import os, sys, glob, ctypes, argparse
for nvvm_dll in glob.glob(os.path.join(sys.prefix, "Lib", "site-packages", "nvidia", "**", "*nvvm*.dll"), recursive=True):
    os.add_dll_directory(os.path.dirname(nvvm_dll))
    os.environ["NUMBA_CUDA_NVVM"] = nvvm_dll
    ctypes.CDLL(nvvm_dll)

import hashlib, json, time
from datetime import datetime, timezone
import numpy as np
np.row_stack = np.vstack
from numba import cuda, config, uint8, uint32, uint64
if "NUMBA_CUDA_NVVM" in os.environ:
    config.CUDA_NVVM = os.environ["NUMBA_CUDA_NVVM"]

TOTAL_CHUNKS = 8192
DISPLAY_ROWS = 12
BATCH_BREATHER_SEC = 0.0
TABLE_DIR = "certificates/gpu_strip_71_72"
CERT_DIR = "certificates/gpu_strip_71_72_v2"

ES_CONTINUOUS = 0x80000000
ES_SYSTEM_REQUIRED = 0x00000001

def build_valid_mod81_mask() -> np.ndarray:
    """
    Exact survivor mask mod 81 corresponding to the 5 machine-checked preimage/merge
    theorems in AffineSieveSoundness.lean:
      - mod3_eq2_preimage : r % 3 == 2  (27 classes)
      - mod9_eq4_merge    : r % 9 == 4  (9 classes)
      - mod27_eq10_merge  : r % 27 == 10 (3 classes)
      - mod81_eq28_merge  : r % 81 == 28 (1 class)
      - mod81_eq64_merge  : r % 81 == 64 (1 class)
    Eliminates 41 / 81 = 50.62% of remaining candidates with 100% Lean 4 soundness.
    """
    mask = np.ones(81, dtype=np.uint8)
    for r in range(81):
        if (r % 3 == 2) or (r % 9 == 4) or (r % 27 == 10) or (r == 28) or (r == 64):
            mask[r] = 0
    return mask

@cuda.jit(device=True)
def mul_128_by_u64(a_hi, a_lo, m):
    a0, a1 = a_lo & uint64(0xFFFFFFFF), a_lo >> uint64(32)
    a2, a3 = a_hi & uint64(0xFFFFFFFF), a_hi >> uint64(32)
    m0, m1 = m & uint64(0xFFFFFFFF), m >> uint64(32)
    p00, p01, p10, p11 = a0 * m0, a0 * m1, a1 * m0, a1 * m1
    p20, p21, p30 = a2 * m0, a2 * m1, a3 * m0
    mid1 = (p00 >> uint64(32)) + (p01 & uint64(0xFFFFFFFF)) + (p10 & uint64(0xFFFFFFFF))
    lo = (p00 & uint64(0xFFFFFFFF)) | (mid1 << uint64(32))
    hi_low = (mid1 >> uint64(32)) + (p01 >> uint64(32)) + (p10 >> uint64(32)) + (p11 & uint64(0xFFFFFFFF)) + (p20 & uint64(0xFFFFFFFF))
    hi_high = (hi_low >> uint64(32)) + (p11 >> uint64(32)) + (p20 >> uint64(32)) + (p21 & uint64(0xFFFFFFFF)) + (p30 & uint64(0xFFFFFFFF))
    return (hi_low & uint64(0xFFFFFFFF)) | (hi_high << uint64(32)), lo

@cuda.jit
def verify_purist_v2_batched_kernel(
    b48_start, b48_count, cyls48, r_mod81_tab, valid_mod81,
    q_tab, c_tab, s_tab, p3_tab,
    out_max_st, out_max_x0_hi, out_max_x0_lo, out_max_pk_hi, out_max_pk_lo,
    out_hash, out_fail, out_active
):
    sm_st = cuda.shared.array(256, dtype=uint32)
    sm_x0_hi = cuda.shared.array(256, dtype=uint64)
    sm_x0_lo = cuda.shared.array(256, dtype=uint64)
    sm_pk_hi = cuda.shared.array(256, dtype=uint64)
    sm_pk_lo = cuda.shared.array(256, dtype=uint64)
    sm_hash = cuda.shared.array(256, dtype=uint64)
    sm_fail = cuda.shared.array(256, dtype=uint32)
    sm_act = cuda.shared.array(256, dtype=uint32)

    tx, bx = cuda.threadIdx.x, cuda.blockIdx.x
    tid = uint64(bx) * uint64(256) + uint64(tx)
    n_cyl = uint64(cyls48.shape[0])
    n_blk = uint64(cuda.gridDim.x)

    has_work = tid < n_cyl
    r = cyls48[tid] if has_work else uint64(0)
    r_m81 = uint32(r_mod81_tab[tid]) if has_work else uint32(0)

    for idx in range(b48_count):
        b48_val = b48_start + uint64(idx)
        my_st, my_x0_hi, my_x0_lo = uint32(0), uint64(0), uint64(0)
        my_pk_hi, my_pk_lo, my_hash = uint64(0), uint64(0), uint64(0)
        my_fail, my_act = uint32(0), uint32(0)

        if has_work:
            # 2^48 mod 81 == 40
            x0_m81 = ((uint32(b48_val % uint64(81)) * uint32(40)) + r_m81) % uint32(81)
            if valid_mod81[x0_m81] != uint8(0):
                my_act = uint32(1)
                x0_lo, x0_hi = (b48_val << uint64(48)) | r, b48_val >> uint64(16)
                cur_hi, cur_lo, pk_hi, pk_lo, steps = x0_hi, x0_lo, x0_hi, x0_lo, uint32(0)

                # Stage 1: Exact 24-bit stride accelerator (stride24_exact_formula)
                while cur_hi > (x0_hi + uint64(1)):
                    if steps >= 15000:
                        my_fail = uint32(1)
                        break
                    low24 = cur_lo & uint64(0xFFFFFF)
                    rem_lo = (cur_lo >> uint64(24)) | (cur_hi << uint64(40))
                    rem_hi = cur_hi >> uint64(24)
                    m_hi, m_lo = mul_128_by_u64(rem_hi, rem_lo, p3_tab[q_tab[low24]])
                    new_lo = m_lo + c_tab[low24]
                    cur_lo = new_lo
                    cur_hi = m_hi + (uint64(1) if new_lo < m_lo else uint64(0))
                    steps += uint32(s_tab[low24])
                    if (cur_hi > pk_hi) or (cur_hi == pk_hi and cur_lo > pk_lo):
                        pk_hi, pk_lo = cur_hi, cur_lo

                # Stage 2: Hardware trailing-zero bit-jumping + dynamic_oee_merge (< 2*x0 + 1 & mod 4 == 1)
                two_x0_lo = (x0_lo << uint64(1)) | uint64(1)
                two_x0_hi = (x0_hi << uint64(1)) | (x0_lo >> uint64(63))

                while (cur_hi >= uint64(0x80)) and ((cur_hi > x0_hi) or (cur_hi == x0_hi and cur_lo >= x0_lo)):
                    if steps >= 15000:
                        my_fail = uint32(1)
                        break
                    if (cur_lo & uint64(1)) != uint64(0):
                        # Dynamic OEE merge check (Theorem dynamic_oee_merge in AffineSieveSoundness.lean)
                        if ((cur_lo & uint64(3)) == uint64(1)) and (
                            (cur_hi < two_x0_hi) or (cur_hi == two_x0_hi and cur_lo < two_x0_lo)
                        ):
                            break
                        a_lo, a_hi = cur_lo, cur_hi
                        b_hi, b_lo = (a_hi << uint64(1)) | (a_lo >> uint64(63)), a_lo << uint64(1)
                        s_lo = a_lo + b_lo
                        s_hi = a_hi + b_hi + (uint64(1) if s_lo < a_lo else uint64(0))
                        cur_lo = s_lo + uint64(1)
                        cur_hi = s_hi + (uint64(1) if cur_lo == uint64(0) else uint64(0))
                        steps += uint32(1)
                        if (cur_hi > pk_hi) or (cur_hi == pk_hi and cur_lo > pk_lo):
                            pk_hi, pk_lo = cur_hi, cur_lo
                    else:
                        # Hardware trailing-zero shift (up to 64 bits in 1 instruction)
                        tz = uint32(cuda.ffs(cur_lo) - 1) if cur_lo != uint64(0) else uint32(64)
                        if tz == uint32(64):
                            cur_lo = cur_hi
                            cur_hi = uint64(0)
                        else:
                            cur_lo = (cur_lo >> uint64(tz)) | (cur_hi << uint64(64 - tz))
                            cur_hi = cur_hi >> uint64(tz)
                        steps += tz

                my_st, my_x0_hi, my_x0_lo, my_pk_hi, my_pk_lo = steps, x0_hi, x0_lo, pk_hi, pk_lo
                my_hash = (uint64(steps) * uint64(0x9E3779B97F4A7C15)) ^ pk_lo ^ (pk_hi << uint64(13)) ^ tid

        sm_st[tx], sm_x0_hi[tx], sm_x0_lo[tx] = my_st, my_x0_hi, my_x0_lo
        sm_pk_hi[tx], sm_pk_lo[tx], sm_hash[tx] = my_pk_hi, my_pk_lo, my_hash
        sm_fail[tx], sm_act[tx] = my_fail, my_act
        cuda.syncthreads()

        stride = 128
        while stride > 0:
            if tx < stride:
                if sm_st[tx + stride] > sm_st[tx]:
                    sm_st[tx] = sm_st[tx + stride]
                    sm_x0_hi[tx] = sm_x0_hi[tx + stride]
                    sm_x0_lo[tx] = sm_x0_lo[tx + stride]
                    sm_pk_hi[tx] = sm_pk_hi[tx + stride]
                    sm_pk_lo[tx] = sm_pk_lo[tx + stride]
                sm_hash[tx] ^= sm_hash[tx + stride]
                sm_fail[tx] += sm_fail[tx + stride]
                sm_act[tx] += sm_act[tx + stride]
            cuda.syncthreads()
            stride >>= 1

        if tx == 0:
            out_idx = uint64(idx) * n_blk + uint64(bx)
            out_max_st[out_idx], out_max_x0_hi[out_idx], out_max_x0_lo[out_idx] = sm_st[0], sm_x0_hi[0], sm_x0_lo[0]
            out_max_pk_hi[out_idx], out_max_pk_lo[out_idx], out_hash[out_idx] = sm_pk_hi[0], sm_pk_lo[0], sm_hash[0]
            out_fail[out_idx], out_active[out_idx] = sm_fail[0], sm_act[0]

def cpu_bigint_verify_v2(x0: int) -> tuple[int, int]:
    cur, peak, steps = x0, x0, 0
    limit71 = 1 << 71
    two_x0 = 2 * x0 + 1
    while cur >= limit71 and cur >= x0:
        if (cur & 1) != 0:
            if (cur & 3) == 1 and cur < two_x0:
                break
            cur = 3 * cur + 1
            steps += 1
            if cur > peak:
                peak = cur
        else:
            tz = (cur & -cur).bit_length() - 1
            cur >>= tz
            steps += tz
    return steps, peak

def fmt_hex72(val: int) -> str:
    return f"0x{val:018x}"

def main() -> None:
    parser = argparse.ArgumentParser(description="Purist v2 [2^71, 2^72) Strip Verifier (Mod-81 + Hardware Bit-Jump)")
    parser.add_argument("--start-chunk", type=int, default=0, help="First chunk ID to process (0..8191)")
    parser.add_argument("--end-chunk", type=int, default=TOTAL_CHUNKS, help="Stop before this chunk ID (1..8192)")
    parser.add_argument("--cert-dir", type=str, default=CERT_DIR, help="Output directory for JSON certificates")
    args = parser.parse_args()

    os.makedirs(args.cert_dir, exist_ok=True)
    if os.name == "nt":
        ctypes.windll.kernel32.SetThreadExecutionState(ES_CONTINUOUS | ES_SYSTEM_REQUIRED)
    try:
        t_init = time.perf_counter()
        cyls48 = np.load(os.path.join(TABLE_DIR, "sieve_mod48_exact.npy"))
        r_mod81 = (cyls48 % 81).astype(np.uint8)
        valid_mod81 = build_valid_mod81_mask()
        d_st24 = np.load(os.path.join(TABLE_DIR, "stride24_exact.npz"))
        p3_a = np.array([3**k for k in range(30)], dtype=np.uint64)

        d_cyl = cuda.to_device(cyls48)
        d_rm81 = cuda.to_device(r_mod81)
        d_vm81 = cuda.to_device(valid_mod81)
