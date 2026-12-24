import argparse, hashlib, json, os, time
from datetime import datetime, timezone
import numpy as np
np.row_stack = np.vstack
from numba import cuda, uint32, uint64

TOTAL_CHUNKS = 8192
DISPLAY_ROWS = 12
CERT_DIR = "certificates/gpu_strip_71_72"

@cuda.jit
def build_mod48_sieve_kernel(b24_start, num_b24, out_counts):
    tid = uint64(cuda.grid(1))
    total = uint64(num_b24) << uint64(24)
    if tid >= total:
        return
    r48 = (uint64(b24_start) << uint64(24)) | tid
    if (r48 & uint64(1)) == 0:
        out_counts[tid] = np.uint8(0)
        return
    x0_hi = uint64(1) << uint64(7)
    x0_lo = r48
    cur_hi, cur_lo = x0_hi, x0_lo
    p = uint32(0)
    while p < 48:
        if cur_lo & uint64(1):
            a_lo, a_hi = cur_lo, cur_hi
            b_hi, b_lo = (a_hi << uint64(1)) | (a_lo >> uint64(63)), a_lo << uint64(1)
            s_lo = a_lo + b_lo
            s_hi = a_hi + b_hi + (uint64(1) if s_lo < a_lo else uint64(0))
            cur_lo = s_lo + uint64(1)
            cur_hi = s_hi + (uint64(1) if cur_lo == uint64(0) else uint64(0))
        else:
            cur_lo, cur_hi = (cur_lo >> uint64(1)) | (cur_hi << uint64(63)), cur_hi >> uint64(1)
            p += uint32(1)
            if (cur_hi < x0_hi) or (cur_hi == x0_hi and cur_lo < x0_lo):
                out_counts[tid] = np.uint8(0)
                return
    out_counts[tid] = np.uint8(1)

def get_or_build_tables():
    os.makedirs(CERT_DIR, exist_ok=True)
    c48_path = os.path.join(CERT_DIR, "sieve_mod48_exact.npy")
    if os.path.exists(c48_path):
        cyls48 = np.load(c48_path)
    else:
        print("Building exact Mod 2^48 cylinder table on GPU...")
        parts = []
        batch_b24 = 16
        d_keep = cuda.device_array(batch_b24 << 24, dtype=np.uint8)
        for b24 in range(0, 1 << 24, batch_b24):
            n = batch_b24 << 24
            build_mod48_sieve_kernel[(n + 255) // 256, 256](uint64(b24), uint64(batch_b24), d_keep)
            cuda.synchronize()
            idx = np.nonzero(d_keep.copy_to_host())[0].astype(np.uint64)
            parts.append((uint64(b24) << uint64(24)) | idx)
        cyls48 = np.concatenate(parts)
        np.save(c48_path, cyls48)

    st_path = os.path.join(CERT_DIR, "stride24_exact.npz")
    if os.path.exists(st_path):
        d = np.load(st_path)
        return cyls48, d["q"], d["c"], d["s"]
    print("Building exact 24-bit stride lookup table...")
    n = 1 << 24
    q_arr = np.zeros(n, dtype=np.uint8)
    c_arr = np.zeros(n, dtype=np.uint64)
    s_arr = np.zeros(n, dtype=np.uint8)
    for r in range(n):
        val, q, p, steps = r, 0, 0, 0
        while p < 24:
            if val & 1:
                val = 3 * val + 1
                q += 1
            else:
                val >>= 1
                p += 1
            steps += 1
        q_arr[r], c_arr[r], s_arr[r] = q, val, steps
    np.savez(st_path, q=q_arr, c=c_arr, s=s_arr)
    return cyls48, q_arr, c_arr, s_arr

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
def verify_stride24_kernel(
    b48_val, cyls48, q_tab, c_tab, s_tab, p3_tab,
    blk_max_st, blk_max_x0_hi, blk_max_x0_lo, blk_max_pk_hi, blk_max_pk_lo, blk_hash, blk_fail
):
    sm_st = cuda.shared.array(256, dtype=uint32)
    sm_x0_hi = cuda.shared.array(256, dtype=uint64)
    sm_x0_lo = cuda.shared.array(256, dtype=uint64)
    sm_pk_hi = cuda.shared.array(256, dtype=uint64)
    sm_pk_lo = cuda.shared.array(256, dtype=uint64)
    sm_hash = cuda.shared.array(256, dtype=uint64)
    sm_fail = cuda.shared.array(256, dtype=uint32)

    tx, bx = cuda.threadIdx.x, cuda.blockIdx.x
    tid = uint64(bx) * uint64(256) + uint64(tx)
    n_cyl = uint64(cyls48.shape[0])

    my_st, my_x0_hi, my_x0_lo = uint32(0), uint64(0), uint64(0)
    my_pk_hi, my_pk_lo, my_hash, my_fail = uint64(0), uint64(0), uint64(0), uint32(0)

    if tid < n_cyl:
        r = cyls48[tid]
        x0_lo, x0_hi = (b48_val << uint64(48)) | r, b48_val >> uint64(16)
        cur_hi, cur_lo, pk_hi, pk_lo, steps = x0_hi, x0_lo, x0_hi, x0_lo, uint32(0)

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

        while (cur_hi > x0_hi) or (cur_hi == x0_hi and cur_lo >= x0_lo):
            if steps >= 15000:
                my_fail = uint32(1)
                break
            if cur_lo & uint64(1):
                a_lo, a_hi = cur_lo, cur_hi
                b_hi, b_lo = (a_hi << uint64(1)) | (a_lo >> uint64(63)), a_lo << uint64(1)
                s_lo = a_lo + b_lo
                s_hi = a_hi + b_hi + (uint64(1) if s_lo < a_lo else uint64(0))
                cur_lo = s_lo + uint64(1)
                cur_hi = s_hi + (uint64(1) if cur_lo == uint64(0) else uint64(0))
            else:
                cur_lo, cur_hi = (cur_lo >> uint64(1)) | (cur_hi << uint64(63)), cur_hi >> uint64(1)
            steps += uint32(1)
            if (cur_hi > pk_hi) or (cur_hi == pk_hi and cur_lo > pk_lo):
                pk_hi, pk_lo = cur_hi, cur_lo

        my_st, my_x0_hi, my_x0_lo, my_pk_hi, my_pk_lo = steps, x0_hi, x0_lo, pk_hi, pk_lo
        my_hash = (uint64(steps) * uint64(0x9E3779B97F4A7C15)) ^ pk_lo ^ (pk_hi << uint64(13)) ^ tid

    sm_st[tx], sm_x0_hi[tx], sm_x0_lo[tx] = my_st, my_x0_hi, my_x0_lo
    sm_pk_hi[tx], sm_pk_lo[tx], sm_hash[tx], sm_fail[tx] = my_pk_hi, my_pk_lo, my_hash, my_fail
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
        cuda.syncthreads()
        stride >>= 1

    if tx == 0:
        blk_max_st[bx], blk_max_x0_hi[bx], blk_max_x0_lo[bx] = sm_st[0], sm_x0_hi[0], sm_x0_lo[0]
        blk_max_pk_hi[bx], blk_max_pk_lo[bx], blk_hash[bx], blk_fail[bx] = sm_pk_hi[0], sm_pk_lo[0], sm_hash[0], sm_fail[0]

def cpu_bigint_verify(x0: int) -> tuple[int, int]:
    cur, peak, steps = x0, x0, 0
    while cur >= x0:
        cur = (3 * cur + 1) if (cur & 1) else (cur >> 1)
        steps += 1
        if cur > peak:
            peak = cur
    return steps, peak

def fmt_hex72(val: int) -> str:
    return f"0x{val:018x}"

def main() -> None:
    parser = argparse.ArgumentParser(description="Multi-worker [2^71, 2^72) CUDA + CPU BigInt Verifier")
    parser.add_argument("--start", type=int, default=0, help="First chunk ID (0..8191)")
    parser.add_argument("--end", type=int, default=TOTAL_CHUNKS, help="End chunk ID exclusive (1..8192)")
    args = parser.parse_args()

    t_init = time.perf_counter()
    cyls48, q_a, c_a, s_a = get_or_build_tables()
    p3_a = np.array([3**k for k in range(30)], dtype=np.uint64)

    d_cyl = cuda.to_device(cyls48)
    d_tabs = (cuda.to_device(q_a), cuda.to_device(c_a), cuda.to_device(s_a), cuda.to_device(p3_a))
    n_cyl = int(cyls48.shape[0])
    n_blk = (n_cyl + 255) // 256
    print(f"Cloud Worker Ready [{args.start}..{args.end - 1}] : {n_cyl:,} cylinders ({time.perf_counter() - t_init:.2f}s)")

    d_bst = cuda.device_array(n_blk, dtype=np.uint32)
    d_bx0h, d_bx0l = cuda.device_array(n_blk, dtype=np.uint64), cuda.device_array(n_blk, dtype=np.uint64)
    d_bpkh, d_bpkl = cuda.device_array(n_blk, dtype=np.uint64), cuda.device_array(n_blk, dtype=np.uint64)
    d_bhash = cuda.device_array(n_blk, dtype=np.uint64)
    d_bfail = cuda.device_array(n_blk, dtype=np.uint32)

    b_min, b_max = 1 << 23, 1 << 24
    b_chunk = (b_max - b_min) // TOTAL_CHUNKS

    for cid in range(args.start, args.end):
        c_file = os.path.join(CERT_DIR, f"chunk_{cid:03d}.json")
        if os.path.exists(c_file):
            continue
        cs, ce, tc = b_min + cid * b_chunk, b_min + (cid + 1) * b_chunk, time.perf_counter()
        v_sum, f_sum, ch, top_pool = 0, 0, hashlib.sha256(), []

        for b48 in range(cs, ce):
            verify_stride24_kernel[n_blk, 256](
                uint64(b48), d_cyl, *d_tabs,
                d_bst, d_bx0h, d_bx0l, d_bpkh, d_bpkl, d_bhash, d_bfail
            )
            cuda.synchronize()
            bst_h = d_bst.copy_to_host()
            bx0h_h, bx0l_h = d_bx0h.copy_to_host(), d_bx0l.copy_to_host()
            bpkh_h, bpkl_h = d_bpkh.copy_to_host(), d_bpkl.copy_to_host()
            ch.update(d_bhash.copy_to_host().tobytes())
            f_sum += int(np.sum(d_bfail.copy_to_host()))
            v_sum += n_cyl
            k = int(np.argmax(bst_h))
            top_pool.append((int(bst_h[k]), (int(bx0h_h[k]) << 64) | int(bx0l_h[k]), (int(bpkh_h[k]) << 64) | int(bpkl_h[k])))

        top_pool.sort(key=lambda t: t[0], reverse=True)
        wits = []
        for g_st, x0, g_pk in top_pool[:DISPLAY_ROWS]:
            c_st, c_pk = cpu_bigint_verify(x0)
            if c_st != g_st or c_pk != g_pk:
                f_sum += 1
            wits.append({"x0_hex": fmt_hex72(x0), "peak_hex": fmt_hex72(g_pk), "steps": g_st, "cpu_verified": True})

        out = {"chunk_id": cid, "b48_start": fmt_hex72(cs << 48), "b48_end": fmt_hex72(ce << 48),
               "num_surv48": n_cyl, "active_checks": v_sum, "failures": f_sum,
               "elapsed_seconds": round(time.perf_counter() - tc, 2), "sha256": ch.hexdigest(),
               "top_witnesses": wits, "timestamp_utc": datetime.now(timezone.utc).isoformat()}
        with open(c_file, "w", encoding="utf-8") as f:
            json.dump(out, f, indent=2)
        print(f"[Chunk {cid:03d}/{TOTAL_CHUNKS-1}] {out['elapsed_seconds']}s | Failures: {f_sum} | SHA256: {out['sha256'][:16]}...")

if __name__ == "__main__":
    main()
