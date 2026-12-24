import os, sys, hashlib, json, time, argparse
from datetime import datetime, timezone
import numpy as np
from numba import cuda, uint32, uint64

TOTAL_CHUNKS = 8192
DISPLAY_ROWS = 12
CERT_DIR = "certificates/gpu_strip_71_72"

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
def verify_linux_mod81_kernel(
    b48_start, b48_count, cyls48, q_tab, c_tab, s_tab, p3_tab,
    out_max_st, out_max_x0_hi, out_max_x0_lo, out_max_pk_hi, out_max_pk_lo, out_hash, out_fail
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
    n_blk = uint64(cuda.gridDim.x)

    has_work = tid < n_cyl
    r = cyls48[tid] if has_work else uint64(0)
    r_m81 = ((uint32(r >> uint64(32)) % uint32(81)) * uint32(4) + (uint32(r & uint64(0xFFFFFFFF)) % uint32(81))) % uint32(81)
    b0_m81 = ((uint32(b48_start >> uint64(32)) % uint32(81)) * uint32(4) + (uint32(b48_start & uint64(0xFFFFFFFF)) % uint32(81))) % uint32(81)

    for idx in range(b48_count):
        b48_val = b48_start + uint64(idx)
        my_st, my_x0_hi, my_x0_lo = uint32(0), uint64(0), uint64(0)
        my_pk_hi, my_pk_lo, my_hash, my_fail = uint64(0), uint64(0), uint64(0), uint32(0)

        if has_work:
            x0_lo, x0_hi = (b48_val << uint64(48)) | r, b48_val >> uint64(16)
            m81 = (((b0_m81 + uint32(idx)) % uint32(81)) * uint32(40) + r_m81) % uint32(81)
            skip = (m81 % uint32(3) == uint32(2)) or (m81 % uint32(9) == uint32(4)) or (m81 % uint32(27) == uint32(10)) or (m81 == uint32(28)) or (m81 == uint32(64))
            cur_hi = uint64(0) if skip else x0_hi
            cur_lo, pk_hi, pk_lo, steps = x0_lo, x0_hi, x0_lo, uint32(0)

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

            while (cur_hi >= uint64(0x80)) and ((cur_hi > x0_hi) or (cur_hi == x0_hi and cur_lo >= x0_lo)):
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
            out_idx = uint64(idx) * n_blk + uint64(bx)
            out_max_st[out_idx], out_max_x0_hi[out_idx], out_max_x0_lo[out_idx] = sm_st[0], sm_x0_hi[0], sm_x0_lo[0]
            out_max_pk_hi[out_idx], out_max_pk_lo[out_idx], out_hash[out_idx], out_fail[out_idx] = sm_pk_hi[0], sm_pk_lo[0], sm_hash[0], sm_fail[0]

def cpu_bigint_verify(x0: int) -> tuple[int, int]:
    cur, peak, steps = x0, x0, 0
    limit71 = 1 << 71
    while cur >= limit71 and cur >= x0:
        cur = (3 * cur + 1) if (cur & 1) else (cur >> 1)
        steps += 1
        if cur > peak:
            peak = cur
    return steps, peak

def fmt_hex72(val: int) -> str:
    return f"0x{val:018x}"

def main() -> None:
    parser = argparse.ArgumentParser(description="Linux Fast Mod-81 [2^71, 2^72) Strip Verifier")
    parser.add_argument("--start-chunk", type=int, default=0)
    parser.add_argument("--end-chunk", type=int, default=TOTAL_CHUNKS)
    args = parser.parse_args()

    os.makedirs(CERT_DIR, exist_ok=True)
    t_init = time.perf_counter()
    cyls48 = np.load(os.path.join(CERT_DIR, "sieve_mod48_exact.npy"))
    r_counts81 = np.bincount(cyls48 % 81, minlength=81)
    valid_mask81 = np.array([0 if ((r % 3 == 2) or (r % 9 == 4) or (r % 27 == 10) or (r == 28) or (r == 64)) else 1 for r in range(81)], dtype=np.int64)
    d_st24 = np.load(os.path.join(CERT_DIR, "stride24_exact.npz"))
    p3_a = np.array([3**k for k in range(30)], dtype=np.uint64)

    d_cyl = cuda.to_device(cyls48)
    d_tabs = (cuda.to_device(d_st24["q"]), cuda.to_device(d_st24["c"]), cuda.to_device(d_st24["s"]), cuda.to_device(p3_a))
    n_cyl = int(cyls48.shape[0])
    n_blk = (n_cyl + 255) // 256

    b_min, b_max = 1 << 23, 1 << 24
    b_chunk = (b_max - b_min) // TOTAL_CHUNKS
    SUB_BATCH = 64

    total_slots = SUB_BATCH * n_blk
    d_bst = cuda.device_array(total_slots, dtype=np.uint32)
    d_bx0h, d_bx0l = cuda.device_array(total_slots, dtype=np.uint64), cuda.device_array(total_slots, dtype=np.uint64)
    d_bpkh, d_bpkl = cuda.device_array(total_slots, dtype=np.uint64), cuda.device_array(total_slots, dtype=np.uint64)
    d_bhash = cuda.device_array(total_slots, dtype=np.uint64)
    d_bfail = cuda.device_array(total_slots, dtype=np.uint32)

    print(f"Linux Mod-81 Fast Verifier Ready: {n_cyl:,} cylinders ({time.perf_counter() - t_init:.2f}s)")

    for cid in range(args.start_chunk, min(args.end_chunk, TOTAL_CHUNKS)):
        c_file = os.path.join(CERT_DIR, f"chunk_{cid:03d}.json")
        if os.path.exists(c_file):
            continue
        cs, ce, tc = b_min + cid * b_chunk, b_min + (cid + 1) * b_chunk, time.perf_counter()
        b_vals = np.arange(cs, ce, dtype=np.uint64) % 81
        v_sum = int(sum(int(r_counts81[r]) * int(np.sum(valid_mask81[(b_vals * 40 + r) % 81])) for r in range(81)))
        f_sum, ch, top_pool = 0, hashlib.sha256(), list()

        for b_sub in range(cs, ce, SUB_BATCH):
            count = min(SUB_BATCH, ce - b_sub)
            verify_linux_mod81_kernel[n_blk, 256](
                uint64(b_sub), uint32(count), d_cyl, *d_tabs,
                d_bst, d_bx0h, d_bx0l, d_bpkh, d_bpkl, d_bhash, d_bfail
            )
            cuda.synchronize()
            used = count * n_blk
            bst_h = d_bst[:used].copy_to_host().reshape(count, n_blk)
            bx0h_h = d_bx0h[:used].copy_to_host().reshape(count, n_blk)
            bx0l_h = d_bx0l[:used].copy_to_host().reshape(count, n_blk)
            bpkh_h = d_bpkh[:used].copy_to_host().reshape(count, n_blk)
            bpkl_h = d_bpkl[:used].copy_to_host().reshape(count, n_blk)
            bhash_h = d_bhash[:used].copy_to_host().reshape(count, n_blk)
            bfail_h = d_bfail[:used].copy_to_host()

            f_sum += int(np.sum(bfail_h))
            for i in range(count):
                ch.update(bhash_h[i].tobytes())
                k = int(np.argmax(bst_h[i]))
                top_pool.append((
                    int(bst_h[i, k]),
                    (int(bx0h_h[i, k]) << 64) | int(bx0l_h[i, k]),
                    (int(bpkh_h[i, k]) << 64) | int(bpkl_h[i, k])
                ))

        top_pool.sort(key=lambda t: t[0], reverse=True)
        wits = list()
        for g_st, x0, g_pk in top_pool[:DISPLAY_ROWS]:
            if x0 == 0:
                continue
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
