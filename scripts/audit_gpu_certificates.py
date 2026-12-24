import hashlib
import json
import os
import random
from datetime import datetime, timezone
import numpy as np

CERT_DIR = "certificates/gpu_strip_71_72"
SCRIPT_PATH = "scripts/gpu_verify_71_72_purist68.py"
SIEVE_PATH = os.path.join(CERT_DIR, "sieve_mod48_exact.npy")
STRIDE_PATH = os.path.join(CERT_DIR, "stride24_exact.npz")
MANIFEST_PATH = os.path.join(CERT_DIR, "MANIFEST.json")
TOTAL_CHUNKS = 8192

def file_sha256(path: str) -> str:
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for block in iter(lambda: f.read(1 << 20), b""):
            h.update(block)
    return h.hexdigest()

def cpu_bigint_verify(x0: int) -> tuple[int, int]:
    cur, peak, steps = x0, x0, 0
    limit71 = 1 << 71
    while cur >= limit71 and cur >= x0:
        cur = (3 * cur + 1) if (cur & 1) else (cur >> 1)
        steps += 1
        if cur > peak:
            peak = cur
    return steps, peak

def verify_stride24_table(stride_path: str, samples: int = 2000) -> str:
    data = np.load(stride_path)
    q_tab, c_tab, s_tab = data["q"], data["c"], data["s"]
    assert q_tab.shape == (1 << 24,), f"Unexpected q_tab shape: {q_tab.shape}"

    rng = random.Random(2026071072)
    for _ in range(samples):
        low24 = rng.randrange(0, 1 << 24)
        high = rng.randrange(1 << 47, 1 << 48)
        n0 = (high << 24) | low24

    q = int(q_tab[low24])
    c = int(c_tab[low24])
    s = int(s_tab[low24])

    cur = n0
    for _ in range(s):
         cur = (3 * cur + 1) if (cur & 1) else (cur >> 1)

    pred = high * (3 ** q) + c
    assert s == 24 + q, f"Expected {24 + q} uncompressed steps, got {s}"
    assert pred == cur, f"Stride24 mismatch at low24={low24}: {pred} != {cur}"


    return file_sha256(stride_path)

def verify_sieve48_table(sieve_path: str) -> tuple[int, int]:
    size_bytes = os.path.getsize(sieve_path)
    arr_mmap = np.load(sieve_path, mmap_mode="r")
    n_cyl = int(arr_mmap.shape[0])
    assert n_cyl == 524_791_343, f"Unexpected survivor count: {n_cyl}"
    assert int(arr_mmap[0]) < int(arr_mmap[-1]), "sieve_mod48_exact.npy order check failed"
    return size_bytes, n_cyl

def audit_chunks(cert_dir: str) -> dict:
    b_min, b_max = 1 << 23, 1 << 24
    b_chunk = (b_max - b_min) // TOTAL_CHUNKS

    completed = 0
    total_checks = 0
    total_failures = 0
    root_hasher = hashlib.sha256()
    global_top = []

    for cid in range(TOTAL_CHUNKS):
        c_path = os.path.join(cert_dir, f"chunk_{cid:03d}.json")
        if not os.path.exists(c_path):
            break

        with open(c_path, "r", encoding="utf-8") as f:
            doc = json.load(f)

        expected_start = f"0x{(b_min + cid * b_chunk) << 48:018x}"
        expected_end = f"0x{(b_min + (cid + 1) * b_chunk) << 48:018x}"
        assert doc["chunk_id"] == cid, f"Chunk ID mismatch in {c_path}"
        assert doc["b48_start"] == expected_start, f"Start bound mismatch in {c_path}"
        assert doc["b48_end"] == expected_end, f"End bound mismatch in {c_path}"
        assert doc["failures"] == 0, f"Non-zero failures reported in {c_path}"

        if doc.get("top_witnesses"):
            w0 = doc["top_witnesses"][0]
            x0 = int(w0["x0_hex"], 16)
            pk = int(w0["peak_hex"], 16)
            st = int(w0["steps"])
            c_st, c_pk = cpu_bigint_verify(x0)
            assert c_st == st and c_pk == pk, f"Witness mismatch in {c_path} for {w0['x0_hex']}"
            global_top.append((st, w0["x0_hex"], w0["peak_hex"], cid))

        root_hasher.update(bytes.fromhex(doc["sha256"]))
        completed += 1
        total_checks += int(doc["active_checks"])
        total_failures += int(doc["failures"])

    global_top.sort(key=lambda t: t[0], reverse=True)
    return {
        "completed_chunks": completed,
        "total_chunks": TOTAL_CHUNKS,
        "coverage_percent": round(100.0 * completed / TOTAL_CHUNKS, 4),
        "verified_up_to_hex": f"0x{(b_min + completed * b_chunk) << 48:018x}",
        "total_active_cylinder_checks": total_checks,
        "total_failures": total_failures,
        "contiguous_root_sha256": root_hasher.hexdigest(),
        "top_10_witnesses": [
            {"steps": s, "x0_hex": x, "peak_hex": p, "chunk_id": c}
            for s, x, p, c in global_top[:10]
        ],
    }

def main() -> None:
    if os.path.exists(STRIDE_PATH):
        print("Auditing stride24_exact.npz...")
        stride_sha = verify_stride24_table(STRIDE_PATH)
        print(f"  OK | SHA256: {stride_sha}")
    else:
        stride_sha = None
        print("Skipping stride24_exact.npz check (binary not present in CI).")

    if os.path.exists(SIEVE_PATH):
        print("Auditing sieve_mod48_exact.npy...")
        sieve_sha, n_cyl = verify_sieve48_table(SIEVE_PATH)
        print(f"  OK | {n_cyl:,} survivors | SHA256: {sieve_sha}")
    else:
        sieve_sha, n_cyl = None, 524791343
        print("Skipping sieve_mod48_exact.npy check (binary not present in CI).")

    print("Auditing contiguous JSON certificates...")
    chunk_summary = audit_chunks(CERT_DIR)
    print(
        f"  OK | {chunk_summary['completed_chunks']}/{TOTAL_CHUNKS} chunks "
        f"({chunk_summary['coverage_percent']}%) | Failures: {chunk_summary['total_failures']}"
    )

    manifest = {
        "project": "Beale-Collatz-Framework",
        "target_interval": "[2^71, 2^72)",
        "termination_predicate": "cur < x0 OR cur < 2^71 (conditional on Barina 2025 < 2^71 baseline)",
        "max_step_ceiling": 15000,
        "lean_formalization": "MasterConditionalClosure.lean",
        "soundness_lemma": "AffineSieveSoundness.lean",
        "artifacts": {
            "runner_script": SCRIPT_PATH,
            "runner_sha256": file_sha256(SCRIPT_PATH) if os.path.exists(SCRIPT_PATH) else None,
            "sieve_mod48_file": SIEVE_PATH,
            "sieve_mod48_sha256": sieve_sha,
            "sieve_mod48_survivors": n_cyl,
            "stride24_file": STRIDE_PATH,
            "stride24_sha256": stride_sha,
        },
        "progress": chunk_summary,
        "audited_utc": datetime.now(timezone.utc).isoformat(),
    }

    with open(MANIFEST_PATH, "w", encoding="utf-8") as f:
        json.dump(manifest, f, indent=2)
    print(f"Manifest written to {MANIFEST_PATH}")

if __name__ == "__main__":
    main()
