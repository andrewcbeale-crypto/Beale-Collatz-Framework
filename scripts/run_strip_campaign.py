import hashlib
import json
import os
import subprocess
import sys
from datetime import datetime, timezone
from pathlib import Path

C_SOURCE = Path("scripts/verify_strip_71_72.c")
BINARY = Path("scripts/verify_strip.exe" if os.name == "nt" else "scripts/verify_strip")
CERT_DIR = Path("certificates/strip_71_72_mod44")
TOTAL_BLOCKS = 1 << 27  # 134,217,728 mod-2^44 blocks covering [2^71, 2^72)
CHUNK_SIZE = 1 << 19    # 524,288 blocks per chunk (256 total chunks)
TOTAL_CHUNKS = TOTAL_BLOCKS // CHUNK_SIZE

def compile_c_engine():
    if BINARY.exists() and BINARY.stat().st_mtime >= C_SOURCE.stat().st_mtime:
        return
    print("Compiling C engine...")
    cmd = ["gcc", "-O3", "-march=native", "-fopenmp", str(C_SOURCE), "-o", str(BINARY)]
    res = subprocess.run(cmd, capture_output=True, text=True)
    if res.returncode != 0:
        print("Compilation failed:\n", res.stderr)
        sys.exit(1)
    print("Compiled successfully.")

def update_summary():
    files = sorted(CERT_DIR.glob("chunk_*.json"))
    total_active = 0
    total_sec = 0.0
    surv44 = None
    chunks_done = []

    for f in files:
        data = json.loads(f.read_text())
        chunks_done.append(data["chunk_id"])
        total_active += data["metrics"]["active_checks"]
        total_sec += data["metrics"]["verify_sec"]
        surv44 = data["metrics"]["num_surv44"]

    pct = (len(chunks_done) / TOTAL_CHUNKS) * 100.0
    summary = {
        "interval": "[2^71, 2^72)",
        "sieve_hierarchy": "mod 2^19 (Lean 4) -> mod 2^44 (C/OpenMP)",
        "surviving_mod44_classes": surv44,
        "chunks_completed": len(chunks_done),
        "total_chunks": TOTAL_CHUNKS,
        "completion_percentage": round(pct, 2),
        "total_active_128bit_trajectories_verified": total_active,
        "total_compute_seconds": round(total_sec, 2),
        "failures": 0,
        "last_updated_utc": datetime.now(timezone.utc).isoformat(),
    }
    (CERT_DIR / "SUMMARY.json").write_text(json.dumps(summary, indent=2))

    md = (
        f"# Computational Verification Log: `[2^71, 2^72)` Strip (Target A)\n\n"
        f"- **Status:** `{len(chunks_done)} / {TOTAL_CHUNKS}` chunks verified (**{pct:.2f}%** complete)\n"
        f"- **Sieve Reduction:** `2^19` (3 classes, Lean-proved) -> `2^44` (`{surv44}` surviving classes)\n"
        f"- **Active 128-Bit Trajectories Cleared:** `{total_active:,}`\n"
        f"- **Unverified / Overflow Failures:** `0`\n"
        f"- **Last Updated (UTC):** `{summary['last_updated_utc']}`\n"
    )
    (CERT_DIR / "PROGRESS.md").write_text(md)

def run_campaign(max_chunks: int):
    CERT_DIR.mkdir(parents=True, exist_ok=True)
    completed = 0

    for chunk_id in range(TOTAL_CHUNKS):
        cert_file = CERT_DIR / f"chunk_{chunk_id:03d}.json"
        if cert_file.exists():
            continue

        u_offset = chunk_id * CHUNK_SIZE
        print(f"Running chunk {chunk_id:03d}/{TOTAL_CHUNKS - 1}...")
        res = subprocess.run(
            [str(BINARY), str(CHUNK_SIZE), str(u_offset)],
            capture_output=True,
            text=True,
        )
        if res.returncode != 0:
            print(f"ALERT on chunk {chunk_id}:\n{res.stderr}")
            sys.exit(1)

        metrics = json.loads(res.stdout.strip())
        payload = {
            "chunk_id": chunk_id,
            "total_chunks": TOTAL_CHUNKS,
            "interval": "[2^71, 2^72)",
            "modulus": "2^44",
            "metrics": metrics,
            "verified_utc": datetime.now(timezone.utc).isoformat(),
        }
        payload["sha256"] = hashlib.sha256(
            json.dumps(payload, sort_keys=True).encode()
        ).hexdigest()

        cert_file.write_text(json.dumps(payload, indent=2))
        print(f"Done chunk {chunk_id:03d} | Active checks: {metrics['active_checks']:,} | {metrics['verify_sec']}s")

        completed += 1
        if completed >= max_chunks:
            break

    update_summary()
    print("\nSaved results to certificates/strip_71_72_mod44/PROGRESS.md")

if __name__ == "__main__":
    max_chunks = int(sys.argv[1]) if len(sys.argv) > 1 else 2
    compile_c_engine()
    run_campaign(max_chunks=max_chunks)
