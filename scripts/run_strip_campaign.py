import hashlib
import json
import os
import platform
import subprocess
import sys
import time
from datetime import datetime, timezone

TOTAL_CHUNKS = 256
BLOCKS_PER_CHUNK = 524288  # 2^27 / 256
OUT_DIR = "certificates/strip_71_72_mod44"
SURVIVING_MOD19_RESIDUES = (258207, 520351, 231583)

def get_bin_path():
    ext = ".exe" if platform.system() == "Windows" else ""
    return f"scripts/verify_strip{ext}"

def compile_engine():
    c_src = "scripts/verify_strip_71_72.c"
    bin_path = get_bin_path()
    print("Compiling C engine with native CPU optimizations...")
    cmd = ["gcc", "-O3", "-march=native", "-flto", "-fopenmp", c_src, "-o", bin_path]
    res = subprocess.run(cmd, capture_output=True, text=True)
    if res.returncode != 0:
        cmd_fallback = ["gcc", "-O3", "-fopenmp", c_src, "-o", bin_path]
        res = subprocess.run(cmd_fallback, capture_output=True, text=True)
        if res.returncode != 0:
            print("Compilation failed:\n", res.stderr)
            sys.exit(1)
    print("Compiled successfully.\n")
    return bin_path

def render_bar(done, total, width=30):
    filled = int(width * done / total)
    return "[" + ("#" * filled) + ("-" * (width - filled)) + "]"

def update_progress_files():
    chunk_files = sorted(
        f for f in os.listdir(OUT_DIR) if f.startswith("chunk_") and f.endswith(".json")
    )
    completed = len(chunk_files)
    total_active = 0
    total_failures = 0
    total_sec = 0.0
    chunks_data = []

    for fname in chunk_files:
        with open(os.path.join(OUT_DIR, fname), "r", encoding="utf-8") as f:
            data = json.load(f)
            total_active += data["metrics"]["active_checks"]
            total_failures += data["metrics"]["failures"]
            total_sec += data["metrics"]["verify_sec"]
            chunks_data.append(data)

    pct = (completed / TOTAL_CHUNKS) * 100.0
    summary = {
        "framework_version": "4.2.0",
        "target_interval": "[2^71, 2^72)",
        "sieve_mod19_survivors": list(SURVIVING_MOD19_RESIDUES),
        "sieve_depth": "mod 2^52",
        "total_chunks": TOTAL_CHUNKS,
        "completed_chunks": completed,
        "completion_pct": round(pct, 2),
        "total_active_checks": total_active,
        "total_failures": total_failures,
        "total_compute_sec": round(total_sec, 2),
        "last_updated_utc": datetime.now(timezone.utc).isoformat(),
    }

    with open(os.path.join(OUT_DIR, "SUMMARY.json"), "w", encoding="utf-8") as f:
        json.dump(summary, f, indent=2)

    status_badge = (
        "COMPLETE (100% VERIFIED)"
        if completed == TOTAL_CHUNKS and total_failures == 0
        else f"IN PROGRESS ({completed}/{TOTAL_CHUNKS})"
    )
    md_lines = [
        "# Strip `[2^71, 2^72)` Mod-2^52 Verification Progress",
        "",
        f"- **Status:** {status_badge} ({pct:.2f}% complete)",
        "- **Base Corridors (mod 2^19):** `{258207, 520351, 231583}`",
        f"- **Total Active Trajectory Checks:** `{total_active:,}`",
        f"- **Unverified / Overflow Failures:** `{total_failures}`",
        f"- **Cumulative C Engine Time:** `{total_sec:.2f}s`",
        f"- **Last Updated:** `{summary['last_updated_utc']}`",
        "",
        "## Recent Verified Chunks",
        "| Chunk | Mod-2^52 Survivors | Active Checks | Failures | Time (s) | SHA-256 Prefix |",
        "| :--- | ---: | ---: | ---: | ---: | :--- |",
    ]
    for d in chunks_data[-15:]:
        m = d["metrics"]
        md_lines.append(
            f"| `{d['chunk_id']:03d}` | {m['num_surv44']:,} | {m['active_checks']:,} | "
            f"{m['failures']} | {m['verify_sec']:.2f} | `{d['sha256'][:16]}...` |"
        )

    with open(os.path.join(OUT_DIR, "PROGRESS.md"), "w", encoding="utf-8") as f:
        f.write("\n".join(md_lines) + "\n")

    return completed, total_active, total_sec

def run_campaign(max_chunks=256):
    os.makedirs(OUT_DIR, exist_ok=True)
    bin_path = compile_engine()

    existing = len([f for f in os.listdir(OUT_DIR) if f.startswith("chunk_") and f.endswith(".json")])
    print(f"Resuming campaign: {existing}/{TOTAL_CHUNKS} chunks already completed.\n")

    ran = 0
    session_start = time.time()

    for chunk_id in range(TOTAL_CHUNKS):
        out_file = os.path.join(OUT_DIR, f"chunk_{chunk_id:03d}.json")
        if os.path.exists(out_file):
            continue
        if ran >= max_chunks:
            break

        u_offset = chunk_id * BLOCKS_PER_CHUNK
        print(f"Running chunk {chunk_id:03d}/{TOTAL_CHUNKS - 1} (offset {u_offset:,})...", flush=True)

        t0 = time.time()
        res = subprocess.run(
            [bin_path, str(BLOCKS_PER_CHUNK), str(u_offset)],
            capture_output=True,
            text=True,
        )
        wall_sec = time.time() - t0

        if res.returncode != 0:
            print(f"Error on chunk {chunk_id}: {res.stderr}")
            sys.exit(1)

        metrics = json.loads(res.stdout.strip())
        if metrics["failures"] != 0:
            print(f"CRITICAL: Non-zero failure in chunk {chunk_id}!")
            sys.exit(1)

        payload = {
            "chunk_id": chunk_id,
            "total_chunks": TOTAL_CHUNKS,
            "interval": "[2^71, 2^72)",
            "sieve_mod19_survivors": list(SURVIVING_MOD19_RESIDUES),
            "metrics": metrics,
            "wall_sec": round(wall_sec, 3),
            "timestamp_utc": datetime.now(timezone.utc).isoformat(),
        }
        canonical = json.dumps(payload, sort_keys=True).encode("utf-8")
        payload["sha256"] = hashlib.sha256(canonical).hexdigest()

        with open(out_file, "w", encoding="utf-8") as f:
            json.dump(payload, f, indent=2)

        ran += 1
        completed, total_active, _ = update_progress_files()

        avg_sec = (time.time() - session_start) / ran
        rem_chunks = TOTAL_CHUNKS - completed
        eta_min = (rem_chunks * avg_sec) / 60.0
        bar = render_bar(completed, TOTAL_CHUNKS)
        pct = (completed / TOTAL_CHUNKS) * 100.0

        print(
            f"  {bar} {pct:5.1f}% ({completed}/{TOTAL_CHUNKS}) | "
            f"Chunk: {metrics['verify_sec']:.1f}s (sieve: {metrics['sieve_sec']:.2f}s) | "
            f"ETA: {eta_min:.1f} min | Checks: {total_active:,}"
        )

if __name__ == "__main__":
    limit = int(sys.argv[1]) if len(sys.argv) > 1 else 256
    run_campaign(max_chunks=limit)
