import hashlib
import json
import os
from datetime import datetime, timezone

CERT_DIR = "certificates/gpu_strip_71_72"
TOTAL_CHUNKS = 8192
OUT_FILE = os.path.join(CERT_DIR, "SUMMARY.json")


def main() -> None:
    missing = []
    total_checks = 0
    total_failures = 0
    total_seconds = 0.0
    merkle_hasher = hashlib.sha256()

    best_steps = -1
    best_witness = None
    max_peak_val = -1
    max_peak_witness = None

    for cid in range(TOTAL_CHUNKS):
        c_path = os.path.join(CERT_DIR, f"chunk_{cid:03d}.json")
        if not os.path.exists(c_path):
            missing.append(cid)
            continue

        with open(c_path, "r", encoding="utf-8") as f:
            data = json.load(f)

        if data.get("chunk_id") != cid:
            raise ValueError(f"Chunk ID mismatch in {c_path}: got {data.get('chunk_id')}")

        checks = int(data["active_checks"])
        failures = int(data["failures"])
        elapsed = float(data["elapsed_seconds"])
        digest = str(data["sha256"])

        total_checks += checks
        total_failures += failures
        total_seconds += elapsed
        merkle_hasher.update(f"{cid}:{checks}:{failures}:{digest}\n".encode("utf-8"))

        for w in data.get("top_witnesses", []):
            st = int(w["steps"])
            pk = int(w["peak_hex"], 16)
            if st > best_steps:
                best_steps = st
                best_witness = w
            if pk > max_peak_val:
                max_peak_val = pk
                max_peak_witness = w

    completed = TOTAL_CHUNKS - len(missing)
    summary = {
        "strip": "[2^71, 2^72)",
        "total_chunks_target": TOTAL_CHUNKS,
        "completed_chunks": completed,
        "missing_chunks_count": len(missing),
        "missing_chunk_ids_preview": missing[:25],
        "complete": (len(missing) == 0 and total_failures == 0),
        "total_active_checks": total_checks,
        "total_failures": total_failures,
        "total_gpu_seconds": round(total_seconds, 2),
        "master_sha256_manifest": merkle_hasher.hexdigest(),
        "record_stopping_time_witness": best_witness,
        "record_peak_witness": max_peak_witness,
        "generated_utc": datetime.now(timezone.utc).isoformat(),
    }

    os.makedirs(CERT_DIR, exist_ok=True)
    with open(OUT_FILE, "w", encoding="utf-8") as f:
        json.dump(summary, f, indent=2)

    print(f"Completed Chunks : {completed}/{TOTAL_CHUNKS}")
    print(f"Active Checks    : {total_checks:,}")
    print(f"Total Failures   : {total_failures}")
    print(f"Master SHA-256   : {summary['master_sha256_manifest']}")
    if best_witness:
        print(f"Max Steps Witness: {best_witness['x0_hex']} ({best_witness['steps']} steps)")
    print(f"Saved Manifest   : {OUT_FILE}")


if __name__ == "__main__":
    main()
