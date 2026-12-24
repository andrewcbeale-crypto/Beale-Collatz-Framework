import glob
import os
import re
import subprocess
import sys

CERT_DIR = os.path.join("certificates", "gpu_strip_71_72")
WORKER_SCRIPT = os.path.join("scripts", "gpu_verify_71_72_v2.py")
START_CHUNK = 203
END_CHUNK = 1024  # 200 chunks: 0203..0402 (safe zone below Pod range 1024+)

def get_done_chunks():
    done = set()
    for p in glob.glob(os.path.join(CERT_DIR, "chunk_*.json")):
        m = re.search(r"chunk_(\d+)\.json$", os.path.basename(p))
        if m:
            done.add(int(m.group(1)))
    return done

def push_laptop_certs():
    subprocess.run(["git", "add", f"{CERT_DIR}/chunk_*.json"], capture_output=True, check=False)
    commit = subprocess.run(
        ["git", "commit", "-m", "laptop certs"],
        capture_output=True,
        text=True,
        check=False,
    )
    if commit.returncode == 0:
        subprocess.run(["git", "push", "-u", "origin", "HEAD:laptop-certs"], capture_output=True, check=False)

def main():
    os.makedirs(CERT_DIR, exist_ok=True)
    print("=" * 60)
    print(f"  RTX 4070 LAPTOP WORKER  |  200-Chunk Slice: {START_CHUNK:04d}-{END_CHUNK - 1:04d}")
    print("=" * 60)

    while True:
        done = get_done_chunks()
        missing = [c for c in range(START_CHUNK, END_CHUNK) if c not in done]

        if not missing:
            print(f"\nCompleted all 200 chunks ({START_CHUNK:04d}-{END_CHUNK - 1:04d})!")
            push_laptop_certs()
            break

        # Run in clean 10-chunk batches so progress is saved and pushed frequently
        batch_start = missing[0]
        batch_end = batch_start + 1
        while batch_end in missing and (batch_end - batch_start) < 10:
            batch_end += 1

        print(f"\n[RTX 4070] Verifying chunks {batch_start:04d} to {batch_end - 1:04d} ({len(missing)} remaining in 200-chunk slice)...")
        res = subprocess.run(
            [sys.executable, WORKER_SCRIPT, "--start-chunk", str(batch_start), "--end-chunk", str(batch_end)],
            check=False,
        )
        push_laptop_certs()

        if res.returncode != 0:
            print(f"[RTX 4070] Worker stopped with exit code {res.returncode}.")
            break

if __name__ == "__main__":
    try:
        main()
    except KeyboardInterrupt:
        print("\nLaptop worker stopped.")
