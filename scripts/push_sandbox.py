import glob
import json
import os
import platform
import re
import subprocess
import time
import urllib.request
from datetime import datetime

TOTAL_CHUNKS = 8191
CERT_DIR = os.path.join("certificates", "gpu_strip_71_72")
RUNPOD_API_KEY = os.environ.get("RUNPOD_API_KEY", "").strip()
ACTIVE_WINDOW_SECONDS = 600  # Fallback: branches pushed within last 10 mins


def run_git(args):
    try:
        res = subprocess.run(
            ["git"] + args,
            capture_output=True,
            text=True,
            check=False,
        )
        return res.returncode, res.stdout.strip()
    except Exception:
        return 1, ""


def fetch_running_runpods():
    """Query RunPod GraphQL API for currently RUNNING pods."""
    if not RUNPOD_API_KEY:
        return None

    query = {"query": "{ myself { pods { id name desiredStatus } } }"}
    req = urllib.request.Request(
        f"https://runpod.io{RUNPOD_API_KEY}",
        data=json.dumps(query).encode("utf-8"),
        headers={"Content-Type": "application/json"},
        method="POST",
    )
    try:
        with urllib.request.urlopen(req, timeout=10) as resp:
            payload = json.loads(resp.read().decode("utf-8"))
        pods = payload.get("data", {}).get("myself", {}).get("pods", [])
        running = []
        for p in pods:
            if p.get("desiredStatus") == "RUNNING":
                full_name = p.get("name", p.get("id", "pod"))
                first_word = re.split(r"[-_\s]", full_name)[0]
                running.append(
                    {
                        "id": p.get("id", ""),
                        "first_word": first_word,
                    }
                )
        return running
    except Exception:
        return None


def sync_and_scan():
    fetch_rc, _ = run_git(["fetch", "--all", "--prune"])

    _, raw_branches = run_git(["branch", "-r"])
    pod_branches = []
    for line in raw_branches.splitlines():
        b = line.strip()
        if re.match(r"^origin/pod\d+-certs$", b):
            pod_branches.append(b)

    now_ts = int(time.time())
    branch_info = {}

    for b in sorted(pod_branches, key=lambda x: int(re.search(r"\d+", x).group())):
        run_git(["checkout", b, "--", f"{CERT_DIR}/chunk_*.json"])

        _, ts_str = run_git(["log", "-1", "--format=%ct", b])
        _, tree_out = run_git(["ls-tree", "--name-only", b, f"{CERT_DIR}/"])
        branch_chunks = [
            f for f in tree_out.splitlines() if re.search(r"chunk_\d+\.json$", f)
        ]

        last_ts = int(ts_str) if ts_str.isdigit() else 0
        age_sec = max(0, now_ts - last_ts)
        short_branch = b.replace("origin/", "")

        branch_info[short_branch] = {
            "branch": short_branch,
            "chunks": len(branch_chunks),
            "last_ts": last_ts,
            "age_sec": age_sec,
        }

    live_pods = fetch_running_runpods()
    recent_branches = sorted(
        branch_info.values(), key=lambda x: x["last_ts"], reverse=True
    )

    connected_pods = []
    if live_pods is not None:
        n = len(live_pods)
        matched_branches = sorted(
            recent_branches[:n],
            key=lambda x: int(re.search(r"\d+", x["branch"]).group()),
        )
        sorted_live = sorted(live_pods, key=lambda x: x["first_word"])

        for idx, rp in enumerate(sorted_live):
            b_data = matched_branches[idx] if idx < len(matched_branches) else None
            connected_pods.append(
                {
                    "node": rp["first_word"],
                    "role": "RunPod GPU",
                    "source": b_data["branch"] if b_data else "connecting...",
                    "chunks": b_data["chunks"] if b_data else 0,
                    "status": format_age(b_data["age_sec"]) if b_data else "online",
                }
            )
    else:
        for b_data in sorted(
            branch_info.values(),
            key=lambda x: int(re.search(r"\d+", x["branch"]).group()),
        ):
            if b_data["last_ts"] > 0 and b_data["age_sec"] <= ACTIVE_WINDOW_SECONDS:
                first_word = re.split(r"[-_\s]", b_data["branch"])[0]
                connected_pods.append(
                    {
                        "node": first_word,
                        "role": "RunPod GPU",
                        "source": b_data["branch"],
                        "chunks": b_data["chunks"],
                        "status": format_age(b_data["age_sec"]),
                    }
                )

    closed_count = max(0, len(pod_branches) - len(connected_pods))

    # Scan local laptop certificates
    local_files = glob.glob(os.path.join(CERT_DIR, "chunk_*.json"))
    unique_ids = set()
    for path in local_files:
        m = re.search(r"chunk_(\d+)\.json$", os.path.basename(path))
        if m:
            unique_ids.add(int(m.group(1)))

    laptop_name = re.split(r"[-_\s.]", platform.node() or "laptop")[0].lower()
    laptop_row = {
        "node": f"{laptop_name} (laptop)",
        "role": "Local Hub",
        "source": "local disk",
        "chunks": len(unique_ids),
        "status": "synced" if fetch_rc == 0 else "offline",
    }

    return unique_ids, laptop_row, connected_pods, closed_count, (live_pods is not None)


def format_age(sec):
    if sec < 60:
        return f"{sec}s ago"
    mins = sec // 60
    if mins < 60:
        return f"{mins}m {sec % 60}s ago"
    return f"{mins // 60}h {mins % 60}m ago"


def render():
    while True:
        unique_ids, laptop_row, connected_pods, closed_count, api_ok = sync_and_scan()
        total_banked = len(unique_ids)
        remaining = max(0, TOTAL_CHUNKS - total_banked)
        pct = (total_banked / TOTAL_CHUNKS) * 100.0

        active_chunks = sum(p["chunks"] for p in connected_pods)
        closed_banked = max(0, total_banked - active_chunks)
        link_mode = "LIVE RUNPOD API" if api_ok else "GIT LIVE (10m window)"

        os.system("cls" if os.name == "nt" else "clear")
        now_str = datetime.now().strftime("%Y-%m-%d %H:%M:%S")

        print("=" * 72)
        print(f"  BEALE-COLLATZ STRIP 71-72 DASHBOARD   |   {now_str}")
        print("=" * 72)
        print(f"  TOTAL BANKED CHUNKS : {total_banked:,} / {TOTAL_CHUNKS:,}  ({pct:.2f}%)")
        print(f"  REMAINING CHUNKS    : {remaining:,}")
        print(f"  CONNECTED NODES     : 1 laptop + {len(connected_pods)} active pods  ({link_mode})")
        print(f"  BANKED POOL         : {closed_banked:,} from {closed_count} closed pods + {active_chunks:,} active")
        print("=" * 72)
        print()
        print("  CONNECTED LAPTOP & ACTIVE PODS")
        print("  " + "-" * 68)
        print(f"  {'NODE':<20} {'ROLE':<14} {'SOURCE':<14} {'CHUNKS':>8} {'STATUS':>10}")
        print("  " + "-" * 68)

        # Always show laptop first, followed only by currently connected pods
        for row in [laptop_row] + connected_pods:
            print(
                f"  {row['node']:<20} {row['role']:<14} {row['source']:<14} {row['chunks']:>8,} {row['status']:>10}"
            )

        print()
        print("  Auto-refreshing every 60s... (Press Ctrl+C to exit)")
        time.sleep(60)


if __name__ == "__main__":
    try:
        render()
    except KeyboardInterrupt:
        print("\nDashboard stopped.")
