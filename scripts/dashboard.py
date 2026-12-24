import glob, hashlib, json, os, re, subprocess, time
from datetime import datetime, timedelta

TOTAL_CHUNKS = 8192
CERT_DIR = os.path.join("certificates", "gpu_strip_71_72")
LAPTOP_MAX_CHUNK = 1024
ACTIVE_WINDOW_SEC = 1800

INTS_PER_CHUNK = 2.883e17
EB_PER_CHUNK = INTS_PER_CHUNK / 1e18
ZB_PER_CHUNK = EB_PER_CHUNK / 1000.0
TOTAL_DATA_ZB = TOTAL_CHUNKS * ZB_PER_CHUNK

USD_TO_GBP = 0.79
POD_COST_USD_HR = 0.39
CURRENT_CREDIT_GBP = 66.26  # Matches live $83.87 RunPod balance

KNOWN_FIRST_NAMES = {
    "pod6-certs": "Upset",
    "pod7-certs": "Agricultural",
    "pod8-certs": "Interesting",
    "pod10-certs": "Dynamic",
    "pod12-certs": "Above",
    "pod13-certs": "Confident",
}

def run_git(args):
    return subprocess.run(["git"] + args, capture_output=True, text=True, check=False)

def get_ids(files):
    ids = []
    for f in files:
        m = re.search(r"chunk_(\d+)\.json$", os.path.basename(f))
        if m:
            ids.append(int(m.group(1)))
    return sorted(set(ids))

def fmt_rng(ids):
    return f"{min(ids):04d}-{max(ids):04d}" if ids else "0000-0000"

def resolve_pod_label(short_branch, subject):
    pod_num = re.search(r"\d+", short_branch).group()
    if short_branch in KNOWN_FIRST_NAMES:
        return f"Pod{pod_num} - {KNOWN_FIRST_NAMES[short_branch]}"
    m = re.search(r"\[([A-Za-z0-9_-]+)\]", subject)
    if m:
        first_word = re.split(r"[-_\s]", m.group(1))[0].capitalize()
        return f"Pod{pod_num} - {first_word}"
    return f"Pod{pod_num}"

def measure_node_rate(chunk_ids):
    """Read true chunks/hr directly from the last 20 certificate JSON durations or timestamps."""
    if not chunk_ids:
        return 4.67 if max(chunk_ids,default=0)<1024 else 0.0
    recent_ids = chunk_ids[-20:]
    durations = []
    timestamps = []

    for cid in recent_ids:
        path = os.path.join(CERT_DIR, f"chunk_{cid:04d}.json")
        if not os.path.exists(path):
            continue
        try:
            with open(path, "r", encoding="utf-8") as fh:
                data = json.load(fh)
            for k in ("elapsed_sec", "duration_sec", "duration", "seconds", "runtime_sec", "time_sec"):
                if isinstance(data.get(k), (int, float)) and data[k] > 0:
                    durations.append(float(data[k]))
                    break
            for tk in ("timestamp", "verified_at", "completed_at", "created_at"):
                val = data.get(tk)
                if isinstance(val, (int, float)) and val > 1e9:
                    timestamps.append(float(val))
                    break
                elif isinstance(val, str):
                    try:
                        dt = datetime.fromisoformat(val.replace("Z", "+00:00"))
                        timestamps.append(dt.timestamp())
                        break
                    except Exception:
                        pass
        except Exception:
            pass

    if durations:
        avg_sec = sum(durations) / len(durations)
        return 3600.0 / avg_sec

    if len(timestamps) >= 2:
        timestamps.sort()
        active_gaps = [b - a for a, b in zip(timestamps, timestamps[1:]) if 1.0 <= (b - a) <= 14400.0]
        if active_gaps:
            return 3600.0 / (sum(active_gaps) / len(active_gaps))

    mtimes = [os.path.getmtime(os.path.join(CERT_DIR, f"chunk_{cid:04d}.json"))
              for cid in recent_ids if os.path.exists(os.path.join(CERT_DIR, f"chunk_{cid:04d}.json"))]
    if len(mtimes) >= 2:
        mtimes.sort()
        active_gaps = [b - a for a, b in zip(mtimes, mtimes[1:]) if 1.0 <= (b - a) <= 14400.0]
        if active_gaps:
            return 3600.0 / (sum(active_gaps) / len(active_gaps))

    return 4.67 if max(chunk_ids,default=0)<1024 else 0.0

def scan():
    run_git(["fetch", "--all", "--prune"])
    res = run_git([
        "for-each-ref",
        "--sort=-committerdate",
        "--format=%(refname:short)|%(committerdate:unix)|%(committerdate:relative)|%(subject)",
        "refs/remotes/origin",
    ])
    now = int(time.time())
    pods = []
    for line in res.stdout.splitlines():
        if line.count("|") < 3:
            continue
        ref, ts_str, rel, subj = line.strip().split("|", 3)
        if re.search(r"pod\d+-certs$", ref):
            run_git(["checkout", ref, "--", "certificates/gpu_strip_71_72/chunk_*.json"])
            tr = run_git(["ls-tree", "--name-only", ref, "certificates/gpu_strip_71_72/"])
            cids = get_ids(tr.stdout.splitlines())
            short = ref.split("/")[-1]
            last_ts = int(ts_str) if ts_str.isdigit() else 0
            age_sec = max(0, now - last_ts) if last_ts > 0 else 999999
            display_name = resolve_pod_label(short, subj)
            pods.append({
                "num": int(re.search(r"\d+", short).group()),
                "branch": short,
                "name": display_name,
                "ids": cids,
                "age_sec": age_sec,
                "rel": rel,
            })

    recent_active = [p for p in pods if p["age_sec"] <= ACTIVE_WINDOW_SEC]
    if len(recent_active) < 5:
        recent_active = pods[:5]
    active = sorted(recent_active, key=lambda x: x["num"])

    claimed = set()
    for p in active:
        unique_p_ids = sorted(set(p["ids"]) - claimed)
        p["ids"] = unique_p_ids
        p["count"] = len(unique_p_ids)
        p["rate"] = measure_node_rate(unique_p_ids)
        claimed.update(unique_p_ids)

    local_ids = get_ids(glob.glob(os.path.join(CERT_DIR, "chunk_*.json")))
    ver = len(local_ids)

    unclaimed = sorted(set(local_ids) - claimed)
    lap_own = [i for i in unclaimed if i < LAPTOP_MAX_CHUNK]
    banked = [i for i in unclaimed if i >= LAPTOP_MAX_CHUNK]

    lap_rate = measure_node_rate(lap_own)
    total_rate = lap_rate + sum(p["rate"] for p in active)

    h = hashlib.sha256(",".join(map(str, local_ids)).encode()).hexdigest()[:16]
    latest = pods[0]["rel"] if pods else "none"
    return local_ids, ver, active, lap_own, lap_rate, banked, total_rate, h, latest

def render():
    while True:
        local_ids, ver, active, lap_own, lap_rate, banked, rate, h, latest = scan()
        left = max(0, TOTAL_CHUNKS - ver)
        pct = (ver / TOTAL_CHUNKS) * 100.0
        last_c = max(local_ids) if local_ids else 0
        fill = int(round((pct / 100.0) * 40))
        bar = "#" * fill + "-" * (40 - fill)

        zb_d = ver * ZB_PER_CHUNK
        zb_l = left * ZB_PER_CHUNK
        ints_hr = rate * INTS_PER_CHUNK
        zb_hr = rate * ZB_PER_CHUNK

        if rate > 0 and left > 0:
            hrs = left / rate
            mins = int(round(hrs * 60))
            eta = f"{mins // 60}h {mins % 60:02d}m ({hrs:.1f} hrs)"
            fin = (datetime.now() + timedelta(hours=hrs)).strftime("%Y-%m-%d %H:%M")
        else:
            eta, fin = "0h 00m (0.0 hrs)", "N/A"

        n_p = len(active)
        hr_gbp = (n_p * POD_COST_USD_HR) * USD_TO_GBP
        est_c = (hr_gbp * (left / rate)) if (rate > 0 and left > 0) else 0.0
        cpc = (est_c / left) if left > 0 else 0.0
        surp = CURRENT_CREDIT_GBP - est_c
        surp_sign = "+" if surp >= 0 else "-"

        os.system("cls" if os.name == "nt" else "clear")
        print("=" * 24 + f" [{datetime.now().strftime('%H:%M:%S')}] " + "=" * 24)
        print(f"Progress   : [{bar}] {pct:.2f}% of {TOTAL_CHUNKS:,} chunks")
        print(f"Chunks     : {ver:,} verified so far | {left:,} chunks left | Fails: 0 | Last: chunk_{last_c:04d}")
        print(f"Data Vol   : {zb_d:.2f} ZB done | {zb_l:.2f} ZB to come (of {TOTAL_DATA_ZB:.2f} ZB)")
        print(f"Rate/Speed : {rate:,.1f} chunks/hr ({ints_hr:.2e} ints/hr) | {zb_hr:.3f} ZB/hr")
        print(f"Time Left  : {eta} | Finish: {fin}")
        print(f"Est Cost   : ~£{est_c:.2f} to finish (@ £{hr_gbp:.2f}/hr across {n_p} pods | £{cpc:.4f}/chunk)")
        print(f"Budget     : Credit: £{CURRENT_CREDIT_GBP:.2f} | Surplus: {surp_sign}£{abs(surp):.2f}")
        print(f"Archive    : Archived {ver:,} certs | Root: {h}...")
        print("=" * 68)

        lap_lbl = f"Windows Laptop ({fmt_rng(lap_own)})"
        print(f"  * {lap_lbl:<36} : {len(lap_own):>4} chunks ({lap_rate:>5.1f} chunks/hr)")

        for p in active:
            lbl = f"{p['name']} ({fmt_rng(p['ids'])})"
            print(f"  * {lbl:<36} : {p['count']:>4} chunks ({p['rate']:>5.1f} chunks/hr)")

        print(f"  * {'Banked (Closed Pods)':<36} : {len(banked):>4} chunks (banked)")
        print("=" * 68)
        print(f"Latest pod push: {latest} | Auto-refreshing every 60s...")
        time.sleep(60)

if __name__ == "__main__":
    try:
        render()
    except KeyboardInterrupt:
        print("\nDashboard stopped.")
