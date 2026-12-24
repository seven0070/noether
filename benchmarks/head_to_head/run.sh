#!/usr/bin/env bash
set -euo pipefail

# Noether v5.1 — Reproducible Head-to-Head Benchmarks (Blood-style)
#
# Races Noether against established external tools on REAL committed proofs
# and CNFs from discoveries/. Writes exact measured timings to results.json.

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)"
cd "$ROOT"
export PATH="$HOME/.local/bin:$HOME/.elan/bin:$PATH"

OUT_JSON="${1:-benchmarks/head_to_head/results.json}"
TMP_DIR="$(mktemp -d)"
trap 'rm -rf "$TMP_DIR"' EXIT

if [ ! -x bin/noether ] || [ ! -x bin/noether-verify ]; then
  echo "==> Building bin/noether and bin/noether-verify..."
  make build >/dev/null
fi

python3 - "$ROOT" "$OUT_JSON" "$TMP_DIR" <<'PY'
import json
import os
import platform
import shutil
import subprocess
import sys
import time

root, out_json, tmp_dir = sys.argv[1], sys.argv[2], sys.argv[3]

def cmd_ver(cmd):
    try:
        p = subprocess.run(cmd, capture_output=True, text=True, timeout=5)
        txt = (p.stdout + p.stderr).strip().splitlines()
        return txt[0] if txt else f"exit={p.returncode}"
    except Exception as e:
        return f"unavailable ({e})"

def run_timed_ms(cmd, timeout=120):
    t0 = time.perf_counter()
    try:
        p = subprocess.run(cmd, capture_output=True, text=True, timeout=timeout)
        ms = (time.perf_counter() - t0) * 1000.0
        return ms, p.returncode, p.stdout, p.stderr
    except subprocess.TimeoutExpired:
        ms = (time.perf_counter() - t0) * 1000.0
        return ms, -1, "", "TIMEOUT"

def median_ms(fn, runs=3):
    vals = []
    last = None
    for _ in range(runs):
        ms, rc, out, err = fn()
        vals.append(ms)
        last = (rc, out, err)
        if rc == -1:
            break
    vals.sort()
    return round(vals[len(vals) // 2], 2), last

env_info = {
    "timestamp_utc": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
    "os": platform.platform(),
    "cpu_count": os.cpu_count(),
    "go": cmd_ver(["go", "version"]),
    "kissat": cmd_ver(["kissat", "--version"]) if shutil.which("kissat") else "missing",
    "cadical": cmd_ver(["cadical", "--version"]) if shutil.which("cadical") else "missing",
    "drat_trim": "installed" if shutil.which("drat-trim") else "missing",
    "python3": cmd_ver(["python3", "--version"]),
    "sympy": "missing",
}
try:
    import sympy
    env_info["sympy"] = sympy.__version__
except Exception:
    pass

print("==> Environment:", json.dumps(env_info, indent=2))

# ---------------------------------------------------------------------------
# Race 1: DRAT Proof Checking (noether-verify frozen Go TCB vs drat-trim C)
# ---------------------------------------------------------------------------
drat_cases = [
    ("r3_x2y_even_core",
     "discoveries/vade_v1/out/r3_x_plus_2y_even_ord/infinite_lift/core_universal.cnf",
     "discoveries/vade_v1/out/r3_x_plus_2y_even_ord/infinite_lift/core_universal.drat"),
    ("r3_x3y_shift3_core",
     "discoveries/vade_v5/out/r3_1x_plus_3y_shift3/infinite_lift/core_universal.cnf",
     "discoveries/vade_v5/out/r3_1x_plus_3y_shift3/infinite_lift/core_universal.drat"),
    ("wr3_x2y_s4_n226",
     "discoveries/vade_v3/out/wr3_x_plus_2y_even_shift/wr3_x_plus_2y_even_shift_s4_n226_unsat.cnf",
     "discoveries/vade_v3/out/wr3_x_plus_2y_even_shift/wr3_x_plus_2y_even_shift_s4_n226_unsat.drat"),
    ("wr3_x3y_s4_n490",
     "discoveries/vade_v5/out/wr3_1x_plus_3y_shift3/wr3_1x_plus_3y_shift3_s4_n490_unsat.cnf",
     "discoveries/vade_v5/out/wr3_1x_plus_3y_shift3/wr3_1x_plus_3y_shift3_s4_n490_unsat.drat"),
    ("wr3_x2y_even_core_4mb",
     "discoveries/vade_v3/out/wr3_x_plus_2y_even_shift/infinite_lift/core_universal.cnf",
     "discoveries/vade_v3/out/wr3_x_plus_2y_even_shift/infinite_lift/core_universal.drat"),
]

print("\n==> Race 1: DRAT Proof Checking (noether-verify vs drat-trim)")
race1 = []
has_drat_trim = shutil.which("drat-trim") is not None
for label, cnf, drat in drat_cases:
    if not (os.path.exists(cnf) and os.path.exists(drat)):
        print(f"  SKIP {label} (missing file)")
        continue
    sz = os.path.getsize(drat)
    nv_ms, (nv_rc, nv_out, nv_err) = median_ms(
        lambda c=cnf, d=drat: run_timed_ms(["./bin/noether-verify", "--dimacs", c, "--drat", d, "--json"], timeout=120),
        runs=3,
    )
    nv_ok = (nv_rc == 0 and '"valid":true' in nv_out.replace(" ", "").lower())
    entry = {
        "case": label,
        "cnf": cnf,
        "drat": drat,
        "drat_bytes": sz,
        "noether_verify_ms": nv_ms,
        "noether_verify_ok": nv_ok,
        "drat_trim_ms": None,
        "drat_trim_ok": None,
    }
    if has_drat_trim:
        dt_ms, (dt_rc, dt_out, dt_err) = median_ms(
            lambda c=cnf, d=drat: run_timed_ms(["drat-trim", c, d], timeout=120),
            runs=3,
        )
        entry["drat_trim_ms"] = dt_ms
        entry["drat_trim_ok"] = (dt_rc == 0 and "s VERIFIED" in (dt_out + dt_err))
    race1.append(entry)
    print(f"  {label:24s} ({sz/1024:7.1f} KB)  noether-verify={nv_ms:7.2f} ms (ok={nv_ok})  drat-trim={entry['drat_trim_ms']} ms (ok={entry['drat_trim_ok']})")

# ---------------------------------------------------------------------------
# Race 2: SAT Solving + Mandatory TCB Verification (builtin vs kissat vs cadical)
# ---------------------------------------------------------------------------
sat_cases = [
    ("wr3_x2y_s0_n58",  "discoveries/vade_v3/out/wr3_x_plus_2y_even_shift/wr3_x_plus_2y_even_shift_s0_n58_unsat.cnf"),
    ("wr3_x2y_s2_n142", "discoveries/vade_v3/out/wr3_x_plus_2y_even_shift/wr3_x_plus_2y_even_shift_s2_n142_unsat.cnf"),
    ("wr3_x2y_s4_n226", "discoveries/vade_v3/out/wr3_x_plus_2y_even_shift/wr3_x_plus_2y_even_shift_s4_n226_unsat.cnf"),
]

print("\n==> Race 2: SAT Solving + Mandatory TCB DRAT Verification (builtin vs kissat vs cadical)")
race2 = []
backends = ["builtin"]
for b in ["kissat", "cadical"]:
    if shutil.which(b):
        backends.append(b)

for label, cnf in sat_cases:
    if not os.path.exists(cnf):
        continue
    sz = os.path.getsize(cnf)
    row = {"case": label, "cnf": cnf, "cnf_bytes": sz, "solvers": {}}
    best_ms = None
    best_solver = None
    for b in backends:
        wdir = os.path.join(tmp_dir, f"{label}_{b}")
        os.makedirs(wdir, exist_ok=True)
        ms, (rc, out, err) = median_ms(
            lambda bk=b, c=cnf, wd=wdir: run_timed_ms(
                ["./bin/noether", "oracle", "solve", f"--backend={bk}", "--timeout=30", f"--work-dir={wd}", "--json", c],
                timeout=35,
            ),
            runs=3,
        )
        ok = False
        status = "ERROR"
        if rc == 0:
            try:
                j = json.loads(out)
                status = j.get("status", "UNKNOWN")
                ok = bool(j.get("verified_by_tcb")) and status == "UNSAT"
            except Exception:
                pass
        elif rc == -1:
            status = "TIMEOUT"
        row["solvers"][b] = {"ms": ms, "status": status, "verified_by_tcb": ok}
        if ok and (best_ms is None or ms < best_ms):
            best_ms = ms
            best_solver = b
    row["portfolio_best_solver"] = best_solver
    row["portfolio_best_ms"] = best_ms
    race2.append(row)
    parts = "  ".join(f"{k}={v['ms']:.1f}ms({v['status']})" for k, v in row["solvers"].items())
    print(f"  {label:18s} ({sz/1024:6.1f} KB)  {parts}  winner={best_solver}")

# ---------------------------------------------------------------------------
# Race 3: Exact Algebra & Q-SOS Certificate Verification (noether-verify --cert)
# ---------------------------------------------------------------------------
cert_files = sorted([
    os.path.join("discoveries/vade_v3/out/algebra", f)
    for f in os.listdir("discoveries/vade_v3/out/algebra")
    if f.endswith(".cert.json")
])

print("\n==> Race 3: Algebra & Q-SOS Certificate Verification (noether-verify --cert vs raw JSON parse baseline)")
race3 = []
for cf in cert_files:
    label = os.path.basename(cf).replace(".cert.json", "")
    sz = os.path.getsize(cf)
    nv_ms, (nv_rc, nv_out, nv_err) = median_ms(
        lambda p=cf: run_timed_ms(["./bin/noether-verify", "--cert", p, "--json"], timeout=15),
        runs=5,
    )
    status = "INVALID"
    valid = False
    if nv_rc == 0:
        try:
            j = json.loads(nv_out)
            valid = bool(j.get("valid"))
            status = j.get("status", "UNKNOWN")
        except Exception:
            pass
    # Raw JSON parse-only baseline (does NOT verify math — shows startup/parse floor)
    t0 = time.perf_counter()
    for _ in range(100):
        with open(cf, "r") as f:
            _ = json.load(f)
    py_parse_ms = round(((time.perf_counter() - t0) * 1000.0) / 100.0, 4)
    entry = {
        "case": label,
        "cert": cf,
        "cert_bytes": sz,
        "noether_verify_ms": nv_ms,
        "valid": valid,
        "status": status,
        "python_json_parse_only_ms": py_parse_ms,
    }
    race3.append(entry)
    print(f"  {label:32s}  noether-verify={nv_ms:6.2f} ms (valid={valid}, {status})  py-json-parse-only={py_parse_ms:.4f} ms")

report = {
    "env": env_info,
    "race1_drat_check": race1,
    "race2_sat_plus_tcb": race2,
    "race3_algebra_certs": race3,
}
os.makedirs(os.path.dirname(out_json), exist_ok=True)
with open(out_json, "w") as f:
    json.dump(report, f, indent=2)
    f.write("\n")
print(f"\n==> Wrote benchmark results to {out_json}")
PY
