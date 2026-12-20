#!/usr/bin/env bash
# Noether v3.0 — One-Command Paper & Artifact Reproduction Script
#
# Exit codes:
#   0  All checks and discovery artifacts verified
#   1  Verification, test, build, or benchmark failure
#   2  Missing required artifact or invalid CLI usage
#
# Usage:
#   ./scripts/reproduce_paper.sh [--skip-bench] [--help]

set -euo pipefail

REPO_ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$REPO_ROOT"

BIN="${REPO_ROOT}/bin/noether"
VERIFY_BIN="${REPO_ROOT}/bin/noether-verify"
BENCH_SCRIPT="${REPO_ROOT}/benchmarks/run_benchmarks.sh"
BENCH_RESULTS="${REPO_ROOT}/benchmarks/results.json"
AI_DEMO_SCRIPT="${REPO_ROOT}/scripts/ai_conjecture_demo.sh"
DEMO14_FILE="${REPO_ROOT}/examples/14_ai_conjecture_verify_loop.noe"
DISC_DIR="${REPO_ROOT}/discoveries"
DISC_RESULTS="${DISC_DIR}/results.json"
DISC_PROOFS="${DISC_DIR}/proofs"
REPORT_FILE="${DISC_DIR}/verify_report.txt"

SKIP_BENCH=0

usage() {
  cat <<'EOF'
Usage: ./scripts/reproduce_paper.sh [--skip-bench] [--help]

Options:
  --skip-bench   Skip executing benchmarks/run_benchmarks.sh and validate existing benchmarks/results.json
  -h, --help     Show this help message and exit

Exit codes:
  0  All checks and artifacts verified
  1  Verification, build, test, or benchmark failure
  2  Missing required artifact or invalid usage
EOF
}

while [[ $# -gt 0 ]]; do
  case "$1" in
    --skip-bench)
      SKIP_BENCH=1
      shift
      ;;
    -h|--help)
      usage
      exit 0
      ;;
    *)
      echo "ERROR: unknown argument: $1" >&2
      usage >&2
      exit 2
      ;;
  esac
done

if ! command -v go >/dev/null 2>&1; then
  echo "ERROR: required tool 'go' not found in PATH" >&2
  exit 2
fi
if ! command -v python3 >/dev/null 2>&1; then
  echo "ERROR: required tool 'python3' not found in PATH" >&2
  exit 2
fi

TMP_DIR="$(mktemp -d)"
cleanup() {
  rm -rf "$TMP_DIR"
}
trap cleanup EXIT

STEP_IDS=()
STEP_NAMES=()
STEP_STATUS=()
STEP_ELAPSED=()
STEP_DETAIL=()
FAIL_COUNT=0
PASS_COUNT=0

TCB_SHA256="unknown"
NOETHER_SHA256="unknown"
BENCH_SUMMARY="not run"
DISC_SUMMARY_JSON="${TMP_DIR}/disc_summary.json"
BATCH_SUMMARY_LINE="not run"
BATCH_TOTAL=0
BATCH_PASSED=0
BATCH_FAILED=0

now_ms() {
  python3 -c 'import time; print(int(time.time() * 1000))'
}

fmt_dur() {
  local start_ms="$1"
  local end_ms="$2"
  python3 -c 'import sys; s, e = int(sys.argv[1]), int(sys.argv[2]); print(f"{max(0, e-s)/1000.0:.2f}s")' "$start_ms" "$end_ms"
}

record_step() {
  local id="$1"
  local name="$2"
  local status="$3"
  local elapsed="$4"
  local detail="$5"
  STEP_IDS+=("$id")
  STEP_NAMES+=("$name")
  STEP_STATUS+=("$status")
  STEP_ELAPSED+=("$elapsed")
  STEP_DETAIL+=("$detail")
  if [[ "$status" == "PASS" ]]; then
    PASS_COUNT=$((PASS_COUNT + 1))
    printf "[PASS] %s %s (%s) — %s\n" "$id" "$name" "$elapsed" "$detail"
  else
    FAIL_COUNT=$((FAIL_COUNT + 1))
    printf "[FAIL] %s %s (%s) — %s\n" "$id" "$name" "$elapsed" "$detail" >&2
  fi
}

file_sha256() {
  local p="$1"
  if command -v sha256sum >/dev/null 2>&1; then
    sha256sum "$p" | awk '{print $1}'
  else
    python3 -c 'import hashlib, sys; h=hashlib.sha256(); h.update(open(sys.argv[1],"rb").read()); print(h.hexdigest())' "$p"
  fi
}

file_size_human() {
  local p="$1"
  if [[ -e "$p" ]]; then
    du -sh "$p" 2>/dev/null | awk '{print $1}'
  else
    printf "missing"
  fi
}

echo "============================================================"
echo "Noether v3.0 — Paper & Artifact Reproduction"
echo "Repo:       ${REPO_ROOT}"
echo "Timestamp:  $(date -u '+%Y-%m-%dT%H:%M:%SZ')"
echo "Skip bench: ${SKIP_BENCH}"
echo "============================================================"

# ----------------------------------------------------------------------------
# [1/6] Zero-external-dep guard & CGO_ENABLED=0 static build
# ----------------------------------------------------------------------------
echo ""
echo "==> [1/6] Zero-external-dependency guard & CGO_ENABLED=0 static build"
s1_start="$(now_ms)"

if [[ ! -f "${REPO_ROOT}/go.mod" ]]; then
  echo "ERROR: missing required file go.mod" >&2
  exit 2
fi

check_zero_deps() {
  if grep -Eq '^[[:space:]]*require([[:space:]]|\(|$)' go.mod; then
    echo "go.mod contains forbidden require directive"
    grep -En '^[[:space:]]*require([[:space:]]|\(|$)' go.mod || true
    return 1
  fi

  local mod_list
  mod_list="$(go list -m all)"
  if [[ "$mod_list" != "noether" ]]; then
    echo "go list -m all returned unexpected modules: ${mod_list}"
    return 1
  fi

  local std_file all_file bad
  std_file="${TMP_DIR}/go_std.txt"
  all_file="${TMP_DIR}/go_imports.txt"

  go list std | sort -u > "$std_file"
  go list -f '{{range .Imports}}{{.}}{{"\n"}}{{end}}{{range .TestImports}}{{.}}{{"\n"}}{{end}}{{range .XTestImports}}{{.}}{{"\n"}}{{end}}' ./... \
    | grep -v '^$' \
    | grep -v '^noether$' \
    | grep -v '^noether/' \
    | sort -u > "$all_file"

  bad="$(comm -23 "$all_file" "$std_file")"
  if [[ -n "$bad" ]]; then
    echo "non-stdlib external imports detected:"
    echo "$bad"
    return 1
  fi
}

s1_ok=1
if ! dep_out="$(check_zero_deps 2>&1)"; then
  printf "%s\n" "$dep_out" >&2
  s1_ok=0
fi

mkdir -p "${REPO_ROOT}/bin"
if [[ "$s1_ok" -eq 1 ]]; then
  if ! CGO_ENABLED=0 go build -o "$BIN" ./cmd/noether; then
    echo "ERROR: failed to build bin/noether" >&2
    s1_ok=0
  fi
fi
if [[ "$s1_ok" -eq 1 ]]; then
  if ! CGO_ENABLED=0 go build -o "$VERIFY_BIN" ./cmd/noether-verify; then
    echo "ERROR: failed to build bin/noether-verify" >&2
    s1_ok=0
  fi
fi

s1_end="$(now_ms)"
if [[ "$s1_ok" -eq 1 ]]; then
  tcb_info_txt="$("$VERIFY_BIN" --tcb-info)"
  printf "%s\n" "$tcb_info_txt"
  tcb_info_json="$("$VERIFY_BIN" --tcb-info --json)"
  TCB_SHA256="$(python3 -c 'import json, sys; d=json.loads(sys.argv[1]); print(d.get("sha256",""))' "$tcb_info_json")"
  if [[ ! "$TCB_SHA256" =~ ^[0-9a-f]{64}$ ]]; then
    echo "ERROR: invalid noether-verify SHA-256 from --tcb-info: ${TCB_SHA256}" >&2
    record_step "[1/6]" "deps+static-build" "FAIL" "$(fmt_dur "$s1_start" "$s1_end")" "invalid tcb-info sha256"
    exit 1
  fi
  NOETHER_SHA256="$(file_sha256 "$BIN")"
  record_step "[1/6]" "deps+static-build" "PASS" "$(fmt_dur "$s1_start" "$s1_end")" "zero external deps; noether-verify sha256=${TCB_SHA256:0:16}..."
else
  record_step "[1/6]" "deps+static-build" "FAIL" "$(fmt_dur "$s1_start" "$s1_end")" "dependency guard or static build failed"
  exit 1
fi

# ----------------------------------------------------------------------------
# [2/6] TCB purity & corruption fuzz suite
# ----------------------------------------------------------------------------
echo ""
echo "==> [2/6] TCB purity & corruption fuzz suite"
s2_start="$(now_ms)"
s2_log="${TMP_DIR}/tcb_fuzz_tests.log"
T_REGEX='TestDRATTCBBoundAndStdlibOnly|TestNoetherVerifyImportPurity|TestKernelImportIsolation|TestRUPTCBBoundAndStdlibOnly|TestCertMutationFuzz|TestAISandboxEscape'
REQUIRED_TESTS=(
  TestDRATTCBBoundAndStdlibOnly
  TestNoetherVerifyImportPurity
  TestKernelImportIsolation
  TestRUPTCBBoundAndStdlibOnly
  TestCertMutationFuzz
  TestAISandboxEscape
)

s2_rc=0
CGO_ENABLED=0 go test -count=1 -v -run "$T_REGEX" ./tests/... >"$s2_log" 2>&1 || s2_rc=$?
cat "$s2_log"

missing_tests=()
for tname in "${REQUIRED_TESTS[@]}"; do
  if ! grep -Eq "^--- PASS: ${tname}([[:space:]]|$)" "$s2_log"; then
    missing_tests+=("$tname")
  fi
done

s2_end="$(now_ms)"
if [[ "$s2_rc" -eq 0 && "${#missing_tests[@]}" -eq 0 ]]; then
  record_step "[2/6]" "tcb-purity+fuzz" "PASS" "$(fmt_dur "$s2_start" "$s2_end")" "all ${#REQUIRED_TESTS[@]} TCB purity & fuzz tests passed"
else
  if [[ "${#missing_tests[@]}" -gt 0 ]]; then
    echo "ERROR: expected passing tests not observed: ${missing_tests[*]}" >&2
  fi
  record_step "[2/6]" "tcb-purity+fuzz" "FAIL" "$(fmt_dur "$s2_start" "$s2_end")" "exit=${s2_rc} missing=[${missing_tests[*]}]"
fi

# ----------------------------------------------------------------------------
# [3/6] Live SAT/CnC benchmarks (or validate existing results with --skip-bench)
# ----------------------------------------------------------------------------
echo ""
if [[ "$SKIP_BENCH" -eq 1 ]]; then
  echo "==> [3/6] Validating existing benchmarks/results.json (--skip-bench)"
  s3_start="$(now_ms)"
  if [[ ! -s "$BENCH_RESULTS" ]]; then
    echo "ERROR: --skip-bench set, but missing or empty ${BENCH_RESULTS}" >&2
    exit 2
  fi
  s3_rc=0
  BENCH_SUMMARY="$(python3 - "$BENCH_RESULTS" <<'PY' 2>&1
import json, sys
path = sys.argv[1]
with open(path, "r", encoding="utf-8") as f:
    data = json.load(f)
if isinstance(data, list):
    n = len(data)
    if n == 0:
        raise SystemExit("benchmarks/results.json is an empty list")
    print(f"existing results.json valid ({n} records, skipped rerun)")
elif isinstance(data, dict):
    rows = None
    for k in ("results", "benchmarks", "entries", "runs"):
        if isinstance(data.get(k), list):
            rows = data[k]
            break
    if rows is not None:
        if len(rows) == 0:
            raise SystemExit("benchmarks/results.json contains empty result array")
        print(f"existing results.json valid ({len(rows)} records, skipped rerun)")
    elif len(data) > 0:
        print(f"existing results.json valid ({len(data)} top-level keys, skipped rerun)")
    else:
        raise SystemExit("benchmarks/results.json is empty")
else:
    raise SystemExit("benchmarks/results.json must be a JSON object or array")
PY
)" || s3_rc=$?
  s3_end="$(now_ms)"
  if [[ "$s3_rc" -eq 0 ]]; then
    record_step "[3/6]" "sat-cnc-benchmarks" "PASS" "$(fmt_dur "$s3_start" "$s3_end")" "$BENCH_SUMMARY"
  else
    printf "%s\n" "$BENCH_SUMMARY" >&2
    record_step "[3/6]" "sat-cnc-benchmarks" "FAIL" "$(fmt_dur "$s3_start" "$s3_end")" "invalid benchmarks/results.json"
  fi
else
  echo "==> [3/6] Running live SAT/CnC benchmarks (benchmarks/run_benchmarks.sh)"
  s3_start="$(now_ms)"
  if [[ ! -f "$BENCH_SCRIPT" ]]; then
    echo "ERROR: missing required benchmark script ${BENCH_SCRIPT}" >&2
    exit 2
  fi
  s3_rc=0
  if [[ -x "$BENCH_SCRIPT" ]]; then
    "$BENCH_SCRIPT" || s3_rc=$?
  else
    bash "$BENCH_SCRIPT" || s3_rc=$?
  fi
  if [[ "$s3_rc" -eq 0 && ! -s "$BENCH_RESULTS" ]]; then
    echo "ERROR: benchmark script exited 0 but ${BENCH_RESULTS} is missing or empty" >&2
    s3_rc=1
  fi
  if [[ "$s3_rc" -eq 0 ]]; then
    BENCH_SUMMARY="$(python3 - "$BENCH_RESULTS" <<'PY' 2>&1
import json, sys
with open(sys.argv[1], "r", encoding="utf-8") as f:
    data = json.load(f)
if isinstance(data, list):
    print(f"live run complete ({len(data)} records in benchmarks/results.json)")
elif isinstance(data, dict):
    for k in ("results", "benchmarks", "entries", "runs"):
        if isinstance(data.get(k), list):
            print(f"live run complete ({len(data[k])} records in benchmarks/results.json)")
            break
    else:
        print(f"live run complete ({len(data)} keys in benchmarks/results.json)")
else:
    raise SystemExit("unexpected JSON root type in benchmarks/results.json")
PY
)" || s3_rc=$?
  fi
  s3_end="$(now_ms)"
  if [[ "$s3_rc" -eq 0 ]]; then
    record_step "[3/6]" "sat-cnc-benchmarks" "PASS" "$(fmt_dur "$s3_start" "$s3_end")" "$BENCH_SUMMARY"
  else
    BENCH_SUMMARY="failed (exit=${s3_rc})"
    record_step "[3/6]" "sat-cnc-benchmarks" "FAIL" "$(fmt_dur "$s3_start" "$s3_end")" "$BENCH_SUMMARY"
  fi
fi

# ----------------------------------------------------------------------------
# [4/6] Trustworthy AI conjecture-verify demo
# ----------------------------------------------------------------------------
echo ""
echo "==> [4/6] Trustworthy AI conjecture-verify demo"
s4_start="$(now_ms)"
if [[ ! -f "$AI_DEMO_SCRIPT" ]]; then
  echo "ERROR: missing required script ${AI_DEMO_SCRIPT}" >&2
  exit 2
fi
if [[ ! -f "$DEMO14_FILE" ]]; then
  echo "ERROR: missing required example ${DEMO14_FILE}" >&2
  exit 2
fi

s4_cert="${TMP_DIR}/14_ai_conjecture_verify_loop.cert.json"
s4_ok=1
if ! bash "$AI_DEMO_SCRIPT"; then
  s4_ok=0
fi
if [[ "$s4_ok" -eq 1 ]]; then
  if ! "$BIN" run --cert "$s4_cert" "$DEMO14_FILE"; then
    s4_ok=0
  fi
fi
if [[ "$s4_ok" -eq 1 ]]; then
  if ! "$VERIFY_BIN" --cert "$s4_cert"; then
    s4_ok=0
  fi
fi
s4_end="$(now_ms)"
if [[ "$s4_ok" -eq 1 ]]; then
  record_step "[4/6]" "ai-conjecture-demo" "PASS" "$(fmt_dur "$s4_start" "$s4_end")" "ai_conjecture_demo.sh + Demo 14 run/verify passed"
else
  record_step "[4/6]" "ai-conjecture-demo" "FAIL" "$(fmt_dur "$s4_start" "$s4_end")" "AI demo or Demo 14 verification failed"
fi

# ----------------------------------------------------------------------------
# [5/6] Discovery campaign independent TCB verification (single zero-skip pass)
# ----------------------------------------------------------------------------
echo ""
echo "==> [5/6] Discovery campaign verification (discoveries/results.json, single zero-skip pass)"
s5_start="$(now_ms)"

if [[ ! -f "$DISC_RESULTS" ]]; then
  echo "ERROR: missing required artifact ${DISC_RESULTS}" >&2
  exit 2
fi
if [[ ! -d "$DISC_PROOFS" ]]; then
  echo "ERROR: missing required directory ${DISC_PROOFS}" >&2
  exit 2
fi

s5_py_rc=0
python3 - "$REPO_ROOT" "$VERIFY_BIN" "$DISC_RESULTS" "$DISC_PROOFS" "$DISC_SUMMARY_JSON" <<'PY' || s5_py_rc=$?
import collections
import concurrent.futures
import json
import os
import re
import subprocess
import sys

repo_root, verify_bin, results_path, proofs_dir, summary_out = sys.argv[1:6]

def resolve_path(p):
    if not p:
        return ""
    if os.path.isabs(p):
        return p
    return os.path.join(repo_root, p)

def norm_rel(p):
    return os.path.normpath(os.path.relpath(p, repo_root))

def run_verify(args):
    proc = subprocess.run([verify_bin, *args, "--json"], capture_output=True, text=True)
    data = None
    if proc.stdout.strip():
        try:
            data = json.loads(proc.stdout)
        except json.JSONDecodeError:
            data = None
    return proc.returncode, data, proc.stdout.strip(), proc.stderr.strip()

try:
    with open(results_path, "r", encoding="utf-8") as f:
        entries = json.load(f)
except Exception as exc:
    print(f"ERROR: failed to parse {results_path}: {exc}", file=sys.stderr)
    sys.exit(1)

if not isinstance(entries, list) or len(entries) == 0:
    print(f"ERROR: {results_path} must be a non-empty JSON array", file=sys.stderr)
    sys.exit(1)

required_fields = (
    "id",
    "verdict",
    "status",
    "proof_mode",
    "cnf_path",
    "cert_path",
    "cert_digest",
    "verified_by_noether_verify",
)

seen_ids = set()
referenced_files = set()
work_items = []
failures = []
missing_files = []

for idx, entry in enumerate(entries):
    if not isinstance(entry, dict):
        failures.append(f"entry[{idx}]: expected JSON object")
        continue
    eid = entry.get("id", f"<idx:{idx}>")
    missing_keys = [k for k in required_fields if k not in entry]
    if missing_keys:
        failures.append(f"{eid}: missing required fields {missing_keys}")
        continue
    if eid in seen_ids:
        failures.append(f"{eid}: duplicate entry id")
        continue
    seen_ids.add(eid)

    if entry["verified_by_noether_verify"] is not True:
        failures.append(f"{eid}: verified_by_noether_verify is {entry['verified_by_noether_verify']!r} (expected True)")
        continue

    cert_path = resolve_path(entry["cert_path"])
    cnf_path = resolve_path(entry["cnf_path"])
    drat_path = resolve_path(entry.get("drat_path", ""))
    model_path = resolve_path(entry.get("model_path", ""))
    verdict = entry["verdict"]

    if not os.path.isfile(cert_path):
        missing_files.append(f"{eid}: missing cert_path {cert_path}")
        continue
    if not os.path.isfile(cnf_path):
        missing_files.append(f"{eid}: missing cnf_path {cnf_path}")
        continue

    referenced_files.add(norm_rel(cert_path))
    referenced_files.add(norm_rel(cnf_path))

    if verdict == "UNSAT":
        if not drat_path:
            failures.append(f"{eid}: UNSAT entry missing drat_path")
            continue
        if not os.path.isfile(drat_path):
            missing_files.append(f"{eid}: missing drat_path {drat_path}")
            continue
        referenced_files.add(norm_rel(drat_path))
        proof_size = os.path.getsize(cert_path) + os.path.getsize(drat_path)
    elif verdict == "SAT":
        if not model_path:
            failures.append(f"{eid}: SAT entry missing model_path")
            continue
        if not os.path.isfile(model_path):
            missing_files.append(f"{eid}: missing model_path {model_path}")
            continue
        referenced_files.add(norm_rel(model_path))
        proof_size = os.path.getsize(cert_path) + os.path.getsize(model_path)
    else:
        failures.append(f"{eid}: unsupported verdict {verdict!r} (expected SAT or UNSAT)")
        continue

    work_items.append((proof_size, idx, entry, cert_path, cnf_path, drat_path, model_path))

# Exact disk bijection check (catches orphaned/unlisted proof files in 0 extra verify time)
on_disk_files = set()
for root, _, files in os.walk(proofs_dir):
    for fn in files:
        if fn.endswith((".cnf", ".drat", ".cert.json", ".model.json")):
            on_disk_files.add(norm_rel(os.path.join(root, fn)))
orphan_files = sorted(on_disk_files - referenced_files)
if orphan_files:
    failures.append(f"orphaned unlisted proof files in {proofs_dir}: {orphan_files[:10]} (total {len(orphan_files)})")

# Longest-job-first scheduling across isolated read-only noether-verify subprocesses
tasks = []
for proof_size, idx, entry, cert_path, cnf_path, drat_path, model_path in sorted(work_items, key=lambda x: -x[0]):
    eid = entry["id"]
    tasks.append((os.path.getsize(cert_path), eid, "cert", entry, ["--cert", cert_path]))
    if entry["verdict"] == "UNSAT":
        tasks.append((os.path.getsize(drat_path) + os.path.getsize(cnf_path), eid, "drat", entry, ["--dimacs", cnf_path, "--drat", drat_path]))
    else:
        tasks.append((os.path.getsize(model_path) + os.path.getsize(cnf_path), eid, "model", entry, ["--dimacs", cnf_path, "--model", model_path]))
tasks.sort(key=lambda x: -x[0])

def exec_task(task):
    _, eid, kind, entry, args = task
    rc, rep, out, err = run_verify(args)
    if rc != 0 or not isinstance(rep, dict) or not rep.get("valid"):
        reason = rep.get("error") if isinstance(rep, dict) else (err or out)
        return (eid, kind, False, f"{eid}: {kind} verify failed (rc={rc}): {reason}")
    if kind == "cert":
        if rep.get("digest") != entry["cert_digest"]:
            return (eid, kind, False, f"{eid}: cert digest mismatch (results={entry['cert_digest']}, verified={rep.get('digest')})")
        if rep.get("status") != entry["status"]:
            return (eid, kind, False, f"{eid}: cert status mismatch (results={entry['status']}, verified={rep.get('status')})")
    elif kind == "drat":
        if rep.get("status") != "UNSAT":
            return (eid, kind, False, f"{eid}: drat status mismatch (expected UNSAT, got {rep.get('status')})")
    elif kind == "model":
        if rep.get("status") != "SAT":
            return (eid, kind, False, f"{eid}: model status mismatch (expected SAT, got {rep.get('status')})")
    return (eid, kind, True, "")

max_workers = max(1, min(4, os.cpu_count() or 1))
check_results = collections.defaultdict(dict)
checks_passed = 0
checks_total = len(tasks)

with concurrent.futures.ThreadPoolExecutor(max_workers=max_workers) as pool:
    for eid, kind, ok, msg in pool.map(exec_task, tasks):
        check_results[eid][kind] = ok
        if ok:
            checks_passed += 1
        else:
            failures.append(msg)

proof_modes = collections.Counter()
lit_statuses = collections.Counter()
families = set()
pair_stems = set()
sat_count = 0
unsat_count = 0
verified_count = 0

for _, _, entry, _, _, _, _ in work_items:
    eid = entry["id"]
    verdict = entry["verdict"]
    proof_kind = "drat" if verdict == "UNSAT" else "model"
    if check_results[eid].get("cert") and check_results[eid].get(proof_kind):
        verified_count += 1
        if verdict == "UNSAT":
            unsat_count += 1
        else:
            sat_count += 1
        proof_modes[entry["proof_mode"]] += 1
        lit_statuses[entry.get("literature_status", "unknown")] += 1
        if entry.get("family"):
            families.add(entry["family"])
        pair_stems.add(re.sub(r"_n\d+$", "", eid))

summary = {
    "total": len(entries),
    "verified": verified_count,
    "failed": len(failures),
    "missing_files": len(missing_files),
    "sat": sat_count,
    "unsat": unsat_count,
    "exactness_pairs": len(pair_stems),
    "families": len(families),
    "proof_modes": dict(sorted(proof_modes.items())),
    "literature_status": dict(sorted(lit_statuses.items())),
    "tcb_checks_total": checks_total,
    "tcb_checks_passed": checks_passed,
    "files_on_disk": len(on_disk_files),
    "orphan_files": len(orphan_files),
    "workers": max_workers,
}
with open(summary_out, "w", encoding="utf-8") as f:
    json.dump(summary, f, indent=2)
    f.write("\n")

print(f"Single-pass TCB verification: {verified_count}/{len(entries)} entries ({checks_passed}/{checks_total} noether-verify checks, workers={max_workers}, SAT={sat_count}, UNSAT={unsat_count}, pairs={len(pair_stems)})")
print(f"File bijection: {len(on_disk_files)} proof files on disk, {len(referenced_files)} referenced, {len(orphan_files)} orphans, {len(missing_files)} missing")
print(f"proof_mode breakdown: {dict(sorted(proof_modes.items()))}")
print(f"literature_status breakdown: {dict(sorted(lit_statuses.items()))}")

if missing_files:
    for m in sorted(missing_files):
        print(f"MISSING: {m}", file=sys.stderr)
if failures:
    for fl in sorted(failures):
        print(f"FAIL: {fl}", file=sys.stderr)

if missing_files and not failures:
    sys.exit(2)
if failures or verified_count != len(entries) or checks_passed != checks_total:
    sys.exit(1)
PY

if [[ "$s5_py_rc" -eq 2 ]]; then
  exit 2
fi

if [[ -s "$DISC_SUMMARY_JSON" ]]; then
  IFS=$'\t' read -r BATCH_TOTAL BATCH_PASSED BATCH_FAILED BATCH_SUMMARY_LINE < <(python3 - "$DISC_SUMMARY_JSON" <<'PY'
import json, sys
d = json.load(open(sys.argv[1], "r", encoding="utf-8"))
tot = int(d.get("tcb_checks_total", 0))
pas = int(d.get("tcb_checks_passed", 0))
fld = tot - pas
orph = int(d.get("orphan_files", 0))
files = int(d.get("files_on_disk", 0))
print(f"{tot}\t{pas}\t{fld}\tsingle-pass noether-verify ({pas}/{tot} checks, {files} files, {orph} orphans)")
PY
)
fi

s5_end="$(now_ms)"
if [[ "$s5_py_rc" -eq 0 ]]; then
  d_ver="$(python3 -c 'import json, sys; d=json.load(open(sys.argv[1])); print("%d/%d" % (d["verified"], d["total"]))' "$DISC_SUMMARY_JSON")"
  record_step "[5/6]" "discovery-verify" "PASS" "$(fmt_dur "$s5_start" "$s5_end")" "${d_ver} entries (${BATCH_PASSED}/${BATCH_TOTAL} TCB checks, 0 orphans)"
else
  record_step "[5/6]" "discovery-verify" "FAIL" "$(fmt_dur "$s5_start" "$s5_end")" "exit=${s5_py_rc} (${BATCH_PASSED}/${BATCH_TOTAL} TCB checks)"
fi

# ----------------------------------------------------------------------------
# [6/6] Generate reproducible summary report (discoveries/verify_report.txt)
# ----------------------------------------------------------------------------
echo ""
echo "==> [6/6] Writing summary report -> discoveries/verify_report.txt"
s6_start="$(now_ms)"

TIMESTAMP_UTC="$(date -u '+%Y-%m-%dT%H:%M:%SZ')"
GO_VERSION="$(go version)"
UNAME_INFO="$(uname -srm)"
CPU_COUNT="$(nproc 2>/dev/null || echo unknown)"
CPU_MODEL="$(awk -F: '/model name/{gsub(/^[ \t]+/,"",$2); print $2; exit}' /proc/cpuinfo 2>/dev/null || echo unknown)"
MEM_TOTAL="$(awk '/MemTotal/{printf "%.2f GiB", $2/1024/1024; exit}' /proc/meminfo 2>/dev/null || echo unknown)"
GIT_REV="unavailable"
if command -v git >/dev/null 2>&1 && [[ -d "${REPO_ROOT}/.git" ]]; then
  GIT_REV="$(git rev-parse --short HEAD 2>/dev/null || echo unknown)"
  if [[ -n "$(git status --porcelain 2>/dev/null || true)" ]]; then
    GIT_REV="${GIT_REV} (dirty)"
  fi
fi

EXT_PRESENT=()
EXT_ABSENT=()
for tool in cadical kissat minisat drat-trim cake_lpr z3 cvc5 pdflatex; do
  if command -v "$tool" >/dev/null 2>&1; then
    EXT_PRESENT+=("$tool")
  else
    EXT_ABSENT+=("$tool")
  fi
done

{
  echo "========================================================================"
  echo "NOETHER v3.0 — REPRODUCTION & VERIFICATION REPORT"
  echo "========================================================================"
  echo "Timestamp (UTC):        ${TIMESTAMP_UTC}"
  echo "Repository:             ${REPO_ROOT}"
  echo "Git Revision:           ${GIT_REV}"
  echo "OS / Kernel:            ${UNAME_INFO}"
  echo "CPU:                    ${CPU_MODEL} (${CPU_COUNT} vCPU)"
  echo "Memory:                 ${MEM_TOTAL}"
  echo "Go Version:             ${GO_VERSION}"
  echo "Build Mode:             CGO_ENABLED=0 (zero external Go dependencies)"
  echo "bin/noether SHA-256:    ${NOETHER_SHA256}"
  echo "bin/noether-verify SHA: ${TCB_SHA256}"
  echo "Benchmark Mode:         $( [[ "$SKIP_BENCH" -eq 1 ]] && echo "skip-bench (validated existing results.json)" || echo "live" )"
  echo "External Tools Present: ${EXT_PRESENT[*]:-none}"
  echo "External Tools Absent:  ${EXT_ABSENT[*]:-none}"
  echo ""
  echo "------------------------------------------------------------------------"
  echo "STEP RESULTS"
  echo "------------------------------------------------------------------------"
  printf "%-6s %-22s %-6s %-8s %s\n" "STEP" "CHECK" "STATUS" "TIME" "DETAIL"
  printf "%-6s %-22s %-6s %-8s %s\n" "------" "----------------------" "------" "--------" "----------------------------------"
  for i in "${!STEP_IDS[@]}"; do
    printf "%-6s %-22s %-6s %-8s %s\n" "${STEP_IDS[$i]}" "${STEP_NAMES[$i]}" "${STEP_STATUS[$i]}" "${STEP_ELAPSED[$i]}" "${STEP_DETAIL[$i]}"
  done
  printf "%-6s %-22s %-6s %-8s %s\n" "[6/6]" "write-verify-report" "PASS" "-" "writing discoveries/verify_report.txt"
  echo ""
  echo "------------------------------------------------------------------------"
  echo "DISCOVERY CAMPAIGN SUMMARY"
  echo "------------------------------------------------------------------------"
  if [[ -s "$DISC_SUMMARY_JSON" ]]; then
    python3 - "$DISC_SUMMARY_JSON" <<'PY'
import json, sys
d = json.load(open(sys.argv[1], "r", encoding="utf-8"))
print(f"Total Entries Verified: {d['verified']} / {d['total']} (failed={d['failed']}, missing={d['missing_files']})")
print(f"Exactness Pairs:        {d['exactness_pairs']} (SAT={d['sat']}, UNSAT={d['unsat']})")
print(f"Families Covered:       {d['families']}")
print("Proof Mode Breakdown:")
for k, v in d["proof_modes"].items():
    print(f"  - {k}: {v}")
print("Literature Status Breakdown:")
for k, v in d["literature_status"].items():
    print(f"  - {k}: {v}")
PY
  else
    echo "Discovery summary unavailable."
  fi
  echo "TCB Verification:       ${BATCH_SUMMARY_LINE} (total=${BATCH_TOTAL}, passed=${BATCH_PASSED}, failed=${BATCH_FAILED})"
  echo ""
  echo "------------------------------------------------------------------------"
  echo "ARTIFACT SIZES"
  echo "------------------------------------------------------------------------"
  printf "  %-32s %s\n" "bin/noether" "$(file_size_human "$BIN")"
  printf "  %-32s %s\n" "bin/noether-verify" "$(file_size_human "$VERIFY_BIN")"
  printf "  %-32s %s\n" "benchmarks/" "$(file_size_human "${REPO_ROOT}/benchmarks")"
  printf "  %-32s %s\n" "benchmarks/results.json" "$(file_size_human "$BENCH_RESULTS")"
  printf "  %-32s %s\n" "discoveries/" "$(file_size_human "$DISC_DIR")"
  printf "  %-32s %s\n" "discoveries/results.json" "$(file_size_human "$DISC_RESULTS")"
  printf "  %-32s %s\n" "discoveries/proofs/" "$(file_size_human "$DISC_PROOFS")"
  for td in "${DISC_PROOFS}"/track_*; do
    if [[ -d "$td" ]]; then
      printf "    %-30s %s\n" "discoveries/proofs/$(basename "$td")/" "$(file_size_human "$td")"
    fi
  done
  echo ""
  echo "========================================================================"
  if [[ "$FAIL_COUNT" -eq 0 ]]; then
    echo "OVERALL RESULT: PASS ($((PASS_COUNT + 1)) passed, ${FAIL_COUNT} failed, exit 0)"
  else
    echo "OVERALL RESULT: FAIL ($((PASS_COUNT + 1)) passed, ${FAIL_COUNT} failed, exit 1)"
  fi
  echo "========================================================================"
} > "$REPORT_FILE"

s6_end="$(now_ms)"
if [[ -s "$REPORT_FILE" ]]; then
  record_step "[6/6]" "write-verify-report" "PASS" "$(fmt_dur "$s6_start" "$s6_end")" "wrote discoveries/verify_report.txt"
else
  record_step "[6/6]" "write-verify-report" "FAIL" "$(fmt_dur "$s6_start" "$s6_end")" "failed to write discoveries/verify_report.txt"
fi

echo ""
echo "============================================================"
echo "Summary: ${PASS_COUNT} passed, ${FAIL_COUNT} failed"
echo "Report:  ${REPORT_FILE}"
echo "============================================================"

if [[ "$FAIL_COUNT" -ne 0 ]]; then
  exit 1
fi
exit 0
