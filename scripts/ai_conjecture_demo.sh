#!/usr/bin/env bash
set -euo pipefail

ROOT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
NOETHER_BIN="${ROOT_DIR}/bin/noether"
VERIFY_BIN="${ROOT_DIR}/bin/noether-verify"

DEMO_FILE="${ROOT_DIR}/examples/14_ai_conjecture_verify_loop.noe"
ESC_PLOT="${ROOT_DIR}/testdata/fail/14_sandbox_escape_plot_svg.noe"
ESC_IMPORT="${ROOT_DIR}/testdata/fail/14b_sandbox_escape_import.noe"
CERT_OUT="/tmp/14_ai.cert.json"
ESC_SVG="/tmp/noether-should-never-exist.svg"

cleanup() {
  rm -f "${CERT_OUT}" "${ESC_SVG}" "/tmp/noether-swarm.jsonl"
}
trap cleanup EXIT

if [[ ! -x "${NOETHER_BIN}" ]]; then
  echo "ERROR: missing executable ${NOETHER_BIN} (build bin/noether first)" >&2
  exit 2
fi
if [[ ! -x "${VERIFY_BIN}" ]]; then
  echo "ERROR: missing executable ${VERIFY_BIN} (build bin/noether-verify first)" >&2
  exit 2
fi

json_escape_file() {
  python3 -c 'import json, sys; print(json.dumps(open(sys.argv[1], "r", encoding="utf-8").read()))' "$1"
}

run_sandbox_escape_check() {
  local label="$1"
  local file_path="$2"
  local req_id="$3"
  local src_json req resp

  src_json="$(json_escape_file "${file_path}")"
  req="{\"id\":\"${req_id}\",\"mode\":\"program\",\"source\":${src_json},\"strict\":true}"

  # Sandbox rejections may exit non-zero or zero with status=INVALID; capture output either way.
  set +e
  resp="$(printf '%s\n' "${req}" | "${NOETHER_BIN}" verify-ai --mode=json)"
  local rc=$?
  set -e

  echo "  ${label} (exit=${rc}): ${resp}"
  python3 - "${resp}" "${label}" <<'PY'
import json, sys
raw, label = sys.argv[1], sys.argv[2]
try:
    data = json.loads(raw)
except Exception as exc:
    print(f"FAIL [{label}]: invalid JSON response: {exc}\nraw={raw}", file=sys.stderr)
    sys.exit(1)

status = data.get("status", "")
diags = data.get("diagnostics") or []
diag_codes = [d.get("code", "") for d in diags if isinstance(d, dict)]
raw_str = json.dumps(data)

if status in ("PROVED", "CERTIFIED", "BOUNDED", "CHECKED"):
    print(f"FAIL [{label}]: sandbox escape unexpectedly accepted with status={status}", file=sys.stderr)
    sys.exit(1)
if "E_SANDBOX_DENIED" not in diag_codes and "E_SANDBOX_DENIED" not in raw_str:
    print(f"FAIL [{label}]: expected E_SANDBOX_DENIED in diagnostics, got {diag_codes}", file=sys.stderr)
    sys.exit(1)
print(f"  PASS [{label}]: status={status}, E_SANDBOX_DENIED enforced")
PY
}

echo "=== Noether v3.0 AI Conjecture-and-Verify Demo ==="

echo ""
echo "[1/5] Running offline conjecture-and-verify loop: bin/noether verify-ai --demo-loop"
demo_out="$("${NOETHER_BIN}" verify-ai --demo-loop)"
echo "${demo_out}"
if ! grep -q "REFUTED" <<< "${demo_out}"; then
  echo "FAIL: --demo-loop output missing REFUTED step" >&2
  exit 1
fi
if ! grep -q "PROVED" <<< "${demo_out}"; then
  echo "FAIL: --demo-loop output missing PROVED step" >&2
  exit 1
fi
if ! grep -Eq 'tcb_verified"?[[:space:]]*[:=][[:space:]]*true' <<< "${demo_out}"; then
  echo "FAIL: --demo-loop output missing tcb_verified: true" >&2
  exit 1
fi
echo "  PASS [demo-loop]: REFUTED -> repaired -> PROVED with tcb_verified=true"

echo ""
echo "[2/5] Testing sandbox escape rejection (plot_svg & host import)"
rm -f "${ESC_SVG}"
run_sandbox_escape_check "sandbox_escape_plot_svg" "${ESC_PLOT}" "esc-plot-14"
if [[ -e "${ESC_SVG}" ]]; then
  echo "FAIL: sandbox escape created ${ESC_SVG}" >&2
  exit 1
fi
echo "  PASS [no-file]: confirmed ${ESC_SVG} does NOT exist"

run_sandbox_escape_check "sandbox_escape_import" "${ESC_IMPORT}" "esc-import-14b"

echo ""
echo "[3/5] Running Demo 14 end-to-end with standalone TCB verification & fmt check"
rm -f "${CERT_OUT}"
"${NOETHER_BIN}" fmt --check "${DEMO_FILE}"
"${NOETHER_BIN}" check "${DEMO_FILE}"
"${NOETHER_BIN}" run --cert "${CERT_OUT}" "${DEMO_FILE}"
"${VERIFY_BIN}" --cert "${CERT_OUT}"
echo "  PASS [demo14]: fmt --check, check, run --cert, and noether-verify --cert passed"

echo ""
echo "[4/5] Running verified swarm session (planner, proposer, verifier, repairer, assessor)"
SWARM_TRACE="/tmp/noether-swarm.jsonl"
rm -f "${SWARM_TRACE}"
swarm_out="$("${NOETHER_BIN}" verify-ai --swarm --trace "${SWARM_TRACE}")"
printf "%s\n" "${swarm_out}"
if ! printf "%s\n" "${swarm_out}" | grep -q "halt=complete honest=true"; then
  echo "FAIL: swarm session did not complete honestly" >&2
  exit 1
fi
if ! grep -q '"role":"verifier"' "${SWARM_TRACE}" || ! grep -q '"role":"assessor"' "${SWARM_TRACE}"; then
  echo "FAIL: swarm trace missing verifier or assessor events" >&2
  exit 1
fi
echo "  PASS [swarm]: assessor accepted only trusted verdicts"

echo ""
echo "[5/5] Optional live LLM proposer note"
if [[ -n "${NOETHER_AI_ENDPOINT:-}" ]]; then
  echo "  NOETHER_AI_ENDPOINT is set (${NOETHER_AI_ENDPOINT})."
  echo "  Live OpenAI-compatible proposer mode runs outside the sandbox using Go stdlib net/http"
  echo "  (zero external deps); set NOETHER_AI_API_KEY and NOETHER_AI_MODEL as needed."
else
  echo "  Running in deterministic offline mode (zero external deps, no network required)."
  echo "  To connect a live OpenAI-compatible proposer outside the sandbox, set:"
  echo "    NOETHER_AI_ENDPOINT, NOETHER_AI_API_KEY, NOETHER_AI_MODEL"
fi

echo ""
echo "ALL AI CONJECTURE-AND-VERIFY DEMO CHECKS PASSED."
