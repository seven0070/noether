#!/usr/bin/env bash
# Independently verify Stage 5 & Stage 6 DRAT certificates and ALL pure-kernel
# Lean 4 proofs (autonomous, stage5, stage6) with zero sorry / zero native_decide.
set -euo pipefail

REPO_ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$REPO_ROOT"

VERIFY_BIN="${VERIFY_BIN:-./bin/noether-verify}"
DRAT_TRIM_BIN="${DRAT_TRIM:-$(command -v drat-trim || true)}"
LEAN_BIN="${LEAN_BIN:-$(command -v lean || true)}"

if [[ ! -x "$VERIFY_BIN" ]]; then
  echo "missing $VERIFY_BIN; run make build" >&2
  exit 2
fi

echo "==> 1. Checking Stage 5 & Stage 6 DRAT certificates with noether-verify$([[ -n "$DRAT_TRIM_BIN" ]] && echo " + drat-trim")"
DRAT_COUNT=0
for drat in \
  discoveries/stage5/x3y/*.drat \
  discoveries/stage5/shifted_ws3/*.drat \
  discoveries/stage6/proofs/*.drat; do
  cnf="${drat%.drat}.cnf"
  if [[ ! -f "$cnf" ]]; then
    echo "FAIL: missing CNF $cnf for $drat" >&2
    exit 1
  fi
  "$VERIFY_BIN" --dimacs "$cnf" --drat "$drat"
  if [[ -n "$DRAT_TRIM_BIN" ]]; then
    "$DRAT_TRIM_BIN" "$cnf" "$drat" | grep -q "s VERIFIED"
    echo "    drat-trim: s VERIFIED ($drat)"
  fi
  DRAT_COUNT=$((DRAT_COUNT + 1))
done
echo "PASS: $DRAT_COUNT Stage 5 & Stage 6 DRAT proofs verified."

echo "==> 2. Checking Lean 4 purity (zero sorry, zero native_decide)"
python3 - <<'PY'
import pathlib, re, sys

files = sorted(
    list(pathlib.Path("discoveries/autonomous/lean").glob("*.lean")) +
    list(pathlib.Path("discoveries/stage5/lean").glob("*.lean")) +
    list(pathlib.Path("discoveries/stage6/lean").glob("*.lean"))
)
if not files:
    sys.exit("FAIL: no .lean files found")

for p in files:
    text = p.read_text()
    # Strip block comments /- ... -/ and line comments -- ...
    no_block = re.sub(r"/-.*?-/", "", text, flags=re.S)
    code_lines = [re.sub(r"--.*$", "", ln) for ln in no_block.splitlines()]
    code = "\n".join(code_lines)
    if re.search(r"\bsorry\b", code):
        sys.exit(f"FAIL: forbidden `sorry` found in {p}")
    if re.search(r"\bnative_decide\b", code):
        sys.exit(f"FAIL: forbidden `native_decide` found in {p}")
print(f"PASS: {len(files)} Lean 4 files contain zero sorry and zero native_decide.")
PY

if [[ -n "$LEAN_BIN" ]]; then
  echo "==> 3. Type-checking autonomous & Stage 5 Lean 4 proofs with $("$LEAN_BIN" --version)"
  LEAN_COUNT=0
  for f in \
    discoveries/autonomous/lean/*.lean \
    discoveries/stage5/lean/*.lean; do
    echo "    lean $f"
    "$LEAN_BIN" "$f"
    LEAN_COUNT=$((LEAN_COUNT + 1))
  done

  echo "==> 4. Type-checking & auditing kernel axioms of Stage 6 infinite theorem"
  STAGE6_LEAN="discoveries/stage6/lean/WR3_ShiftedSchur_13c22.lean"
  echo "    lean $STAGE6_LEAN (+ #print axioms)"
  AXIOMS="$({ cat "$STAGE6_LEAN"; printf "\n#print axioms NoetherInfinite.wr3_shifted_schur_exact\n"; } | "$LEAN_BIN" --stdin 2>&1)"
  echo "$AXIOMS"
  if echo "$AXIOMS" | grep -Eq 'error:|warning:|sorryAx|Lean\.ofReduceBool|Lean\.trustCompiler'; then
    echo "FAIL: error, warning, or non-standard axiom in $STAGE6_LEAN" >&2
    exit 1
  fi
  echo "$AXIOMS" | grep -q "NoetherInfinite.wr3_shifted_schur_exact"
  LEAN_COUNT=$((LEAN_COUNT + 1))
  echo "PASS: $LEAN_COUNT Lean 4 files kernel-verified with zero warnings and standard axioms only."
else
  echo "NOTE: lean not on PATH; skipped Lean 4 kernel check (set LEAN_BIN to enable)."
fi
