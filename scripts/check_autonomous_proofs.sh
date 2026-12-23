#!/usr/bin/env bash
# Recheck the stored autonomous-campaign certificates without rerunning the search.
set -euo pipefail

REPO_ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$REPO_ROOT"

VERIFY_BIN="${VERIFY_BIN:-./bin/noether-verify}"
WITNESS="${WITNESS:-/tmp/noether-rado-witness}"
PROOF_DIR="discoveries/autonomous/proofs"

if [[ ! -x "$VERIFY_BIN" ]]; then
  echo "missing $VERIFY_BIN; run make build" >&2
  exit 2
fi
go build -o "$WITNESS" ./scripts/rado_witness

python3 - <<'PY'
import hashlib, json, pathlib
manifest = json.loads(pathlib.Path("discoveries/autonomous/manifest.json").read_text())
for item in manifest:
    path = pathlib.Path(item["path"])
    digest = hashlib.sha256(path.read_bytes()).hexdigest()
    if digest != item["sha256"] or path.stat().st_size != item["bytes"]:
        raise SystemExit(f"digest mismatch: {path}")
print(f"manifest ok: {len(manifest)} files")
PY

check_sat() {
  local id="$1" n="$2" colors="$3" a="$4" b="$5" c="$6" distinct="${7:-true}"
  local cnf="$PROOF_DIR/${id}_n${n}.cnf"
  local model="$PROOF_DIR/${id}_n${n}.model.json"
  "$VERIFY_BIN" --dimacs "$cnf" --model "$model" >/dev/null
  "$WITNESS" --n="$n" --colors="$colors" --a="$a" --b="$b" --c="$c" --d=0 --distinct="$distinct" --model="$model" >/dev/null
}

check_unsat() {
  local id="$1" n="$2"
  local cnf="$PROOF_DIR/${id}_n${n}.cnf"
  local drat="$PROOF_DIR/${id}_n${n}.drat"
  "$VERIFY_BIN" --dimacs "$cnf" --drat "$drat" >/dev/null
  if [[ -n "${DRAT_TRIM:-}" ]]; then
    "$DRAT_TRIM" "$cnf" "$drat" | grep -q "s VERIFIED"
  elif command -v drat-trim >/dev/null 2>&1; then
    drat-trim "$cnf" "$drat" | grep -q "s VERIFIED"
  fi
}

check_sat family-3color-x-2y-1z 57 3 1 2 1
check_unsat family-3color-x-2y-1z 58
check_sat family-3color-x-2y-2z 23 3 1 2 2
check_unsat family-3color-x-2y-2z 24
check_sat family-3color-x-2y-3z 28 3 1 2 3
check_unsat family-3color-x-2y-3z 29
check_sat family-3color-x-2y-5z 84 3 1 2 5
check_unsat family-3color-x-2y-5z 85
check_sat family-3color-x-2y-6z 87 3 1 2 6
check_unsat family-3color-x-2y-6z 88
check_sat family-3color-x-2y-7z 182 3 1 2 7
check_unsat family-3color-x-2y-7z 183
check_sat family-3color-x-2y-4z 800 3 1 2 4
check_sat family-3color-x-2y-8z 785 3 1 2 8
check_unsat family-3color-x-2y-8z 786
# Ordinary 3-color x+2y=8z. Variables need not be distinct.
check_sat ordinary-3color-x-2y-8z 421 3 1 2 8 false
check_unsat ordinary-3color-x-2y-8z 422
for k in 4 12 20 28 32 36; do
  go run ./scripts/valuation_coloring --colors=3 --a=1 --b=2 --c="$k" --prime=2 --n=4000 >/dev/null
done
for k in $(seq 9 24); do
  go run ./scripts/lemma_coloring --k="$k" --n=4000 >/dev/null
done
if go run ./scripts/lemma_coloring --k=8 --n=100 >/dev/null 2>&1; then
  echo "lemma checker accepted k=8, but the hypothesis does not hold" >&2
  exit 1
fi

echo "PASS: stored autonomous certificates rechecked"
