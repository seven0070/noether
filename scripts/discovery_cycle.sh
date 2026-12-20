#!/usr/bin/env bash
# Repeatable certified search for the distinct-variable threshold of x + 2y = z.
# Propose a bound, probe it with the solver, and keep the lesson only after an
# independent check. A SAT witness means the threshold is still higher. An UNSAT
# proof means the threshold has been reached. The checker, not the search, decides.
set -euo pipefail

REPO_ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$REPO_ROOT"

BIN="${BIN:-./bin/noether}"
VERIFY_BIN="${VERIFY_BIN:-./bin/noether-verify}"
START_N="${START_N:-43}"
LIMIT_N="${LIMIT_N:-70}"
OUT_DIR="${OUT_DIR:-/tmp/noether-discovery-cycle}"

if [[ ! -x "$BIN" || ! -x "$VERIFY_BIN" ]]; then
  echo "missing binaries; run make build" >&2
  exit 2
fi

run_once() {
  local label="$1"
  local dir="$OUT_DIR/$label"
  rm -rf "$dir"
  mkdir -p "$dir"
  local lessons="$dir/lessons.jsonl"
  : > "$lessons"
  local n verdict
  for ((n = START_N; n <= LIMIT_N; n++)); do
    local cnf="$dir/n${n}.cnf"
    local model="$dir/n${n}.model.json"
    local drat="$dir/n${n}.drat"
    "$BIN" export-cnf --kind=rado --n="$n" --colors=3 --a=1 --b=2 --c=1 --d=0 --distinct --out="$cnf" >/dev/null
    local report
    report="$("$BIN" solve-dimacs --mode=v3 --model="$model" --drat="$drat" --json "$cnf")"
    verdict="$(printf '%s\n' "$report" | sed -n 's/.*"status": "\([^"]*\)".*/\1/p' | head -n 1)"
    case "$verdict" in
      SAT)
        "$VERIFY_BIN" --dimacs "$cnf" --model "$model" >/dev/null
        go run ./scripts/rado_witness --n="$n" --colors=3 --a=1 --b=2 --c=1 --d=0 --distinct=true --model="$model" >/dev/null
        printf '{"n":%d,"verdict":"SAT","lesson":"coloring exists; threshold is higher","checker":"accepted"}\n' "$n" >> "$lessons"
        ;;
      UNSAT)
        "$VERIFY_BIN" --dimacs "$cnf" --drat "$drat" >/dev/null
        printf '{"n":%d,"verdict":"UNSAT","lesson":"no coloring exists; threshold reached","checker":"accepted"}\n' "$n" >> "$lessons"
        printf '%s\n' "$n" > "$dir/threshold.txt"
        echo "$label threshold=$n"
        return 0
        ;;
      *)
        echo "$label n=$n unexpected solver status: $verdict" >&2
        return 1
        ;;
    esac
  done
  echo "$label found no UNSAT threshold through n=$LIMIT_N" >&2
  return 1
}

run_once first
run_once second
if ! cmp -s "$OUT_DIR/first/threshold.txt" "$OUT_DIR/second/threshold.txt"; then
  echo "repeat threshold mismatch" >&2
  exit 1
fi
threshold="$(cat "$OUT_DIR/first/threshold.txt")"
echo "PASS: repeated certified search reached threshold=$threshold"
