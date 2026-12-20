#!/usr/bin/env bash
# Independently recheck the distinct-variable pair for x + 2y = z with 3 colors.
# Lower bound: a coloring of {1..57} with no monochromatic pairwise-distinct solution.
# Upper bound: the stored DRAT proof that {1..58} is unsatisfiable.
set -euo pipefail

REPO_ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$REPO_ROOT"

VERIFY_BIN="${VERIFY_BIN:-./bin/noether-verify}"
if [[ ! -x "$VERIFY_BIN" ]]; then
  echo "missing $VERIFY_BIN; run make build" >&2
  exit 2
fi

SAT_CNF="discoveries/proofs/track_a/wr3_1_2_1_n57.cnf"
SAT_MODEL="discoveries/proofs/track_a/wr3_1_2_1_n57.model.json"
SAT_CERT="discoveries/proofs/track_a/wr3_1_2_1_n57.cert.json"
UNSAT_CNF="discoveries/proofs/track_a/wr3_1_2_1_n58.cnf"
UNSAT_DRAT="discoveries/proofs/track_a/wr3_1_2_1_n58.drat"
UNSAT_CERT="discoveries/proofs/track_a/wr3_1_2_1_n58.cert.json"

"$VERIFY_BIN" --cert "$SAT_CERT"
"$VERIFY_BIN" --dimacs "$SAT_CNF" --model "$SAT_MODEL"
"$VERIFY_BIN" --cert "$UNSAT_CERT"
"$VERIFY_BIN" --dimacs "$UNSAT_CNF" --drat "$UNSAT_DRAT"

go run ./scripts/rado_witness \
  --n=57 --colors=3 --a=1 --b=2 --c=1 --d=0 --distinct=true \
  --model="$SAT_MODEL"

if [[ -n "${DRAT_TRIM:-}" ]]; then
  "$DRAT_TRIM" "$UNSAT_CNF" "$UNSAT_DRAT"
elif command -v drat-trim >/dev/null 2>&1; then
  drat-trim "$UNSAT_CNF" "$UNSAT_DRAT"
else
  echo "drat-trim not installed; CNF/DRAT check used bin/noether-verify only"
fi

echo "PASS: distinct-variable R_3(x+2y=z) pair checks at n=57 SAT and n=58 UNSAT"
