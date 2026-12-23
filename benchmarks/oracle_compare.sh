#!/usr/bin/env bash
# Compare Noether's built-in CDCL solver against any installed external SAT
# backends (kissat, cadical, minisat) on the same DIMACS CNF files.
# Every external answer is strictly TCB-verified by internal/drat / model check.
set -euo pipefail

ROOT="$(cd "$(dirname "$0")/.." && pwd)"
NOETHER="${ROOT}/bin/noether"
if [[ ! -x "${NOETHER}" ]]; then
  echo "Building bin/noether..."
  (cd "${ROOT}" && CGO_ENABLED=0 go build -o bin/noether ./cmd/noether)
fi

echo "=== Detected external contenders ==="
"${NOETHER}" oracle list
echo ""

CNF_FILES=("$@")
if [[ ${#CNF_FILES[@]} -eq 0 ]]; then
  CNF_FILES=(
    "${ROOT}/discoveries/proofs/track_b/wr3_shift_10_n152.cnf"
    "${ROOT}/discoveries/proofs/track_a/wr3_1_1_1_n24.cnf"
  )
fi

for f in "${CNF_FILES[@]}"; do
  if [[ ! -f "$f" ]]; then
    echo "Skipping missing file: $f"
    continue
  fi
  echo "--- Instance: $(basename "$f") ---"
  "${NOETHER}" oracle solve --backend=builtin "$f"
  for b in kissat cadical minisat; do
    if command -v "$b" >/dev/null 2>&1; then
      "${NOETHER}" oracle solve --backend="$b" --cross-check "$f"
    fi
  done
done
