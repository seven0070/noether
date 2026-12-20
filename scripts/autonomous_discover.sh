#!/usr/bin/env bash
# Run the checker-gated autonomous Rado campaign twice and require the same
# checked thresholds. Optional DRAT_TRIM, or drat-trim on PATH, adds an
# external UNSAT check.
set -euo pipefail

REPO_ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$REPO_ROOT"

if [[ ! -x ./bin/noether || ! -x ./bin/noether-verify ]]; then
  echo "missing binaries; run make build" >&2
  exit 2
fi

WITNESS="${WITNESS:-/tmp/noether-rado-witness}"
OUT_DIR="${OUT_DIR:-/tmp/noether-autonomous}"
go build -o "$WITNESS" ./scripts/rado_witness
go run ./scripts/autonomous_discover --witness="$WITNESS" --out="$OUT_DIR" --repeat=2
