#!/usr/bin/env bash
# Propose later equations, keep a result only after the fixed checker accepts
# it, and require two runs to agree.
set -euo pipefail

REPO_ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$REPO_ROOT"

if [[ ! -x ./bin/noether-verify ]]; then
  echo "missing ./bin/noether-verify; run make build" >&2
  exit 2
fi

WITNESS="${WITNESS:-/tmp/noether-rado-witness}"
OUT_DIR="${OUT_DIR:-/tmp/noether-research-loop}"
go build -o "$WITNESS" ./scripts/rado_witness
go run ./scripts/research_loop --witness="$WITNESS" --out="$OUT_DIR" --repeat=2
