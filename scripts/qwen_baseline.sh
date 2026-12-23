#!/usr/bin/env bash
# Score the Noether coding baseline. Fixture mode needs no model weights.
# Model mode needs a local Qwen runtime and does not fine-tune the model.
set -euo pipefail

REPO_ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$REPO_ROOT"

if [[ ! -x ./bin/noether ]]; then
  make build
fi

PYTHON="${QWEN_PYTHON:-python3}"
if [[ "${1:-}" == "--model" ]]; then
  shift
  "$PYTHON" scripts/qwen_noether/baseline.py --model "$@"
else
  "$PYTHON" scripts/qwen_noether/baseline.py --fixtures
  "$PYTHON" scripts/qwen_noether/baseline.py --fixtures --tasks agents/qwen/baseline/heldout.json
fi
