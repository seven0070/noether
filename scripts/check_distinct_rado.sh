#!/usr/bin/env bash
# Independent recheck of the 3-color distinct-variable family x + 2y = kz.
# Rebuilds the DIMACS encoding from the equation, checks the stored witnesses,
# and checks the interval coloring of {1..785}. Does not rerun the SAT search,
# and does not claim that Levels 3, 4, or 5 are closed.
set -euo pipefail

REPO_ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$REPO_ROOT"

go run ./scripts/distinct_rado_check --root=. --self-test

python3 - <<'PY'
import hashlib, json, pathlib
rows = [json.loads(line) for line in pathlib.Path("research/history.jsonl").read_text().splitlines() if line.strip()]
prev = None
for row in rows:
    recorded = row.pop("record_sha256")
    if row.get("previous_sha256") != prev:
        raise SystemExit(f"history chain break at seq {row.get('seq')}")
    line = json.dumps(row, sort_keys=True, separators=(",", ":"))
    digest = hashlib.sha256(line.encode()).hexdigest()
    if digest != recorded:
        raise SystemExit(f"history digest mismatch at seq {row.get('seq')}")
    prev = digest
if rows[-1].get("level_3_closed") is not False or rows[-1].get("outreach_sent") is not False:
    raise SystemExit("history status must leave Levels 3-5 open and outreach unsent")
print(f"history ok: {len(rows)} records")
PY
