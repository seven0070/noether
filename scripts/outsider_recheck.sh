#!/usr/bin/env bash
# One-command outsider recheck of the stored autonomous certificates.
# Builds the verifier if needed, checks the literature dossier against the
# stored campaign thresholds, rechecks the certificates, and rebuilds the
# stored formulas from the equation. Does not rerun the search, and does
# not claim that Levels 3, 4, or 5 are closed.
set -euo pipefail

REPO_ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$REPO_ROOT"

if [[ ! -x ./bin/noether-verify ]]; then
  make build
fi

python3 - <<'PY'
import json
import pathlib

literature = json.loads(pathlib.Path("discoveries/autonomous/literature.json").read_text())
results = json.loads(pathlib.Path("discoveries/autonomous/results.json").read_text())

if literature.get("exhaustive") is not False:
    raise SystemExit("literature.json must record that the search was not exhaustive")
if literature.get("priority_claim") is not False:
    raise SystemExit("literature.json must not make a priority claim")
if literature.get("independent_mathematician_confirmation") is not False:
    raise SystemExit("literature.json must record that independent confirmation is absent")
for key in ("level_3_closed", "level_4_closed", "level_5_closed"):
    if literature.get(key) is not False:
        raise SystemExit(f"literature.json must leave {key} false")

by_k = {item["k"]: item for item in literature["candidates"]}
family = {
    item["equation"]["c"]: item
    for item in results["results"]
    if item["equation"].get("family") == "x+2y=kz"
}

for k, checked in family.items():
    record = by_k.get(k)
    if record is None:
        raise SystemExit(f"literature.json missing k={k}")
    if checked["kind"] == "exact":
        if record["kind"] != "exact" or record["checked_result"] != checked["threshold"]:
            raise SystemExit(
                f"literature mismatch at k={k}: campaign {checked['threshold']} vs dossier {record.get('checked_result')}"
            )
        if record["literature_status"] != "certified-candidate-unconfirmed":
            raise SystemExit(f"k={k} must stay an unconfirmed certified candidate")
        ordinary = record.get("ordinary_published")
        if isinstance(ordinary, int) and checked["threshold"] < ordinary:
            raise SystemExit(f"k={k} distinct value is below the ordinary published lower bound")
        local_ordinary = record.get("ordinary_local_certified")
        if isinstance(local_ordinary, int) and checked["threshold"] < local_ordinary:
            raise SystemExit(f"k={k} distinct value is below the local ordinary comparison")
        if k == 8 and local_ordinary != 422:
            raise SystemExit("k=8 must record the local ordinary comparison 422")
    elif checked["kind"] == "lower-bound" and k == 4:
        if record["kind"] != "infinite" or record["literature_status"] != "published-lemma-application":
            raise SystemExit("k=4 must be recorded as a published-lemma infinite case")
    else:
        raise SystemExit(f"unexpected campaign kind for k={k}: {checked['kind']}")

infinite = by_k.get(9)
if infinite is None or infinite["kind"] != "infinite":
    raise SystemExit("literature.json must record the published infinite cases for k >= 9")

print(f"literature dossier ok: {len(literature['candidates'])} records; Levels 3-5 remain open")
PY

./scripts/check_autonomous_proofs.sh
./scripts/check_distinct_rado.sh

echo "PASS: outsider recheck of stored certificates and literature dossier"
echo "Levels 3, 4, and 5 remain open: novelty is unconfirmed and no outside discovery is recorded."
