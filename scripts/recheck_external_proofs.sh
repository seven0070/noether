#!/usr/bin/env bash
# Recheck the stored autonomous UNSAT proofs with drat-trim and cake_lpr.
# These checkers did not produce the proofs. A pass is not a novelty claim.
# cake_lpr can exit 0 after a failed check and writes that failure to stderr,
# so a pass requires the success line and no failure line.
set -euo pipefail

REPO_ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$REPO_ROOT"

PROOF_DIR="discoveries/autonomous/proofs"
DRAT_TRIM="${DRAT_TRIM:-}"
CAKE_LPR="${CAKE_LPR:-}"

if [[ -z "$DRAT_TRIM" ]]; then
  DRAT_TRIM="$(command -v drat-trim || true)"
fi
if [[ -z "$CAKE_LPR" ]]; then
  CAKE_LPR="$(command -v cake_lpr || true)"
fi
if [[ -z "$DRAT_TRIM" || ! -x "$DRAT_TRIM" ]]; then
  echo "missing drat-trim; set DRAT_TRIM to the checker binary" >&2
  exit 2
fi
if [[ -z "$CAKE_LPR" || ! -x "$CAKE_LPR" ]]; then
  echo "missing cake_lpr; set CAKE_LPR to the checker binary" >&2
  exit 2
fi

WORKDIR="$(mktemp -d)"
trap 'rm -rf "$WORKDIR"' EXIT

has_line() {
  local text="$1" line="$2"
  grep -F -x -q "$line" <<<"$text"
}

check_unsat() {
  local id="$1" n="$2"
  local cnf="$PROOF_DIR/${id}_n${n}.cnf"
  local drat="$PROOF_DIR/${id}_n${n}.drat"
  local lrat="$WORKDIR/${id}_n${n}.lrat"
  local trim_out cake_out trim_rc cake_rc

  if [[ ! -f "$cnf" || ! -f "$drat" ]]; then
    echo "missing certificate for ${id} n=${n}" >&2
    exit 1
  fi

  set +e
  trim_out="$("$DRAT_TRIM" "$cnf" "$drat" 2>&1)"
  trim_rc=$?
  set -e
  trim_out="${trim_out//$'\r'/}"
  if [[ "$trim_rc" -ne 0 ]] || ! has_line "$trim_out" "s VERIFIED" || has_line "$trim_out" "s NOT VERIFIED"; then
    echo "drat-trim rejected ${id} n=${n}" >&2
    echo "$trim_out" >&2
    exit 1
  fi

  set +e
  trim_out="$("$DRAT_TRIM" "$cnf" "$drat" -L "$lrat" 2>&1)"
  trim_rc=$?
  set -e
  trim_out="${trim_out//$'\r'/}"
  if [[ "$trim_rc" -ne 0 ]] || ! has_line "$trim_out" "s VERIFIED" || has_line "$trim_out" "s NOT VERIFIED"; then
    echo "drat-trim failed to emit LRAT for ${id} n=${n}" >&2
    echo "$trim_out" >&2
    exit 1
  fi
  if [[ ! -s "$lrat" ]]; then
    echo "empty LRAT for ${id} n=${n}" >&2
    exit 1
  fi

  set +e
  cake_out="$("$CAKE_LPR" "$cnf" "$lrat" 2>&1)"
  cake_rc=$?
  set -e
  if [[ "$cake_rc" -ne 0 ]] || ! has_line "$cake_out" "s VERIFIED UNSAT" || grep -F -q "Checking failed" <<<"$cake_out"; then
    echo "cake_lpr rejected ${id} n=${n} (exit ${cake_rc})" >&2
    echo "$cake_out" >&2
    exit 1
  fi
  echo "accepted ${id} n=${n}"
}

check_unsat family-3color-x-2y-1z 58
check_unsat family-3color-x-2y-2z 24
check_unsat family-3color-x-2y-3z 29
check_unsat family-3color-x-2y-5z 85
check_unsat family-3color-x-2y-6z 88
check_unsat family-3color-x-2y-7z 183
check_unsat family-3color-x-2y-8z 786
check_unsat ordinary-3color-x-2y-8z 422

echo "PASS: drat-trim and cake_lpr accepted 8 stored UNSAT proofs"
