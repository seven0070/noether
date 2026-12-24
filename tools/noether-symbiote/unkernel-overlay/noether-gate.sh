#!/bin/sh
# noether-gate — POSIX proof-carrying gate for Symbiote Noether inside unkernel (Alpine/Debian aarch64).
# Runs Noether-Core programs, verifies emitted certificates and VADE ledgers via the frozen TCB,
# and optionally forwards verified records to the workerd NeuroVaultBrain Durable Object.
set -eu

NOETHER_BIN="${NOETHER_BIN:-/usr/local/bin/noether}"
VERIFY_BIN="${VERIFY_BIN:-/usr/local/bin/noether-verify}"
BRAIN_URL="${SYMBIOTE_BRAIN_URL:-}"

usage() {
  cat >&2 <<'EOF'
Usage:
  noether-gate run <file.ncore>
  noether-gate audit <ledger.jsonl>
  noether-gate verify-certs <dir>
  noether-gate status

Environment:
  SYMBIOTE_BRAIN_URL  Optional workerd worker base URL (e.g. http://10.0.2.2:8787)
                      to append verified records into the AuDHD/HSP NeuroVaultBrain DO.
EOF
  exit 2
}

post_brain() {
  topic="$1"
  content="$2"
  [ -n "$BRAIN_URL" ] || return 0
  escaped=$(printf '%s' "$content" | sed 's/\\/\\\\/g; s/"/\\"/g' | tr '\n' ' ')
  payload=$(printf '{"speaker_role":"assistant","source":"unkernel-noether-gate","topic":"%s","content":"%s"}' "$topic" "$escaped")
  endpoint="${BRAIN_URL%/}/api/brain/append"
  if command -v curl >/dev/null 2>&1; then
    curl -fsS -X POST -H "Content-Type: application/json" -d "$payload" "$endpoint" >/dev/null
  elif command -v wget >/dev/null 2>&1; then
    wget -qO- --header="Content-Type: application/json" --post-data="$payload" "$endpoint" >/dev/null
  else
    echo "noether-gate: warning: neither curl nor wget found; skipping brain append" >&2
  fi
}

cmd="${1:-}"
[ -n "$cmd" ] || usage
shift

case "$cmd" in
  status)
    echo "Symbiote Noether guest gate"
    echo "  noether:        $NOETHER_BIN"
    echo "  noether-verify: $VERIFY_BIN"
    echo "  brain_url:      ${BRAIN_URL:-<disabled>}"
    if [ -x "$NOETHER_BIN" ]; then
      "$NOETHER_BIN" version 2>/dev/null || echo "  noether binary present"
    fi
    ;;

  run)
    [ $# -ge 1 ] || usage
    target="$1"
    [ -f "$target" ] || { echo "noether-gate: file not found: $target" >&2; exit 1; }
    out=$("$NOETHER_BIN" core run "$target")
    printf '%s\n' "$out"
    post_brain "ncore-run" "noether-gate verified run of $target: $out"
    ;;

  audit)
    [ $# -ge 1 ] || usage
    ledger="$1"
    [ -f "$ledger" ] || { echo "noether-gate: ledger not found: $ledger" >&2; exit 1; }
    out=$("$NOETHER_BIN" vade audit --ledger="$ledger" --check-drat=true)
    printf '%s\n' "$out"
    post_brain "vade-audit" "noether-gate audited ledger $ledger: $out"
    ;;

  verify-certs)
    [ $# -ge 1 ] || usage
    dir="$1"
    [ -d "$dir" ] || { echo "noether-gate: directory not found: $dir" >&2; exit 1; }
    count=0
    for cert in "$dir"/*.cert.json; do
      [ -f "$cert" ] || continue
      "$VERIFY_BIN" --cert "$cert"
      count=$((count + 1))
    done
    echo "noether-gate: verified $count certificate(s) in $dir"
    post_brain "cert-verify" "noether-gate verified $count certificate(s) in $dir"
    ;;

  *)
    usage
    ;;
esac
