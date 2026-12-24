#!/bin/sh
# super-linux — Guest helper for the Noether Symbiote Mutant ("Super Linux") overlay.
# Wraps noether-mutant for pithings/unkernel (Alpine/Debian aarch64) and optionally
# syncs promoted genomes and cube-and-conquer swarm plans to the workerd DO coordinator.
set -eu

MUTANT_BIN="${MUTANT_BIN:-/usr/local/bin/noether-mutant}"
MUTANT_ROOT="${NOETHER_MUTANT_ROOT:-/var/noether}"
BRAIN_URL="${SYMBIOTE_BRAIN_URL:-}"

usage() {
  cat >&2 <<'EOF'
Usage:
  super-linux boot
  super-linux admit-cert <file.cert.json>
  super-linux admit-drat <file.cnf> <file.drat>
  super-linux evolve --cert <file.cert.json> [--generations N] [--seed S]
  super-linux evolve --dimacs <file.cnf> --drat <file.drat> [--generations N] [--seed S]
  super-linux audit
  super-linux swarm-plan <family> [cubes]
  super-linux status

Environment:
  NOETHER_MUTANT_ROOT  State root inside guest (default: /var/noether)
  SYMBIOTE_BRAIN_URL   Optional workerd worker base URL (e.g. http://10.0.2.2:8787)
EOF
  exit 2
}

post_json() {
  endpoint_path="$1"
  payload="$2"
  [ -n "$BRAIN_URL" ] || return 0
  url="${BRAIN_URL%/}${endpoint_path}"
  if command -v curl >/dev/null 2>&1; then
    curl -fsS -X POST -H "Content-Type: application/json" -d "$payload" "$url" >/dev/null
  elif command -v wget >/dev/null 2>&1; then
    wget -qO- --header="Content-Type: application/json" --post-data="$payload" "$url" >/dev/null
  else
    echo "super-linux: warning: neither curl nor wget found; skipping sync to $endpoint_path" >&2
  fi
}

cmd="${1:-}"
[ -n "$cmd" ] || usage
shift

case "$cmd" in
  boot)
    "$MUTANT_BIN" init --root "$MUTANT_ROOT"
    "$MUTANT_BIN" audit --root "$MUTANT_ROOT"
    "$MUTANT_BIN" status --root "$MUTANT_ROOT"
    if [ -n "$BRAIN_URL" ] && [ -f "$MUTANT_ROOT/genome/genome.json" ]; then
      post_json "/api/mutant/genome" "$(cat "$MUTANT_ROOT/genome/genome.json")"
    fi
    ;;

  admit-cert)
    [ $# -ge 1 ] || usage
    "$MUTANT_BIN" admit --root "$MUTANT_ROOT" --cert "$1"
    ;;

  admit-drat)
    [ $# -ge 2 ] || usage
    "$MUTANT_BIN" admit --root "$MUTANT_ROOT" --dimacs "$1" --drat "$2"
    ;;

  evolve)
    [ $# -ge 1 ] || usage
    "$MUTANT_BIN" evolve --root "$MUTANT_ROOT" "$@"
    if [ -n "$BRAIN_URL" ] && [ -f "$MUTANT_ROOT/genome/genome.json" ]; then
      post_json "/api/mutant/genome" "$(cat "$MUTANT_ROOT/genome/genome.json")"
    fi
    ;;

  audit)
    "$MUTANT_BIN" audit --root "$MUTANT_ROOT"
    ;;

  swarm-plan)
    [ $# -ge 1 ] || usage
    family="$1"
    cubes="${2:-4}"
    plan=$("$MUTANT_BIN" swarm-plan --root "$MUTANT_ROOT" --family "$family" --cubes "$cubes" --json)
    printf '%s\n' "$plan"
    if [ -n "$BRAIN_URL" ]; then
      post_json "/api/mutant/dispatch" "$plan"
    fi
    ;;

  status)
    "$MUTANT_BIN" status --root "$MUTANT_ROOT"
    ;;

  *)
    usage
    ;;
esac
