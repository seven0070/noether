#!/bin/sh
# Symbiote Noether guest shell environment for pithings/unkernel (aarch64 Linux-in-Wasm).

case ":$PATH:" in
  *:/usr/local/bin:*) ;;
  *) PATH="/usr/local/bin:$PATH"; export PATH ;;
esac

if [ -d /mnt/noether/usr/local/bin ]; then
  case ":$PATH:" in
    *:/mnt/noether/usr/local/bin:*) ;;
    *) PATH="/mnt/noether/usr/local/bin:$PATH"; export PATH ;;
  esac
fi

if [ -t 1 ] && [ -z "${NOETHER_SYMBIOTE_QUIET:-}" ]; then
  printf '\n[Symbiote Noether — Mutant Super-Linux] Proof-carrying guest overlay attached.\n'
  printf '  Commands: noether | noether-verify | noether-gate status | super-linux status\n'
  printf '  Mutant:   every admitted proof and evolved genome is TCB-gated with atomic rollback.\n\n'
fi
