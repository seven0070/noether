#!/usr/bin/env bash
# Builds the Symbiote Noether static linux/arm64 guest overlay for pithings/unkernel.
# Outputs: overlay-root/usr/local/bin/{noether,noether-verify,noether-mutant,noether-gate,super-linux}
#          overlay-root/etc/profile.d/noether-symbiote.sh
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO_ROOT="$(cd "$SCRIPT_DIR/../../.." && pwd)"
OVERLAY_ROOT="$SCRIPT_DIR/overlay-root"

echo "==> Preparing overlay directory at $OVERLAY_ROOT"
rm -rf "$OVERLAY_ROOT"
mkdir -p "$OVERLAY_ROOT/usr/local/bin" "$OVERLAY_ROOT/etc/profile.d"

echo "==> Cross-compiling static CGO_ENABLED=0 linux/arm64 noether, noether-verify & noether-mutant..."
(
  cd "$REPO_ROOT"
  CGO_ENABLED=0 GOOS=linux GOARCH=arm64 go build -trimpath -ldflags="-s -w" \
    -o "$OVERLAY_ROOT/usr/local/bin/noether" ./cmd/noether
  CGO_ENABLED=0 GOOS=linux GOARCH=arm64 go build -trimpath -ldflags="-s -w" \
    -o "$OVERLAY_ROOT/usr/local/bin/noether-verify" ./cmd/noether-verify
  CGO_ENABLED=0 GOOS=linux GOARCH=arm64 go build -trimpath -ldflags="-s -w" \
    -o "$OVERLAY_ROOT/usr/local/bin/noether-mutant" ./cmd/noether-mutant
)

install -m 0755 "$SCRIPT_DIR/noether-gate.sh" "$OVERLAY_ROOT/usr/local/bin/noether-gate"
install -m 0755 "$SCRIPT_DIR/super-linux.sh" "$OVERLAY_ROOT/usr/local/bin/super-linux"
install -m 0644 "$SCRIPT_DIR/profile-noether-symbiote.sh" "$OVERLAY_ROOT/etc/profile.d/noether-symbiote.sh"

echo "==> Generating overlay manifest (SHA-256)..."
(
  cd "$OVERLAY_ROOT"
  sha256sum usr/local/bin/noether usr/local/bin/noether-verify usr/local/bin/noether-mutant usr/local/bin/noether-gate usr/local/bin/super-linux etc/profile.d/noether-symbiote.sh > SHA256SUMS
)

echo "==> Symbiote Noether overlay ready:"
ls -lh "$OVERLAY_ROOT/usr/local/bin/"
cat "$OVERLAY_ROOT/SHA256SUMS"
