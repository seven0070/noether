# Symbiote Noether (`wasm` + `workerd` + `unkernel`)

**Symbiote Noether** bonds Noether onto two real WebAssembly/V8 runtimes without rewriting Linux or modifying Noether's frozen Trusted Computing Base (`internal/drat/`, `internal/sat/rup/`, `internal/kernel/`, `cmd/noether-verify/`):

1. **Noether Wasm Verifier & Translator** (`cmd/noether-wasm/`):
   Compiles `internal/kernel`, `internal/drat`, `internal/corelang`, and `internal/vade` SHA-256 ledger verification to WebAssembly (`GOOS=js GOARCH=wasm`, zero external Go dependencies).
   Exports:
   - `noetherVerifyCert(certJSON)`
   - `noetherVerifyDRAT(cnfText, dratText)`
   - `noetherTranslate(ncoreText, target)`
   - `noetherAuditLedger(jsonlText)`

2. **`workerd` V8 Edge Worker + Durable Object Brain** (`worker/`):
   Runs `noether.wasm` inside Cloudflare [`workerd`](https://github.com/cloudflare/workerd) alongside `NeuroVaultBrain` — a SQLite-backed Durable Object implementing:
   - Tamper-evident SHA-256 hash-chained ledger (`verifyChain()`)
   - Clean-room Caudal-inspired exponential half-life attention (`score(t) = score(t0) * 2^(-dt / half_life)`, inspired by [`caudal-labs/caudal`](https://github.com/caudal-labs/caudal), Apache 2.0)
   - Mandatory **AuDHD (ADHD + Autism) & HSP** cognitive gate on every entry ingress and regulated recall egress
   - HTTP API + JSON-RPC MCP endpoint (`/api/mcp`)

3. **`unkernel` Symbiote Guest Overlay** (`unkernel-overlay/`):
   Packages static `CGO_ENABLED=0 linux/arm64` binaries (`noether`, `noether-verify`) plus the POSIX `noether-gate` helper into a 9p guest overlay for [`pithings/unkernel`](https://github.com/pithings/unkernel) (Linux 7.x in Wasm, Alpine/Debian `aarch64`).

## Quick Start

### 1. Build the Wasm module
```bash
make wasm
```
Produces `tools/noether-symbiote/wasm/noether.wasm` and copies Go's `wasm_exec.js` shim.

### 2. Run end-to-end V8 + Wasm + Brain + Overlay tests
```bash
node --test tools/noether-symbiote/tests/symbiote.test.mjs
```

### 3. Run inside Cloudflare `workerd` (V8)
```bash
cd tools/noether-symbiote/worker
npx wrangler dev --config wrangler.json
# or with workerd directly after bundling/serving wrangler.json
```

Routes:
- `GET /health`
- `POST /api/verify/cert`
- `POST /api/verify/drat`
- `POST /api/translate`
- `POST /api/audit/ledger`
- `POST /api/brain/append`
- `GET /api/brain/focus?topic=...&k=5`
- `GET /api/brain/verify`
- `GET|POST /api/brain/profile`
- `GET /api/brain/trace/:id`
- `POST /api/brain/search`
- `POST /api/mcp`

### 4. Build and boot the `unkernel` guest overlay
```bash
bash tools/noether-symbiote/unkernel-overlay/build_overlay.sh
npm install unkernel
SYMBIOTE_BRAIN_URL=http://127.0.0.1:8787 node tools/noether-symbiote/unkernel-overlay/boot_symbiote.mjs
```

Inside the guest shell:
```sh
noether-gate status
noether-gate run /path/to/program.ncore
noether-gate audit /path/to/ledger.jsonl
noether-gate verify-certs /path/to/certs
```

## Attribution & Credits
- **Caudal temporal attention pattern:** clean-room half-life decay formula inspired by [`caudal-labs/caudal`](https://github.com/caudal-labs/caudal) (Apache 2.0).
- **Anatomical brain visualization (companion app `tools/neurovault`):** Z-Anatomy / BodyParts3D (CC BY-SA 4.0).
- **Runtime hosts:** [`cloudflare/workerd`](https://github.com/cloudflare/workerd) (Apache 2.0) and [`pithings/unkernel`](https://github.com/pithings/unkernel) (MIT SDK / GPLv2 Linux kernel guest — unmodified).
