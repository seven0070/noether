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
- `POST /api/mutant/genome` (register evolved genome through AuDHD/HSP gate)
- `GET /api/mutant/genome` (latest registered genome)
- `POST /api/mutant/dispatch` (dispatch cube-and-conquer swarm task)
- `POST /api/mutant/result` (submit cube result; Wasm-verifies attached `cert` or `cnf`+`drat`)
- `GET /api/mutant/task/:id` (task & cube status)
- `POST /api/mcp` (includes `mutant_dispatch` and `mutant_status`)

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

# Mutant Super-Linux supervisor (TCB-gated user-space layer on unmodified unkernel Linux)
super-linux status
super-linux admit-cert /path/to/quartic_auto.cert.json
super-linux admit-drat /path/to/file.cnf /path/to/file.drat
super-linux evolve --cert /path/to/quartic_auto.cert.json --generations 3
super-linux audit
super-linux swarm-plan wr3_x_plus_3y_3c 4
```

### 5. Mutant Super-Linux — Honest Scope
The "mutant" does **not** patch or rewrite Linux kernel C code (`pithings/unkernel` stays completely unmodified) and does **not** magically create supercomputer hardware. Instead, it turns the Linux guest into a **self-checking, proof-gated "Super Linux" user-space overlay**:
- **Quarantine-before-admission:** invalid or tampered certificates and DRAT proofs are quarantined and logged (exit `1`), never promoted into `/var/noether/verified/`.
- **Atomic TCB-gated evolution:** `noether-mutant evolve` mutates runtime hyperparameters (`cube_depth`, `symmetry_mode`, `worker_concurrency`, `hsp_sensory_cap`, `caudal_half_life_sec`), verifies against Noether's frozen TCB, and performs an atomic rollback if verification fails or fitness regresses.
- **Cube-and-conquer swarm planning:** `swarm-plan` emits deterministic task slices coordinated by the `workerd` `NeuroVaultBrain` SQLite Durable Object, with Wasm pre-verification on submitted proofs and SHA-256 hash-chain auditing.

### 6. Noether-Mastered Mega Swarm
Coordinates `N` V8 Worker isolates (`node:worker_threads` + `noether.wasm` + local SQLite `BrainStorageEngine`) paired 1:1 with `N` isolated Super-Linux `noether-mutant` roots under a master SHA-256 ledger:
- **Noether-assigned sizing (`noether-mutant mega-plan`):** pass `--n 0 --mega` to let Noether auto-define `N` (`10` by default in mega mode, or any custom `N` in `[2, 16]`) and emit deterministic round-robin assignments with `v8_isolate_id`, `linux_root_suffix`, and `monitor_id`.
- **Monitor topologies (`--monitor-mode`):**
  - `separate` (default): `N` dedicated monitors (`monitor-0` ... `monitor-(N-1)`), one per agent isolate + Mutant root.
  - `combined`: `1` unified monitor (`monitor-combined`) inspecting all `N` agents together.
- **Run via CLI or test suite:**
```bash
CGO_ENABLED=0 go build -o bin/noether-mutant ./cmd/noether-mutant
node tools/noether-symbiote/megaswarm/cli.mjs --n 0 --mega --monitor-mode separate --tasks 20
node --test tools/noether-symbiote/tests/megaswarm.test.mjs
```

## Attribution & Credits
- **Caudal temporal attention pattern:** clean-room half-life decay formula inspired by [`caudal-labs/caudal`](https://github.com/caudal-labs/caudal) (Apache 2.0).
- **Anatomical brain visualization (companion app `tools/neurovault`):** Z-Anatomy / BodyParts3D (CC BY-SA 4.0).
- **Runtime hosts:** [`cloudflare/workerd`](https://github.com/cloudflare/workerd) (Apache 2.0) and [`pithings/unkernel`](https://github.com/pithings/unkernel) (MIT SDK / GPLv2 Linux kernel guest — unmodified).
