# Noether Web V8 Isolate Engine

A zero-dependency web console and V8 Isolate engine that compiles `noether.wasm` **once** on the main thread (`WebAssembly.compileStreaming`) and transfers the compiled `WebAssembly.Module` to **`N` real browser Web Worker V8 isolates** (`1 <= N <= 16`).

Each Web Worker runs inside its own V8 Isolate:
- Separate V8 heap and event loop
- Zero DOM, cookie, or `localStorage` access
- Protected by Chromium's V8 Sandbox memory-write cage
- Verified client-side SHA-256 hash-chained audit log (`crypto.subtle.digest`)

## Local Launch

```bash
# 1. Build Noether's Go -> WebAssembly runtime
make wasm

# 2. Start the zero-dependency Node 22 server
node tools/noether-v8-web/server.mjs
```

Open `http://localhost:8080` (or set `PORT=9090` / `HOST=127.0.0.1`).

## Features

- **Single-compile fan-out:** `noether.wasm` is compiled once and instantiated in every V8 isolate via `WebAssembly.Module`.
- **Dynamic isolate lifecycle:** `spawn(n)`, `+1` (`spawnOne()`), per-isolate `Kill` (`terminateOne(id)`), and `Terminate All` (`terminateAll()`).
- **Fair work-stealing Mega Swarm:** `allBooted` barrier + fair work-stealing prevents fast isolates from starving booting peers.
- **Monitor modes:** Ping all isolates via **Separate (`N`)** or **Combined (`1`)** monitor topology.
- **Real repository fixtures:** `/api/fixtures` serves `quartic_auto.cert.json`, `ramsey_r33` (`CNF` + `DRAT`), `15_v7_multi_domain_discovery.ncore`, and `discoveries/vade_v7/out/ledger.jsonl`.
- **Interactive tamper test:** Edit `lower_bound` in one click and verify real Wasm rejection & quarantine.
- **Calm Mode:** Toggle reduced motion, muted contrast, and wider spacing.

## Cloud Run Deployment

Because `server.mjs` uses zero external dependencies and honors `PORT` (`8080` default) on `0.0.0.0`, it runs directly in any Node 22 container that includes `tools/noether-symbiote/wasm/{noether.wasm,wasm_exec.js}` and the repo fixtures. The server also sends `Cross-Origin-Opener-Policy: same-origin` and `Cross-Origin-Embedder-Policy: require-corp` headers.

## Security & V8 Sandbox Threat Model

Per Chromium's V8 Sandbox design (`src/sandbox/README.md`), the V8 Sandbox provides **write-only** isolation inside the 64-bit V8 address space (protecting trusted host memory outside the sandbox from corruption via V8 bugs). It does **not** prevent side-channel **reads** (such as Spectre) from within the same OS process. Never place server-side secrets, API keys, or private credentials in the same process as untrusted V8 isolate code.

## Automated Tests

```bash
node --test tools/noether-v8-web/tests/v8_engine.test.mjs
```
