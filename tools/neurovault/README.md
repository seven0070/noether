# NeuroVault — Noether's Brain

Clean-room, local-first Second Brain + interactive **3D Anatomical Brain Visualizer** wired directly into **Noether**.

- **Desktop shell:** Tauri v2 (`src-tauri/tauri.conf.json`, `--features tauri-app`) + headless `neurovault-daemon` binary for Linux/CI/MCP.
- **Storage:** Plain Obsidian-compatible Markdown files (`entries/`, `living/`) + local SQLite FTS5 ledger with strict owner-only Unix permissions (`0700`/`0600`).
- **Tamper-evident hash chain:** Every entry stores UUIDv7, RFC 3339 timestamp, strict `speaker_role` (`human | assistant | third_party`), `parent_version_id`, `prev_hash`, and canonical SHA-256 `entry_hash` (`verify_chain()` catches edits & role spoofing).
- **Noether integration:** Imports `ledger.jsonl` & `.ncore` directly into the 8 anatomical brain lobes and translates any entry between **Noether-Core (`.ncore`)**, **Plain English**, **LaTeX**, and **Lean 4**.
- **MCP Memory Server:** 9 tools (`search_memory`, `get_entry`, `get_neighbors`, `add_memory_note`, `list_living_files`, `read_living_file`, `translate_noether`, `focus_now`, `get_cognitive_gate`) over stdio & localhost SSE behind a single master switch.
- **Caudal Temporal Attention + Mandatory AuDHD & HSP Gate:** Every entry entering the brain and every recall leaving it passes through `src-tauri/src/neuro_gate.rs` (ADHD novelty salience & working-memory chunking, Autism monotropism context-switch bridges & ambiguity/rule extraction, HSP sensory load cap & Calm Mode) feeding `src-tauri/src/attention.rs` (exponential half-life temporal attention scoring inspired by Caudal).
- **Privacy Gate & AI Modes:** Default `No AI` (0 tokens), optional local Ollama/LM Studio, or BYOK Cloud with local PII redaction diff preview, explicit approval token, and daily/monthly token spend caps.
- **OpenTimestamps:** Optional 32-byte Merkle root stamping (zero note text leaves your machine).
- **Chrome Extension (MV3):** `extension/` captures ChatGPT, Claude, Gemini, and Grok chats only when toggled ON, authenticated with `.neurovault/bridge.token` over `127.0.0.1`.

## Open Attributions
- **Caudal** (Apache 2.0): <https://github.com/caudal-labs/caudal> (temporal relevance attention model).
- **Z-Anatomy** (CC BY-SA 4.0): <https://www.z-anatomy.com/>
- **BodyParts3D** (CC BY-SA 2.1 JP / CC BY-SA 4.0): <https://lifesciencedb.jp/bp3d/>

Re-generate `src/assets/brain_20k.bin` (20,000 × 8 bytes = 160,000 bytes) from local Z-Anatomy / BodyParts3D `.obj` meshes:
```sh
python3 scripts/brain-mesh/sample_brain.py --input-dir /path/to/brain_objs
```

## Quick Start & Tests
```sh
# Rust core + MCP integration tests
cd src-tauri && cargo test

# Frontend tests (Vitest) + production build (Vite + Three.js)
npm install && npm test && npm run build

# Run local daemon (stdio MCP or localhost HTTP/SSE bridge)
cd src-tauri && cargo run --bin neurovault-daemon -- --vault ./my_vault --port 17890
```
