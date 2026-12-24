# Noether One-Way Voice Bridge for NVIDIA PersonaPlex

> **Architectural Rule:** This adapter lives strictly **outside** Noether's zero-dependency Go core (`bin/noether` and `bin/noether-verify` never import Python or PyTorch).

## How It Works ("Code Speaks")

1. Start Noether's Black Widow MCP Server + Narration Stream:
   ```bash
   ./bin/noether mcp serve --addr=127.0.0.1:8765 --workspace=discoveries/vade_v3/out --persona=referee
   ```
2. **Zero-GPU option (instant):** Open `http://127.0.0.1:8765/` in any browser and click **Enable Voice** — Noether speaks every proof, counterexample, and Lean 4 lift live using the browser's built-in Web Speech API.
3. **Custom NVIDIA PersonaPlex voice option (GPU / Colab):**
   Install [`NVIDIA/personaplex`](https://github.com/NVIDIA/personaplex) (`pip install moshi/.` + `export HF_TOKEN=...`), then connect the bridge to Noether's one-way SSE stream:
   ```bash
   python3 tools/voice-personaplex/bridge.py \
     --url http://127.0.0.1:8765/events/narrate \
     --voice-prompt NATF2.pt \
     --persona referee \
     --input-wav silence_5s.wav \
     --out-dir ./noether_voice_out
   ```
   Use `--dry-run` to inspect live spoken events without a GPU.
