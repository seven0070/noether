# abstra-strat

A modular, open-source system that combines **creative abstraction** (discovering and compressing reusable lambda primitives via [Stitch](https://github.com/mlb2251/stitch)) and **strategic judgment** (sandboxed deterministic verification + adversarial lookahead via [OpenSpiel](https://github.com/google-deepmind/open_spiel) or built-in Nim minimax) inside a **compounding evolutionary loop** ([OpenEvolve](https://github.com/algorithmicsuperintelligence/openevolve) / [ShinkaEvolve](https://github.com/SakanaAI/shinkaevolve) adapters + zero-key local proposer) with a **DGM-style self-modification gate**.

Every generation reuses what previous generations learned, and no abstraction or self-modification is committed unless it passes the immutable evaluator and held-out checks.

## Architecture

| Module | Role | Real Integration + Zero-Key Fallback |
| :--- | :--- | :--- |
| [`src/proposer.py`](src/proposer.py) | Proposes & mutates candidate DSL programs + strategic weights | `OpenEvolveAdapter` / `ShinkaEvolveAdapter` + `LocalEvolutionaryProposer` |
| [`src/evaluator.py`](src/evaluator.py) | **IMMUTABLE** isolated subprocess (`python -I`, mem/CPU/timeout limits) | Deterministic verifier + `OpenSpielStrategicEvaluator` (`pyspiel`) / Nim minimax |
| [`src/abstractor.py`](src/abstractor.py) | Extracts & deduplicates reusable `(lam ...)` abstractions + LILO labels | Real Rust **`stitch-core`** (`stitch_core.compress`) + S-expression fallback |
| [`src/library.py`](src/library.py) | Versioned SHA-256 JSON primitive store (`fn_0`, `fn_1`, ...) | Strictly rejects duplicates and held-out regressions |
| [`src/loop.py`](src/loop.py) | 6-step compounding cycle persisted to `runs/history.jsonl` | Zero-key CLI: `python -m src.loop --generations 3` |
| [`src/self_modify.py`](src/self_modify.py) | Sandboxed DGM-style patch gate (ONLY `proposer.py` / `abstractor.py`) | Blocks `evaluator.py`, `tasks/*`, `tests/*`; auto-rolls back on regression |
| [`tasks/`](tasks/) | Functional Stitch-compatible DSL, 12 tasks (8 train / 4 held-out), Nim game | Ready out of the box |

## Quick Start (Zero API Keys Required)

```bash
python3 -m venv .venv
source .venv/bin/activate
pip install -e ".[dev,stitch]"   # installs pytest + real Rust stitch-core

# Run the full pytest suite
pytest

# Run a 3-generation compounding loop
python -m src.loop --generations 3
```

Telemetry is appended per generation to `runs/history.jsonl`, and accepted abstractions are persisted to `runs/library.json`.

## Swapping in Real LLM Keys / OpenSpiel / OpenEvolve / ShinkaEvolve

```bash
# 1. Real OpenSpiel adversarial evaluation
pip install open_spiel
python -m src.loop --generations 3 --strategic openspiel

# 2. Real LLM-driven evolution via OpenEvolve or ShinkaEvolve
pip install openevolve   # or: pip install shinka
export OPENAI_API_KEY="sk-..."
python -m src.loop --generations 3 --proposer openevolve   # or: --proposer shinka

# 3. Force pure-Python fallback abstractor (without Rust stitch-core)
python -m src.loop --generations 3 --abstractor fallback
```

## Hard Safety Invariants
1. **Immutable evaluator & held-out fixtures:** `src/self_modify.py` enforces an explicit allowlist (`src/proposer.py`, `src/abstractor.py`) and checks SHA-256 digests of `src/evaluator.py`, `tasks/dataset.json`, `tasks/dsl.py`, and `tasks/strategic_game.py` before and after every patch.
2. **Sandboxed execution:** every candidate runs inside `python -I` locked to a temporary directory with stripped environment variables, `RLIMIT_CPU`, `RLIMIT_AS`, and wall-clock timeouts.
3. **Held-out gating:** `PrimitiveLibrary` rejects any abstraction that degrades held-out accuracy or adds no compression gain.

## Integrated with Noether (`src/noether_bridge.py`)
`tools/abstra-strat/` is wired directly into Noether's frozen TCB (`bin/noether-verify`), Mutant Super-Linux (`bin/noether-mutant`), and `N×N` V8 Mega Swarm (`tools/noether-symbiote/megaswarm/cli.mjs`):

```bash
# From the root of seven0070/noether:
make build && make wasm
CGO_ENABLED=0 go build -o bin/noether-mutant ./cmd/noether-mutant

cd tools/abstra-strat
python -c 'from src.noether_bridge import run_noether_compounding_cycle; import json; print(json.dumps(run_noether_compounding_cycle("runs/noether_wired"), indent=2))'
```

`src/noether_bridge.py` is listed in `IMMUTABLE_FILES` inside `src/self_modify.py`, so self-modification can never weaken the Noether verification bridge.
