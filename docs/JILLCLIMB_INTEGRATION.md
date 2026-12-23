# Noether × `openai/jillclimb` / `willclimb` Integration

This design and starter crate (`tools/noether-climb/`) adapts the core safety and
snapshot invariants of [`openai/jillclimb`](https://github.com/openai/jillclimb)
(and its WebAssembly sibling `willclimb`) specifically for **Noether**.

## Why `jillclimb` Fits Noether

| `jillclimb` / `willclimb` property | How Noether uses it |
|---|---|
| `#![forbid(unsafe_code)]`, `#![no_std]`, zero deps | Matches Noether's minimal TCB & zero-dependency discipline |
| Host-controlled I/O, clocks, randomness, storage | Hardened deterministic sandbox for AI-generated programs (`verify-ai`) |
| Separate execution fuel & live memory budgets | Prevents infinite loops / OOM without relying only on OS `RLIMIT_CPU` |
| Pausable / resumable execution | Pause long math/search runs cleanly, inspect progress, grant more fuel |
| Versioned snapshots preserving spent fuel | Checkpoint long Rado/Collatz/SAT searches and resume across machines |

## What Is Built Here (`tools/noether-climb/`)

`noether-climb` is a standalone, zero-dependency Rust crate (`cargo test`) that
implements the exact contract above for deterministic math/search kernels:
- **`#![forbid(unsafe_code)]`** and **`#![no_std]`** (`alloc` only)
- Separate `Budgets { fuel_limit, max_stack, max_locals, max_emits, max_memory_bytes }`
- Exact pause/resume via `StepOutcome::PausedFuel { fuel_spent }`
- Checksummed versioned binary snapshots (`NCLIMB01` v1) rejecting bit-flips and
  corrupted payloads cleanly without panics
- Deterministic traps (`DivisionByZero`, `StackOverflow`, `IntegerOverflow`, etc.)

## Next Steps to Pair With Upstream `willclimb`

1. Wire Noether's WASM codegen (from `level-1-fast-verify-ledger`) to run untrusted
   compiled `.noe` / AI-generated modules inside `willclimb` via Bazel (`MODULE.bazel`).
2. Keep the North Star invariant intact: **anything executed inside `noether-climb`
   or `willclimb` remains untrusted** until `bin/noether-verify` independently checks
   its emitted `.cert.json` or `.drat` receipt.
3. Add a browser playground mirroring `jillclimb`'s web demo so mathematicians can
   paste `.noe` code or proof receipts and verify them client-side.
