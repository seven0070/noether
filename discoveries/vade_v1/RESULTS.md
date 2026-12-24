# Noether VADE v0.1 — Verified Autonomous Discovery Engine Results

**Date:** 2026-12-24  
**Command:** `noether vade run --campaign=discoveries/vade_v1/campaign.json --out=discoveries/vade_v1/out`  
**Audit:** `noether vade audit --ledger=discoveries/vade_v1/out/ledger.jsonl --check-drat=true --cross-check=true --check-lean=true`  
**Tools:** Pure Go `internal/vade` (zero external Go deps), `kissat 4.0.5`, frozen TCB `internal/drat` (299 LOC), `drat-trim`, **Lean 4.37.1**.

> **Honesty notice:** Every exact finite value, counterexample, universal UNSAT core, and infinite Lean 4 theorem below is independently verified by Noether's frozen TCB (`internal/drat`), `drat-trim`, and/or pure-kernel Lean 4.37.1 (zero `sorry`, zero `native_decide`, axioms strictly `[propext, Classical.choice, Quot.sound]`). Items labeled `candidate-novel-unconfirmed` were not found in our literature search, but novelty remains **unconfirmed** pending review by independent combinatorics researchers.

---

## 1. Autonomous Pure-Kernel Infinite Theorems Produced by `noether vade` (Zero Hand-Written Lean)

| Family | Equation | Proved Infinite Theorem | Universal Core | Lean 4.37.1 Artifact | Kernel Axioms | Literature Status |
|---|---|---|---|---|---|---|
| `r3_shifted_schur_ord` | $x + y + c = z$ (3 colors, ordinary) | **$\forall c \ge 0,\; R_3(x + y + c = z) = 13c + 14$** | **14 pts / 49 triples** | [`r3_shifted_schur_ord_exact.lean`](out/r3_shifted_schur_ord/infinite_lift/r3_shifted_schur_ord_exact.lean) | `[propext, Classical.choice, Quot.sound]` (~6.9s) | `published-formalized` (Schaal, 1995) |
| `r3_x_plus_2y_even_ord` | $x + 2y + 2c = z$ (3 colors, ordinary) | **$\forall c \ge 0,\; R_3(x + 2y + 2c = z) = 42c + 43$** *(and $\infty$ for all odd shifts $2c+1$ by parity mod 2)* | **27 pts / 165 triples** | [`r3_x_plus_2y_even_ord_exact.lean`](out/r3_x_plus_2y_even_ord/infinite_lift/r3_x_plus_2y_even_ord_exact.lean) | `[propext, Classical.choice, Quot.sound]` (~14.2s) | `candidate-novel-unconfirmed` |

### How VADE Proved Both Automatically
1. Solved finite shifts $c = 0, 1, 2, 3, 4$ via `kissat` + mandatory `internal/drat` & `drat-trim` verification.
2. Refuted a seeded false conjecture (`13c + 22` for ordinary `r3_shifted_schur_ord`) at $c = 0$ (`actual = 14 != 22`), recording the concrete counterexample in [`out/memory.json`](out/memory.json) and [`out/ledger.jsonl`](out/ledger.jsonl).
3. Mined exact linear laws (`13c + 14` and `42c + 43` for $c \ge 0$).
4. Synthesized canonical 7-interval affine lower-bound colorings via sticky-greedy block extraction.
5. Extracted minimal universal symbolic affine UNSAT cores valid for **all** $c \ge 0$ (`core_universal.cnf` + double-verified `core_universal.drat`).
6. Built backward-pruned 3-coloring refutation trees and emitted direct, warning-free, pure-kernel Lean 4.37.1 proofs — verified automatically with zero `sorry` and zero `native_decide`.

---

## 2. Open Shifted Distinct Family: $WR_3(x + 2y + s = z)$ (`candidate-novel-unconfirmed`)

VADE scanned the 3-color pairwise-distinct shifted family $x + 2y + s = z$ and discovered a clean parity dichotomy:

$$WR_3(x + 2y + s = z) = \begin{cases} \infty & \text{if } s = 2m + 1 \text{ is odd} \\ 42m + 58 \text{ (= } 21s + 58\text{)} & \text{if } s = 2m \ge 0 \text{ is even} \end{cases}$$

### Verification Status (Strict Separation of Proof Engines)
- **All odd shifts ($s = 2m + 1 \implies \infty$):** Proved for **every** $m, N \in \mathbb{N}$ in pure-kernel **Lean 4.37.1** (`NoetherVADE.wr3_x2y_odd_infinite` in [`lean/WR3_x_plus_2y_shift_bounds.lean`](lean/WR3_x_plus_2y_shift_bounds.lean)) via parity mod 2.
- **Even-shift infinite lower bound ($\forall m \ge 0,\; WR_3(x + 2y + 2m = z) \ge 42m + 58$):** Proved for **every** $m \in \mathbb{N}$ in pure-kernel **Lean 4.37.1** (`NoetherVADE.wr3_x2y_even_lower` in [`lean/WR3_x_plus_2y_shift_bounds.lean`](lean/WR3_x_plus_2y_shift_bounds.lean)) via the 7-interval coloring mined by VADE:
  - Color 0: $[1, 2m+3] \cup [8m+13, 10m+14] \cup [32m+46, 34m+47] \cup [40m+56, 42m+57]$
  - Color 1: $[2m+4, 8m+12] \cup [34m+48, 40m+55]$
  - Color 2: $[10m+15, 32m+45]$
- **Finite exact values ($m = 0, 1, 2, 3, 4 \implies 58, 100, 142, 184, 226$):** All 5/5 double-verified (SAT coloring + UNSAT DRAT in `internal/drat` + `drat-trim`) and hash-chained in [`out/ledger.jsonl`](out/ledger.jsonl).
- **Universal symbolic upper bound ($\forall m \ge 0,\; WR_3(x + 2y + 2m = z) \le 42m + 58$):** VADE extracted a **79-point / 679-triple universal symbolic UNSAT core** ([`core_universal.cnf`](out/wr3_x_plus_2y_even_shift/infinite_lift/core_universal.cnf) + [`core_universal.drat`](out/wr3_x_plus_2y_even_shift/infinite_lift/core_universal.drat)) double-verified by `internal/drat` and `drat-trim` (`s VERIFIED`, 0 RAT lemmas). Lifting cores > 64 points directly into Lean 4 via an LRAT-in-Lean4 proof replayer is scheduled for VADE Phase 3 (so the ledger keeps `wr3_x_plus_2y_even_shift` honestly labeled `BOUNDED` at the Lean-only level until LRAT replay lands).

---

## 3. Tamper-Evident Ledger & Independent Replay

Anyone can independently audit the entire VADE v0.1 run (SHA-256 hash chain, every artifact digest, every DRAT proof in `internal/drat` + `drat-trim`, and every pure-kernel Lean 4 theorem):

```bash
make build
./bin/noether vade status --ledger=discoveries/vade_v1/out/ledger.jsonl
./bin/noether vade audit --ledger=discoveries/vade_v1/out/ledger.jsonl --check-drat=true --cross-check=true --check-lean=true
```
