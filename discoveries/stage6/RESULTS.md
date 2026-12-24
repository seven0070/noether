# Noether Stage 6 — First Complete Exact Infinite Theorem in Pure-Kernel Lean 4 + Live CI

**Date:** 2026-12-24  
**Tools:** `noether` (`feat/v6-infinite-theorem-and-ci`), `kissat 4.0.5`, `bin/noether-verify` (299-LOC `internal/drat`), `drat-trim`, **Lean 4.37.1**.

---

## 1. The Infinite Theorem (Proved for ALL $c \ge 1$ at Once)

$$\forall c \in \mathbb{N},\quad c \ge 1 \;\Longrightarrow\; WR_3(x + y + c = z) = 13c + 22$$

That is, for **every integer $c \ge 1$** (infinitely many instances simultaneously):
1. **Infinite Lower Bound (`NoetherInfinite.wr3_shifted_schur_lower`):** There exists a 3-coloring of $\{1, \dots, 13c + 21\}$ with **zero** monochromatic pairwise-distinct solutions to $x + y + c = z$.
2. **Infinite Upper Bound (`NoetherInfinite.wr3_shifted_schur_upper`):** **Every** 3-coloring of $\{1, \dots, 13c + 22\}$ **must** contain a monochromatic pairwise-distinct solution to $x + y + c = z$.

*(Boundary note: The formula does not apply to $c = 0$, where the classical weak Schur number is $WS(3) = 23$ and the forcing threshold is $24$, matching `discoveries/VALIDATION.md`.)*

---

## 2. Honest Literature Attribution

- **Published theorem:** Boza, Marín, Revuelta, and Sanz proved analytically that the 3-color weak Rado number for $x + y + c = z$ ($x \neq y$, which automatically implies $z \neq x, y$ for $c \ge 0$) equals $13c + 22$ for every $c > 0$:
  - *Electronic Notes in Discrete Mathematics* 54 (2016), 241–245. DOI: `10.1016/j.endm.2016.09.042`
  - *Experimental Mathematics* 28 (2019), no. 2, 194–208. DOI: `10.1080/10586458.2017.1382403`
- **Ordinary (non-distinct) comparison:** Schaal (1995) proved the ordinary 3-color Rado number $R_3(x + y + c = z) = 13c + 14$ for $c \ge 0$.
- **What Stage 6 contributes:** Earlier stages (`discoveries/RESULTS.md`, `discoveries/stage5/RESULTS.md`) could only verify individual finite values ($c = 1 \dots 15, 20$) one by one. In Stage 6, Noether transitions from **finite tables to a complete machine-verified infinite theorem**: extracting a minimal 46-point universal symbolic UNSAT core valid for all $c \ge 1$ and compiling a direct, standalone pure-kernel Lean 4 proof covering all infinitely many $c \ge 1$ in a single theorem.

---

## 3. How the Proof Works

### Lower Bound (7-Interval Palindromic 3-Coloring)
For every $c \in \mathbb{N}$, define `ws3Color c : Nat → Fin 3` on $\{1, \dots, 13c + 21\}$:
- **Color 0:** $[1,\, c+2] \cup [3c+7,\, 4c+7] \cup [9c+17,\, 10c+17] \cup [12c+21,\, 13c+21]$
- **Color 1:** $[c+3,\, 3c+6] \cup [10c+18,\, 12c+20]$
- **Color 2:** $[4c+8,\, 9c+16]$

Lean 4 checks all interval combinations symbolically via `omega` for arbitrary $c : \mathbb{N}$.

### Upper Bound (Minimal 46-Point Universal Symbolic Affine Core)
1. Change coordinates to $u(c) = x(c) + c = a c + b$, so $x(c) = (a - 1) c + b$ and $x + y + c = z \iff u_x + u_y = u_z$ (pure additive linearity in $(a, b)$!).
2. Keep only triples $(p_1, p_2, p_3)$ with $p_1 + p_2 = p_3$ whose coordinates stay inside $[1, 13c + 22]$ and stay pairwise distinct for **every** $c \ge 1$ (proved symbolically via `ptInBounds_sound` and `distinctAlways_sound`).
3. Kissat + `drat-trim` core extraction + greedy point minimization reduced the 321-point symbolic grid to a **minimal universal UNSAT core of 46 affine points and 251 additive triples** valid for every $c \ge 1$.
4. With WLOG color-permutation symmetry breaking (`col'(1) = 0`, `col'(2) ≠ 2`, proved in `exists_wlog_perm`), a backward-pruned 3-coloring refutation tree (1,197 leaves, 1,175 splits, 23,022 kept deductions, factored into 46 sub-theorems) compiles to direct pure-kernel Lean 4 proof terms (no reflection interpreter, no `native_decide`, no `sorry`, no external Lean dependencies).

---

## 4. Independent Verification Evidence

| Artifact | Checker(s) | Result | Axioms / Details |
|---|---|---|---|
| `lean/WR3_ShiftedSchur_13c22.lean` | **Lean 4.37.1** (pure kernel) | **PASS** (0 errors, 0 warnings, ~59s) | `[propext, Classical.choice, Quot.sound]` — **zero `sorry`, zero `native_decide`** |
| `proofs/wr3_shifted_schur_universal46.cnf` + `.drat` (symmetry-free) | `bin/noether-verify` + `drat-trim` | **`VALID`** + **`s VERIFIED`** | 138 vars, 937 clauses, 18,007 RUP, 0 RAT (`0.96s` / `0.80s`) |
| `proofs/wr3_shifted_schur_universal46_wlog.cnf` + `.drat` (WLOG) | `bin/noether-verify` + `drat-trim` | **`VALID`** + **`s VERIFIED`** | 138 vars, 939 clauses, 3,661 RUP, 0 RAT (`0.08s` / `0.68s`) |

---

## 5. Live Public CI (`.github/workflows/verify.yml`)

Every push and pull request to `main` now runs two parallel GitHub Actions jobs:
1. **`test`:** Zero external Go dependency check (`make check-deps`), full build, unit tests, TCB purity/LOC gates (`TestDRATTCBBoundAndStdlibOnly`, `TestNoetherVerifyImportPurity`), discovery rechecks, autonomous proof verification, outsider recheck, research loop, and Qwen baseline fixture gate.
2. **`drat-lean-and-climb`:** Builds `bin/noether-verify` and upstream `drat-trim`, installs **Lean 4.37.1**, runs `./scripts/verify_stage5_stage6.sh` (cross-checking all 13 Stage 5 + Stage 6 DRAT proofs, rejecting any `sorry`/`native_decide`, kernel-verifying all 14 `.lean` files across `autonomous`, `stage5`, and `stage6`, and auditing the exact kernel axioms of `NoetherInfinite.wr3_shifted_schur_exact`), and runs `cargo test` on the zero-dependency safe-Rust sandbox VM (`tools/noether-climb`).
