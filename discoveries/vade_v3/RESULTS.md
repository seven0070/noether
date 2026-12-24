# VADE Phase 3 Results — CPS LRAT-to-Lean4 Compiler, Multi-Solver Portfolio, & Multi-Domain Algebra/SOS

> **Honest Scientific Attribution:** `WR_3(x + 2y + 2c = z) = 42c + 58` (for all $c \ge 0$, distinct variables $x, y, z$) is labeled **`candidate-novel-unconfirmed`**. It was not found in Chang–De Loera–Wesley (2022), Towell (2026), Sario (2026), or OEIS, but novelty is never claimed until independently confirmed by domain experts.

## What Phase 3 Unlocked

1. **Zero-Overhead Constructive CPS LRAT-to-Lean4 Compiler (`internal/vade/lrat_lifter.go`)**
   - Breaks the 64-point / 256-triple direct DPLL ceiling from VADE v0.1 (`direct_dpll`) by compiling `drat-trim` pure-RUP LRAT refutations directly into constructive continuation-passing-style (CPS) Lean 4 lambda terms.
   - Uses a compact 7-field `CoreEnv` structure, `QTree 5` (up to 1,024 triples, arbitrary point count), 1-line hoisted `o<cid>` original-clause lemmas (reducing `tripleTree.get5` once per used clause instead of ~173,000 times), and dead-unit / unused-parameter pruning for zero warnings.
   - **Autonomously promoted the previously `BOUNDED` open distinct family `WR_3(x + 2y + 2c = z) = 42c + 58` (79 affine points / 679 triples / 8,640 CPS LRAT lemmas) to a complete, standalone, pure-kernel Lean 4.37.1 infinite theorem** — with zero hand-written Lean!

2. **Multi-Solver SAT Portfolio Racer (`internal/oracle/portfolio.go`)**
   - Concurrently races `kissat`, `cadical`, and Noether's pure-Go `builtin` CDCL v3 solver.
   - The **first** solver whose result passes Noether's frozen TCB (`internal/drat` + optional `drat-trim` cross-check) wins and cancels the losers.
   - In the live campaign below, **all three** solvers (`builtin`, `kissat`, and `cadical`) won individual instances while maintaining 100% TCB + `drat-trim` verification.

3. **Multi-Domain Algebraic & Exact $\mathbb{Q}$-SOS Verification (`internal/vade/algebra.go`)**
   - Extends VADE beyond combinatorics/SAT into exact multivariate polynomial identities (`RulePolyEq`, including automatic counterexample discovery for false claims) and exact rational Sum-of-Squares lower bounds (`RuleSOS`).
   - Emits `cert/v1` `.cert.json` files verified directly by Noether's frozen `internal/kernel` (and standalone `bin/noether-verify --cert`) and audited inside the same SHA-256 `ledger.jsonl`.

---

## Live Unsupervised Campaign Summary (`discoveries/vade_v3/campaign.json`)

Executed with a single command:

```bash
./bin/noether vade run --campaign=discoveries/vade_v3/campaign.json --out=discoveries/vade_v3/out
```

### 1. Combinatorial Portfolio Discovery + Automated CPS LRAT Infinite Proof

| Family | Equation | Shift $c$ | Exact Value | SAT Winner | UNSAT Winner | TCB + `drat-trim` |
|---|---|---:|---:|---|---|---|
| `wr3_x_plus_2y_even_shift` | $x + 2y + 2c = z$ (3 colors, distinct) | 0 | **58** | `portfolio:builtin` | `portfolio:builtin` | PASS |
| `wr3_x_plus_2y_even_shift` | $x + 2y + 2c = z$ (3 colors, distinct) | 1 | **100** | `portfolio:builtin` | `portfolio:builtin` | PASS |
| `wr3_x_plus_2y_even_shift` | $x + 2y + 2c = z$ (3 colors, distinct) | 2 | **142** | `portfolio:builtin` | `portfolio:kissat` | PASS |
| `wr3_x_plus_2y_even_shift` | $x + 2y + 2c = z$ (3 colors, distinct) | 3 | **184** | `portfolio:cadical` | `portfolio:builtin` | PASS |
| `wr3_x_plus_2y_even_shift` | $x + 2y + 2c = z$ (3 colors, distinct) | 4 | **226** | `portfolio:cadical` | `portfolio:builtin` | PASS |

- **Seeded false conjecture refuted:** `42c + 43` (ordinary formula applied to distinct case) automatically refuted at `c = 2` (`127 ≠ 142`) and logged in `memory.json` + `ledger.jsonl`.
- **Automated infinite theorem proved in pure-kernel Lean 4.37.1:**
  - Theorem: $\forall c \ge 0,\; WR_3(x + 2y + 2c = z) = 42c + 58$
  - File: `out/wr3_x_plus_2y_even_shift/infinite_lift/wr3_x_plus_2y_even_shift_exact.lean`
  - Universal symbolic core: **79 affine points, 679 triples, 8,640 CPS LRAT lemmas**
  - Universal DRAT core: double-verified by frozen `internal/drat` + `drat-trim`
  - Exact Lean 4 kernel axioms:
    ```
    'NoetherVADE.wr3_x_plus_2y_even_shift_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
    ```
  - Combined with the odd-shift $\infty$ proof in `discoveries/vade_v1/lean/WR3_x_plus_2y_shift_bounds.lean`, the entire 3-color distinct shifted family $x + 2y + s = z$ is now completely classified for all $s \ge 0$ in pure-kernel Lean 4!

### 2. Multi-Domain Exact Algebra & $\mathbb{Q}$-SOS Certificates (`out/algebra/`)

| Task | Statement | Status | Evidence / Kernel Rule |
|---|---|---|---|
| `brahmagupta_fibonacci_identity` | $(a^2+b^2)(c^2+d^2) = (ac-bd)^2 + (ad+bc)^2$ | **PROVED** | `RulePolyEq` (`brahmagupta_fibonacci_identity.cert.json`) |
| `freshman_dream_cube_false` | $(x+y)^3 = x^3 + y^3$ | **REFUTED** | `RulePolyEq` counterexample `x=1, y=1` (`freshman_dream_cube_false.cert.json`) |
| `sharp_quadratic_rational_sos` | $x^2 + xy + y^2 - x - y + 1 \ge \frac{2}{3}$ | **PROVED** | `RuleSOS` (2 exact $\mathbb{Q}$ squares: $\frac{1}{4}(2x+y-1)^2 + \frac{1}{12}(3y-1)^2$) |
| `bivariate_quartic_sos` | $2x^4 + 2y^4 + x^2y^2 - 4x^2y - 4xy^2 + 4x^2 + 4y^2 - 4xy + 3 \ge 3$ | **PROVED** | `RuleSOS` (4 exact squares) |
| `hallucinated_sos_bound_rejected` | $x^2 + xy + y^2 - x - y + 1 \ge 1$ (invalid SOS) | **UNKNOWN** | Rejected by frozen `internal/kernel` (`E_CERT_INVALID`) |

---

## Independent Verification

Re-verify the entire SHA-256 hash chain, every artifact digest, all 6 DRAT proofs (`internal/drat` + `drat-trim`), all 4 `.cert.json` kernel certificates, and the pure-kernel Lean 4.37.1 infinite theorem with one command:

```bash
./bin/noether vade audit \
  --ledger=discoveries/vade_v3/out/ledger.jsonl \
  --check-drat=true --cross-check=true --check-lean=true
```
