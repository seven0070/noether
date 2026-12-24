# Noether Stage 5 — Frontier Discovery & Full-Speed Kissat Engine Results

**Date:** 2026-12-23 / 2026-12-24  
**Tools:** `noether` (`feat/v5-frontier-discovery`), `kissat 4.0.5`, `bin/noether-verify` (299-LOC `internal/drat`), `drat-trim`, **Lean 4.37.1**.

> **Honesty notice:** All exact values below are **certified computational results**
> whose upper bounds are verified by **both** `bin/noether-verify` and `drat-trim`,
> and whose lower-bound colorings are verified independently (and exported to pure-kernel
> Lean 4.37.1 for `x + 3y = kz`). Novelty against the full combinatorics literature
> remains **unconfirmed** pending review by independent mathematicians.

---

## 1. Full-Speed Kissat (`--allow-factor`) in `internal/oracle`

- Added `--allow-factor` to `noether oracle solve` while keeping `internal/drat` **untouched at 299 LOC**.
- When `kissat 4.0.5` enables Bounded Variable Addition (`--factor=true`) and emits fresh extension variables (`v > numVars`), Noether **only** accepts the UNSAT result if an independent external DRAT checker (`cake_lpr` or `drat-trim`) returns verified, and labels the outcome honestly as `extension-variable DRAT verified by <checker> (outside internal/drat)`.
- **Live check on `wr3_1_4_5_n55.cnf`:**
  - `--factor=false`: `7,507.2 ms` (`internal/drat` + `drat-trim` VERIFIED)
  - `--allow-factor`: **`6,615.5 ms`** (`-11.9%`, `drat-trim` `s VERIFIED`)

---

## 2. Campaign A — Testing the `13c + 22` Conjecture for $WR_3(x + y + c = z)$

Earlier data (`discoveries/RESULTS.md`) matched `13c + 22` for $c \in \{1..10\}$ (`35..152`). We extended exact certified testing to $c = 11, 12, 13, 14, 15, 20$:

| $c$ | Predicted `13c + 22` | Exact Certified $WR_3(x+y+c=z)$ | Match? | `kissat` (ms) | DRAT Size | `drat-trim` | `noether-verify` |
|---:|---:|---:|:---:|---:|---:|:---:|:---:|
| 11 | 165 | **165** | ✓ | 487.6 | 1.52 MB | `s VERIFIED` | `VALID` |
| 12 | 178 | **178** | ✓ | 586.5 | 1.82 MB | `s VERIFIED` | `VALID` |
| 13 | 191 | **191** | ✓ | 586.5 | 1.58 MB | `s VERIFIED` | `VALID` |
| 14 | 204 | **204** | ✓ | 611.2 | 1.94 MB | `s VERIFIED` | `VALID` |
| 15 | 217 | **217** | ✓ | 692.6 | 2.05 MB | `s VERIFIED` | `VALID` |
| 20 | 282 | **282** | ✓ | 1,347.6 | 3.84 MB | `s VERIFIED` | `VALID` |

**Result:** **6/6 exact matches!** Across $c \in \{1..15, 20\}$, all **16** certified values equal `13c + 22` (note: fails at $c = 0$, where $WR_3(x+y=z) = 24$). This remains an **unproved empirical conjecture** — a strong candidate for an analytic proof!

---

## 3. Campaign B — New Family: 3-Color Distinct $R(x + 3y = kz, 3; \text{distinct})$

| $k$ | Exact Value | Status | Clauses (UNSAT) | DRAT Size | `drat-trim` | `noether-verify` | Lean 4.37.1 (`by decide`) |
|---:|---:|:---:|---:|---:|:---:|:---:|:---:|
| 1 | **118** | Exact | 7,171 | 500.9 KB | `s VERIFIED` | `VALID` | `lean/x3y_k1_n117.lean` |
| 2 | **81** | Exact | 4,983 | 463.1 KB | `s VERIFIED` | `VALID` | `lean/x3y_k2_n80.lean` |
| 3 | **30** | Exact | 789 | 62.1 KB | `s VERIFIED` | `VALID` | `lean/x3y_k3_n29.lean` |
| 4 | **54** | Exact | 2,244 | 1.47 MB | `s VERIFIED` | `VALID` | `lean/x3y_k4_n53.lean` |
| 5 | **111** | Exact | 7,494 | 2.54 MB | `s VERIFIED` | `VALID` | `lean/x3y_k5_n110.lean` |
| 6 | ≥ 137 | Bounded | — | — | — | — | (upper bound open in 15s cap) |

*(Note: By Chang–De Loera–Wesley Lemma 3.1(ii), $1 + 3 \le \sqrt{1 \cdot k} \implies$ all $k \ge 16$ are $\infty$.)*
