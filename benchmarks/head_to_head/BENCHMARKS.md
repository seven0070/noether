# Noether v5.1 — Head-to-Head Benchmarks

> **Honest Methodology:** Every number below was measured live on real committed proof artifacts from `discoveries/` using `./benchmarks/head_to_head/run.sh`. This compares **end-to-end CLI implementations** (including process startup and mandatory proof checking), not languages in the abstract.

## Environment

| Component | Value |
|---|---|
| Timestamp (UTC) | `2026-12-24T06:30:44Z` |
| OS / Arch | `Linux-6.18.65-x86_64-with-glibc2.39` |
| CPU Cores | `4` |
| Go | `go1.27.5 linux/amd64` |
| External SAT Oracles | `kissat 4.0.5`, `cadical 3.1.1` |
| Independent DRAT Checker | `drat-trim` (C, `-O2`) |
| Python | `Python 3.12.16` (`sympy` not installed) |

Raw JSON: [`results.json`](results.json)

---

## Race 1 — DRAT Proof Checking (`noether-verify` frozen Go TCB vs `drat-trim` C)

Median wall-clock time across 3 runs (lower is better). Both checkers verified every proof independently (`ok=True`).

| Proof Artifact | DRAT Size | `noether-verify` (Go TCB) | `drat-trim` (C) | Faster |
|---|---:|---:|---:|---|
| `r3_x2y_even_core` | 18.3 KB | **11.69 ms** | 113.31 ms | **`noether-verify` (9.7×)** |
| `r3_x3y_shift3_core` | 95.9 KB | **46.10 ms** | 138.29 ms | **`noether-verify` (3.0×)** |
| `wr3_x2y_s4_n226` | 506.5 KB | 419.91 ms | **329.50 ms** | `drat-trim` (1.3×) |
| `wr3_x3y_s4_n490` | 719.8 KB | 1,102.18 ms | **419.35 ms** | `drat-trim` (2.6×) |
| `wr3_x2y_even_core_4mb` | 4,057.1 KB | 2,007.53 ms | **988.88 ms** | `drat-trim` (2.0×) |

---

## Race 2 — SAT Solving + Mandatory TCB DRAT Verification (`builtin` vs `kissat` vs `cadical`)

Median wall-clock time across 3 runs via `noether oracle solve --backend=<solver> --timeout=30` (includes solving **and** mandatory `internal/drat` verification; lower is better). Every winner returned `UNSAT` with `verified_by_tcb=true`.

| CNF Instance | CNF Size | `builtin` (Go CDCL v3) | `kissat 4.0.5` | `cadical 3.1.1` | Fastest (Portfolio Winner) |
|---|---:|---:|---:|---:|---|
| `wr3_x2y_s0_n58` | 36.4 KB | **67.8 ms** | 288.3 ms | 108.2 ms | **`builtin`** |
| `wr3_x2y_s2_n142` | 220.0 KB | 363.5 ms | 377.5 ms | **301.3 ms** | **`cadical`** |
| `wr3_x2y_s4_n226` | 563.0 KB | **372.6 ms** | 1,051.1 ms | 612.0 ms | **`builtin`** |

*Note:* `internal/oracle.RunSATPortfolio` races all three solvers concurrently and cancels losers as soon as the first result passes TCB verification, capturing the best solver on each problem automatically.

---

## Race 3 — Exact Algebra & $\mathbb{Q}$-SOS Certificate Verification (`noether-verify --cert`)

Median wall-clock time across 5 runs (standalone CLI process startup + JSON parse + exact rational multivariate polynomial verification).

| Certificate (`cert/v1`) | Status | `noether-verify --cert` | Python `json.load` *(parse only, NO math)* |
|---|---|---:|---:|
| `brahmagupta_fibonacci_identity` | `PROVED` | **4.82 ms** | 0.0545 ms |
| `freshman_dream_cube_false` | `REFUTED` | **5.56 ms** | 0.0540 ms |
| `sharp_quadratic_rational_sos` | `PROVED` | **5.65 ms** | 0.0596 ms |
| `bivariate_quartic_sos` | `PROVED` | **5.76 ms** | 0.0494 ms |

---

## Brutally Honest Tradeoffs

1. **Small/medium DRAT vs massive DRAT:** `noether-verify` uses a small, auditable forward RUP+RAT verifier (`internal/drat`, pure zero-dep Go). On cores under ~100 KB, it beats `drat-trim` by **3×–9.7×**; on massive 500 KB–4 MB proofs, `drat-trim`'s C backward-trimming engine is **1.3×–2.6× faster**. Noether therefore uses `noether-verify` as its frozen TCB and supports `drat-trim` cross-checking alongside it.
2. **Pure-Go `builtin` CDCL v3 vs `kissat`/`cadical`:** On these shifted Rado instances, `builtin` + in-process DRAT verification won 2 of 3 races because external solvers pay subprocess startup, disk I/O, and larger proof-checking overhead. On much harder industrial or high-`N` combinatorial CNFs, `kissat` and `cadical` are vastly stronger search engines — which is exactly why Noether races all three in `portfolio` mode rather than betting on one.
3. **What Race 3 does *not* measure:** `sympy` is not installed in this benchmark environment, so the Python column is explicitly a *parse-only floor* (`json.load`) performing zero algebraic verification.
4. **No single-binary bloat:** `noether` and `noether-verify` are static `CGO_ENABLED=0` Go binaries with zero external dependencies; `kissat`, `cadical`, `drat-trim`, and Lean 4 remain optional external tools.

---

## Reproduce

```bash
make build
./benchmarks/head_to_head/run.sh benchmarks/head_to_head/results.json
```
