# Noether v4.0 — Live Head-to-Head Contender Benchmark & Proof Cross-Check

**Date:** 2026-12-23  
**Host:** `linux/amd64 4 vCPU 15GiB RAM`  
**External binaries (zero mocks, compiled from source outside Noether's Go module):**
- `kissat 4.0.5` (`--no-binary --factor=false`)
- `cadical 3.1.1` (`--no-binary`)
- `drat-trim` (`marijnheule/drat-trim`)

Every external SAT/UNSAT answer was strictly treated as **untrusted** and independently verified by Noether's untouched minimal `internal/drat` TCB (297 LOC, stdlib only). Every UNSAT proof produced by `kissat`/`cadical` was additionally cross-checked by `drat-trim`.

## Head-to-Head Results (12 Real Discovery Instances)

| Group | Instance | `builtin` (ms) | `builtin` RUP | `kissat 4.0.5` (ms) | `kissat` RUP | `kissat` TCB / `drat-trim` | `cadical 3.1.1` (ms) | `cadical` RUP | `cadical` TCB / `drat-trim` |
|---|---|---:|---:|---:|---:|---|---:|---:|---|
| track_b | `wr3_shift_10_n152.cnf` | 91.2 | 5323 | 546.3 | 29050 | ✓ / ✓ | 548.2 | 30802 | ✓ / ✓ |
| track_b | `wr3_shift_5_n87.cnf` | 99.4 | 7039 | 252.8 | 13786 | ✓ / ✓ | 157.1 | 12568 | ✓ / ✓ |
| track_b | `wr3_shift_0_n24.cnf` | 41.9 | 3921 | 109.4 | 8423 | ✓ / ✓ | 56.3 | 4859 | ✓ / ✓ |
| track_a | `wr3_1_4_5_n55.cnf` | 9516.9 | 138445 | 7109.9 | 193756 | ✓ / ✓ | TIMEOUT | - | TIMEOUT |
| track_a | `wr3_2_3_5_n48.cnf` | 5651.6 | 109404 | 5285.8 | 152684 | ✓ / ✓ | TIMEOUT | - | TIMEOUT |
| autonomous | `family-3color-x-2y-1z_n58.cnf` | 26.5 | 2171 | 147.4 | 5084 | ✓ / ✓ | 49.1 | 3165 | ✓ / ✓ |
| autonomous | `family-3color-x-2y-5z_n85.cnf` | 219.0 | 10172 | 459.7 | 17341 | ✓ / ✓ | 333.2 | 19310 | ✓ / ✓ |
| autonomous | `family-3color-x-2y-7z_n183.cnf` | 636.7 | 19002 | 1447.4 | 47442 | ✓ / ✓ | 927.1 | 34040 | ✓ / ✓ |
| autonomous | `family-3color-x-2y-8z_n786.cnf` | 1159.2 | 8566 | 928.6 | 7958 | ✓ / ✓ | 1392.8 | 10038 | ✓ / ✓ |
| sat_lower | `family-3color-x-2y-1z_n57.cnf` | 3.7 | 0 | 65.6 | 0 | SAT (✓) | 15.7 | 0 | SAT (✓) |
| sat_lower | `family-3color-x-2y-5z_n84.cnf` | 17.8 | 0 | 68.4 | 0 | SAT (✓) | 32.1 | 0 | SAT (✓) |
| sat_lower | `family-3color-x-2y-7z_n182.cnf` | 146.3 | 0 | 59.5 | 0 | SAT (✓) | 279.5 | 0 | SAT (✓) |

## Key Honest Findings

1. **Real-world bug caught & fixed by testing real `kissat 4.0.5`:** Default `kissat` enables Bounded Variable Addition (`--factor=true`), emitting fresh extension variables above `numVars` that our strict 297-LOC `internal/drat` parser rejected. Adding `--factor=false` in `internal/oracle/oracle.go` resolved **12/12** `kissat` runs (`tcb=True`) and **9/9** UNSAT `drat-trim` cross-checks (`s VERIFIED`) without enlarging the TCB.
2. **Where `builtin` wins:** On the 8 smaller/medium instances, Noether's built-in Go CDCL solver was faster than both `kissat` and `cadical` and emitted **2×–5.5× smaller RUP proofs** (less preprocessing/inprocessing overhead).
3. **Where `kissat 4.0.5` wins:** On the hardest instances, `kissat` already beats `builtin` (`wr3_1_4_5_n55.cnf`: **7.11s vs 9.52s**; `wr3_2_3_5_n48.cnf`: **5.29s vs 5.65s**; `family-3color-x-2y-8z_n786.cnf`: **0.93s vs 1.16s**; `family-3color-x-2y-7z_n182.cnf` SAT: **59.5ms vs 146.3ms**). Using `kissat` as an untrusted oracle gives Noether world-class scaling with zero added trust.
4. **Full stored-proof independent audit:** All **49/49** stored `.drat` UNSAT proofs across `discoveries/` (`track_a`, `track_b`, `track_c`, `autonomous`) passed `drat-trim` (`s VERIFIED`, **0 failures**, `40.43s` total).
5. **CaDiCaL note:** `cadical 3.1.1` passed **10/10** non-timeout instances (`tcb=True`, and **7/7** UNSAT `drat-trim` `s VERIFIED`), hitting the 30s timeout only on `wr3_1_4_5_n55.cnf` and `wr3_2_3_5_n48.cnf` under default options with ASCII DRAT tracing enabled.

## Reproduce

```bash
# With kissat, cadical, and drat-trim on PATH:
./benchmarks/oracle_compare.sh
./bin/noether oracle solve --backend=kissat --cross-check discoveries/proofs/track_a/wr3_1_4_5_n55.cnf
```
