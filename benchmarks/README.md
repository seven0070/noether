# Noether v3.0 SAT & Cube-and-Conquer Benchmark Report

This document summarizes the reproducible benchmark suite run for **Noether v3.0** (`schema: noether-bench/v3.0`, timestamp `2026-12-20T20:40:53Z`). All metrics below are taken directly from [`results.json`](results.json), [`results.csv`](results.csv), [`run_benchmarks.sh`](run_benchmarks.sh), [`sat_bench_test.go`](sat_bench_test.go), and the exported DIMACS files under [`cnf/`](cnf/).

Every single run (`138/138` = `23` instances × `6` solver configurations) solved to its expected status (`SAT` or `UNSAT`), emitted a complete proof or witness, and passed end-to-end verification (`0` timeouts, `0` errors).

---

## 1. Overview & Experimental Setup

### Hardware & Toolchain (verbatim from [`results.json`](results.json))

| Property | Value |
| --- | --- |
| Kernel / `uname -a` | `Linux devbox 6.18.65 #1-DevBox SMP PREEMPT_DYNAMIC @1795419406 x86_64 x86_64 x86_64 GNU/Linux` |
| OS / Arch | `linux` / `amd64` |
| CPU Model | `Intel(R) Xeon(R) CPU @ 2.00GHz` |
| `nproc` / `GOMAXPROCS` | `4` / `4` |
| Go Version | `go1.24.3` |
| `CGO_ENABLED` | `0` |
| Benchmark Schema | `noether-bench/v3.0` |
| Run Timestamp (UTC) | `2026-12-20T20:40:53Z` |
| Per-run Timeout | `20 s` (`NOETHER_BENCH_TIMEOUT_SEC`, default `20`) |
| DRAT Verify Deadline | `30 s` (`dratVerifyLimitSec` in `sat_bench_test.go`) |
| DRAT Export File Cap | `10 MiB` (`MAX_DRAT_BYTES` in `run_benchmarks.sh`) |

### Solver Configurations Tested

All configurations run via [`sat_bench_test.go`](sat_bench_test.go) (`TestSATBenchmarkSuite`) with `EmitProof: true` and `EmitDRAT: true`:

| Mode Key | `SATMode` | Restart Policy | Cube-and-Conquer | Depth | Workers | Proof Mode |
| --- | --- | --- | --- | --- | --- | --- |
| `v2` | `v2` | `luby` | No | `0` | `1` | RUP + DRAT |
| `v3-glucose` | `v3` | `glucose` | No | `0` | `1` | RUP + DRAT |
| `v3-luby` | `v3` | `luby` | No | `0` | `1` | RUP + DRAT |
| `v3-cnc(d=3,w=1)` | `v3` | `glucose` | Yes (`SolveParallelCnC`) | `3` | `1` | `ProofModeRaw` (RUP + DRAT) |
| `v3-cnc(d=3,w=2)` | `v3` | `glucose` | Yes (`SolveParallelCnC`) | `3` | `2` | `ProofModeRaw` (RUP + DRAT) |
| `v3-cnc(d=3,w=4)` | `v3` | `glucose` | Yes (`SolveParallelCnC`) | `3` | `4` | `ProofModeRaw` (RUP + DRAT) |

Before each timed run, `sat_bench_test.go` invokes `runtime.GC()`. `SAT` witnesses are verified by `rup.VerifyModel`; `UNSAT` proofs are verified by both `rup.VerifyUNSAT` (pure RUP trace) and `drat.Verify` (ASCII DRAT trace).

### External Solvers / Verifiers Status

Checked automatically by both `run_benchmarks.sh` and `sat_bench_test.go` (`detectExternalTools`):

- **Present:** *(none)*
- **Absent:** `cadical`, `cake_lpr`, `cvc5`, `drat-trim`, `kissat`, `minisat`, `z3`

Because no external C/C++ solvers or proof checkers were installed on the benchmark VM, all proof checks in this report were performed by Noether's built-in verifiers (`rup.VerifyUNSAT`, `drat.Verify`, and `bin/noether-verify`). Section 5 lists exact commands for independent external cross-checking.

---

## 2. Benchmark Suite Inventory (`benchmarks/cnf/*.cnf`)

There are **23 DIMACS CNF instances** (`8` SAT, `15` UNSAT) spanning five combinatorial families, plus **6 exported DRAT proof files** (`benchmarks/cnf/*.drat`) generated and checked by `bin/noether-verify` in step `[3/4]` of `run_benchmarks.sh`.

| Instance | Family | Expected | Vars | Clauses | File Size | CNF Path | Exported DRAT Proof |
| --- | --- | --- | ---: | ---: | ---: | --- | --- |
| `PHP(4,3)` | PHP | UNSAT | 12 | 22 | 212 B | `benchmarks/cnf/php_4_3.cnf` | — |
| `PHP(5,4)` | PHP | UNSAT | 20 | 45 | 449 B | `benchmarks/cnf/php_5_4.cnf` | `benchmarks/cnf/php_5_4.drat` (363 B) |
| `PHP(6,5)` | PHP | UNSAT | 30 | 81 | 822 B | `benchmarks/cnf/php_6_5.cnf` | — |
| `PHP(7,6)` | PHP | UNSAT | 42 | 133 | 1,362 B | `benchmarks/cnf/php_7_6.cnf` | — |
| `R(3,3)_K5` | Ramsey | SAT | 10 | 20 | 232 B | `benchmarks/cnf/ramsey_3_3_k5.cnf` | — |
| `R(3,3)_K6` | Ramsey | UNSAT | 15 | 40 | 464 B | `benchmarks/cnf/ramsey_3_3_k6.cnf` | `benchmarks/cnf/ramsey_3_3_k6.drat` (203 B) |
| `R(3,4)_K8` | Ramsey | SAT | 28 | 126 | 2,284 B | `benchmarks/cnf/ramsey_3_4_k8.cnf` | — |
| `R(3,4)_K9` | Ramsey | UNSAT | 36 | 210 | 3,985 B | `benchmarks/cnf/ramsey_3_4_k9.cnf` | `benchmarks/cnf/ramsey_3_4_k9.drat` (752,336 B) |
| `Schur_S2_n4` | Schur | SAT | 8 | 16 | 201 B | `benchmarks/cnf/schur_s2_n4.cnf` | — |
| `Schur_S2_n5` | Schur | UNSAT | 10 | 22 | 264 B | `benchmarks/cnf/schur_s2_n5.cnf` | — |
| `Schur_S3_n13` | Schur | SAT | 39 | 178 | 2,165 B | `benchmarks/cnf/schur_s3_n13.cnf` | — |
| `Schur_S3_n14` | Schur | UNSAT | 42 | 203 | 2,479 B | `benchmarks/cnf/schur_s3_n14.cnf` | `benchmarks/cnf/schur_s3_n14.drat` (4,018 B) |
| `W(2,3)_n8` | VdW | SAT | 16 | 40 | 458 B | `benchmarks/cnf/vdw_2_3_n8.cnf` | — |
| `W(2,3)_n9` | VdW | UNSAT | 18 | 50 | 582 B | `benchmarks/cnf/vdw_2_3_n9.cnf` | `benchmarks/cnf/vdw_2_3_n9.drat` (65 B) |
| `w(2;3,4)_n17` | VdW | SAT | 34 | 138 | 1,868 B | `benchmarks/cnf/vdw_2_3_4_n17.cnf` | — |
| `w(2;3,4)_n18` | VdW | UNSAT | 36 | 153 | 2,085 B | `benchmarks/cnf/vdw_2_3_4_n18.cnf` | — |
| `W(2;3,6)_n31` | VdW | SAT | 62 | 368 | 5,722 B | `benchmarks/cnf/vdw_2_3_6_n31.cnf` | — |
| `W(2;3,6)_n32` | VdW | UNSAT | 64 | 391 | 6,103 B | `benchmarks/cnf/vdw_2_3_6_n32.cnf` | — |
| `W(2;4,4)_n34` | VdW | SAT | 68 | 420 | 6,853 B | `benchmarks/cnf/vdw_2_4_4_n34.cnf` | — |
| `W(2;4,4)_n35` | VdW | UNSAT | 70 | 444 | 7,264 B | `benchmarks/cnf/vdw_2_4_4_n35.cnf` | — |
| `WR3(x+y=z)_n24` | WR3 | UNSAT | 72 | 492 | 6,395 B | `benchmarks/cnf/wr3_1_1_1_0_n24.cnf` | `benchmarks/cnf/wr3_1_1_1_0_n24.drat` (224,772 B) |
| `WR3(x+2y=3z)_n29` | WR3 | UNSAT | 87 | 872 | 11,664 B | `benchmarks/cnf/wr3_1_2_3_0_n29.cnf` | — |
| `WR3(x+y+10=z)_n152` | WR3 | UNSAT | 456 | 15518 | 246,947 B | `benchmarks/cnf/wr3_1_1_1_10_n152.cnf` | — |

---

## 3. Summary & Complete Solver Comparison

### Aggregate Mode Summary (verbatim from [`results.json`](results.json) `modes[]`)

| Mode Key | Verified | Timeouts | Errors | Total Wall (ms) | Speedup vs `v2` (shared total) | GeoMean Speedup vs `v2` | Total Conflicts | Total Propagates | Total Restarts | Total Deleted Clauses |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `v2` | 23/23 | 0 | 0 | 661.786 | 1.000× | 1.000× | 28,626 | 463,886 | 137 | 0 |
| `v3-glucose` | 23/23 | 0 | 0 | 490.555 | 1.349× | 0.900× | 30,726 | 516,883 | 107 | 11,020 |
| `v3-luby` | 23/23 | 0 | 0 | 415.271 | 1.594× | 0.976× | 26,797 | 457,622 | 128 | 7,937 |
| `v3-cnc(d=3,w=1)` | 23/23 | 0 | 0 | 613.997 | 1.078× | 0.623× | 49,546 | 1,193,799 | 152 | 6,604 |
| `v3-cnc(d=3,w=2)` | 23/23 | 0 | 0 | 428.464 | 1.545× | 0.538× | 49,601 | 1,195,103 | 152 | 6,604 |
| `v3-cnc(d=3,w=4)` | 23/23 | 0 | 0 | 322.082 | 2.055× | 0.471× | 49,668 | 1,196,390 | 152 | 6,604 |

> **Reading total vs. geomean speedup:** Aggregate wall time is dominated by the five largest instances (`R(3,4)_K9`, `WR3(x+y+10=z)_n152`, `WR3(x+y=z)_n24`, `WR3(x+2y=3z)_n29`, `PHP(7,6)`). On those, `v3-luby` and `v3-cnc(d=3,w=4)` significantly outperform `v2`, yielding **1.594×** and **2.055×** total-wall speedups respectively. Across all 23 instances equally weighted (geometric mean), `v3-cnc` scores **0.471×–0.623×** because fixed cube-splitting and goroutine setup add ~0.3–3.5 ms of overhead on sub-millisecond problems.

### Proof Size, Verification Cost & Peak Heap by Mode

| Mode Key | Total Solve (ms) | Total Proof Clauses | Total DRAT Bytes | Total RUP Verify (ms) | Total DRAT Verify (ms) | Total Verify (ms) | Peak Heap Observed (Max Instance) |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | --- |
| `v2` | 661.786 | 28,330 | 1,242,198 | 813.044 | 1067.225 | 1880.269 | 6,100,584 B (`R(3,4)_K9`) |
| `v3-glucose` | 490.555 | 30,373 | 1,533,335 | 837.897 | 843.373 | 1681.270 | 7,651,440 B (`WR3(x+y+10=z)_n152`) |
| `v3-luby` | 415.271 | 26,426 | 1,217,242 | 640.218 | 699.073 | 1339.291 | 6,190,904 B (`WR3(x+y+10=z)_n152`) |
| `v3-cnc(d=3,w=1)` | 613.997 | 49,330 | 1,988,206 | 1028.594 | 1485.899 | 2514.493 | 8,094,696 B (`WR3(x+y+10=z)_n152`) |
| `v3-cnc(d=3,w=2)` | 428.464 | 49,330 | 1,988,206 | 985.489 | 1460.849 | 2446.338 | 8,882,048 B (`WR3(x+y+10=z)_n152`) |
| `v3-cnc(d=3,w=4)` | 322.082 | 49,330 | 1,988,206 | 989.152 | 1459.225 | 2448.377 | 20,794,864 B (`WR3(x+y+10=z)_n152`) |

### Complete Per-Instance Table (138 Runs, verbatim from [`results.json`](results.json) / [`results.csv`](results.csv))

Columns: `Wall (ms)` is solve time excluding proof verification. `Speedup vs v2` is computed as `v2.wall_ms / row.wall_ms` for the same instance. `SAT` instances have `0` proof clauses / DRAT bytes and report model verification time under `RUP Verify (ms)`.

| Instance | Solver Mode | Status | Wall (ms) | Conflicts | Conflicts/s | Propagates | Restarts | Deleted | Peak Heap (B) | Proof Clauses | DRAT Bytes | RUP Verify (ms) | DRAT Verify (ms) | Speedup vs `v2` | Verified |
| --- | --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | --- |
| `PHP(4,3)` | `v2` | UNSAT | 0.131 | 7 | 53,546.29 | 54 | 0 | 0 | 175,008 | 7 | 48 | 0.018 | 0.053 | 1.00× | true |
| `PHP(4,3)` | `v3-glucose` | UNSAT | 0.189 | 6 | 31,816.90 | 51 | 0 | 0 | 175,576 | 6 | 36 | 0.021 | 0.093 | 0.69× | true |
| `PHP(4,3)` | `v3-luby` | UNSAT | 0.127 | 6 | 47,311.15 | 51 | 0 | 0 | 175,608 | 6 | 36 | 0.018 | 0.041 | 1.03× | true |
| `PHP(4,3)` | `v3-cnc(d=3,w=1)` | UNSAT | 0.299 | 0 | 0.00 | 41 | 0 | 0 | 197,208 | 11 | 75 | 0.014 | 0.071 | 0.44× | true |
| `PHP(4,3)` | `v3-cnc(d=3,w=2)` | UNSAT | 0.823 | 0 | 0.00 | 41 | 0 | 0 | 198,568 | 11 | 75 | 0.016 | 0.051 | 0.16× | true |
| `PHP(4,3)` | `v3-cnc(d=3,w=4)` | UNSAT | 0.607 | 0 | 0.00 | 41 | 0 | 0 | 200,696 | 11 | 75 | 0.013 | 0.048 | 0.22× | true |
| `PHP(5,4)` | `v2` | UNSAT | 0.356 | 28 | 78,735.51 | 277 | 0 | 0 | 195,928 | 28 | 364 | 0.052 | 0.141 | 1.00× | true |
| `PHP(5,4)` | `v3-glucose` | UNSAT | 0.402 | 30 | 74,651.56 | 297 | 0 | 0 | 198,608 | 30 | 363 | 0.112 | 0.324 | 0.89× | true |
| `PHP(5,4)` | `v3-luby` | UNSAT | 0.302 | 30 | 99,202.41 | 297 | 0 | 0 | 198,608 | 30 | 363 | 0.058 | 0.139 | 1.18× | true |
| `PHP(5,4)` | `v3-cnc(d=3,w=1)` | UNSAT | 0.836 | 24 | 28,691.08 | 281 | 0 | 0 | 279,024 | 33 | 350 | 0.053 | 0.171 | 0.43× | true |
| `PHP(5,4)` | `v3-cnc(d=3,w=2)` | UNSAT | 1.324 | 24 | 18,122.54 | 281 | 0 | 0 | 279,312 | 33 | 350 | 0.052 | 0.187 | 0.27× | true |
| `PHP(5,4)` | `v3-cnc(d=3,w=4)` | UNSAT | 1.462 | 24 | 16,419.19 | 281 | 0 | 0 | 279,936 | 33 | 350 | 0.044 | 0.131 | 0.24× | true |
| `PHP(6,5)` | `v2` | UNSAT | 0.892 | 165 | 185,007.03 | 1,913 | 1 | 0 | 310,968 | 165 | 4,240 | 0.495 | 1.076 | 1.00× | true |
| `PHP(6,5)` | `v3-glucose` | UNSAT | 0.733 | 139 | 189,745.81 | 1,603 | 0 | 0 | 279,320 | 139 | 2,700 | 0.429 | 0.721 | 1.22× | true |
| `PHP(6,5)` | `v3-luby` | UNSAT | 0.767 | 140 | 182,592.18 | 1,623 | 1 | 0 | 280,560 | 140 | 2,795 | 0.436 | 1.167 | 1.16× | true |
| `PHP(6,5)` | `v3-cnc(d=3,w=1)` | UNSAT | 1.050 | 151 | 143,848.57 | 1,857 | 0 | 0 | 404,856 | 158 | 3,004 | 0.321 | 0.754 | 0.85× | true |
| `PHP(6,5)` | `v3-cnc(d=3,w=2)` | UNSAT | 1.814 | 151 | 83,237.46 | 1,857 | 0 | 0 | 406,168 | 158 | 3,004 | 0.315 | 0.720 | 0.49× | true |
| `PHP(6,5)` | `v3-cnc(d=3,w=4)` | UNSAT | 1.894 | 151 | 79,725.11 | 1,857 | 0 | 0 | 406,696 | 158 | 3,004 | 0.313 | 0.789 | 0.47× | true |
| `PHP(7,6)` | `v2` | UNSAT | 8.727 | 803 | 92,013.32 | 10,628 | 5 | 0 | 907,984 | 803 | 31,260 | 7.302 | 10.859 | 1.00× | true |
| `PHP(7,6)` | `v3-glucose` | UNSAT | 8.650 | 963 | 111,328.77 | 11,784 | 3 | 0 | 972,536 | 963 | 30,197 | 8.369 | 11.796 | 1.01× | true |
| `PHP(7,6)` | `v3-luby` | UNSAT | 10.669 | 979 | 91,758.20 | 11,753 | 6 | 0 | 1,031,128 | 979 | 32,505 | 9.637 | 17.458 | 0.82× | true |
| `PHP(7,6)` | `v3-cnc(d=3,w=1)` | UNSAT | 5.328 | 915 | 171,720.83 | 11,451 | 1 | 0 | 814,592 | 922 | 26,883 | 4.328 | 7.697 | 1.64× | true |
| `PHP(7,6)` | `v3-cnc(d=3,w=2)` | UNSAT | 4.695 | 915 | 194,900.22 | 11,451 | 1 | 0 | 814,880 | 922 | 26,883 | 4.788 | 7.653 | 1.86× | true |
| `PHP(7,6)` | `v3-cnc(d=3,w=4)` | UNSAT | 8.030 | 915 | 113,952.95 | 11,451 | 1 | 0 | 816,112 | 922 | 26,883 | 5.269 | 9.673 | 1.09× | true |
| `R(3,3)_K5` | `v2` | SAT | 0.072 | 1 | 13,800.53 | 12 | 0 | 0 | 184,680 | 0 | 0 | 0.002 | 0.000 | 1.00× | true |
| `R(3,3)_K5` | `v3-glucose` | SAT | 0.054 | 1 | 18,482.24 | 12 | 0 | 0 | 185,736 | 0 | 0 | 0.002 | 0.000 | 1.33× | true |
| `R(3,3)_K5` | `v3-luby` | SAT | 0.071 | 1 | 14,023.87 | 12 | 0 | 0 | 185,736 | 0 | 0 | 0.002 | 0.000 | 1.01× | true |
| `R(3,3)_K5` | `v3-cnc(d=3,w=1)` | SAT | 0.273 | 1 | 3,668.73 | 17 | 0 | 0 | 195,720 | 0 | 0 | 0.002 | 0.000 | 0.26× | true |
| `R(3,3)_K5` | `v3-cnc(d=3,w=2)` | SAT | 0.847 | 1 | 1,180.78 | 27 | 0 | 0 | 202,400 | 0 | 0 | 0.002 | 0.000 | 0.09× | true |
| `R(3,3)_K5` | `v3-cnc(d=3,w=4)` | SAT | 3.483 | 0 | 0.00 | 14 | 0 | 0 | 198,592 | 0 | 0 | 0.002 | 0.000 | 0.02× | true |
| `R(3,3)_K6` | `v2` | UNSAT | 0.152 | 23 | 151,387.50 | 127 | 0 | 0 | 203,560 | 23 | 241 | 0.039 | 0.126 | 1.00× | true |
| `R(3,3)_K6` | `v3-glucose` | UNSAT | 0.181 | 22 | 121,443.63 | 125 | 0 | 0 | 205,576 | 22 | 203 | 0.036 | 0.124 | 0.84× | true |
| `R(3,3)_K6` | `v3-luby` | UNSAT | 0.127 | 22 | 173,628.92 | 125 | 0 | 0 | 205,576 | 22 | 203 | 0.038 | 0.106 | 1.20× | true |
| `R(3,3)_K6` | `v3-cnc(d=3,w=1)` | UNSAT | 0.545 | 26 | 47,715.18 | 168 | 0 | 0 | 280,408 | 35 | 381 | 0.052 | 0.129 | 0.28× | true |
| `R(3,3)_K6` | `v3-cnc(d=3,w=2)` | UNSAT | 1.184 | 26 | 21,967.66 | 168 | 0 | 0 | 280,712 | 35 | 381 | 0.101 | 0.149 | 0.13× | true |
| `R(3,3)_K6` | `v3-cnc(d=3,w=4)` | UNSAT | 1.195 | 26 | 21,749.48 | 168 | 0 | 0 | 281,080 | 35 | 381 | 0.053 | 0.126 | 0.13× | true |
| `R(3,4)_K8` | `v2` | SAT | 0.158 | 3 | 18,972.81 | 44 | 0 | 0 | 224,440 | 0 | 0 | 0.009 | 0.000 | 1.00× | true |
| `R(3,4)_K8` | `v3-glucose` | SAT | 0.131 | 3 | 22,856.27 | 44 | 0 | 0 | 229,176 | 0 | 0 | 0.009 | 0.000 | 1.21× | true |
| `R(3,4)_K8` | `v3-luby` | SAT | 0.139 | 3 | 21,508.31 | 44 | 0 | 0 | 229,176 | 0 | 0 | 0.008 | 0.000 | 1.14× | true |
| `R(3,4)_K8` | `v3-cnc(d=3,w=1)` | SAT | 0.364 | 4 | 10,985.33 | 42 | 0 | 0 | 229,224 | 0 | 0 | 0.007 | 0.000 | 0.43× | true |
| `R(3,4)_K8` | `v3-cnc(d=3,w=2)` | SAT | 0.471 | 4 | 8,495.29 | 45 | 0 | 0 | 256,176 | 0 | 0 | 0.012 | 0.000 | 0.34× | true |
| `R(3,4)_K8` | `v3-cnc(d=3,w=4)` | SAT | 0.532 | 5 | 9,406.79 | 62 | 0 | 0 | 258,928 | 0 | 0 | 0.008 | 0.000 | 0.30× | true |
| `R(3,4)_K9` | `v2` | UNSAT | 476.571 | 13,378 | 28,071.39 | 133,757 | 59 | 0 | 6,100,584 | 13,378 | 667,859 | 621.375 | 796.699 | 1.00× | true |
| `R(3,4)_K9` | `v3-glucose` | UNSAT | 275.954 | 12,589 | 45,619.91 | 127,057 | 102 | 5,151 | 6,700,504 | 12,589 | 752,336 | 604.502 | 496.388 | 1.73× | true |
| `R(3,4)_K9` | `v3-luby` | UNSAT | 227.438 | 11,291 | 49,644.40 | 116,991 | 46 | 4,934 | 5,561,952 | 11,291 | 644,384 | 449.283 | 416.796 | 2.10× | true |
| `R(3,4)_K9` | `v3-cnc(d=3,w=1)` | UNSAT | 187.792 | 16,129 | 85,887.78 | 159,743 | 136 | 2,307 | 3,845,672 | 16,136 | 644,131 | 584.337 | 799.418 | 2.54× | true |
| `R(3,4)_K9` | `v3-cnc(d=3,w=2)` | UNSAT | 145.080 | 16,129 | 111,173.39 | 159,743 | 136 | 2,307 | 3,732,104 | 16,136 | 644,131 | 537.415 | 777.526 | 3.28× | true |
| `R(3,4)_K9` | `v3-cnc(d=3,w=4)` | UNSAT | 91.706 | 16,129 | 175,877.59 | 159,743 | 136 | 2,307 | 5,017,440 | 16,136 | 644,131 | 540.206 | 769.444 | 5.20× | true |
| `Schur_S2_n4` | `v2` | SAT | 0.046 | 0 | 0.00 | 8 | 0 | 0 | 185,584 | 0 | 0 | 0.003 | 0.000 | 1.00× | true |
| `Schur_S2_n4` | `v3-glucose` | SAT | 0.111 | 0 | 0.00 | 8 | 0 | 0 | 186,128 | 0 | 0 | 0.002 | 0.000 | 0.41× | true |
| `Schur_S2_n4` | `v3-luby` | SAT | 0.340 | 0 | 0.00 | 8 | 0 | 0 | 186,256 | 0 | 0 | 0.003 | 0.000 | 0.14× | true |
| `Schur_S2_n4` | `v3-cnc(d=3,w=1)` | SAT | 0.011 | 0 | 0.00 | 0 | 0 | 0 | 0 | 0 | 0 | 0.001 | 0.000 | 4.18× | true |
| `Schur_S2_n4` | `v3-cnc(d=3,w=2)` | SAT | 0.008 | 0 | 0.00 | 0 | 0 | 0 | 0 | 0 | 0 | 0.001 | 0.000 | 5.75× | true |
| `Schur_S2_n4` | `v3-cnc(d=3,w=4)` | SAT | 0.008 | 0 | 0.00 | 0 | 0 | 0 | 0 | 0 | 0 | 0.025 | 0.000 | 5.75× | true |
| `Schur_S2_n5` | `v2` | UNSAT | 0.096 | 2 | 20,907.38 | 18 | 0 | 0 | 188,600 | 2 | 7 | 0.017 | 0.036 | 1.00× | true |
| `Schur_S2_n5` | `v3-glucose` | UNSAT | 0.103 | 2 | 19,495.46 | 18 | 0 | 0 | 189,384 | 2 | 7 | 0.012 | 0.037 | 0.93× | true |
| `Schur_S2_n5` | `v3-luby` | UNSAT | 0.066 | 2 | 30,332.44 | 18 | 0 | 0 | 189,384 | 2 | 7 | 0.012 | 0.034 | 1.45× | true |
| `Schur_S2_n5` | `v3-cnc(d=3,w=1)` | UNSAT | 0.086 | 0 | 0.00 | 0 | 0 | 0 | 184,824 | 3 | 11 | 0.025 | 0.034 | 1.12× | true |
| `Schur_S2_n5` | `v3-cnc(d=3,w=2)` | UNSAT | 0.136 | 0 | 0.00 | 0 | 0 | 0 | 185,096 | 3 | 11 | 0.025 | 0.035 | 0.71× | true |
| `Schur_S2_n5` | `v3-cnc(d=3,w=4)` | UNSAT | 0.164 | 0 | 0.00 | 0 | 0 | 0 | 185,096 | 3 | 11 | 0.013 | 0.038 | 0.59× | true |
| `Schur_S3_n13` | `v2` | SAT | 0.620 | 104 | 167,732.20 | 1,495 | 1 | 0 | 301,152 | 0 | 0 | 0.037 | 0.000 | 1.00× | true |
| `Schur_S3_n13` | `v3-glucose` | SAT | 0.562 | 91 | 161,989.73 | 1,268 | 0 | 0 | 306,128 | 0 | 0 | 0.009 | 0.000 | 1.10× | true |
| `Schur_S3_n13` | `v3-luby` | SAT | 0.528 | 91 | 172,410.53 | 1,268 | 0 | 0 | 306,096 | 0 | 0 | 0.008 | 0.000 | 1.17× | true |
| `Schur_S3_n13` | `v3-cnc(d=3,w=1)` | SAT | 0.293 | 7 | 23,929.66 | 130 | 0 | 0 | 250,888 | 0 | 0 | 0.008 | 0.000 | 2.12× | true |
| `Schur_S3_n13` | `v3-cnc(d=3,w=2)` | SAT | 0.364 | 7 | 19,253.78 | 130 | 0 | 0 | 256,152 | 0 | 0 | 0.013 | 0.000 | 1.70× | true |
| `Schur_S3_n13` | `v3-cnc(d=3,w=4)` | SAT | 1.108 | 21 | 18,953.77 | 333 | 0 | 0 | 384,760 | 0 | 0 | 0.039 | 0.000 | 0.56× | true |
| `Schur_S3_n14` | `v2` | UNSAT | 1.156 | 231 | 199,889.07 | 3,611 | 2 | 0 | 367,400 | 231 | 5,155 | 0.773 | 1.665 | 1.00× | true |
| `Schur_S3_n14` | `v3-glucose` | UNSAT | 1.117 | 220 | 196,945.20 | 3,254 | 0 | 0 | 371,504 | 220 | 4,018 | 0.732 | 1.332 | 1.03× | true |
| `Schur_S3_n14` | `v3-luby` | UNSAT | 1.315 | 239 | 181,702.21 | 3,730 | 2 | 0 | 375,416 | 239 | 4,434 | 0.858 | 1.490 | 0.88× | true |
| `Schur_S3_n14` | `v3-cnc(d=3,w=1)` | UNSAT | 1.502 | 193 | 128,475.67 | 2,928 | 0 | 0 | 621,968 | 200 | 3,736 | 0.604 | 1.231 | 0.77× | true |
| `Schur_S3_n14` | `v3-cnc(d=3,w=2)` | UNSAT | 1.855 | 193 | 104,054.01 | 2,928 | 0 | 0 | 622,304 | 200 | 3,736 | 0.614 | 1.207 | 0.62× | true |
| `Schur_S3_n14` | `v3-cnc(d=3,w=4)` | UNSAT | 2.480 | 193 | 77,821.36 | 2,928 | 0 | 0 | 623,552 | 200 | 3,736 | 0.609 | 1.169 | 0.47× | true |
| `W(2,3)_n8` | `v2` | SAT | 0.058 | 1 | 17,234.25 | 21 | 0 | 0 | 196,552 | 0 | 0 | 0.004 | 0.000 | 1.00× | true |
| `W(2,3)_n8` | `v3-glucose` | SAT | 0.101 | 1 | 9,885.23 | 21 | 0 | 0 | 198,328 | 0 | 0 | 0.003 | 0.000 | 0.57× | true |
| `W(2,3)_n8` | `v3-luby` | SAT | 0.066 | 1 | 15,246.46 | 21 | 0 | 0 | 198,328 | 0 | 0 | 0.004 | 0.000 | 0.88× | true |
| `W(2,3)_n8` | `v3-cnc(d=3,w=1)` | SAT | 0.434 | 0 | 0.00 | 16 | 0 | 0 | 202,336 | 0 | 0 | 0.002 | 0.000 | 0.13× | true |
| `W(2,3)_n8` | `v3-cnc(d=3,w=2)` | SAT | 0.521 | 0 | 0.00 | 32 | 0 | 0 | 213,576 | 0 | 0 | 0.003 | 0.000 | 0.11× | true |
| `W(2,3)_n8` | `v3-cnc(d=3,w=4)` | SAT | 0.366 | 0 | 0.00 | 16 | 0 | 0 | 205,232 | 0 | 0 | 0.003 | 0.000 | 0.16× | true |
| `W(2,3)_n9` | `v2` | UNSAT | 0.185 | 9 | 48,725.56 | 101 | 0 | 0 | 205,880 | 9 | 72 | 0.031 | 0.082 | 1.00× | true |
| `W(2,3)_n9` | `v3-glucose` | UNSAT | 0.099 | 9 | 91,303.82 | 101 | 0 | 0 | 207,808 | 9 | 65 | 0.027 | 0.082 | 1.87× | true |
| `W(2,3)_n9` | `v3-luby` | UNSAT | 0.325 | 9 | 27,732.24 | 101 | 0 | 0 | 207,808 | 9 | 65 | 0.035 | 0.092 | 0.57× | true |
| `W(2,3)_n9` | `v3-cnc(d=3,w=1)` | UNSAT | 1.128 | 0 | 0.00 | 66 | 0 | 0 | 240,800 | 11 | 79 | 0.093 | 0.094 | 0.16× | true |
| `W(2,3)_n9` | `v3-cnc(d=3,w=2)` | UNSAT | 0.655 | 0 | 0.00 | 66 | 0 | 0 | 241,088 | 11 | 79 | 0.024 | 0.092 | 0.28× | true |
| `W(2,3)_n9` | `v3-cnc(d=3,w=4)` | UNSAT | 0.756 | 0 | 0.00 | 66 | 0 | 0 | 241,392 | 11 | 79 | 0.023 | 0.083 | 0.24× | true |
| `w(2;3,4)_n17` | `v2` | SAT | 0.708 | 23 | 32,498.04 | 348 | 0 | 0 | 234,960 | 0 | 0 | 0.049 | 0.000 | 1.00× | true |
| `w(2;3,4)_n17` | `v3-glucose` | SAT | 0.364 | 15 | 41,203.02 | 227 | 0 | 0 | 236,928 | 0 | 0 | 0.013 | 0.000 | 1.95× | true |
| `w(2;3,4)_n17` | `v3-luby` | SAT | 0.160 | 15 | 93,950.82 | 227 | 0 | 0 | 236,960 | 0 | 0 | 0.014 | 0.000 | 4.42× | true |
| `w(2;3,4)_n17` | `v3-cnc(d=3,w=1)` | SAT | 1.131 | 20 | 17,689.33 | 367 | 0 | 0 | 397,128 | 0 | 0 | 0.014 | 0.000 | 0.63× | true |
| `w(2;3,4)_n17` | `v3-cnc(d=3,w=2)` | SAT | 1.381 | 20 | 14,479.16 | 367 | 0 | 0 | 397,624 | 0 | 0 | 0.011 | 0.000 | 0.51× | true |
| `w(2;3,4)_n17` | `v3-cnc(d=3,w=4)` | SAT | 1.508 | 13 | 8,618.83 | 264 | 0 | 0 | 395,408 | 0 | 0 | 0.011 | 0.000 | 0.47× | true |
| `w(2;3,4)_n18` | `v2` | UNSAT | 0.303 | 34 | 112,211.96 | 560 | 0 | 0 | 246,080 | 34 | 541 | 0.124 | 2.386 | 1.00× | true |
| `w(2;3,4)_n18` | `v3-glucose` | UNSAT | 0.637 | 35 | 54,948.42 | 566 | 0 | 0 | 252,320 | 35 | 458 | 0.195 | 0.344 | 0.48× | true |
| `w(2;3,4)_n18` | `v3-luby` | UNSAT | 0.276 | 35 | 126,656.03 | 566 | 0 | 0 | 252,256 | 35 | 458 | 0.264 | 0.299 | 1.10× | true |
| `w(2;3,4)_n18` | `v3-cnc(d=3,w=1)` | UNSAT | 0.852 | 24 | 28,184.40 | 491 | 0 | 0 | 476,832 | 35 | 506 | 0.123 | 0.353 | 0.36× | true |
| `w(2;3,4)_n18` | `v3-cnc(d=3,w=2)` | UNSAT | 1.329 | 24 | 18,056.30 | 491 | 0 | 0 | 477,120 | 35 | 506 | 0.120 | 0.306 | 0.23× | true |
| `w(2;3,4)_n18` | `v3-cnc(d=3,w=4)` | UNSAT | 1.360 | 24 | 17,644.40 | 491 | 0 | 0 | 477,424 | 35 | 506 | 0.109 | 0.416 | 0.22× | true |
| `W(2;3,6)_n31` | `v2` | SAT | 0.620 | 73 | 117,720.48 | 1,556 | 0 | 0 | 345,376 | 0 | 0 | 0.035 | 0.000 | 1.00× | true |
| `W(2;3,6)_n31` | `v3-glucose` | SAT | 1.152 | 127 | 110,261.24 | 2,586 | 0 | 0 | 405,656 | 0 | 0 | 0.022 | 0.000 | 0.54× | true |
| `W(2;3,6)_n31` | `v3-luby` | SAT | 1.184 | 119 | 100,482.40 | 2,457 | 1 | 0 | 401,664 | 0 | 0 | 0.021 | 0.000 | 0.52× | true |
| `W(2;3,6)_n31` | `v3-cnc(d=3,w=1)` | SAT | 1.432 | 121 | 84,470.13 | 2,793 | 0 | 0 | 618,544 | 0 | 0 | 0.028 | 0.000 | 0.43× | true |
| `W(2;3,6)_n31` | `v3-cnc(d=3,w=2)` | SAT | 1.713 | 176 | 102,734.31 | 4,060 | 0 | 0 | 812,016 | 0 | 0 | 0.021 | 0.000 | 0.36× | true |
| `W(2;3,6)_n31` | `v3-cnc(d=3,w=4)` | SAT | 2.194 | 272 | 123,958.09 | 6,039 | 0 | 0 | 1,016,744 | 0 | 0 | 0.024 | 0.000 | 0.28× | true |
| `W(2;3,6)_n32` | `v2` | UNSAT | 2.579 | 359 | 139,199.08 | 7,735 | 2 | 0 | 556,408 | 359 | 12,728 | 2.194 | 3.508 | 1.00× | true |
| `W(2;3,6)_n32` | `v3-glucose` | UNSAT | 3.136 | 415 | 132,325.15 | 9,068 | 0 | 0 | 578,920 | 415 | 10,738 | 3.562 | 3.805 | 0.82× | true |
| `W(2;3,6)_n32` | `v3-luby` | UNSAT | 2.512 | 327 | 130,187.34 | 7,461 | 2 | 0 | 534,768 | 327 | 8,101 | 1.903 | 3.010 | 1.03× | true |
| `W(2;3,6)_n32` | `v3-cnc(d=3,w=1)` | UNSAT | 3.467 | 425 | 122,601.41 | 9,117 | 0 | 0 | 1,097,672 | 432 | 11,790 | 2.321 | 3.915 | 0.74× | true |
| `W(2;3,6)_n32` | `v3-cnc(d=3,w=2)` | UNSAT | 3.017 | 425 | 140,890.45 | 9,117 | 0 | 0 | 1,097,976 | 432 | 11,790 | 2.304 | 3.974 | 0.85× | true |
| `W(2;3,6)_n32` | `v3-cnc(d=3,w=4)` | UNSAT | 6.334 | 425 | 67,093.96 | 9,117 | 0 | 0 | 1,098,424 | 432 | 11,790 | 2.261 | 3.780 | 0.41× | true |
| `W(2;4,4)_n34` | `v2` | SAT | 0.782 | 91 | 116,335.71 | 1,864 | 0 | 0 | 384,320 | 0 | 0 | 0.019 | 0.000 | 1.00× | true |
| `W(2;4,4)_n34` | `v3-glucose` | SAT | 1.390 | 115 | 82,745.72 | 2,267 | 0 | 0 | 419,176 | 0 | 0 | 0.019 | 0.000 | 0.56× | true |
| `W(2;4,4)_n34` | `v3-luby` | SAT | 1.163 | 141 | 121,290.32 | 2,958 | 1 | 0 | 427,136 | 0 | 0 | 0.032 | 0.000 | 0.67× | true |
| `W(2;4,4)_n34` | `v3-cnc(d=3,w=1)` | SAT | 1.929 | 180 | 93,303.36 | 3,799 | 0 | 0 | 669,784 | 0 | 0 | 0.018 | 0.000 | 0.41× | true |
| `W(2;4,4)_n34` | `v3-cnc(d=3,w=2)` | SAT | 1.609 | 180 | 111,836.88 | 3,807 | 0 | 0 | 761,168 | 0 | 0 | 0.022 | 0.000 | 0.49× | true |
| `W(2;4,4)_n34` | `v3-cnc(d=3,w=4)` | SAT | 1.094 | 144 | 131,677.73 | 3,027 | 0 | 0 | 659,232 | 0 | 0 | 0.026 | 0.000 | 0.71× | true |
| `W(2;4,4)_n35` | `v2` | UNSAT | 2.971 | 392 | 131,957.96 | 8,806 | 2 | 0 | 555,312 | 392 | 12,410 | 2.727 | 3.942 | 1.00× | true |
| `W(2;4,4)_n35` | `v3-glucose` | UNSAT | 4.985 | 609 | 122,177.77 | 12,874 | 0 | 0 | 740,896 | 609 | 15,438 | 3.789 | 5.748 | 0.60× | true |
| `W(2;4,4)_n35` | `v3-luby` | UNSAT | 3.324 | 404 | 121,529.34 | 8,628 | 3 | 0 | 570,080 | 404 | 9,755 | 2.365 | 3.656 | 0.89× | true |
| `W(2;4,4)_n35` | `v3-cnc(d=3,w=1)` | UNSAT | 4.307 | 531 | 123,299.75 | 11,709 | 0 | 0 | 1,215,960 | 538 | 14,851 | 3.112 | 4.832 | 0.69× | true |
| `W(2;4,4)_n35` | `v3-cnc(d=3,w=2)` | UNSAT | 4.454 | 531 | 119,232.04 | 11,709 | 0 | 0 | 1,216,264 | 538 | 14,851 | 2.948 | 4.971 | 0.67× | true |
| `W(2;4,4)_n35` | `v3-cnc(d=3,w=4)` | UNSAT | 5.370 | 531 | 98,884.65 | 11,709 | 0 | 0 | 1,216,584 | 538 | 14,851 | 2.910 | 4.859 | 0.55× | true |
| `WR3(x+y=z)_n24` | `v2` | UNSAT | 45.012 | 4,191 | 93,107.62 | 78,046 | 21 | 0 | 1,984,984 | 4,191 | 143,792 | 45.128 | 65.706 | 1.00× | true |
| `WR3(x+y=z)_n24` | `v3-glucose` | UNSAT | 52.967 | 5,102 | 96,323.62 | 94,096 | 0 | 1,969 | 3,609,520 | 5,102 | 224,772 | 62.570 | 87.475 | 0.85× | true |
| `WR3(x+y=z)_n24` | `v3-luby` | UNSAT | 38.738 | 3,921 | 101,217.23 | 75,287 | 20 | 970 | 3,539,152 | 3,921 | 138,327 | 45.220 | 60.579 | 1.16× | true |
| `WR3(x+y=z)_n24` | `v3-cnc(d=3,w=1)` | UNSAT | 42.659 | 6,062 | 142,103.35 | 116,024 | 6 | 0 | 3,672,192 | 6,069 | 180,802 | 59.240 | 92.947 | 1.06× | true |
| `WR3(x+y=z)_n24` | `v3-cnc(d=3,w=2)` | UNSAT | 27.129 | 6,062 | 223,452.16 | 116,024 | 6 | 0 | 3,672,992 | 6,069 | 180,802 | 58.869 | 100.581 | 1.66× | true |
| `WR3(x+y=z)_n24` | `v3-cnc(d=3,w=4)` | UNSAT | 21.845 | 6,062 | 277,494.64 | 116,024 | 6 | 0 | 3,673,104 | 6,069 | 180,802 | 59.933 | 94.579 | 2.06× | true |
| `WR3(x+2y=3z)_n29` | `v2` | UNSAT | 44.674 | 3,390 | 75,883.75 | 82,091 | 16 | 0 | 3,158,432 | 3,390 | 128,731 | 43.056 | 58.053 | 1.00× | true |
| `WR3(x+2y=3z)_n29` | `v3-glucose` | UNSAT | 35.923 | 3,427 | 95,398.53 | 82,579 | 1 | 1,007 | 3,498,416 | 3,427 | 131,656 | 40.229 | 53.825 | 1.24× | true |
| `WR3(x+2y=3z)_n29` | `v3-luby` | UNSAT | 45.008 | 3,698 | 82,163.60 | 86,898 | 18 | 969 | 3,682,192 | 3,698 | 149,176 | 48.777 | 67.064 | 0.99× | true |
| `WR3(x+2y=3z)_n29` | `v3-cnc(d=3,w=1)` | UNSAT | 42.370 | 4,984 | 117,629.97 | 116,627 | 1 | 0 | 2,967,504 | 4,991 | 175,412 | 58.596 | 99.547 | 1.05× | true |
| `WR3(x+2y=3z)_n29` | `v3-cnc(d=3,w=2)` | UNSAT | 32.282 | 4,984 | 154,390.44 | 116,627 | 1 | 0 | 3,465,192 | 4,991 | 175,412 | 58.768 | 86.727 | 1.38× | true |
| `WR3(x+2y=3z)_n29` | `v3-cnc(d=3,w=4)` | UNSAT | 28.143 | 4,984 | 177,093.27 | 116,627 | 1 | 0 | 3,659,976 | 4,991 | 175,412 | 59.151 | 93.120 | 1.59× | true |
| `WR3(x+y+10=z)_n152` | `v2` | UNSAT | 74.917 | 5,318 | 70,984.77 | 130,814 | 28 | 0 | 5,775,536 | 5,318 | 234,750 | 89.555 | 122.893 | 1.00× | true |
| `WR3(x+y+10=z)_n152` | `v3-glucose` | UNSAT | 101.614 | 6,805 | 66,969.43 | 166,977 | 1 | 2,893 | 7,651,440 | 6,805 | 360,348 | 113.233 | 181.279 | 0.74× | true |
| `WR3(x+y+10=z)_n152` | `v3-luby` | UNSAT | 80.626 | 5,323 | 66,021.11 | 137,098 | 28 | 1,064 | 6,190,904 | 5,323 | 226,633 | 81.222 | 127.142 | 0.93× | true |
| `WR3(x+y+10=z)_n152` | `v3-cnc(d=3,w=1)` | UNSAT | 315.909 | 19,749 | 62,514.77 | 756,132 | 8 | 4,297 | 8,094,696 | 19,756 | 926,195 | 315.295 | 474.706 | 0.24× | true |
| `WR3(x+y+10=z)_n152` | `v3-cnc(d=3,w=2)` | UNSAT | 195.773 | 19,749 | 100,876.81 | 756,132 | 8 | 4,297 | 8,882,048 | 19,756 | 926,195 | 319.045 | 476.670 | 0.38× | true |
| `WR3(x+y+10=z)_n152` | `v3-cnc(d=3,w=4)` | UNSAT | 140.443 | 19,749 | 140,619.32 | 756,132 | 8 | 4,297 | 20,794,864 | 19,756 | 926,195 | 318.107 | 480.970 | 0.53× | true |

---

## 4. Parallel Cube-and-Conquer Analysis (`v3-cnc d=3 w=1/2/4`)

### Scaling on the Five Heaviest Instances

| Instance | `v2` (ms) | `v3-glucose` (ms) | `v3-luby` (ms) | `w=1` (ms) | `w=2` (ms) | `w=4` (ms) | `w=2` vs `w=1` | `w=4` vs `w=1` | `w=4` vs `v2` | `w=4` Conflicts (vs `v2`) |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `R(3,4)_K9` | 476.571 | 275.954 | 227.438 | 187.792 | 145.080 | 91.706 | 1.29× | 2.05× | 5.20× | 16,129 (vs 13,378) |
| `WR3(x+y+10=z)_n152` | 74.917 | 101.614 | 80.626 | 315.909 | 195.773 | 140.443 | 1.61× | 2.25× | 0.53× | 19,749 (vs 5,318) |
| `WR3(x+y=z)_n24` | 45.012 | 52.967 | 38.738 | 42.659 | 27.129 | 21.845 | 1.57× | 1.95× | 2.06× | 6,062 (vs 4,191) |
| `WR3(x+2y=3z)_n29` | 44.674 | 35.923 | 45.008 | 42.370 | 32.282 | 28.143 | 1.31× | 1.51× | 1.59× | 4,984 (vs 3,390) |
| `PHP(7,6)` | 8.727 | 8.650 | 10.669 | 5.328 | 4.695 | 8.030 | 1.13× | 0.66× | 1.09× | 915 (vs 803) |

### Key Observations

1. **Where CnC wins decisively:** On `R(3,4)_K9`, `v3-cnc(d=3,w=4)` cuts wall time from `476.571 ms` (`v2`) / `275.954 ms` (`v3-glucose`) / `227.438 ms` (`v3-luby`) down to **`91.706 ms`** (**5.20×** vs `v2`, **2.05×** vs `w=1`). On `WR3(x+y=z)_n24` (`21.845 ms`, **2.06×** vs `v2`, **1.95×** vs `w=1`) and `WR3(x+2y=3z)_n29` (`28.143 ms`, **1.59×** vs `v2`, **1.51×** vs `w=1`), parallel scaling from `w=1` to `w=4` beats all sequential modes.
2. **Where fixed-depth splitting increases total work:** On `WR3(x+y+10=z)_n152`, `v3-cnc` scales cleanly across workers (**1.61×** at `w=2`, **2.25×** at `w=4`), reducing time from `315.909 ms` to `140.443 ms`. However, the `d=3` split generates `19,749` total conflicts compared to `5,318` (`v2`) and `6,805` (`v3-glucose`), leaving `w=4` slower than single-threaded `v2` (`74.917 ms`) and `v3-luby` (`80.626 ms`). Peak heap also rises to `20,794,864 B` at `w=4` (vs `5,775,536 B` for `v2`).
3. **Overhead on tiny instances:** On the remaining 18 instances (all `< 3.5 ms` in `v2`), spawning cubes and goroutines dominates runtime—for example `R(3,3)_K5` (`0.072 ms` → `3.483 ms` at `w=4`), `W(2;3,6)_n32` (`2.579 ms` → `6.334 ms` at `w=4`), and `PHP(5,4)` (`0.356 ms` → `1.462 ms` at `w=4`). Even `PHP(7,6)` peaks at `w=2` (`4.695 ms`, **1.86×** vs `v2`) and regresses at `w=4` (`8.030 ms`) due to worker scheduling overhead.
4. **Deterministic proofs & verification bottleneck:** Across all `UNSAT` runs, `v3-cnc(d=3)` produces **bit-identical proof sizes** regardless of worker count (`49,330` total proof clauses and `1,988,206` total DRAT bytes at `w=1`, `w=2`, and `w=4`). Notably, sequential **unified RUP/DRAT verification exceeds solve time** for every configuration: for `v3-cnc(d=3,w=4)`, total solve time is `322.082 ms` while RUP verification takes `989.152 ms` and DRAT verification takes `1,459.225 ms` (`2,448.377 ms` combined). In `R(3,4)_K9` alone, DRAT verification is `769.444 ms` vs `91.706 ms` solve time.

---

## 5. Reproducing the Benchmarks & External Solver Cross-Check

### Reproduce the Full Noether Suite

```bash
cd /home/antigravity/noether
./benchmarks/run_benchmarks.sh
```

By default, `run_benchmarks.sh`:
1. Builds `bin/noether` and `bin/noether-verify` with `CGO_ENABLED=0` if absent.
2. Exports all 23 DIMACS CNF files to `benchmarks/cnf/*.cnf`.
3. Runs `NOETHER_RUN_BENCH=1 NOETHER_BENCH_OUT_DIR=benchmarks NOETHER_BENCH_TIMEOUT_SEC=20 CGO_ENABLED=0 go test -v -count=1 -timeout 15m -run '^TestSATBenchmarkSuite$' ./benchmarks/...` to regenerate `benchmarks/results.csv` and `benchmarks/results.json`.
4. Exports and verifies the 6 representative DRAT proofs (`php_5_4`, `ramsey_3_3_k6`, `ramsey_3_4_k9`, `schur_s3_n14`, `vdw_2_3_n9`, `wr3_1_1_1_0_n24`) using `bin/noether-verify`.
5. Automatically runs any installed external solvers/verifiers (`cadical`, `kissat`, `minisat`, `drat-trim`, `cake_lpr`, `z3`, `cvc5`).

To run Go microbenchmarks directly without proof emission:

```bash
CGO_ENABLED=0 go test -bench='^BenchmarkSATv3$' -benchmem ./benchmarks/...
```

### Independent External Solver & Proof Checker Commands

On a machine with external SAT tools installed, cross-check the exported files in `benchmarks/cnf/`:

```bash
# CaDiCaL + drat-trim on representative UNSAT instances
cadical benchmarks/cnf/php_5_4.cnf /tmp/php_5_4.drat && drat-trim benchmarks/cnf/php_5_4.cnf /tmp/php_5_4.drat
cadical benchmarks/cnf/ramsey_3_3_k6.cnf /tmp/r33.drat && drat-trim benchmarks/cnf/ramsey_3_3_k6.cnf /tmp/r33.drat
cadical benchmarks/cnf/schur_s3_n14.cnf /tmp/schur14.drat && drat-trim benchmarks/cnf/schur_s3_n14.cnf /tmp/schur14.drat
cadical benchmarks/cnf/vdw_2_3_n9.cnf /tmp/vdw9.drat && drat-trim benchmarks/cnf/vdw_2_3_n9.cnf /tmp/vdw9.drat
cadical benchmarks/cnf/wr3_1_1_1_0_n24.cnf /tmp/wr3_24.drat && drat-trim benchmarks/cnf/wr3_1_1_1_0_n24.cnf /tmp/wr3_24.drat

# Kissat + drat-trim on the heaviest instance
kissat benchmarks/cnf/ramsey_3_4_k9.cnf /tmp/r34.drat && drat-trim benchmarks/cnf/ramsey_3_4_k9.cnf /tmp/r34.drat

# Verify Noether-exported DRAT proofs directly with drat-trim
drat-trim benchmarks/cnf/php_5_4.cnf benchmarks/cnf/php_5_4.drat
drat-trim benchmarks/cnf/ramsey_3_4_k9.cnf benchmarks/cnf/ramsey_3_4_k9.drat
drat-trim benchmarks/cnf/wr3_1_1_1_0_n24.cnf benchmarks/cnf/wr3_1_1_1_0_n24.drat

# Independently verify with formally verified cake_lpr (requires LRAT conversion via drat-trim -L)
drat-trim benchmarks/cnf/ramsey_3_4_k9.cnf benchmarks/cnf/ramsey_3_4_k9.drat -L /tmp/r34.lrat
cake_lpr benchmarks/cnf/ramsey_3_4_k9.cnf /tmp/r34.lrat
```

---

## 6. Threats to Validity

- **Single-VM shared timing noise:** All measurements were captured in a single run (`-count=1`) on a shared 4-vCPU VM (`Intel(R) Xeon(R) CPU @ 2.00GHz`, `nproc=4`). Sub-millisecond timings (18 of the 23 instances finish in `< 4 ms`) are highly sensitive to OS scheduling jitter, Go GC pauses, and VM neighbor contention (e.g., `R(3,3)_K5` spiking to `3.483 ms` at `w=4` despite `0` conflicts).
- **Small-to-medium combinatorial instances:** The suite contains 23 structured combinatorial formulas (ranging from `8` vars / `16` clauses in `Schur_S2_n4` to `456` vars / `15,518` clauses in `WR3(x+y+10=z)_n152`). Results do not necessarily extrapolate to industrial SAT Competition instances with tens or hundreds of thousands of variables, nor to harder multi-second/hour proof runs where clause-database reduction and parallel CnC dominate.
- **No live C/C++ external baseline on this host:** Because `cadical`, `cake_lpr`, `cvc5`, `drat-trim`, `kissat`, `minisat`, and `z3` were all absent on the benchmark VM, this report compares Noether versions (`v2`, `v3-glucose`, `v3-luby`, `v3-cnc`) against each other only. Noether is a pure-Go (`CGO_ENABLED=0`) solver built for self-contained, auditable proof generation—not to match the raw propagation throughput of SIMD/cache-tuned C/C++ industrial solvers like Kissat or CaDiCaL.
- **Proof-emission & internal-verifier coupling:** Timing runs were performed with `EmitProof: true` and `EmitDRAT: true`, which measures proof-emitting performance rather than pure decision speed (`BenchmarkSATv3` uses `EmitProof: false`). Additionally, UNSAT proofs were verified by Noether's own checkers rather than an independent third-party checker such as `drat-trim` or `cake_lpr`.
