# Noether v3.0 — Locked Scientific Value, TCB Minimization, SAT Scalability, Trustworthy AI & Discovery Architecture

> **Status:** LOCKED (v3.0 Wave 1 Complete)
> **North Star:** *"Every mathematical answer should come with evidence of why it is correct."*
> **Repo:** `/home/antigravity/noether/` | **Binaries:** `bin/noether`, `bin/noether-verify` | **Go:** `1.24.3` (`CGO_ENABLED=0`, zero external deps)

---

## 1. Non-Negotiable Invariants (v1 + v2 Preserved)

1. **Zero external Go dependencies:** `go list -m all` → `noether`; `CGO_ENABLED=0` static binaries.
2. **All 53 existing `./scripts/verify.sh` checks + `CGO_ENABLED=1 go test -race -count=1 ./...` (31+ pkgs, 0 races)** remain 100% green.
3. **`internal/sat/rup/rup.go` FROZEN:** untouched at **`148 LOC`** (`<150` ceiling, imports `fmt`, `slices` only).
4. **`internal/kernel/` import boundary FROZEN:** strictly Go stdlib + `{noether/internal/diag, noether/internal/num, noether/internal/sat/rup}`. Zero new imports.
5. **100% Scientific Honesty:** never confuse working demos with full-language formal verification; never claim absolute priority without exhaustive archival check; explicitly separate `raw` (zero-trust-gap pure RUP) vs `sym_broken_rat` (RAT-checked color-permutation symmetry breaking); disclose absent host tools (`cadical`, `kissat`, `minisat`, `drat-trim`, `cake_lpr`, `z3`, `cvc5`, `pdflatex`).

---

## 2. Exact v3.0 Acyclic Package Import DAG (0 Cycles)

- **L0 (stdlib only):** `internal/diag`, `internal/dim`, **`internal/drat` (NEW, `<=300 LOC`)**, `internal/num`, `internal/par`, `internal/plot`, `internal/sat/rup` (**148 LOC, FROZEN**)
- **L1:** `internal/ast`, `internal/kernel` (stdlib + `{diag, num, sat/rup}`), `internal/linalg`, `internal/sat` (adds `cnc.go`, `encoders.go`; imports `sat/rup`, `drat`), `internal/sim`, `internal/sym`, `internal/tensor`, `internal/token`
- **L2:** **`cmd/noether-verify` (NEW standalone TCB binary — strictly stdlib + `{diag, num, sat/rup, drat, kernel}`!)**, `internal/lexer`, `internal/ode`, `internal/pde`, `internal/quantum`, `internal/revad`, `internal/smt`, `internal/value`
- **L3:** `internal/bmc`, `internal/fmt`, `internal/parser`
- **L4:** `internal/loader`
- **L5:** `internal/types`
- **L6 (decoupled siblings):** `internal/eval`, `internal/vm`
- **L7:** **`internal/aibridge` (NEW — `{loader, types, eval, vm, kernel, diag, value}` + stdlib `net/http` outside sandbox only; NEVER imported by `eval`/`vm`/`kernel`)**, `internal/repl`
- **L8:** `cmd/noether` (adds `verify-ai`, `export-cnf`, `solve-dimacs`, `discover`)

---

## 3. Priority 1: Minimal TCB (`internal/drat`, `cmd/noether-verify`), Kernel Hardening & Corruption Fuzzing

### 3.1 `internal/drat` (stdlib-only, target `<=300 LOC`)
- **DIMACS (`ParseDIMACS`, `FormatDIMACS`):** 0-indexed `int32` encoding `((v-1)<<1)|sign` matching `sat/rup` with zero cross-import. Parse via `strconv.ParseInt(tok,10,64)`; reject `math.MinInt64`, `|lit|>numVars`, `numVars>1_000_000`, `numClauses>10_000_000`, duplicate `p cnf`, missing header, unterminated clause, or mid-clause `%`. Handle `c` comments, blank lines, empty clause `0`, `%` EOF. Deduplicate lits; ignore tautologies in active DB.
- **ASCII DRAT (`ParseDRAT`, `FormatDRAT`, `Verify`):** Steps `{Delete bool, Clause []int32}` (`<lits> 0` add, `d <lits> 0` delete). Canonical-keyed multiset `counts[key]` + occurrence lists `occ[lit]` so duplicate adds/deletes stay sound. Reject dangling deletes by default (`AllowDanglingDelete: false`).
  - **RUP:** Assume `¬l` for all `l∈C`; BCP trail mark/rewind must conflict.
  - **RAT (pivot `p = C[0]`):** If non-empty & not RUP, assume `¬C`; for every active `D` with `¬p∈D`, if `C ∪ (D \ {¬p})` is non-tautological, save trail, assume `¬(D \ {¬p})`, require BCP conflict, restore. Require explicit terminal `[]`.
  - **Bounds:** `Options{MaxVars, MaxClauses, MaxSteps, MaxPropSteps, Deadline}` checked every 1024 steps.
- **Purity gate:** `TestDRATTCBBoundAndStdlibOnly` enforces non-test LOC `<=300` and imports `⊆ std`.

### 3.2 `cmd/noether-verify` → `bin/noether-verify`
- **Strict transitive allowlist (`TestNoetherVerifyImportPurity` via `go list -deps`):** Go stdlib + `{noether/cmd/noether-verify, noether/internal/diag, noether/internal/num, noether/internal/sat/rup, noether/internal/drat, noether/internal/kernel}`. ZERO parser, lexer, AST, types, eval, VM, `sat`, `smt`, `sym`, `pde`, `quantum`, `bmc`, or `aibridge`.
- **CLI modes:** `--cert <f.json>`, `--dimacs <f.cnf> --drat <f.drat>` (`--allow-dangling-delete`), `--dimacs <f.cnf> --model <m.json>`, `--batch <dir-or-list>`, `--tcb-info` (prints TCB pkgs + binary SHA-256), `--json`. Exit: `0` valid, `1` invalid/tampered, `2` usage.

### 3.3 Real v2 Kernel Soundness Fixes (`dev3-kernel-harden`, zero new imports)
From the v2 TCB audit (13,793 / 79,011 non-test LOC = 17.5% incl. `diag`/`num`/`rup`/`kernel`; `kernel` = 8,930 LOC, `29` rules = 18 v1 + 11 v2):
1. **Quantum `tol` bound (`verify_v2.go:2962,3283`):** enforce `0 <= tol <= 0.1` (reject `1e300`, `NaN`, `Inf`, `<0`).
2. **Ideal goal binding (`verify_v2.go:124,149`):** reject empty `o.Goal` in `checkGoalBindsIdeal` and bind all generators.
3. **Sub-proof semantic binding (`verify_v2.go:3556-3558,3685,3726,3775,3918`):** close `checkSmtSubProofBindsVars` bypass for non-`SmtUnsat` rules and tighten `goalContainsAny` so unrelated `PolyEq("x==x")` cannot impersonate `BmcCert`/`SynthCert`/`LoopInvariant` sub-proofs.
4. **Interval `REFUTED` domain check (`verify.go:981-998`):** verify counterexample witness lies inside the goal domain box.
5. **ODE step-count cap (`verify_v2.go:2397`):** enforce `<= 100_000` steps.
6. **`SmtModel` duplicate var & `bv` atom eval (`verify_v2.go:1215,1278`):** reject duplicate `a.Var` and reject `"bv"` atoms routed through rational `evalBoolExpr`.
7. **`verifyGapFreeCover` `d == 0` (`verify_math.go:1918`):** reject empty/zero-dim degenerate cover.
8. **Unique `Obligation.ID` (`verify.go:264-301`)** + 64-hex `SourceSHA256` format check (when non-empty).
9. *(Honestly disclosed in `docs/TCB_AUDIT.md`, NOT overstated)*: Go compiler/runtime/`math/big`, front-end-to-`o.Goal` translation, self-reported float64 `CheckedSim`/`PdeMonitor`/`RuntimeCheck` metrics, `bpsw` primality, full language semantics.

### 3.4 Corruption & Mutation Fuzz Matrix (`tests/cert_mutation_fuzz_test.go`)
Covers ALL **29 rules** under `defer recover()`: JSON/envelope tampering (dup/case-variant keys, trailing tokens, depth>128, flipped digest, status promotion), schema downgrade (`cert/v2` rules inside `cert/v1`, top-level & nested), **digest-recomputed semantic forgeries** for every rule (dropped RUP/DRAT clause, mutated witness/cofactor/`farkas_y`/LU/charpoly/Krawczyk/ODE hull/`tol=1e300`/BMC trace/sub-proof swap/`Induction1D` base), boundary/overflow values (`MinInt64`, `1e100001`, `prec=52/4097`, `num_vars=-1/>1e6`). Invariant: **100% rejection, 0 false accepts, 0 panics**.

---

## 4. Priority 2: Research-Grade SAT v3, DRAT, Verified Parallel CnC & Benchmarks

### 4.1 Upgraded CDCL (`internal/sat/cdcl.go` + `contract.go`)
- **API:** `SolveOptions{Mode: "v2"|"v3", EmitProof, EmitDRAT bool, Restart: "glucose"|"luby", MaxConflicts, MaxDecisions int64}` and `SolveWithOptions(f CNF, th Theory, opts SolveOptions) Result`. Default `Solve`/`SolveWithBudget`/`SolveWithTheory` to `"v2"` so benchmarks compare **live `"v2"` vs `"v3"` vs `"v3-cnc"`** apples-to-apples! Extend `Result` with `DRATTrace []drat.Step`, `Restarts`, `LearnedClauses`, `DeletedClauses`, `GlueClauses int64`, `PeakHeapBytes uint64`. Fix `>=` budget off-by-one (`L247, L345`).
- **v3 Features:**
  - **Glucose LBD:** zero-alloc timestamp array `lbdSeen []uint32` counting distinct `level[v]` in each learned clause.
  - **Tiered DB Reduction:** keep originals, binaries (`len==2`), Core glue (`lbd<=2`), Tier-2 (`3<=lbd<=6` if `used>0`, clear flag on GC), and locked reason clauses. At `decisionLevel()==0` / restart when `activeLearned > reduceLimit` (init `2000`, grow `×1.5`), tombstone weaker half (`clauses[cid] = nil`).
    - *RUP mode:* append-only, **never** emit deletes (monotonicity guarantees soundness).
    - *DRAT mode:* emit `d <clause> 0` only for unlocked non-original `len>2 && lbd>2` (no duplicate live copies).
  - **Glucose EMA Restarts (CORRECT SIGN!):** `fastAvg` (`α=1/32`), `slowAvg` (`α=1/16384`). After `>=100` conflicts since restart, restart iff **`fastAvg * 0.8 > slowAvg`** (i.e., `fastAvg > 1.25 * slowAvg`, short-term LBD ≥25% worse than long-term!). Block restart if `trailLen > 1.4 * trailSlowAvg` (`α=1/5000`). Keep Luby (`lubyBase=100`) selectable.
  - **Recursive 1-UIP Minimization:** `minSeen []uint32` + `abstractMask uint64`. Keep `C[0]`; prune `l∈C[1:]` if every `q∈reason[var(l)]\{¬l}` is DL 0, in `C`, or recursively redundant (strictly RUP directly — `¬C' ⊢_UP ¬C ⊢_UP ⊥`!).
  - **BCP Fast-Path & VSIDS:** watch blocking literal `{cid, blocker}`, binary-clause direct enqueue, EVSIDS decay ramp `0.80→0.95`, phase saving + periodic rephasing.

### 4.2 Verified Parallel Cube-and-Conquer (`internal/sat/cnc.go`)
- `SolveParallelCnC(f CNF, opts CnCOptions) Result` (`Depth d`, `Workers ∈ [1, GOMAXPROCS]`, `ProofMode: ProofModeRaw | ProofModeSymBrokenRAT`, `SymClauses []rup.Clause`).
- Deterministic complete binary decision tree of depth `d` (`m <= 2^d` disjoint cubes, zero skipped branches). Bounded worker pool with `context.WithCancel`, isolated `cdclSolver` per cube (`-race` clean). Enqueue cube assumptions `l_1..l_k` at decision level 0 (`reason = -1`).
- **Unified Zero-Trust-Gap Proof (`ProofModeRaw`):**
  1. Each leaf `i` prefixes every learned clause `L_t` as `dedup(¬c_i ∨ L_t)` (skip tautologies); leaf conflict (incl. DL-0 unit conflict) emits `¬c_i`.
  2. Concatenate leaves in deterministic DFS order.
  3. Post-order emit internal binary resolvents (`¬p ∨ v` and `¬p ∨ ¬v` ⇒ `¬p`, 1-step RUP), ending at `[]`.
  4. Verified identically by untouched `rup.VerifyUNSAT`, `internal/drat.Verify`, and `bin/noether-verify`!
- **`SAT` short-circuit:** cancel siblings, `wg.Wait()`, return lowest-index verified model. **`ProofModeSymBrokenRAT`:** prepend `SymClauses` as explicit RAT steps verified strictly by `internal/drat.Verify` (rejected by pure RUP by design).

### 4.3 Combinatorial Encoders (`internal/sat/encoders.go`)
Reuse `RamseyCNF` (`tseitin.go`) and `FormatDIMACS` (`dimacs.go`). Add:
- `PHP(n, m int) CNF`
- `SchurCNF(n, colors int, weak, wlogFirstZero bool) CNF`
- `GeneralizedRadoCNF(n, colors, a, b, c, d int, distinct, wlogFirstZero bool) CNF` (models `ax + by + d = cz`, `1<=x,y,z<=n`, `int64` overflow guard, dedup `y>=x` when `a==b`, `v_{i,c}=(i-1)*colors+c`)
- `VanDerWaerdenCNF(n, colors, k int) CNF` & `VanDerWaerdenAsymCNF(n int, ks []int) CNF` (`W(2,3)=9`, `w(2;3,4)=18`, **`W(3,3)=27`**, `W(2;3,6)=32`, `W(2;4,4)=35`)
- `GraphColorCNF(n int, edges [][2]int, k int) CNF`
- `ExportDIMACS(f CNF, path string) error`

### 4.4 Benchmark Suite (`benchmarks/`)
`benchmarks/sat_bench_test.go` + `benchmarks/run_benchmarks.sh`: live `"v2"` vs `"v3"` vs `"v3-cnc"` (1/2/4 workers on 4 vCPU Xeon 2.00GHz) across `PHP(4..7)`, `R(3,3)`, `R(3,4)`, `Schur S(2)/S(3)`, `W(2,3)=9`, `w(2;3,4)=18`, `W(2;3,6)=32`, `W(2;4,4)=35`, `WR_3` representatives. Record `wall_ms`, `conflicts`, `conflicts_per_sec`, `restarts`, `learned`, `deleted`, `glue`, `peak_heap_bytes`, `proof_clauses`, `drat_bytes`, `rup_verify_ms`, `drat_verify_ms`, and export `benchmarks/cnf/*.cnf` + `.drat` for external `cadical`/`kissat`/`drat-trim`/`cake_lpr` cross-check.

---

## 5. Priority 3: Trustworthy AI Bridge (`internal/aibridge` + `noether verify-ai`)

- **CLI (`cmd/noether`):** `noether verify-ai [--mode=auto|json|ndjson|rpc] [--file=<p>] [--worker] [--allow-import=<dirs>] [--demo-loop] [--swarm] [--batch] [--max-turns=N] [--workers=N] [--trace=<p>] [--json]`.
- **Verified swarm (`--swarm`, `internal/aibridge/swarm.go`):** Planner, proposer, verifier, repairer, and assessor hand off in that order. The only execution tool is `VerifyRequest`. The repairer may forward `repair_hints` and may not issue a verdict. The assessor copies `Response.Status` and accepts `PROVED`, `CERTIFIED`, or `REFUTED` only when `cert_valid` and `tcb_verified` are both true. `--max-turns` is a hard budget from 1 to 32; exhausting it before the proposer finishes halts with `honest=false`. A proposer that finishes exactly at the budget halts as `complete`. `--trace` writes the handoff audit as JSON Lines. `--batch` verifies independent NDJSON requests, optionally with 1..8 workers, and returns responses in input order. Malformed lines stay `INVALID` and are not upgraded.
- **Schemas:** Strict JSON decoder (reject dup keys, depth `>128`, trailing tokens, 1 MiB frame cap).
  - Request: `{id, mode: "program"|"conjecture"|"witness", source, cert_json?, strategy?, limits?: {max_steps, max_depth, max_mem_mb, timeout_ms}, strict?: bool}`.
  - Response: `{id, status: "PROVED"|"REFUTED"|"CERTIFIED"|"BOUNDED"|"CHECKED"|"UNKNOWN"|"INVALID", cert_valid: bool, cert_digest, tcb_verified: bool, counterexample?, witness?, stdout_excerpt?, diagnostics[], repair_hints[], metrics: {wall_ms, steps, engine}}`.
- **Real Hard Sandbox (no fake flags!):**
  - `Sandbox: bool` in `eval.Options` / `vm.Options` / `loader.LoadOptions`: blocks `plot_svg`/`plot_curve_svg`/`plot_heatmap_svg` (`E_SANDBOX_DENIED`) in both tree & VM, blocks FS `import` (`E_SANDBOX_DENIED` unless explicitly allowlisted), forces `par_*` onto single shared `Meter` (or `workers=1`), bounds `Stdout` (`1 MiB`), propagates `context.Context` cancellation into `Meter.Step`/VM loop/solver loops, wires `MaxAllocBytes` (`256 MiB` default) into `eval`/`vm`/`value.Meter`.
  - Child-process isolation: `--worker` self-exec via `exec.CommandContext` + `syscall.Setrlimit` (`RLIMIT_CPU`, optional `RLIMIT_AS`) + `debug.SetMemoryLimit` so runaway `big.Int`/`tensor`/kernel loops are killed cleanly at OS level!
- **Mandatory TCB Re-verification:** Serialize emitted cert → fresh `kernel.UnmarshalCert` → `kernel.Verify` strictly via `internal/kernel` (set `cert_valid` & `tcb_verified` solely from TCB result; downgrade mismatch to `INVALID`).
- **Deterministic `repair_hints`:** Mapped from `E_DIM_MISMATCH`, `E_VC_REFUTED`, `E_VC_UNPROVED`, `E_PROMO_UNCERTIFIED`, `E_SANDBOX_DENIED`, `E_STEP_LIMIT`, `E_OOM`, `E_TIMEOUT`, `E_CERT_*`, `E_PARSE_*`/`E_TYPE_*`.
- **Discovery Loop:** `internal/aibridge/proposer.go` (deterministic offline proposer cycling false→`REFUTED`→repaired→`PROVED`, dim bug→`E_DIM_MISMATCH`→fixed, true SOS/Euler-line/`R(3,3)`→`PROVED`) + `proposer_http.go` (optional stdlib `net/http` OpenAI-compatible client via `NOETHER_AI_ENDPOINT`/`NOETHER_AI_API_KEY`/`NOETHER_AI_MODEL`, outside sandbox only). Exercised by `examples/14_ai_conjecture_verify_loop.noe` + `scripts/ai_conjecture_demo.sh`.

---

## 6. Priority 4: Certified Computational Discovery Campaign (`discoveries/`)

**Campaign: Complete 3-Color Weak (Distinct-Variable) Rado Numbers $WR_3(ax + by + d = cz)$** (30 grid entries + 7 validation anchors = 37 certified exact values; `~18.5s` even on v2 baseline!):
- **Track A (15 homogeneous coprime, distinct $x,y,z$):** `(1,1,1)=24`, `(1,1,2)=27`, `(1,1,3)=99`, `(1,2,1)=58`, `(1,2,2)=24`, `(1,2,3)=29`, `(1,3,1)=118`, `(1,3,2)=81`, `(1,3,3)=30`, `(1,3,4)=54`, `(2,2,3)=90`, `(2,3,2)=73`, `(2,3,3)=40`, plus $a+b=c$ boundary `(1,4,5)=55`, `(2,3,5)=48`.
- **Track B (15 weak shifted Schur $WR_3(x+y+c=z)$, $c \in \{-4..10\}$):** `22, 21, 24, 25, 24, 35, 48, 61, 74, 87, 100, 113, 126, 139, 152`. For $c\in\{1..10\}$ the certified values match the published theorem $WR_2(3,c)=13c+22$ (Boza, Marín, Revuelta, and Sanz, 2019). Noether's certificates check those instances; they do not reprove the theorem for every $c>0$.
- **Track C (7 literature anchors + $WR_2$ shift check):** $R_3(x+ky=z)$ ($k=1..4$: `14,43,94,173`), $R_3(x+y=3z)=54$, $W(2;3,6)=32$, $W(2;4,4)=35$ (+ $WR_2(x+y+c=z)$, $c=0..4$: `9,12,16,20,24`).
- **Artifacts (`/home/antigravity/noether/discoveries/`):**
  - `results.json` (fields: `id, family, params, n, verdict, status, solve_ms, verify_ms, rup_clauses, drat_bytes, proof_mode["raw"|"sym_broken_rat"], literature_status["literature-validated"|"newly-certified-grid-entry"|"frontier-bound"], literature_ref, cnf_path, drat_path, model_path, cert_path, cert_digest, verified_by_noether_verify`).
  - `RESULTS.md` (zero-skipped-cells tables + honesty legend; never claim unverified absolute priority!).
  - `proofs/{track_a,track_b,track_c}/<id>.{cnf,drat,cert.json,model.json}`.
- **Exactness pair:** Every entry proves BOTH `n = M - 1` (`SAT` model verified by `bin/noether-verify`) AND `n = M` (`UNSAT` `.cnf` + `.drat` + `.cert.json` verified by `bin/noether-verify`!). Use `proof_mode: "raw"` wherever fast (`<2s`); if WLOG `c(1)=0` is used, record `"sym_broken_rat"` and include `c(1)=0` as a RAT-verified step in `.drat`!

---

## 7. Priority 5: Paper, Reproducibility & Artifact Contract

- **Paper (`paper/noether_paper.{md,tex}`):** Target *TACAS*/*CADE*/*ITP* (tool/system) or *Experimental Mathematics* (certified tables) / *JAR*. Honest complementary matrix vs Lean 4+Mathlib4, Coq/Rocq, Isabelle/HOL, CaDiCaL/Kissat+DRAT-trim/`cake_lpr`, Z3/cvc5+Alethe, Dafny/F\*/LiquidHaskell, SageMath/SymPy/Arb/MPFI, AlphaProof/FunSearch/AlphaEvolve/DSP/LLM-Modulo (19 verified citations in #271).
- **`docs/TCB_AUDIT.md`:** Exact LOC, transitive imports of `bin/noether-verify`, what IS verified vs runtime-checked/bounded vs NOT formally proved.
- **`scripts/reproduce_paper.sh`:** One command (exit `0` all verified, `1` fail, `2` missing artifact):
  1. Zero-dep guard & `CGO_ENABLED=0` build of `bin/noether` + `bin/noether-verify`.
  2. TCB purity & corruption fuzz tests.
  3. Live v2-vs-v3-vs-CnC SAT benchmarks (`benchmarks/`).
  4. AI conjecture-verify demo (`scripts/ai_conjecture_demo.sh`).
  5. Re-verify EVERY entry in `discoveries/results.json` via `bin/noether-verify`.
  6. Emit summary report (`discoveries/verify_report.txt`).

---

## 8. Non-Overlapping Wave 2A / 2B / Wave 3 File-Ownership Map (≤12 Slots/Phase)

### Wave 2A — Code, TCB Hardening & Sandbox (12 `dev3-*` slots; Step 2A.0 stubs `internal/sat/contract.go` & `internal/drat/contract.go` first!)
| # | Worker | Exclusive Owned Paths |
|---:|---|---|
| 1 | `dev3-drat` | `internal/drat/{contract.go,drat.go,drat_test.go}` |
| 2 | `dev3-noether-verify` | `cmd/noether-verify/{main.go,batch.go,main_test.go}` |
| 3 | `dev3-sat-v3` | `internal/sat/{contract.go,cdcl.go,dimacs.go,sat_test.go}` *(`rup/rup.go` & `tseitin.go` untouched!)* |
| 4 | `dev3-sat-cnc` | `internal/sat/{cnc.go,cnc_test.go}` |
| 5 | `dev3-sat-encoders` | `internal/sat/{encoders.go,encoders_test.go}` |
| 6 | `dev3-kernel-harden` | `internal/kernel/{verify.go,verify_math.go,verify_v2.go,v3_audit_test.go}` *(zero new imports!)* |
| 7 | `dev3-sandbox-eval` | `internal/value/meter.go`, `internal/loader/loader.go`, `internal/eval/{contract.go,session.go,builtins.go,builtins_v2.go,par_v2.go,vm_bridge.go}`, `internal/vm/{vm.go,contract.go}` |
| 8 | `dev3-aibridge` | `internal/aibridge/{contract.go,verify.go,proposer.go,proposer_http.go,sandbox.go,aibridge_test.go}` |
| 9 | `dev3-cli-v3` | `cmd/noether/{main.go,cmd_v3.go,cli_v3_test.go}`, `Makefile` |
| 10 | `dev3-demo14` | `examples/14_ai_conjecture_verify_loop.noe`, `testdata/fail/14_*`, `scripts/ai_conjecture_demo.sh` |
| 11 | `dev3-tests-v3` | `tests/cert_mutation_fuzz_test.go`, `tests/v3_gates_test.go` *(leaves `tests/soundness_test.go` untouched!)* |
| 12 | `dev3-verify-sh` | `scripts/verify.sh` *(keeps all 53 v2 checks untouched + appends v3 gates `[9/10]`–`[10/10]`)* |

### Wave 2B — Benchmarks, Discovery Campaign & Full Verification (7 `ops3-*` slots; runs after Wave 2A binaries compile cleanly!)
1. `ops3-bench` → `benchmarks/{sat_bench_test.go,run_benchmarks.sh,cnf/*,results.csv,results.json}`
2. `ops3-disc-a` → `discoveries/proofs/track_a/*`, `discoveries/logs/track_a.log` (15 homogeneous `WR_3` pairs)
3. `ops3-disc-b` → `discoveries/proofs/track_b/*`, `discoveries/logs/track_b.log` (15 shifted `WR_3` pairs)
4. `ops3-disc-c` → `discoveries/proofs/track_c/*`, `discoveries/logs/track_c.log` (7 validation anchors + `WR_2` shift check)
5. `ops3-demo-ai` → runs `scripts/ai_conjecture_demo.sh` + `bin/noether fmt --check` → `discoveries/logs/ai_demo.log`
6. `ops3-repro` → `scripts/reproduce_paper.sh` + aggregates `discoveries/results.json` + runs `bin/noether-verify --batch discoveries/proofs/` + `./scripts/verify.sh` → `discoveries/verify_report.txt`

### Wave 3 — Adversarial QA, Docs & Paper (9 active + 3 `fix3-*` buffer = 12 slots max)
- **QA (3):** `qa3-redteam-tcb`, `qa3-fuzz-sat`, `qa3-ai-sandbox`
- **Docs & Paper (6):** `synth3-tcb` (`docs/TCB_AUDIT.md`), `synth3-paper-md` (`paper/noether_paper.md`), `synth3-paper-tex` (`paper/noether_paper.tex`), `synth3-bench` (`benchmarks/README.md`), `synth3-results` (`discoveries/RESULTS.md`), `synth3-readme` (`README.md`)
- **Buffer (3):** `fix3-1..3`
