# Noether v3.0: A Zero-Dependency Proof-Producing Scientific Environment with Minimal TCB, Verified Parallel Cube-and-Conquer SAT, and a Sandboxed AI Conjecture–Verify Bridge

**Authors:** Noether Project Contributors — Autonomous Multi-Agent Research Artifact  
**Artifact Version:** Noether v3.0 (`go1.24.3`, `linux/amd64`, `CGO_ENABLED=0`, zero external Go dependencies)  
**Primary Target Venues:** *TACAS* (Tool Paper) / *CADE*–*ITP* (System Description) / *Experimental Mathematics* / *Journal of Automated Reasoning*  
**Date:** December 20, 2026

---

## Abstract

Scientific computing workflows routinely separate *computation* from *justification*: numerical integrators, symbolic algebra systems, SAT/SMT solvers, and LLM-based conjecture generators produce answers whose correctness depends on trusting large, heterogeneous codebases. **Noether v3.0** explores a complementary point in the design space guided by one principle: *every mathematical answer should come with evidence of why it is correct*. Compiled as a single static, zero-dependency Go 1.24.3 binary (`bin/noether`, 13.85 MB, 86,235 non-test Go LOC across 129 files), Noether integrates SI dimensional checking, exact rational/interval arithmetic, computer algebra and Gröbner bases, CDCL/Cube-and-Conquer SAT with RUP/DRAT proof emission, embedded DPLL(T), and bounded scientific checks behind an isolated, standalone trusted verifier binary (`bin/noether-verify`, 4.77 MB, 15,734 non-test Go LOC across 6 packages, or 18.25% of the codebase).

We present four contributions evaluated strictly on reproducible offline artifacts:
1. **Minimal TCB and Soundness Audit:** A standalone verifier (`cmd/noether-verify`) enforcing a strict transitive stdlib-plus-5-package import allowlist, checking 29 proof rules across `cert/v1` (18 rules) and `cert/v2` (11 rules), pure RUP (`internal/sat/rup/rup.go`, frozen at 148 LOC), and ASCII DRAT (`internal/drat`, 297 LOC), hardened against 8 concrete v2 soundness defects and exercised by systematic digest-recomputed mutation fuzzing (`tests/cert_mutation_fuzz_test.go`). We explicitly document a three-tier trust boundary separating kernel-verified rules, runtime-checked/bounded claims, and unproved gaps (Go compiler/runtime, frontend-to-goal lowering, `float64` metrics, and `bpsw` primality).
2. **Research-Grade CDCL and Verified Parallel Cube-and-Conquer (CnC):** An upgraded SAT engine (`v3-glucose`, `v3-luby`, `v3-cnc`) with Glucose LBD clause-DB reduction, EMA restarts, recursive 1-UIP minimization, and deterministic binary CnC assembling a *single unified proof* verified by pure RUP and DRAT. On 23 combinatorial benchmarks (138 total runs, 138/138 verified), `v3-cnc(d=3,w=4)` cuts aggregate wall time from 661.786 ms (`v2`) to 322.082 ms (2.055× aggregate speedup; 5.20× on `R(3,4)_K9`), while we honestly report geomean slowdown (`0.471×`) on sub-millisecond formulas and conflict blowup on shifted weak Rado instances.
3. **Sandboxed AI Conjecture–Verify Bridge:** A protocol-level interface (`noether verify-ai`, supporting JSON, NDJSON, RPC, and `--worker` subprocess isolation with `RLIMIT_CPU` and `debug.SetMemoryLimit`) enforcing hard step, depth, memory, stdout, and import/SVG sandboxing, mandatory TCB re-verification, and deterministic `repair_hints`.
4. **Certified Computational Discovery Campaign:** An 84-entry (42 exact `(M−1 SAT, M UNSAT)` pairs) all-`raw` pure-RUP campaign spanning 7 combinatorial families (`WR_3(ax+by=cz)`, `WR_3(x+y+c=z)`, `R_3(x+ky=z)`, `R_3(x+y=3z)`, `W(2;3,6)`, `W(2;4,4)`, and `WR_2(x+y+c=z)`), totaling 775,926 RUP proof clauses and 36,803,113 DRAT bytes. All 84 entries (168/168 TCB checks across 252 artifact files, 0 orphans) pass independent `bin/noether-verify` verification. We distinguish 28 `literature-validated` entries from 56 `newly-certified-grid-entry` entries without claiming unverified priority. The certified instances `WR_3(x+y+c=z) = 13c + 22` for `c = 1..10` match the published theorem of Boza, Marín, Revuelta, and Sanz (2019). Those certificates check the instances; they do not reprove the general theorem.

---

## 1. Introduction & Design Philosophy

Modern mathematical software excels inside deep silos. Interactive theorem provers such as Lean 4 [1] (with Mathlib [2]) and Isabelle/HOL [3] deliver expressive foundations and machine-checked metatheory, yet carry substantial proof-engineering overhead for exploratory scientific scripts. Industrial SAT solvers such as CaDiCaL and Kissat [6] paired with DRAT-trim [4] and `cake_lpr` [5] achieve unmatched throughput and binary-verified proof checking, yet expect low-level DIMACS inputs disconnected from dimensional physics, exact polynomial ideals, or iterative conjecture loops. Symbolic and numerical libraries such as SymPy [12], Arb [13], and MPFI [14] provide rich mathematical coverage, yet do not natively emit unified proof certificates spanning algebraic identities, interval enclosures, and clausal refutations.

**Noether v3.0** targets the narrow complementary niche between these ecosystems:

> *Every mathematical answer should come with evidence of why it is correct.*

Rather than replacing dedicated proof assistants, industrial C/C++ solvers, or specialized CAS libraries, Noether packages a cohesive, zero-dependency, offline workflow into two static Go binaries built with `CGO_ENABLED=0`:

- `bin/noether` (`13,849,713` bytes, `14M` on disk; SHA-256 `d8b45386e3b40acdb4d0766f089e79837fb2ec34e862b17a298794cd83e11a7e`): the full language toolchain, tree-walking and bytecode VM engines, computer algebra and Gröbner module, dimensional analysis, interval/ODE/PDE/quantum modules, CDCL/CnC SAT and DPLL(T) solvers, CNF encoders, discovery harness, and AI verification bridge.
- `bin/noether-verify` (`4,771,031` bytes, `4.6M` on disk; SHA-256 `756b27caa0d8efe2984baa007dbf1ebaf70e0986933b067a233e509835b712b3`): a standalone, strictly isolated trusted verifier that imports *only* the Go standard library and five low-level packages—never the parser, lexer, AST, type checker, evaluators, SAT/SMT solvers, CAS, PDE/quantum engines, or AI bridge.

Across the entire non-test Go source tree (`cmd/` and `internal/`), Noether v3.0 comprises **86,235 LOC** in **129 files**, with zero external Go modules (`go.mod` contains only `module noether` and `go 1.24.3`). This design supports deterministic offline reproduction and clean separation between *untrusted search/execution* and *independent verification*.

---

## 2. Minimal Trusted Computing Base & Soundness Audit

### 2.1 Standalone Verifier & Exact TCB Footprint

In v3.0, proof verification is factored into the standalone executable `bin/noether-verify` (`cmd/noether-verify`). Its CLI exposes `--cert <file>`, `--dimacs <file> --drat <file>` (with optional `--allow-dangling-delete`), `--dimacs <file> --model <file>`, `--batch <dir|manifest>`, `--tcb-info`, and `--json`, returning exit code `0` for valid, `1` for invalid/tampered, and `2` for usage errors.

Table 1 reports the exact non-test Go LOC of every package reachable from `./cmd/noether-verify`, verified directly via `go list -f '{{.Deps}}' ./cmd/noether-verify` and enforced continuously by `TestNoetherVerifyImportPurity` and `TestDRATTCBBoundAndStdlibOnly` in [v3_gates_test.go](file:///home/antigravity/noether/tests/v3_gates_test.go).

| TCB Package | Files | Non-Test LOC | Role & Import Constraint |
|---|---:|---:|---|
| `cmd/noether-verify` | 2 (`main.go`, `batch.go`) | 1,024 | Standalone CLI, batch manifest verifier, `--tcb-info` |
| `internal/diag` | 1 (`contract.go`) | 176 | Diagnostic span/code data types (stdlib only) |
| `internal/num` | 8 | 4,539 | Exact `big.Int`/rational, interval, complex, root, prime, Collatz, transcendental primitives (stdlib only) |
| `internal/sat/rup` | 1 (`rup.go`) | 148 | **Frozen** append-only RUP checker (`<150` LOC ceiling; imports `fmt`, `slices` only) |
| `internal/drat` | 2 (`contract.go`, `drat.go`) | 297 | DIMACS parser & ASCII DRAT (RUP+RAT) checker (`<=300` LOC ceiling; stdlib only) |
| `internal/kernel` | 8 | 9,550 | `cert/v1` + `cert/v2` schema, SHA-256 digest, 29 rule checkers (`diag`, `num`, `sat/rup` + stdlib) |
| **Total TCB** | **22** | **15,734** | **18.25% of 86,235 total non-test Go LOC (129 files)** |

Note on internal purity: `internal/kernel` imports *only* Go standard library packages plus `noether/internal/diag`, `noether/internal/num`, and `noether/internal/sat/rup`; `internal/drat` imports only `fmt`, `io`, `slices`, `strconv`, `strings`, `time`; and `internal/sat/rup` imports only `fmt`, `slices`. No higher-level compiler, VM, solver, or networking package lies in the transitive dependency closure of `bin/noether-verify`.

### 2.2 Epistemic Statuses and the 29 Proof Rules

Every certificate obligation in [contract.go](file:///home/antigravity/noether/internal/kernel/contract.go) carries one of six explicit epistemic statuses—`PROVED`, `REFUTED`, `CERTIFIED`, `BOUNDED`, `CHECKED`, or `UNKNOWN`—preventing finite checks or simulations from silently masquerading as universal proofs. The kernel checks **29 named proof rules**:

- **`cert/v1` (18 rules):** `Refl`, `Sym`, `Trans`, `Cong`, `PolyEq`, `LinArith`, `IntervalBound`, `SatUnsatRup`, `SatModel`, `BoundedForall`, `Induction1D`, `PrimeCert`, `SOS`, `BuckinghamPi`, `CheckedSim`, `RuntimeCheck`, `CollatzSieve`, `CollatzRange`.
- **`cert/v2` (11 rules):** `GrobnerIdeal`, `Nullstellensatz`, `SmtUnsat`, `SmtModel`, `MatCert`, `OdeEnclosure`, `QuantumCert`, `PdeMonitor`, `BmcCert`, `SynthCert`, `LoopInvariant`.

Each `Cert` envelope stores `schema`, `lang`, `source_sha256`, `generated_at`, `overall_status`, `obligations`, and `kernel_digest_sha256`.

### 2.3 RUP and ASCII DRAT Checkers

1. **Pure RUP (`internal/sat/rup/rup.go`, 148 LOC):** Verifies append-only Reverse Unit Propagation traces ending in the empty clause `[]`. Because clauses are never deleted, unit propagation is monotone, enabling an auditable 148-line kernel checker.
2. **DIMACS & ASCII DRAT (`internal/drat`, 297 LOC):** Implements strict DIMACS parsing (using 0-indexed literal encoding `((v-1)<<1)|sign`, rejecting `math.MinInt64`, out-of-range literals, `numVars > 1_000_000`, `numClauses > 10_000_000`, duplicate `p cnf`, missing headers, unterminated clauses, and mid-clause `%`) and multiset-tracked ASCII DRAT verification supporting both clause additions (`<lits> 0`) and deletions (`d <lits> 0`). Dangling deletes are rejected by default (`--allow-dangling-delete=false`). Non-empty clauses that are not RUP are checked as RAT on pivot `p = C[0]` against every active clause containing `¬p`. All verification runs enforce bounded limits on variables, clauses, steps, propagation steps, and deadlines.

### 2.4 Soundness Hardening and Corruption Fuzzing

During v3.0 hardening of `internal/kernel` (zero new imports), eight concrete soundness issues inherited from v2 were fixed:
1. Bounding `QuantumCert` tolerance to `0 <= tol <= 0.1` (`maxQuantumTol = 0.1` in `verify_v2.go`), rejecting `NaN`, `Inf`, `<0`, and astronomically large tolerances such as `1e300`.
2. Rejecting empty `Goal` strings in ideal goal binding (`GrobnerIdeal` / `Nullstellensatz`) and binding all generators.
3. Closing sub-proof semantic-binding bypasses so unrelated obligations (e.g., `PolyEq("x==x")`) cannot impersonate `BmcCert`, `SynthCert`, or `LoopInvariant` sub-proofs, and tightening `checkSmtSubProofBindsVars`.
4. Verifying that `IntervalBound` `REFUTED` counterexample witnesses lie inside the goal domain box.
5. Capping `OdeEnclosure` step counts at `maxOdeSteps = 100_000`.
6. Rejecting duplicate variable assignments and preventing `"bv"` atoms from falling through rational boolean evaluation in `SmtModel`.
7. Rejecting degenerate zero-dimensional covers (`d == 0`) in `verifyGapFreeCover`.
8. Enforcing unique `Obligation.ID` values and valid 64-hex `SourceSHA256` formatting when non-empty.

To guard against regressions across all 29 rules, [cert_mutation_fuzz_test.go](file:///home/antigravity/noether/tests/cert_mutation_fuzz_test.go) executes `TestCertMutationFuzz` under `defer recover()`, covering `ValidBaseCerts`, `Envelope` tampering (duplicate/case-variant keys, trailing tokens, nesting depth `>128`, flipped digests, status promotion), `PerRule_V1`, `PerRule_V2` (digest-recomputed semantic forgeries and `cert/v2`-inside-`cert/v1` schema downgrades), `BoundaryAndOverflow` (e.g., `MinInt64`, extreme numeric literals, invalid `prec`, `num_vars`), and `SeededMutationFuzz`. In `scripts/reproduce_paper.sh` Step `[2/6]`, all 6 TCB purity and fuzz tests pass in 11.09 s with zero panics and zero false accepts.

### 2.5 Explicit Three-Tier Trust Boundary

Strict scientific honesty requires distinguishing what `bin/noether-verify` actually proves from what remains outside its assurance boundary:

| Tier | Scope | Examples in Noether v3.0 |
|---|---|---|
| **Tier 1: Kernel-Checked Evidence** | Independently re-verified from serialized JSON/DIMACS/DRAT artifacts by `bin/noether-verify` under strict bounds. | `SatUnsatRup` (pure RUP), `internal/drat` (RUP+RAT), `SatModel`, exact rational `PolyEq`/`LinArith`/`SOS`/`BuckinghamPi`, `GrobnerIdeal`/`Nullstellensatz` cofactor checks, `IntervalBound`/`OdeEnclosure` arithmetic checks, `PrimeCert` (rejects BPSW/probabilistic certs), `CollatzSieve`/`CollatzRange` finite ranges, digest & schema checks. |
| **Tier 2: Bounded / Runtime-Checked** | Validated structurally or for finite ranges/tolerances, *not* universal mathematical theorems. | `CollatzRange` (`BOUNDED`, never promoted to `PROVED`), `BoundedForall`, `BmcCert` (bounded depth), `CheckedSim`, `PdeMonitor`, `RuntimeCheck`, `QuantumCert` (bounded `tol <= 0.1`), `SmtUnsat`/`SmtModel` within encoded fragments. |
| **Tier 3: Unproved / Out-of-Scope Gaps** | Explicitly **not** formally verified by `bin/noether-verify`. | Go 1.24.3 compiler, runtime, GC, and `math/big`; OS/CPU hardware; frontend-to-`Obligation.Goal` semantic translation (lexer/parser/typechecker/evaluator fidelity); self-reported `float64` metrics inside simulation/PDE monitors; probabilistic `bpsw` primality helper in `internal/num/prime.go` (strictly disallowed inside `PrimeCert`); absence of CakeML-level binary verification (unlike `cake_lpr` [5]). |

---

## 3. Research-Grade CDCL, Parallel Cube-and-Conquer & Unified DRAT/RUP Proofs

### 3.1 Upgraded CDCL (`v3-glucose` and `v3-luby`)

`internal/sat/cdcl.go` retains the live `v2` solver path alongside the upgraded `v3` engine behind `SolveWithOptions`, enabling direct apples-to-apples comparisons. The `v3` engine adds:

- **Glucose LBD & Tiered Clause-DB Reduction:** Literal Block Distance (LBD) computed per learned clause with an initial reduction limit `initReduceLimit = 2000` (growing by `reduceGrow = 1.5`). Originals, binaries, core glue clauses, and locked reasons are preserved. In pure RUP mode, proof emission remains append-only (no deletions); in DRAT mode, deletions (`d <clause> 0`) are emitted for unlocked non-original clauses.
- **EMA & Luby Restarts:** Glucose-style moving averages with `emaFastAlpha = 1/32`, `emaSlowAlpha = 1/16384`, `emaTrailAlpha = 1/5000`, `emaMinConflicts = 100`, triggering a restart when `fastAvg * 0.8 > slowAvg` (i.e., short-term LBD at least 25% worse than long-term) unless blocked by `trailLen > 1.4 * trailSlowAvg`. Luby restarts (`lubyBase = 100`) remain selectable (`v3-luby`).
- **Recursive 1-UIP Minimization & BCP Fast-Paths:** Blocking-literal watch entries (`watchEntry{cid, blocker}`), direct binary-clause entries (`binEntry{other, cid}`), EVSIDS decay ramping from `0.80` to `0.95` (`evsiDecayStep = 0.01` every `500` conflicts), and phase saving.

### 3.2 Verified Parallel Cube-and-Conquer (`SolveParallelCnC`)

`internal/sat/cnc.go` implements deterministic complete binary Cube-and-Conquer up to `maxCnCDepth = 16`, executing disjoint leaf cubes concurrently on isolated solver instances under `context.WithCancel` cancellation. Crucially, `ProofMode` cleanly separates two epistemic regimes:

1. **`ProofModeRaw` (`"raw"`, zero trust gap):** Every leaf solves `f ∪ {[l] | l ∈ cube}` in append-only RUP mode, lifts each non-tautological learned clause `L` to `dedup(¬cube ∨ L)`, and emits `¬cube` on leaf conflict. Concatenated in deterministic DFS order followed by post-order internal binary resolvents ending at `[]`, the output is a **single unified proof** verifiable identically by frozen `rup.VerifyUNSAT`, `internal/drat.Verify`, and `bin/noether-verify`.
2. **`ProofModeSymBrokenRAT` (`"sym_broken_rat"`):** Prepends explicit symmetry-breaking clauses (`SymClauses`) as DRAT additions verified strictly by `internal/drat.Verify` (intentionally leaving `RUPTrace` empty because symmetry breaking requires RAT rather than pure RUP).

### 3.3 Benchmark Evaluation & Honest Interpretation

All benchmarks in `benchmarks/results.json` (`schema: "noether-bench/v3.0"`, timestamp `2026-12-20T20:40:53Z`, `timeout_sec: 20`) were executed on:
- **Hardware:** `Intel(R) Xeon(R) CPU @ 2.00GHz` (`4` vCPU, `4` cores/socket, `1` thread/core, `15 GiB` RAM, `GOMAXPROCS=4`), `Linux devbox 6.18.65 x86_64`, `go1.24.3`, `CGO_ENABLED=0`.
- **External tools absent on host:** `cadical`, `kissat`, `minisat`, `drat-trim`, `cake_lpr`, `z3`, `cvc5`, `pdflatex`. Accordingly, this paper reports **no** external C/C++ solver timings or claims of parity with CaDiCaL/Kissat [6].

Across **23 benchmark instances** × **6 modes** = **138 runs**, every single run (`138/138`) solved and verified cleanly (`timeouts: 0`, `errors: 0`). Table 2 summarizes aggregate metrics verbatim from `benchmarks/results.json`.

| Mode | Depth / Workers | Solved / Verified | Total Wall (ms) | Speedup vs `v2` (Shared Sum) | Geomean Speedup vs `v2` | Total Conflicts | Total Propagates | Restarts | Deleted Clauses |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `v2` | `0 / 1` | `23 / 23` | 661.786 | 1.000× | 1.000× | 28,626 | 463,886 | 137 | 0 |
| `v3-glucose` | `0 / 1` | `23 / 23` | 490.555 | 1.349× | 0.900× | 30,726 | 516,883 | 107 | 11,020 |
| `v3-luby` | `0 / 1` | `23 / 23` | 415.271 | 1.594× | 0.976× | 26,797 | 457,622 | 128 | 7,937 |
| `v3-cnc(d=3,w=1)` | `3 / 1` | `23 / 23` | 613.997 | 1.078× | 0.623× | 49,546 | 1,193,799 | 152 | 6,604 |
| `v3-cnc(d=3,w=2)` | `3 / 2` | `23 / 23` | 428.464 | 1.545× | 0.538× | 49,601 | 1,195,103 | 152 | 6,604 |
| `v3-cnc(d=3,w=4)` | `3 / 4` | `23 / 23` | 322.082 | 2.055× | 0.471× | 49,668 | 1,196,390 | 152 | 6,604 |

Total proof-checking time across all 23 instances is `813.044 ms` (RUP, `v2`) and `843.373 ms` (DRAT, `v3-glucose`). Maximum peak heap bytes recorded across runs are `6,100,584 B` (`v2`), `7,651,440 B` (`v3-glucose`), and `20,794,864 B` (`v3-cnc(w=4)`).

Table 3 highlights the five largest UNSAT instances verbatim from `benchmarks/results.json`, illustrating both where `v3` and CnC win decisively and where splitting hurts.

| Instance (`Vars / Clauses`) | `v2` Wall (ms) / Confl | `v3-glucose` Wall (ms) / Confl (Del) | `v3-luby` Wall (ms) / Confl | `v3-cnc(d=3,w=1)` Wall (ms) | `v3-cnc(d=3,w=2)` Wall (ms) | `v3-cnc(d=3,w=4)` Wall (ms) / Confl |
|---|---:|---:|---:|---:|---:|---:|
| `PHP(7,6)` (`42 / 133`) | 8.727 / 803 | 8.650 / 963 (0) | 10.669 / 979 | 5.328 | 4.695 | 8.030 / 915 |
| `R(3,4)_K9` (`36 / 210`) | 476.571 / 13,378 | 275.954 / 12,589 (5,151) | 227.438 / 11,291 | 187.792 | 145.080 | 91.706 / 16,129 |
| `WR3(x+y=z)_n24` (`72 / 492`) | 45.012 / 4,191 | 52.967 / 5,102 (1,969) | 38.738 / 3,921 | 42.659 | 27.129 | 21.845 / 6,062 |
| `WR3(x+2y=3z)_n29` (`87 / 872`) | 44.674 / 3,390 | 35.923 / 3,427 (1,007) | 45.008 / 3,698 | 42.370 | 32.282 | 28.143 / 4,984 |
| `WR3(x+y+10=z)_n152` (`456 / 15,518`) | 74.917 / 5,318 | 101.614 / 6,805 (2,893) | 80.626 / 5,323 | 315.909 | 195.773 | 140.443 / 19,749 |

**Honest Performance Analysis:** On `R(3,4)_K9`, `v3-glucose` achieves a `1.73×` speedup over `v2`, `v3-luby` achieves `2.10×`, and `v3-cnc(d=3,w=4)` achieves **`5.20×` over `v2`** (and `2.05×` parallel scaling over `w=1` at `187.792 ms`), producing a single unified 16,136-clause RUP / 644,131-byte DRAT proof (`rup_verify_ms=540.206`, `drat_verify_ms=769.444`). Conversely, *geomean* speedups are below `1.0` across all `v3` and CnC modes because sub-millisecond formulas (`PHP(4,3)`, `Schur_S2_n4`, `R(3,3)_K5`) are dominated by per-instance bookkeeping and goroutine scheduling overhead. Most notably, on the clause-dense `WR3(x+y+10=z)_n152` (`15,518` clauses), fixed depth-3 cube splitting inflates total conflicts nearly 3.7× (`5,318` → `19,749`), making `v3-cnc(d=3,w=4)` (`140.443 ms`) *slower* than sequential `v2` (`74.917 ms`). These results motivate adaptive lookahead-based cube cutoffs rather than fixed-depth splitting.

---

## 4. Trustworthy AI Conjecture–Verify Bridge

To support neuro-symbolic and LLM-assisted mathematical loops without placing untrusted proposers inside the trust boundary, Noether v3.0 provides `internal/aibridge` exposed via the CLI subcommand:

```
noether verify-ai [--mode=auto|json|ndjson|rpc] [--file=<p>] [--worker]
                  [--allow-import=<dirs>] [--engine=vm|tree] [--demo-loop] [--json]
```

### 4.1 Strict Protocol Schema & Hard OS/Runtime Sandbox

Requests and responses use a strict JSON decoder enforcing `MaxRequestBytes = 1 MiB`, `MaxJSONDepth = 128`, duplicate-key rejection, and no trailing tokens.
- **`Request` fields:** `id`, `mode` (`"program" | "conjecture" | "witness"`), `source`, `cert_json?`, `strategy?`, `limits?` (`max_steps`, `max_depth`, `max_mem_mb`, `timeout_ms`), `strict?`.
- **`Response` fields:** `id`, `status` (`"PROVED" | "REFUTED" | "CERTIFIED" | "BOUNDED" | "CHECKED" | "UNKNOWN" | "INVALID"`), `cert_valid`, `cert_digest`, `tcb_verified`, `counterexample?`, `witness?`, `stdout_excerpt?`, `diagnostics[]`, `repair_hints[]`, and `metrics` (`wall_ms`, `steps`, `engine`).

Default sandbox limits in `internal/aibridge/verify.go` are `DefaultMaxSteps = 2_000_000`, `DefaultMaxDepth = 256`, `DefaultMaxMemMB = 256`, `DefaultTimeoutMS = 5000`, and `DefaultMaxStdoutBytes = 1 MiB`. When `UseSubprocess` is enabled, `RunWorkerSubprocess` (`internal/aibridge/sandbox.go`) spawns a fresh `noether verify-ai --worker` child process with:
- OS-level `syscall.Setrlimit(syscall.RLIMIT_CPU, ...)` (with a 2-second grace cushion above `TimeoutMS` so structured `E_TIMEOUT` JSON returns before `SIGXCPU`/`SIGKILL`),
- `debug.SetMemoryLimit(MaxMemMB * 1024 * 1024)`,
- a `4 MiB` worker stdout cap and `64 KiB` stderr cap, and
- strict host isolation denying filesystem `import` (unless explicitly allowlisted via `--allow-import`) and SVG plotting builtins (`plot_svg`, etc.), returning `E_SANDBOX_DENIED`.

All emitted certificates undergo mandatory fresh deserialization and re-verification through `internal/kernel` so `cert_valid` and `tcb_verified` reflect TCB checks exclusively. Deterministic `repair_hints` are synthesized from structured diagnostic codes including `E_DIM_MISMATCH`, `E_DIM_NONCONST_EXP`, `E_DIM_NOT_DIMENSIONLESS`, `E_DIM_UNKNOWN_UNIT`, `E_VC_REFUTED`, `E_VC_UNPROVED`, `E_PROMO_UNCERTIFIED`, `E_SANDBOX_DENIED`, `E_STEP_LIMIT`, `E_OOM`, `E_TIMEOUT`, `E_CERT_INVALID`, `E_CERT_PROMOTION_FORBIDDEN`, `E_CERT_TAMPERED`, `E_CERT_UNKNOWN_RULE`, `E_PARSE_*`, `E_LEX_*`, and `E_TYPE_*`.

### 4.2 Deterministic Offline Loop & Optional HTTP Proposer

`internal/aibridge/proposer.go` ships `OfflineProposer` (zero network, deterministic) alongside an optional stdlib `net/http` OpenAI-compatible client (`proposer_http.go`, configured outside the sandbox via `NOETHER_AI_ENDPOINT`, `NOETHER_AI_API_KEY`, and `NOETHER_AI_MODEL`). Executing `bin/noether verify-ai --demo-loop` produces the following verified 6-step trajectory across 4 episodes:

| Step | Request ID | Status | `cert_valid` | `tcb_verified` | Wall (ms) | Key Evidence / Feedback |
|---:|---|---|---:|---:|---:|---|
| 1 | `ep1-false-conjecture` | `REFUTED` | `true` | `true` | 1.023 | `E_VC_REFUTED`; `counterexample={x:-1}` + repair hint |
| 2 | `ep1-repaired-conjecture` | `PROVED` | `true` | `true` | 2.022 | `sq_diff` identity verified by `poly` |
| 3 | `ep2-dim-mismatch` | `INVALID` | `false` | `false` | 0.247 | `E_DIM_MISMATCH` (`L` vs `T`) + SI repair hint |
| 4 | `ep2-dim-fixed` | `PROVED` | `true` | `true` | 1.374 | Coherent SI arithmetic + pendulum `buckingham_pi` |
| 5 | `ep3-qsos-inequality` | `PROVED` | `true` | `true` | 2.298 | Exact `Q`-SOS certificate for `x^4-x^3+x^2-x+1 >= 2/3` |
| 6 | `ep4-ramsey-r33-k6` | `REFUTED` | `true` | `true` | 4.464 | `R(3,3)` on `K_6` UNSAT with kernel-verified RUP trace |

`scripts/ai_conjecture_demo.sh` additionally validates sandbox escape blocking against `testdata/fail/14_sandbox_escape_plot_svg.noe` (verifying `E_SANDBOX_DENIED` and confirming `/tmp/noether-should-never-exist.svg` is never created) and `testdata/fail/14b_sandbox_escape_import.noe`, plus full `fmt --check`, `check`, `run --cert`, and `bin/noether-verify --cert` execution of [14_ai_conjecture_verify_loop.noe](file:///home/antigravity/noether/examples/14_ai_conjecture_verify_loop.noe) (which also verifies that `collatz_range(1, 1000)` stays honestly `BOUNDED`).

---

## 5. Certified Computational Discovery Campaign

We ran an end-to-end certified combinatorial discovery campaign (`discoveries/results.json`) using Noether v3.0's built-in CNF encoders and `raw` pure-RUP proof emission (zero symmetry-breaking RAT gaps). Every single threshold `M` is backed by a **consecutive exactness pair**:
- `n = M − 1`: `SAT` model (`.cnf`, `.model.json`, `.cert.json`) verified by `bin/noether-verify`;
- `n = M`: `UNSAT` refutation (`.cnf`, `.drat`, `.cert.json`) verified by `bin/noether-verify`.

### 5.1 Aggregate Verification Summary

Verified verbatim from `discoveries/results.json` and `discoveries/verify_report.txt`:
- **Exactness pairs:** `42` (`42` SAT + `42` UNSAT = **`84` entries** across **7 families**).
- **Proof mode:** `raw` for all `84 / 84` entries (zero symmetry-breaking clauses).
- **Honesty tags:** `28` `literature-validated` (14 pairs) and `56` `newly-certified-grid-entry` (28 pairs). We use `newly-certified-grid-entry` strictly to denote entries newly certified *within this artifact's self-contained TCB grid*—we do **not** claim unverified global mathematical priority without an exhaustive archival literature search.
- **Aggregate effort:** `10,875.197 ms` total solve time (`701.645 ms` SAT, `10,173.552 ms` UNSAT), `815,508.470 ms` total verification time (`4,751.237 ms` SAT, `810,757.233 ms` UNSAT), **`775,926` total RUP proof clauses**, and **`36,803,113` total DRAT bytes** (`222M` total across `252` files under `discoveries/proofs/`).
- **Independent TCB audit (`scripts/reproduce_paper.sh` Step `[5/6]`):** **`84 / 84` entries, `168 / 168` TCB checks, `252` files, `0` orphans, `0` failures** in `111.66 s` single-pass `bin/noether-verify`.

### 5.2 Track A: Homogeneous 3-Color Weak Rado Numbers `WR_3(ax + by = cz)`

All 15 pairs require distinct `x, y, z ∈ {1, ..., n}` (`distinct=true, d=0`). Proof files reside under `discoveries/proofs/track_a/` (`154M`).

| Equation | Exact `M` | `SAT` `n=M−1` Solve / Verify (ms) | `UNSAT` `n=M` Solve / Verify (ms) | RUP Clauses | DRAT Bytes | Tag |
|---|---:|---:|---:|---:|---:|---|
| `x + y = z` | **24** | 12.048 / 28.410 | 33.156 / 929.325 | 6,069 | 180,802 | `literature-validated` |
| `x + y = 2z` | **27** | 3.275 / 25.952 | 42.417 / 1,180.795 | 6,520 | 230,526 | `newly-certified-grid-entry` |
| `x + y = 3z` | **99** | 138.771 / 176.516 | 395.468 / 11,884.420 | 36,653 | 1,725,764 | `newly-certified-grid-entry` |
| `x + 2y = z` | **58** | 2.218 / 96.465 | 37.256 / 885.190 | 4,972 | 163,853 | `newly-certified-grid-entry` |
| `x + 2y = 2z` | **24** | 1.227 / 26.647 | 7.260 / 202.627 | 1,421 | 41,876 | `newly-certified-grid-entry` |
| `x + 2y = 3z` | **29** | 6.523 / 32.827 | 35.788 / 919.768 | 4,991 | 175,412 | `newly-certified-grid-entry` |
| `x + 3y = z` | **118** | 13.273 / 265.637 | 91.054 / 2,171.573 | 9,340 | 345,868 | `newly-certified-grid-entry` |
| `x + 3y = 2z` | **81** | 30.230 / 182.867 | 191.740 / 3,344.697 | 13,703 | 579,660 | `newly-certified-grid-entry` |
| `x + 3y = 3z` | **30** | 5.621 / 30.610 | 31.863 / 368.622 | 2,328 | 73,393 | `newly-certified-grid-entry` |
| `x + 3y = 4z` | **54** | 6.488 / 78.044 | 189.991 / 4,167.659 | 16,871 | 717,085 | `newly-certified-grid-entry` |
| `2x + 2y = 3z` | **90** | 172.509 / 130.991 | 1,296.998 / 75,610.810 | 91,203 | 5,177,837 | `newly-certified-grid-entry` |
| `2x + 3y = 2z` | **73** | 1.791 / 112.081 | 68.770 / 1,516.240 | 8,509 | 327,092 | `newly-certified-grid-entry` |
| `2x + 3y = 3z` | **40** | 3.060 / 45.083 | 38.347 / 1,052.201 | 6,237 | 215,266 | `newly-certified-grid-entry` |
| `x + 4y = 5z` | **55** | 41.916 / 64.701 | 3,558.315 / 414,110.978 | 198,636 | 10,253,653 | `newly-certified-grid-entry` |
| `2x + 3y = 5z` | **48** | 84.952 / 50.329 | 2,152.808 / 244,066.567 | 144,723 | 7,305,049 | `newly-certified-grid-entry` |

The two `a + b = c` boundary cases (`x + 4y = 5z` at `M=55` and `2x + 3y = 5z` at `M=48`) account for 44.3% of all RUP clauses and 80.7% of total campaign verification time (`658.2 s` of `815.5 s`), underscoring the cost of pure append-only RUP verification on dense refutations.

### 5.3 Track B: Weak Shifted Schur Numbers `WR_3(x + y + c = z)` (`c ∈ {-4..10}`)

Proof files reside under `discoveries/proofs/track_b/` (`63M`). All 15 entries use `distinct=true` and `raw` pure-RUP proofs.

| Shift `c` | Exact `M` | `13c + 22` | `SAT` `n=M−1` Solve / Verify (ms) | `UNSAT` `n=M` Solve / Verify (ms) | RUP Clauses | DRAT Bytes | Tag |
|---:|---:|---:|---:|---:|---:|---:|---|
| `-4` | **22** | — | 2.128 / 29.301 | 25.295 / 559.586 | 3,563 | 109,424 | `newly-certified-grid-entry` |
| `-3` | **21** | — | 0.847 / 17.551 | 18.271 / 490.464 | 3,460 | 104,268 | `newly-certified-grid-entry` |
| `-2` | **24** | — | 2.604 / 28.424 | 35.479 / 798.062 | 5,296 | 157,384 | `newly-certified-grid-entry` |
| `-1` | **25** | — | 17.489 / 21.417 | 28.257 / 849.423 | 5,532 | 171,821 | `newly-certified-grid-entry` |
| `0` | **24** | — | 11.191 / 23.706 | 32.010 / 955.110 | 6,069 | 180,802 | `literature-validated` |
| `1` | **35** | 35 (match) | 1.436 / 35.774 | 66.994 / 2,414.195 | 12,756 | 427,994 | `newly-certified-grid-entry` |
| `2` | **48** | 48 (match) | 2.145 / 62.200 | 115.237 / 3,273.251 | 16,231 | 605,870 | `newly-certified-grid-entry` |
| `3` | **61** | 61 (match) | 3.949 / 97.172 | 138.021 / 3,710.431 | 18,197 | 713,015 | `newly-certified-grid-entry` |
| `4` | **74** | 74 (match) | 9.323 / 142.883 | 179.858 / 4,700.754 | 21,124 | 873,710 | `newly-certified-grid-entry` |
| `5` | **87** | 87 (match) | 5.189 / 199.460 | 239.414 / 5,105.668 | 23,020 | 1,008,279 | `newly-certified-grid-entry` |
| `6` | **100** | 100 (match) | 13.052 / 263.653 | 193.689 / 4,332.112 | 19,653 | 870,591 | `newly-certified-grid-entry` |
| `7` | **113** | 113 (match) | 9.742 / 295.994 | 207.619 / 5,655.993 | 23,982 | 1,123,569 | `newly-certified-grid-entry` |
| `8` | **126** | 126 (match) | 11.982 / 359.593 | 199.843 / 4,844.390 | 21,185 | 989,151 | `newly-certified-grid-entry` |
| `9` | **139** | 139 (match) | 21.882 / 440.519 | 157.278 / 3,969.846 | 17,104 | 816,560 | `newly-certified-grid-entry` |
| `10` | **152** | 152 (match) | 20.272 / 567.469 | 193.377 / 4,723.224 | 19,756 | 926,195 | `newly-certified-grid-entry` |

> **Literature match:** For every tested positive shift `c ∈ {1, ..., 10}`, the certified results match `WR_3(x + y + c = z) = 13c + 22` (`35, 48, 61, 74, 87, 100, 113, 126, 139, 152`). This is the published theorem `WR_2(3,c) = 13c + 22` for `c > 0` (Boza, Marín, Revuelta, and Sanz, Experimental Mathematics 2019, DOI 10.1080/10586458.2017.1382403). Noether's certificates check these ten instances. They do not reprove the theorem for every `c > 0`. The stored JSON metadata still carries the older "empirical" wording; see `discoveries/VALIDATION.md`.

### 5.4 Track C: Validation Anchors & `WR_2` Shift Check

All 12 pairs in Track C (`discoveries/proofs/track_c/`, `5.0M`) carry tag `literature-validated` and serve as independent sanity checks on the CNF encoders and RUP/DRAT pipeline.

| Family / Instance | Exact `M` | `SAT` `n=M−1` Solve / Verify (ms) | `UNSAT` `n=M` Solve / Verify (ms) | RUP Clauses | DRAT Bytes |
|---|---:|---:|---:|---:|---:|
| `R_3(x + y = z)` | **14** | 1.482 / 15.099 | 4.353 / 30.824 | 200 | 3,736 |
| `R_3(x + 2y = z)` | **43** | 2.968 / 53.678 | 21.675 / 141.757 | 743 | 19,020 |
| `R_3(x + 3y = z)` | **94** | 5.160 / 155.496 | 33.543 / 406.068 | 1,732 | 53,454 |
| `R_3(x + 4y = z)` | **173** | 17.299 / 408.853 | 82.334 / 1,063.820 | 2,950 | 104,301 |
| `R_3(x + y = 3z)` | **54** | 3.031 / 69.801 | 9.710 / 95.155 | 154 | 3,628 |
| `W(2; 3, 6)` | **32** | 7.171 / 27.605 | 7.649 / 79.050 | 432 | 11,790 |
| `W(2; 4, 4)` | **35** | 2.111 / 32.174 | 4.921 / 88.892 | 538 | 14,851 |
| `WR_2(x + y + 0 = z)` | **9** | 1.262 / 9.449 | 0.858 / 7.700 | 13 | 100 |
| `WR_2(x + y + 1 = z)` | **12** | 0.531 / 7.403 | 1.961 / 8.684 | 15 | 119 |
| `WR_2(x + y + 2 = z)` | **16** | 2.495 / 11.196 | 1.366 / 11.154 | 15 | 115 |
| `WR_2(x + y + 3 = z)` | **20** | 0.457 / 14.555 | 1.768 / 12.670 | 15 | 115 |
| `WR_2(x + y + 4 = z)` | **24** | 0.545 / 13.652 | 1.541 / 17.478 | 15 | 115 |

*(Literature reference strings recorded inside `discoveries/results.json` annotate the classical anchors without altering our verified peer-reviewed bibliography in Section 9.)*

---

## 6. Related Work & Honest Positioning

Noether v3.0 is a *specialized complementary scientific environment* uniting computation and checkable evidence—**not** a replacement for dedicated proof assistants, industrial solvers, program verifiers, or CAS libraries.

| Family (Representative Systems) | Where Those Systems Decisively Beat Noether | Complementary Gap Noether Bridges |
|---|---|---|
| **Proof Assistants** (Lean 4 [1] + Mathlib [2], Coq/Rocq, Isabelle/HOL [3]) | Full dependent/HOL foundations, massive curated mathematical libraries, machine-checked metatheory, and mature tactic ecosystems. | Zero-setup single static binary with built-in SI units, exact/interval numerics, CAS, SAT/SMT, PDE/quantum checks, and executable evidence verification without proof-engineering overhead. |
| **SAT / DRAT** (CaDiCaL & Kissat [6], DRAT-trim [4], `cake_lpr` [5]) | Industrial C/C++ throughput, inprocessing/PR rules, and CakeML binary-verified proof checking (`cake_lpr`). | Native high-level combinatorial encoders exporting unified CnC+RUP/DRAT proofs verifiable by `drat-trim`/`cake_lpr` alongside zero-dep Go `bin/noether-verify`. |
| **SMT & Program Verifiers** (Z3 [7], cvc5 [8], Dafny [9], F\* [10], LiquidHaskell [11]) | Mature multi-theory SMT completeness, quantifier/array/bit-vector engines, and full-language program/refinement verification. | Embedded DPLL(T) coupled directly to CAS/Gröbner, interval, and SI dimensional checks under one minimal independent certificate verifier (explicitly *not* full-language verification). |
| **CAS & Certified Numerics** (SageMath, SymPy [12], Arb [13], MPFI [14]) | Broad symbolic and number-theoretic depth; optimized arbitrary-precision MPFR/ball arithmetic with strict outward rounding. | Integrated evidence-producing workflow linking exact/interval checks, symbolic ideals, and clausal proofs inside one offline binary. |
| **AI-for-Math Loops** (FunSearch [15], AlphaProof [16], AlphaEvolve [17], DSP [18], LLM-Modulo [19]) | Frontier RL/LLM search scale and full formalization pipelines (e.g., AlphaProof → Lean 4; DSP → Isabelle). | Lightweight sandboxed JSON/NDJSON/RPC conjecture–verify bridge (`internal/aibridge`) returning TCB-checked `cert_valid`, counterexamples, and deterministic `repair_hints`—proposer-agnostic. |

---

## 7. Threats to Validity, Limitations & Future Work

1. **Unverified Frontend-to-Goal Translation:** `bin/noether-verify` validates serialized `Obligation` records against their stated `Goal` strings; it does not formally prove that the parser, typechecker, or VM faithfully lowered the user's `.noe` program into those goals.
2. **Go Compiler, Runtime, and `float64` Subsystems:** Unlike `cake_lpr` [5], neither `bin/noether-verify` nor Go's `math/big` library is binary-verified. Several Tier-2 scientific checks (`CheckedSim`, `PdeMonitor`, `RuntimeCheck`, bounded `QuantumCert` tolerances) rely on IEEE-754 `float64` arithmetic rather than full directed-rounding arbitrary-precision ball arithmetic [13, 14].
3. **Probabilistic Primality Helper:** `internal/num/prime.go` contains a `bpsw` (Baillie-PSW) test for `n >= 2^64`; although `PrimeCert` verification *strictly rejects* `bpsw` / probabilistic certificates, the helper remains present in `internal/num`.
4. **Small-to-Medium Go Solver vs. Industrial C/C++ Solvers:** Noether's SAT engine targets small-to-medium certified instances (`<= 10^5` clauses in this campaign) with native proof export. External tools (`cadical`, `kissat`, `minisat`, `drat-trim`, `cake_lpr`, `z3`, `cvc5`, `pdflatex`) are absent in the reproduction host environment, so external timing baselines and external binary-verified proof audits were not executed here.
5. **Fixed-Depth CnC Heuristic:** As shown by `WR3(x+y+10=z)_n152` (Table 3), fixed depth-3 splitting can inflate conflicts when clauses are dense. Future work includes adaptive lookahead cube selection, `drat-trim`/`cake_lpr` CI cross-verification, and tighter outward-rounded interval/ball kernels. The positive-shift formula `13c + 22` is already a published theorem; further Noether work on that family is additional instance certification, not a claim to prove the formula again.

---

## 8. Artifact Availability & Reproduction

All binaries, benchmarks, proof traces, and verification scripts are self-contained inside `/home/antigravity/noether/`. One command executes the complete offline pipeline (`scripts/reproduce_paper.sh`; exit `0` = pass, `1` = failure, `2` = missing artifact):

```bash
./scripts/reproduce_paper.sh               # full run incl. live SAT/CnC benchmarks
./scripts/reproduce_paper.sh --skip-bench  # fast rerun validating existing benchmarks/results.json
```

In the recorded verification run (`discoveries/verify_report.txt`, UTC `2026-12-20T21:02:37Z`, `--skip-bench`), all 6 steps passed (`exit 0`):
- `[1/6] deps+static-build`: `PASS` (`0.90 s`) — zero external deps; `bin/noether-verify` SHA-256 `756b27caa0d8efe2984baa007dbf1ebaf70e0986933b067a233e509835b712b3`
- `[2/6] tcb-purity+fuzz`: `PASS` (`11.09 s`) — all 6 TCB purity & fuzz tests passed
- `[3/6] sat-cnc-benchmarks`: `PASS` (`0.55 s`) — `138` records validated in `benchmarks/results.json`
- `[4/6] ai-conjecture-demo`: `PASS` (`1.50 s`) — `scripts/ai_conjecture_demo.sh` + Demo 14 run/verify passed
- `[5/6] discovery-verify`: `PASS` (`111.66 s`) — `84/84` entries (`168/168` TCB checks, `252` files, `0` orphans)
- `[6/6] write-verify-report`: `PASS` — wrote `discoveries/verify_report.txt`

**Optional External Cross-Check Commands** (on hosts with external tools installed):
```bash
cadical <inst.cnf> <proof.drat>          # optional industrial baseline timing
drat-trim <inst.cnf> <proof.drat> -f     # independent forward/backward UNSAT check
drat-trim <inst.cnf> <proof.drat> -L <proof.lpr> && cake_lpr <inst.cnf> <proof.lpr>
```

**Primary Artifact Inventory:**
- `bin/noether` (`14M`, SHA-256 `d8b45386e3b40acdb4d0766f089e79837fb2ec34e862b17a298794cd83e11a7e`)
- `bin/noether-verify` (`4.6M`, SHA-256 `756b27caa0d8efe2984baa007dbf1ebaf70e0986933b067a233e509835b712b3`)
- `benchmarks/` (`1.5M`: `results.json` `92K`, `results.csv`, `29` exported CNF files under `benchmarks/cnf/`)
- `discoveries/` (`222M`: `results.json` `64K`, `verify_report.txt`, `252` proof files across `track_a/` `154M`, `track_b/` `63M`, `track_c/` `5.0M`)
- `tests/cert_mutation_fuzz_test.go`, `tests/v3_gates_test.go`, `examples/14_ai_conjecture_verify_loop.noe`, `scripts/ai_conjecture_demo.sh`, `scripts/reproduce_paper.sh`

---

## References

1. L. de Moura and S. Ullrich. *The Lean 4 Theorem Prover and Programming Language*. CADE-28, 2021.
2. The mathlib Community. *The Lean Mathematical Library*. CPP, 2020.
3. T. Nipkow, L. C. Paulson, and M. Wenzel. *Isabelle/HOL*. LNCS 2283, 2002.
4. N. Wetzler, M. J. H. Heule, and W. A. Hunt Jr. *DRAT-trim: Efficient Checking and Trimming Using Expressive Clausal Proofs*. SAT, 2014.
5. Y. K. Tan, M. J. H. Heule, and M. O. Myreen. *cake_lpr: Verified Propagation Redundancy Checking in CakeML*. TACAS, 2021 (ext. STTT, 2023).
6. A. Biere et al. *CaDiCaL, Gimsatul, IsaSAT and Kissat Entering the SAT Competition 2024*. Proc. SAT Competition, 2024.
7. L. de Moura and N. Bjørner. *Z3: An Efficient SMT Solver*. TACAS, 2008.
8. H. Barbosa et al. *cvc5: A Versatile and Industrial-Strength SMT Solver*. TACAS, 2022.
9. K. R. M. Leino. *Dafny: An Automatic Program Verifier for Functional Correctness*. LPAR-16, 2010.
10. N. Swamy et al. *Dependent Types and Multi-Monadic Effects in F\**. POPL, 2016.
11. N. Vazou, E. L. Seidel, and R. Jhala. *LiquidHaskell: Experience with Refinement Types in the Real World*. Haskell Symposium, 2014.
12. A. Meurer et al. *SymPy: Symbolic Computing in Python*. PeerJ Computer Science 3:e103, 2017.
13. F. Johansson. *Arb: Efficient Arbitrary-Precision Midpoint-Radius Interval Arithmetic*. IEEE Trans. Comput. 66(8), 2017.
14. N. Revol and F. Rouillier. *Motivations for an Arbitrary Precision Interval Arithmetic and the MPFI Library*. Reliable Computing 11(4), 2005.
15. B. Romera-Paredes et al. *Mathematical Discoveries from Program Search with Large Language Models*. Nature 625, 2024.
16. T. Hubert et al. *Olympiad-Level Formal Mathematical Reasoning with Reinforcement Learning*. Nature 651, 2025.
17. A. Novikov et al. *AlphaEvolve: A Coding Agent for Scientific and Algorithmic Discovery*. arXiv:2506.13131, 2025.
18. A. Q. Jiang et al. *Draft, Sketch, and Prove*. ICLR, 2023.
19. S. Kambhampati et al. *Position: LLMs Can't Plan, But Can Help Planning in LLM-Modulo Frameworks*. ICML, 2024.
