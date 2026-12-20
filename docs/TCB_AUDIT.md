# Noether v3.0 — Trusted Computing Base (TCB) & Trust Boundary Audit

> **North Star:** *"Every mathematical answer should come with evidence of why it is correct."*

This document is a live-grounded audit of the **Noether v3.0** Trusted Computing Base (TCB), standalone verifier architecture, proof-rule verification matrix, adversarial mutation-fuzz results, residual gaps, and independent external verification instructions. Every LOC figure, import list, SHA-256 digest, binary size, rule count, and test outcome below was computed directly from `/home/antigravity/noether/` on `go1.24.3` (`linux/amd64`, `CGO_ENABLED=0`).

---

## 1. Executive Summary

Noether separates **untrusted proof/witness production** (the compiler, VM, tree-walking evaluator, SAT/SMT/Gröbner/ODE/PDE/quantum solvers, parallel Cube-and-Conquer engine, and AI bridge) from a **small, isolated, zero-dependency verification kernel** shipped as its own static binary, `bin/noether-verify`.

| Metric | Live Measured Value |
| --- | --- |
| **TCB Packages** | **6 of 33** packages (`cmd/noether-verify`, `internal/diag`, `internal/num`, `internal/sat/rup`, `internal/drat`, `internal/kernel`) |
| **Excluded Packages** | **27 of 33** packages (`70,501` non-test Go LOC excluded from TCB) |
| **TCB Non-Test Go LOC** | **15,734 / 86,235** (`cmd/` + `internal/`) = **18.25%** |
| **TCB Non-Test Go Files** | **22 / 129** = **17.05%** |
| **TCB Test Suite** | 9 test files, **5,089** test LOC (within TCB packages) + external red-team/fuzz/gate suites |
| **Core Checker Subset** (`kernel` + `sat/rup` + `drat`) | **9,995** non-test Go LOC (**11.59%** of repo) |
| **External Go Dependencies** | **0** (`go.mod` declares only `module noether` and `go 1.24.3`) |
| **Proof Rules** | **29** `kernel.Rule` variants (**18** `cert/v1` + **11** `cert/v2`) |
| **Standalone Verifier Binary** | `bin/noether-verify` — **4,771,031 bytes** (`4.6M`), SHA-256 `756b27caa0d8efe2984baa007dbf1ebaf70e0986933b067a233e509835b712b3` |
| **Main Engine Binary (Untrusted)** | `bin/noether` — **13,849,713 bytes** (`14M`), SHA-256 `d8b45386e3b40acdb4d0766f089e79837fb2ec34e862b17a298794cd83e11a7e` |
| **Discovery Campaign Batch Verification** | **84 / 84** entries, **168 / 168** TCB checks (`252` files, `0` orphans, `failed=0`, `111.66s`) |
| **Mutation Fuzz (`TestCertMutationFuzz`)** | **188** subtest results passed + **300** seeded mutations, **0** false accepts, **0** panics |
| **v3.0 Audit Remediations (`TestV3Audit_*`)** | **8 / 8** regression tests passing |

**Honest Bottom Line:** The TCB independently re-checks SHA-256 digests, strict JSON schemas, epistemic status monotonicity, exact rational/integer certificates, outward-rounded interval enclosures, RUP traces, and DRAT/RAT refutations. It is **not** a formally verified proof assistant (such as Lean or Coq/Rocq), **does not** prove front-end source-to-`o.Goal` correspondence, and **does not** replace an independently verified DRAT checker such as `cake_lpr` (which is not installed on this host).

---

## 2. Standalone Verifier Architecture (`cmd/noether-verify`)

`cmd/noether-verify` compiles into a statically linked, zero-external-dependency CLI (`bin/noether-verify`) designed to run completely independently of `bin/noether`.

```text
  Untrusted Producer (bin/noether: 14M, 27 excluded packages)
       │  emits: *.cert.json  |  *.cnf + *.drat  |  *.cnf + *.model.json
       ▼
  ┌─────────────────────────────────────────────────────────────────────┐
  │  bin/noether-verify  (4.6M, CGO_ENABLED=0, 0 external deps)         │
  │  SHA-256: 756b27caa0d8efe26b6de900399f5505e43c97b936cff92dbcd87d... │
  │                                                                     │
  │  --cert <file.json>                   ──► internal/kernel           │
  │  --dimacs <f.cnf> --drat <f.drat>     ──► internal/drat (RUP/RAT)   │
  │  --dimacs <f.cnf> --model <m.json>    ──► internal/drat.VerifyModel │
  │  --batch <dir-or-list>                ──► single-pass batch runner  │
  │  --tcb-info [--json]                  ──► allowlist + self SHA-256  │
  └─────────────────────────────────────────────────────────────────────┘
       │
       ▼
  Exit codes: 0 = valid  |  1 = invalid / tampered  |  2 = usage error
```

### Supported CLI Flags & Modes (`cmd/noether-verify/main.go`)

| Flag / Mode | Purpose |
| --- | --- |
| `--cert <file.json>` | Strict JSON parse + canonical SHA-256 digest + schema/status/rule verification for `cert/v1` and `cert/v2`. |
| `--dimacs <f.cnf> --drat <f.drat>` | ASCII DIMACS CNF + DRAT proof verification (RUP, RAT, deletion accounting, terminal empty clause). |
| `--dimacs <f.cnf> --model <m.json>` | Independent SAT model checking against raw DIMACS clauses (`maxModelJSONDepth = 32`). |
| `--allow-dangling-delete` | Optional flag (for `--drat` or `--batch`) permitting deletes of clauses absent from the active clause DB; **disabled by default**. |
| `--batch <dir-or-list>` | Single-pass verification of a directory of artifacts or a newline-delimited manifest (`cmd/noether-verify/batch.go`). |
| `--tcb-info` | Prints the compiled TCB package allowlist, executable path, live SHA-256 digest, Go version, `GOOS`/`GOARCH`, and `zero_external_deps`. |
| `--json` | Emits machine-readable JSON reports for all modes. |

### Binary Artifacts & Live `verify_report.txt` Summary

| Binary | Size | Exact Bytes | Build Mode | SHA-256 |
| --- | --- | --- | --- | --- |
| `bin/noether-verify` | `4.6M` | `4,771,031` | `CGO_ENABLED=0` | `756b27caa0d8efe2984baa007dbf1ebaf70e0986933b067a233e509835b712b3` |
| `bin/noether` | `14M` | `13,849,713` | `CGO_ENABLED=0` | `d8b45386e3b40acdb4d0766f089e79837fb2ec34e862b17a298794cd83e11a7e` |

Live batch verification recorded in `discoveries/verify_report.txt` (`2026-12-20T21:02:37Z`, Linux `6.18.65` x86_64, 4 vCPU, `go1.24.3`):
- **6 / 6** verification pipeline steps `PASS` (`deps+static-build` `0.90s`, `tcb-purity+fuzz` `11.09s`, `sat-cnc-benchmarks` `0.55s`, `ai-conjecture-demo` `1.50s`, `discovery-verify` `111.66s`, `write-verify-report`).
- **84 / 84** discovery entries verified (`failed=0`, `missing=0`): `42` exactness pairs (`42` SAT, `42` UNSAT) across `7` families (`28` literature-validated, `56` newly-certified-grid-entry).
- **168 / 168** single-pass `bin/noether-verify` checks passed across `252` proof files (`0` orphans).
- **External tools absent on host:** `cadical`, `kissat`, `minisat`, `drat-trim`, `cake_lpr`, `z3`, `cvc5`, `pdflatex`.

---

## 3. Exact TCB Composition & Import Purity

### Per-Package LOC & Direct Imports

Measured across non-test `*.go` files (`cmd/` + `internal/`):

| Package | Files | Non-Test LOC | Test Files | Test LOC | Direct Internal Imports | Direct Stdlib Imports | Ext. Deps |
| --- | ---: | ---: | ---: | ---: | --- | --- | ---: |
| `cmd/noether-verify` | 2 | 1,024 | 1 | 523 | `internal/drat`, `internal/kernel` | `bufio`, `bytes`, `crypto/sha256`, `encoding/hex`, `encoding/json`, `flag`, `fmt`, `io`, `io/fs`, `os`, `path/filepath`, `runtime`, `sort`, `strings`, `time` | 0 |
| `internal/diag` | 1 | 176 | 1 | 105 | *(none)* | `fmt`, `sort`, `strings` | 0 |
| `internal/num` | 8 | 4,539 | 2 | 1,498 | *(none)* | `errors`, `fmt`, `math`, `math/big`, `math/cmplx`, `sort`, `strconv` | 0 |
| `internal/sat/rup` | 1 | 148 | 1 | 128 | *(none)* | `fmt`, `slices` | 0 |
| `internal/drat` | 2 | 297 | 1 | 479 | *(none)* | `fmt`, `io`, `slices`, `strconv`, `strings`, `time` | 0 |
| `internal/kernel` | 8 | 9,550 | 3 | 2,356 | `internal/diag`, `internal/num`, `internal/sat/rup` | `bytes`, `crypto/sha256`, `crypto/subtle`, `encoding/hex`, `encoding/json`, `fmt`, `io`, `math`, `math/big`, `os`, `path/filepath`, `reflect`, `sort`, `strconv`, `strings`, `time`, `unicode` | 0 |
| **TOTAL TCB** | **22** | **15,734** | **9** | **5,089** | *(closed set)* | *(stdlib only)* | **0** |
| **TOTAL REPO (`cmd/` + `internal/`)** | **129** | **86,235** | **50** | **20,386** | — | — | **0** |
| **TCB Fraction** | **17.05%** | **18.25%** | — | — | — | — | **0** |

*Note:* Outside `cmd/` and `internal/`, the only Go files are `tests/*.go` (13 files, 10,817 LOC) and `benchmarks/sat_bench_test.go` (1 file).

### Per-File Breakdown Inside the TCB

| Package | Files (Non-Test LOC) |
| --- | --- |
| `cmd/noether-verify` | `batch.go` (414), `main.go` (603) |
| `internal/diag` | `contract.go` (176) |
| `internal/num` | `collatz.go` (278), `complex.go` (789), `contract.go` (114), `int_rat.go` (651), `interval.go` (703), `prime.go` (785), `root.go` (220), `transcend.go` (999) |
| `internal/sat/rup` | `rup.go` (148) — *enforced `< 150` by `TestRUPLineCountUnder150`* |
| `internal/drat` | `contract.go` (29), `drat.go` (270) — *enforced `<= 300` by `TestDRATLOCCeiling` & `TestDRATTCBBoundAndStdlibOnly`* |
| `internal/kernel` | `contract.go` (78), `evidence.go` (195), `evidence_v2.go` (252), `json.go` (324), `status.go` (130), `verify.go` (1,822), `verify_math.go` (2,283), `verify_v2.go` (4,025) |

### Transitive Dependency Purity (`go list -f '{{.Deps}}' ./cmd/noether-verify`)

Verified directly with `go list` and enforced automatically by `TestNoetherVerifyImportPurity` (`tests/v3_gates_test.go`):
- **Allowed non-stdlib packages in transitive closure:** strictly the 5 internal packages `{noether/internal/diag, noether/internal/drat, noether/internal/kernel, noether/internal/num, noether/internal/sat/rup}`.
- **Completely absent from `cmd/noether-verify` (27 excluded packages):** `cmd/noether` (2,759), `internal/aibridge`, `internal/ast`, `internal/bmc`, `internal/dim`, `internal/eval` (12,416), `internal/fmt` (3,330), `internal/lexer`, `internal/linalg`, `internal/loader`, `internal/ode`, `internal/par`, `internal/parser`, `internal/pde`, `internal/plot`, `internal/quantum` (2,153), `internal/repl`, `internal/revad`, `internal/sat` (2,758), `internal/sim`, `internal/smt` (3,671), `internal/sym` (5,127), `internal/tensor`, `internal/token`, `internal/types` (10,214), `internal/value` (2,297), `internal/vm` (6,486). *(Parenthetical counts are non-test LOC for the top 10 largest excluded packages.)*

---

## 4. Verification Matrix Across All 29 `kernel.Rule` Variants & `internal/drat`

### Epistemic Status Lattice (`internal/kernel/status.go`)

`statusRank` enforces strict monotonicity (`UNKNOWN (0) < REFUTED (1) < CHECKED (2) < BOUNDED (3) < CERTIFIED (4) < PROVED (5)`). `Combine` returns the minimum rank; `Verify` recomputes `overall_status` over all obligations and rejects any status promotion with `E_CERT_PROMOTION_FORBIDDEN`. An empty obligation slice yields `UNKNOWN`.

### Envelope-Level Checks (`internal/kernel/verify.go`, `json.go`)

- Strict JSON decoding (`decodeStrictJSON`): rejects duplicate keys, case-variant keys, trailing tokens, unknown fields where applicable, and JSON nesting depth `> 128` (`maxJSONDepth`).
- Proof nesting depth cap: `maxProofDepth = 128`.
- `schema` must be `"cert/v1"` or `"cert/v2"`; `lang` must be `"noether"`.
- `cert/v1` recursively rejects all 11 `cert/v2` rules (`rejectV2RulesRecursive`) at top level and inside sub-proofs.
- Constant-time SHA-256 verification (`subtle.ConstantTimeCompare`) of `kernel_digest_sha256` over canonical JSON (`E_CERT_TAMPERED` on mismatch or missing digest).
- `source_sha256` must be empty or exactly 64 lowercase hex chars (`isLowerHex64`); duplicate non-empty top-level `obligation.id` values are rejected.

### `cert/v1` Proof Rules (18 Rules)

| # | `kernel.Rule` | Allowed Status(es) | What Is Mathematically Checked by TCB | `o.Goal` Binding? | Known Limits / Caveats |
| ---: | --- | --- | --- | --- | --- |
| 1 | `Refl` | `PROVED` | `lhs == rhs` syntactic reflexivity | Yes (`splitEquality`) | Syntactic only |
| 2 | `Sym` | `PROVED` | Reverses one `PROVED` sub-proof equality | Yes (`splitEquality`) | — |
| 3 | `Trans` | `PROVED` | Chains `PROVED` equality sub-proofs | Yes (`splitEquality`) | — |
| 4 | `Cong` | `PROVED` | Applies matching operator `op` to `PROVED` sub-proofs | Yes (`splitEquality`) | — |
| 5 | `PolyEq` | `PROVED`, `REFUTED` | Exact `*big.Rat` multivariate polynomial identity (`lhs - rhs ≡ 0`) or concrete refutation witness / nonzero residual | Partial (if `splitEquality` succeeds) | Skips binding if goal is not `lhs == rhs` |
| 6 | `LinArith` | `PROVED`, `REFUTED` | Exact `*big.Rat` Farkas certificate (`y ≥ 0`, `yᵀA = 0`, `yᵀb < 0` or `≤ 0` with strict row) or feasible witness `Ax ≤ b` | No | Evidence not bound to `o.Goal` |
| 7 | `IntervalBound` | `CERTIFIED`, `REFUTED` | Gap-free box cover (`maxIntervalBoxes = 10,000`, `prec ∈ [53, 4096]`, rejects `d == 0`/empty/mismatched dim) + outward-rounded `big.Float` eval; `REFUTED` checks witness inside `ev.Boxes` & 1D goal domain | 1D only (`parseGoalInterval1D`) | Multivariate goals skip domain binding |
| 8 | `SatUnsatRup` | `PROVED`, `REFUTED` | `internal/sat/rup.VerifyUNSAT` (2-watched-literal RUP trace to `[]`, `numVars ≤ 1,000,000`) | Rejects `"SAT"` prefix only | Does not tie DIMACS to source formula |
| 9 | `SatModel` | `PROVED`, `REFUTED` | `internal/sat/rup.VerifyModel` checks every clause satisfied by boolean assignment | No | — |
| 10 | `BoundedForall` | `BOUNDED`, `REFUTED` | Exhaustive integer check on `[lo, hi]` (`maxBoundedForallLimit = 1,000,000`) or counterexample witness | No | Never promotable above `BOUNDED` |
| 11 | `Induction1D` | `PROVED` | Checks `base` & `step` `PROVED` sub-proofs + goal matching | Yes (`matchInductionGoals`) | Numeric/non-int `>=` fallback nuance |
| 12 | `PrimeCert` | `PROVED` (`det_mr`/`pratt`/`pocklington`), `REFUTED` (`composite`), `UNKNOWN`/`CHECKED` (`bpsw`) | `det_mr` strictly `< 3,317,044,064,679,887,385,961,981` (`detMRBound`); recursive Pratt/Pocklington trees; non-trivial factor check for `composite`; BPSW **cannot** be promoted to `PROVED`/`CERTIFIED` | No | `bpsw` is probabilistic only |
| 13 | `SOS` | `PROVED` | Exact `*big.Rat` sum-of-squares decomposition `p = Σ cᵢ qᵢ²` with `cᵢ ≥ 0` | No | Evidence not bound to `o.Goal` |
| 14 | `BuckinghamPi` | `PROVED` | Exact `*big.Rat` dimensional-matrix nullspace vector | No | Evidence not bound to `o.Goal` |
| 15 | `CheckedSim` | `CHECKED`, `UNKNOWN` | Validates finite `max_dh ≥ 0`, `tol > 0`, `steps > 0`, and `max_dh ≤ tol` when `CHECKED` | No | **Trusts self-reported metrics**; no re-simulation |
| 16 | `RuntimeCheck` | `CHECKED`, `REFUTED` | Enforces `passed ⇒ CHECKED`, `!passed ⇒ REFUTED`, non-empty `contract` | No | **Trusts self-reported boolean**; no re-execution |
| 17 | `CollatzSieve` | `BOUNDED` | Verifies each listed residue rule `(k ∈ [1, 20], total == 2^k, unique residues)` is contracting via `num.VerifyCollatzRule` | No | Does not verify full covering set; capped `BOUNDED` |
| 18 | `CollatzRange` | `BOUNDED` | Re-executes `num.CollatzRange(lo, hi)` (`limit ≤ 1,000,000`) and checks `max_steps`, `max_step_n`, `max_peak`, `max_peak_n` | No | Finite range only; capped `BOUNDED` |

### `cert/v2` Proof Rules (11 Rules — Strictly Forbidden Inside `cert/v1`)

| # | `kernel.Rule` | Allowed Status(es) | What Is Mathematically Checked by TCB | `o.Goal` Binding? | Known Limits / Caveats |
| ---: | --- | --- | --- | --- | --- |
| 19 | `GrobnerIdeal` | `PROVED` | Exact `*big.Rat` polynomial identity `target - Σ cofactors[j]*gens[j] ≡ 0` | Yes (`checkGoalBindsIdeal`: rejects empty, `<gens>`/`⟨gens⟩` placeholders, checks target & every generator) | — |
| 20 | `Nullstellensatz` | `PROVED` | Exact `*big.Rat` polynomial identity `1 - Σ cofactors[j]*gens[j] ≡ 0` | Yes (`checkGoalBindsIdeal`) | — |
| 21 | `SmtUnsat` | `PROVED`, `REFUTED` | Checks all theory lemmas (`farkas`, `euf`, `bb_split` depth ≤ 64, `cg_cut`, `bv_blast`) + RUP trace to `[]` | Rejects `"SAT"` prefix only | `bv_blast` forbids aux vars (sound, restricts Tseitin) |
| 22 | `SmtModel` | `PROVED`, `REFUTED` | Verifies boolean clauses, rational/int/EUF assignments; rejects duplicate `a.Var`; rejects `"bv"` atoms routed through rational eval | No | — |
| 23 | `MatCert` | `PROVED` (6 exact ops), `CERTIFIED` (`krawczyk`) | Exact `*big.Rat` checks for `inv` (`AB=BA=I`), `solve` (`Ax=b`), `nullspace` (`AN=0`), `det` (`PA=LU`), `rref`, `charpoly` (`dim ≤ 256`); interval Krawczyk contraction (`prec` default 256) | No | Evidence not bound to `o.Goal` |
| 24 | `OdeEnclosure` | `CERTIFIED` | Picard-Lindelöf + Taylor enclosure continuity across steps (`maxOdeOrder = 32`, `maxOdeSteps = 100,000`, `defaultOdePrec = 256`) | No | Evidence not bound to `o.Goal` |
| 25 | `QuantumCert` | `ComplexRat`: `PROVED`/`REFUTED`; `ComplexIV`: `CERTIFIED`/`REFUTED`; `float64`/`ComplexFloat`: `CHECKED`/`REFUTED` | Modes for `hermitian`, `unitary`, `commutator`, `heisenberg`. `ComplexIV` & `float64` enforce finite `0 < tol ≤ 0.1` (`maxQuantumTol = 0.1`); `float64` **never** promotable to `PROVED`/`CERTIFIED` | No | `float64`/`ComplexFloat` is approximate only |
| 26 | `PdeMonitor` | `CHECKED` only | Checks finite `cfl ≤ cfl_limit`, `max_div ≤ tol`, `norm_err ≤ tol`, `energy_ratio ≤ 1 + tol` | No | **Trusts self-reported metrics**; no PDE re-solve |
| 27 | `BmcCert` | `refuted`: `REFUTED`; `bounded`: `BOUNDED`; `k_induction`: `PROVED` | Trace replay / bounded unrolling / `k_induction` sub-proofs; enforces `checkSmtSubProofBindsVars` (blocks unrelated/trivial `PolyEq` & unbound sub-proofs) | Role/formula var binding on sub-proofs | Keyword/var binding is syntactic, not full semantic entailment |
| 28 | `SynthCert` | `smt`: `PROVED`; `bounded`: `BOUNDED` | Checks `smt` (`PROVED`) or `bounded` (`BOUNDED`) synthesis sub-proofs with `checkSmtSubProofBindsVars` | Role/formula var binding on sub-proofs | Same syntactic binding caveat |
| 29 | `LoopInvariant` | Exact `computeOverallStatus(sub_proofs)` | Requires 3–4 sub-proofs (`base`, `step`, `post`, optional `term`), unique IDs, no reused role IDs, `checkSmtSubProofBindsVars` | Role/formula var binding on sub-proofs | Same syntactic binding caveat |

### `internal/drat` (ASCII DRAT Verifier — 297 Non-Test LOC)

- **Parser bounds:** `256 MiB` stream cap, `defV = 1,000,000`, `defC = 10,000,000`, `defS = 10,000,000`; rejects missing/bad `p cnf` headers, `math.MinInt64`/out-of-range literals, dangling `d` tokens, and malformed trailing clauses.
- **Verification logic (`drat.go`):** 2-watched-literal BCP with propagation counter (`MaxPropSteps`) and deadline checks (`Deadline`). Verifies every addition step is either **RUP** or **RAT** (using occurrence lists `occ[norm[0]^1]`), skips tautologies, maintains multiset clause counts for duplicates, rejects dangling deletes unless `--allow-dangling-delete` is explicitly set, and requires a live terminal empty clause (`emptyNet > 0`).
- **Model checker (`VerifyModel`):** confirms `len(model) == numVars`, all literal indices are in bounds, and every original DIMACS clause evaluates true.

---

## 5. Certificate Corruption, Mutation Fuzz & Red-Team Audit

### v3.0 Audit Fixes Verified (`internal/kernel/v3_audit_test.go` — 8/8 PASS in `4.470s`)

All 8 soundness findings raised in the v2 TCB audit (board `#280`) have dedicated regression tests in `internal/kernel/v3_audit_test.go`:

1. **`TestV3Audit_QuantumTolBound`** — enforces `0 < tol ≤ 0.1` (`maxQuantumTol`) for `ComplexIV` (defaulting omitted `0` to `1e-12`) and `float64`; rejects `-0.0`, `NaN`, `Inf`, `0.11`, `1e300`.
2. **`TestV3Audit_IdealGoalBinding`** — rejects empty `o.Goal` and literal `<gens>`/`⟨gens⟩` placeholders on `GrobnerIdeal`/`Nullstellensatz`; binds target and every generator.
3. **`TestV3Audit_SubProofSemanticBinding`** — closes the `checkSmtSubProofBindsVars` bypass for non-`SmtUnsat` sub-proofs (rejects unrelated/trivial `PolyEq`, unbound `SatUnsatRup` where forbidden, and missing formula vars).
4. **`TestV3Audit_IntervalRefutedDomainCheck`** — requires `IntervalBound` `REFUTED` witnesses to lie inside `ev.Boxes` and any 1D goal domain.
5. **`TestV3Audit_OdeStepCap`** — rejects `OdeEnclosure` payloads with `len(ev.Steps) > 100,000` (`maxOdeSteps`).
6. **`TestV3Audit_SmtModelDupVarAndBV`** — rejects duplicate `a.Var` entries and refuses to evaluate `"bv"` atoms through the rational evaluator.
7. **`TestV3Audit_VerifyGapFreeCoverDegenerate`** — rejects empty, `d == 0`, and mismatched-dimension interval covers.
8. **`TestV3Audit_UniqueIDAndSourceSHA256`** — rejects duplicate top-level `obligation.id` values and invalid `source_sha256` strings (even with freshly recomputed digests).

### Mutation Fuzz Suite (`tests/cert_mutation_fuzz_test.go` — Live Run: PASS in `10.630s`)

`TestCertMutationFuzz` covers **all 29 `kernel.Rule` variants** with freshly recomputed SHA-256 digests so attacks bypass the digest layer and exercise the actual mathematical/semantic checks:

- **`ValidBaseCerts`** (29 rules): confirms every baseline certificate verifies before mutation.
- **`Envelope`**: flipped digest byte, missing digest, status promotions with recomputed digests (obligation & overall-only), `cert/v2`→`cert/v1` schema downgrade (top-level and nested inside `Trans`/`Induction1D`), duplicate & case-variant JSON keys, trailing JSON tokens, JSON nesting depth `> 128`, proof nesting depth `> 128`, invalid/short/non-hex `source_sha256`, duplicate `obligation.id`, unknown rule, invalid status.
- **`PerRule_V1`** (all 18 v1 rules): `Refl`/`Sym`/`Trans`/`Cong` mismatches; `PolyEq` error; negative Farkas / wrong strictness / bad witness; `IntervalBound` gap / `lo > hi` / `prec=52,4097` / witness outside domain; `SatUnsatRup` drop/flip/omit empty clause & out-of-range lit; `SatModel` unsat clause & short model; `BoundedForall` promotion & wrong expr; `Induction1D` bad base & `BOUNDED` premise; `PrimeCert` `det_mr` at `detMRBound`, `BPSW→PROVED`, duplicate Pratt factor; `SOS` negative `cᵢ` & perturbed coeff; `BuckinghamPi` wrong vector; `CheckedSim` `MaxDH > Tol` & promotion; `RuntimeCheck` promotion; `CollatzSieve` wrong `B` & promotion; `CollatzRange` wrong peak & promotion.
- **`PerRule_V2`** (all 11 v2 rules): `GrobnerIdeal` perturbed cofactor (`1/1000000`), empty goal, mismatched `<gens>`; `Nullstellensatz` wrong cofactor & empty goal; `SmtUnsat` neg `farkas_y`, broken EUF, bad `cg_cut`, aux var in `bv_blast`; `SmtModel` dup `a.Var`, `bv` rational, `rat_env` vs `euf_classes`; `MatCert` (all 7 ops incl. non-unit `L`, dup charpoly `λ`, non-strict Krawczyk); `OdeEnclosure` gap, step cap, overlapping `t0`/`t1`; `QuantumCert` `tol=1e300`, `NaN`, `±Infinity`, `float64→PROVED`; `PdeMonitor` `cfl > limit`, `NaN`; `BmcCert` unrelated `PolyEq` sub-proof, fake trace, promotion; `SynthCert` promotion & unrelated sub-proof; `LoopInvariant` status above `Combine` & unrelated `PolyEq`.
- **`BoundaryAndOverflow`**: `num_vars = -1`, `num_vars > 1e6`, `math.MinInt64` literal, `1e100001`, `1/0`.
- **`SeededMutationFuzz`**: **300 deterministic mutations** (`150` raw-JSON byte mutations — flip, truncate, trailing token, delete — plus `150` digest-recomputed field mutations — status/overall mismatch, rule name, corrupt JSON evidence, `null` evidence, invalid `source_sha256`).
- **Live Result:** `188` passing `--- PASS: TestCertMutationFuzz/...` subtest lines (`6` top-level groups + `182` leaf subtests) + **`300 mutations run, 0 false accepts, 0 panics`**.

### Complementary Adversarial Suites

| Suite | Size | Scope |
| --- | --- | --- |
| `tests/redteam_kernel_test.go` | 1,524 lines, 10 `Test*` funcs (`39` `t.Run`) | Adversarial attacks on `cert/v1` rules (`SatUnsatRup`, `SatModel`, `IntervalBound`, `PolyEq`, `LinArith`, `SOS`, `PrimeCert`, `Induction1D`, `Collatz`, misc/structural) |
| `tests/redteam_v2_kernel_test.go` | 1,116 lines, 12 `Test*` funcs (`6` `t.Run`) | Adversarial attacks on schema smuggling + all 11 `cert/v2` rules |
| `tests/v3_gates_test.go` | 433 lines, 5 `Test*` funcs | `TestDRATTCBBoundAndStdlibOnly`, `TestNoetherVerifyImportPurity`, `TestAISandboxEscape`, `TestDRATVerifier`, `TestSolveParallelCnC` |
| `internal/drat/drat_test.go` | 479 lines, 9 `Test*` funcs | DIMACS/DRAT round-trips, PHP(4,3) & Ramsey R(3,3), non-RUP RAT, tampered proofs, multiset/dangling deletes, missing/deleted empty clause, bounds/timeouts, LOC ceiling |
| `internal/sat/rup/rup_test.go` | 128 lines, 4 `Test*` funcs | Literal helpers, model verification, UNSAT trace verification, `< 150` LOC ceiling |

---

## 6. Honest Scope — Three-Tier Trust Boundary

### Tier 1 — Verified by the TCB Kernel (`bin/noether-verify`)

- Canonical JSON schema integrity, strict decoding, nesting limits, unique IDs, and constant-time SHA-256 `kernel_digest_sha256` verification (`cert/v1` and `cert/v2`, recursive blocking of v2 rules in `cert/v1`).
- Epistemic status monotonicity (`Combine` / `overall_status` anti-promotion enforcement).
- Boolean satisfiability & unsatisfiability: `SatUnsatRup`, `SatModel`, standalone `internal/drat` (RUP + RAT + multiset deletion + terminal empty clause + `VerifyModel`).
- Exact `*big.Rat` / `*big.Int` algebraic, linear, and number-theoretic certificates: `Refl`, `Sym`, `Trans`, `Cong`, `PolyEq`, `LinArith` (Farkas/witness), `SOS`, `BuckinghamPi`, `GrobnerIdeal`, `Nullstellensatz`, `SmtUnsat` (`farkas`, `euf`, `bb_split`, `cg_cut`, `bv_blast`), `SmtModel` (non-BV), `MatCert` (`inv`, `solve`, `nullspace`, `det`, `rref`, `charpoly`), `QuantumCert` (`ComplexRat`), `PrimeCert` (`det_mr` `< 3.317×10²⁴`, `pratt`, `pocklington`, `composite`).
- Outward-rounded arbitrary-precision `big.Float` interval certificates: `IntervalBound`, `MatCert` (`krawczyk`), `OdeEnclosure` (`prec` default 256, `≤ 100,000` steps), `QuantumCert` (`ComplexIV`, `0 < tol ≤ 0.1`).
- Exact finite-domain / bounded checks (strictly capped at `BOUNDED`): `BoundedForall` (`≤ 1,000,000`), `CollatzRange` (`≤ 1,000,000`), `CollatzSieve` (per-rule contraction for `k ∈ [1, 20]`).

### Tier 2 — Runtime-Checked / Bounded / Heuristic Only

- `RuntimeCheck` — self-reported boolean (`CHECKED` / `REFUTED`); kernel checks status honesty only, does **not** re-execute the program.
- `CheckedSim` — `float64` symplectic/energy drift summary (`CHECKED` / `UNKNOWN`); kernel checks finite `max_dh ≤ tol`, does **not** re-run the integrator.
- `PdeMonitor` — `float64` CFL/divergence/norm/energy metrics (`CHECKED` only); kernel checks finite threshold inequalities, does **not** re-run the PDE solver.
- `QuantumCert` (`float64` / `ComplexFloat`) — approximate floating-point check capped at `CHECKED` / `REFUTED` (`0 < tol ≤ 0.1`).
- `BmcCert` (`bounded`) and `SynthCert` (`bounded`) — finite unrolling/bound only; cannot establish unbounded properties.
- `PrimeCert` (`bpsw`) — Baillie-PSW pseudoprimality test capped at `UNKNOWN` / `CHECKED` (probabilistic only; never `PROVED`).
- `CollatzSieve` — verifies individual contracting residue rules, does not verify full `2^K` residue coverage (`BOUNDED`).

### Tier 3 — Explicitly NOT Formally Proved (Residual TCB)

- **Toolchain & Platform:** Go `1.24.3` compiler, runtime, garbage collector, `math/big`, `crypto/sha256`, Linux kernel, and x86_64 CPU hardware.
- **Front-End Semantic Correspondence:** Noether does **not** formally prove that user `.noe` source code translates faithfully into the `o.Goal` strings or DIMACS/SMT encodings inside a certificate. Several rules (`LinArith`, `SOS`, `BuckinghamPi`, `PrimeCert`, `BoundedForall`, `MatCert`, `OdeEnclosure`, `SatModel`, `SmtModel`) verify the mathematical evidence *internally* without binding it to `o.Goal`, and `SatUnsatRup`/`SmtUnsat` only reject a `"SAT"` prefix. Similarly, `source_sha256` is format-checked (empty or 64 lowercase hex chars), not cross-hashed against an external `.noe` file unless the caller checks it.
- **Sub-Proof Semantic Entailment:** For `BmcCert`, `SynthCert`, and `LoopInvariant`, `checkSmtSubProofBindsVars` prevents trivial/unrelated substitutions via variable and goal-text checks, which is stronger than v2 but still weaker than a full semantic entailment checker inside a proof assistant.
- **Whole-Language Soundness & Termination:** Full operational semantics, type soundness, and termination of the Noether language (`internal/eval`, `internal/vm`, `internal/types`, `internal/par`, `internal/aibridge`) are outside the TCB.
- **Physical / Modeling Assumptions:** Equations of motion, boundary conditions, unit dimensions, and empirical tolerances reflect user-supplied models.
- **Formally Verified DRAT Checking:** `internal/drat` is tested against synthetic/red-team/discovery proofs, **not** formally proved sound in a theorem prover. Neither `drat-trim` nor the CakeML-verified `cake_lpr` binary is preinstalled on this host.

---

## 7. Independent External Verification Instructions

You do **not** need to trust `bin/noether` (or even `bin/noether-verify` for SAT/UNSAT proofs). Run the following from `/home/antigravity/noether`:

### 1. Inspect the Verifier Identity & Rebuild From Source

```bash
# Confirm binary identity, Go version, TCB allowlist, and zero external deps
./bin/noether-verify --tcb-info --json

# Rebuild statically from source and compare SHA-256
CGO_ENABLED=0 go build -o /tmp/noether-verify ./cmd/noether-verify
sha256sum /tmp/noether-verify bin/noether-verify
```

### 2. Re-Run the TCB Purity, Audit & Mutation Fuzz Gates

```bash
# Verify transitive deps of cmd/noether-verify contain only stdlib + 5 TCB packages
go list -f '{{.Deps}}' ./cmd/noether-verify

# Run v3.0 audit regressions, LOC/import purity gates, and 29-rule mutation fuzzing
go test -v ./internal/kernel -run "TestV3Audit"
go test -v ./tests -run "TestDRATTCBBoundAndStdlibOnly|TestNoetherVerifyImportPurity|TestCertMutationFuzz$"
```

### 3. Batch-Verify Certificates & Proofs with `bin/noether-verify`

```bash
# Verify a single certificate
./bin/noether-verify --cert discoveries/proofs/track_a/wr3_1_1_1_n24.cert.json --json

# Verify a single DIMACS + DRAT proof pair
./bin/noether-verify \
  --dimacs discoveries/proofs/track_a/wr3_1_1_1_n24.cnf \
  --drat   discoveries/proofs/track_a/wr3_1_1_1_n24.drat \
  --json

# Batch-verify an entire proof track directory (JSON summary)
./bin/noether-verify --batch discoveries/proofs/track_a --json
```

### 4. Cross-Check UNSAT Proofs with Independent External Checkers (`drat-trim` / `cake_lpr`)

`drat-trim` and `cake_lpr` are **NOT preinstalled** on this host. On a machine with them installed, cross-check any emitted `.cnf` / `.drat` pair without using any Noether binary at all:

```bash
# Check with drat-trim (standard SAT Competition C checker)
drat-trim discoveries/proofs/track_a/wr3_1_1_1_n24.cnf \
          discoveries/proofs/track_a/wr3_1_1_1_n24.drat

# Check with cake_lpr (CakeML formally verified LRAT checker; requires lrat export via drat-trim -L)
drat-trim discoveries/proofs/track_a/wr3_1_1_1_n24.cnf \
          discoveries/proofs/track_a/wr3_1_1_1_n24.drat \
          -L /tmp/wr3_1_1_1_n24.lrat
cake_lpr  discoveries/proofs/track_a/wr3_1_1_1_n24.cnf \
          /tmp/wr3_1_1_1_n24.lrat
```

*(Note: verify that `source_sha256` inside any `.cert.json` matches `sha256sum <program.noe>` externally when binding a certificate back to a specific source file.)*
