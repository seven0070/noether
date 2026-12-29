# Noether v40.0

[![verify](https://github.com/seven0070/noether/actions/workflows/verify.yml/badge.svg)](https://github.com/seven0070/noether/actions/workflows/verify.yml)

> *"Every mathematical answer should come with evidence of why it is correct."*

> **What's new in `v40.0` (Stair 64):** Native zero-dependency integration of the five-pillar `Stair 63 Uncovered` stack — allowlisted literature ingestion & fail-closed quarantine (`noether vade ingest`), pluggable beam proposer + exact rational polynomial gate + live Lean 4 kernel gate (`noether vade beam-search`), hand-written OTLP protobuf/gRPC wire codec + trace waterfall + stateful `firing→resolved` alert lifecycle, zero-CDN Live Visual Time Chamber & collector server (`noether vade chamber-ui`), and content-addressed library branch DAG with 3-way merge conflict detection, GC, optional auto-git (default OFF), and 12/12 `OPEN_UNSOLVED` registry (`noether vade lib-branch`, `noether vade uncovered-demo`). Frozen TCB, zero external Go deps, and pinned `substrate/` (`13` modules, `179` declarations, `27/27` smoke) remain untouched.

**Noether** (`.noe`) is a statically typed, zero-dependency language for Mathematics, Physics, Certified Combinatorial Search, Lean 4 Theorem Compounding, Autonomous Multi-Domain Research Campaigns, and Trustworthy AI Verification. Implemented in pure **Go 1.27.5** (`CGO_ENABLED=0`, zero external modules in [`go.mod`](go.mod)), it compiles into two static `linux/amd64` binaries: the full language/solver runtime **`bin/noether`** (`~24M`) and the isolated minimal verifier **`bin/noether-verify`** (`~5.6M`), plus a browser WebAssembly build (`tools/noether-symbiote/wasm/noether.wasm`, `~8.8M`).

Every proof, numerical enclosure, simulation, combinatorial search result, and AI-proposed conjecture carries an honest epistemic status from a strict lattice enforced by the trusted kernel ([`internal/kernel/status.go`](internal/kernel/status.go)):

| Status | Rank | Exact Meaning |
|---|---:|---|
| `PROVED` | 5 | Deductive proof verified by `internal/kernel` (or a model-checked `SAT`/`SMT` witness via `sat/rup.VerifyModel` / `internal/drat.VerifyModel` and exact `ℚ` atom replay). |
| `CERTIFIED` | 4 | Outward-rounded interval enclosure (`lo <= exact <= hi`), Krawczyk box, `ComplexIV` bound, or `OdeEnclosure` using explicit precision. |
| `BOUNDED` | 3 | Exhaustive finite-range check, finite residue sieve, or `k`-step BMC unrolling — **never** promoted to unbounded `PROVED`. |
| `CHECKED` | 2 | Runtime assertion, AD parity check, or `float64` simulation/PDE/quantum monitor within tolerance — **never** promoted to `PROVED` or `CERTIFIED`. |
| `REFUTED` | 1 | Verified concrete counterexample witness, `UNSAT` RUP/DRAT proof, or replayed BMC failing trace. |
| `UNKNOWN` | 0 | Incomplete, budget exhausted, drift violation, probabilistic-only result (e.g., BPSW `>= 2^64`), or unproved obligation. |

When aggregating obligations into a `cert/v1` or `cert/v2` certificate's `overall_status`, the kernel selects the **weakest** rank (`UNKNOWN` always dominates; `REFUTED` is never hidden behind `PROVED`).

---

## What's New in v39.0 (Stair 63: OTLP Agent Telemetry, Verified Research Radar & Discovery-to-Library Compounding, PR #102)

`v39.0` introduces **Loglane-inspired zero-dependency W3C/OTLP-JSON agent telemetry**, a **Horizon-inspired Verified Research Radar**, and a fail-closed **Discovery-to-Library compounding bridge** (`noether vade radar`), connecting the `v36.0` Frozen-Statement Acceptance Gate directly to the `v38.0` persistent runtime verified library under `$NOETHER_HOME/library/` — in **pure Go stdlib** with **zero external Go dependencies**, **100% immutable `substrate/`**, **zero Mathlib**, **zero `sorry`** in production proofs, **zero custom axioms**, **zero `native_decide`/`ofReduceBool`/`trustCompiler`**, and the **frozen TCB completely untouched** (`internal/kernel`, `internal/drat`, `internal/sat/rup`, `cmd/noether-verify`, `go.mod`):

### 1. Loglane-Inspired W3C/OTLP-JSON Agent Telemetry ([`internal/vade/telemetry_otel.go`](internal/vade/telemetry_otel.go))
- **Thread-Safe Zero-Dependency Tracer (`NewAgentTelemetryTracer`)**: Emits standard OTLP/JSON `resourceSpans` envelopes (`traces.otlp.json`) with W3C 32-hex `traceId` and 16-hex `spanId` parent-child linkage (deterministic under non-zero `--seed`, `crypto/rand` when `--seed=0`), plus structured `metrics.otlp.json` counters, gauges, and millisecond histograms (`WriteOTLPFiles`).
- **Deterministic Alerting & Optional Collector Export (`EvaluateAlerts`, `PostOTLPTraces`)**: Surfaces `CRITICAL` alerts on `false_promotions > 0` or `library_tamper_detected > 0` and `WARN` alerts on `unknown_rate > 0.5` or `gate_rejections > 0`, with optional explicit OTLP/HTTP POST export (`--otlp-endpoint`, 10s timeout, optional bearer token via `OTEL_EXPORTER_OTLP_BEARER_TOKEN`).

### 2. Horizon-Inspired Verified Research Radar & Discovery-to-Library Bridge ([`internal/vade/research_radar.go`](internal/vade/research_radar.go), [`cmd/noether/cmd_vade.go`](cmd/noether/cmd_vade.go))
- **Fail-Closed Discovery-to-Library Bridge (`PromoteFromDiscoveryReceipt`)**: Rejects any receipt where `!receipt.Promoted`, `receipt.Verdict != PROVED`, or `receipt.ReceiptHash == ""` before delegating to `v38.0`'s cold Lean 4.37.1 rebuild, `#print axioms` audit, immutable content-addressed version persistence, atomic `current` activation, and SHA-256 hash-chained `ledger.jsonl`.
- **Sealed Research Radar Digest (`GenerateResearchRadarDigest`, `VerifyResearchRadarDigest`, `noether vade radar`)**: Inspects the active `$NOETHER_HOME/library/` and pinned `substrate/`, evaluates telemetry alerts, and emits `traces.otlp.json`, `metrics.otlp.json`, `radar_digest.json` (with `digest_sha256`), and zero-noise `radar_digest.md` while keeping all 12 registered open conjectures strictly `OPEN_UNSOLVED`.

### 3. Verified Live Traced Compounding Demo (`CGO_ENABLED=0`, Lean 4.37.1)
- **Live `noether vade radar --run-compound-demo --json` (`wall_time_ms=5816`)**:
  - **Chained Runtime Library**: `active_library_hash=9e81ec7abb4f136c3cce50ce79bfc215752b314897bd6249e84f4e755f57a276` (chained onto `parent_hash=13023beb0893a77e8211ad376ae2724a5cb137a3365a7ae9eb01e59392d36925`), `active_library_modules=2` (`RadarHelperA`, `RadarDependentB` importing `NoetherLib.RadarHelperA`), `active_library_intact=true`.
  - **Signals & Adversarial Guard**: `verified_wins=2`, `blocked_traps=1` (lying-worker incomplete-proof trap rejected at both Acceptance Gate and Discovery-to-Library Bridge), **`false_promotions=0`**.
  - **OTLP Telemetry & Sealed Digest**: `span_count=7` (`gate.eval.A`, `library.promote.A`, `gate.eval.B`, `library.promote.B`, `gate.adversarial_guard`, `radar.digest`, `radar.campaign`; W3C `traceId=b0fe09eea607308758df542a70570541`), `metrics=12` points, `digest_sha256=34056a7f9cfb3dc2970e5ffbd788404b22514fa36625f9e3ad8d31ad924e66fd`.
  - **Runtime Provenance & Epistemic Honesty**: `noether vade lib-status --verify --json` PASS (`intact=true`, `module_count=2`, `ledger_entries=2`, `ledger_intact=true`, `ledger_head_hash=c8f8bd709ce7917abd68ae52b591446a4bd953432ff20b6c81bc395f0fd51059`); `open_conjecture_honesty=true` (**all 12/12 registered open conjectures strictly `OPEN_UNSOLVED`**); `substrate/` kept **100% immutable**.

---

## What's New in v38.0 (Stair 62: Runtime-First Persistent Verified Lean Library & Release Lock Manifest, PR #101)

`v38.0` introduces a **Runtime-First Persistent Verified Lean Library** under `$NOETHER_HOME/library/` plus a Git-tracked reproducible release lock manifest ([`library.lock.json`](library.lock.json)), enabling promoted pure-core Lean 4.37.1 lemmas to compound across process restarts with **zero Git in the runtime trust boundary**, **100% immutable `substrate/`**, **pure Go stdlib** (zero external Go dependencies), **zero Mathlib**, **zero `sorry`** in production proofs, **zero custom axioms**, **zero `native_decide`/`ofReduceBool`/`trustCompiler`**, and the **frozen TCB completely untouched** (`internal/kernel`, `internal/drat`, `internal/sat/rup`, `cmd/noether-verify`, `go.mod`):

### 1. Immutable Pinned Substrate & Reproducible Release Lock Manifest ([`library.lock.json`](library.lock.json))
- **100% Immutable `substrate/` (`noether vade lean-substrate --lake-dir=substrate --verify-smoke`)**: Pinned pure-core Lean 4.37.1 substrate remains completely untouched (**`13` modules / `179` declarations / `27/27` smoke checks**, `no_sorry_clean=true`, `ManifestHash=4b85b60ce24062d8257e001a4692073c1ef6cea328b46e416fdeaab66989572a`).
- **Committed Baseline Release Lock ([`library.lock.json`](library.lock.json))**: Pins `schema=noether.library-lock/v1`, `lean_toolchain=leanprover/lean4:v4.37.1`, `substrate_manifest_hash=4b85b60ce24062d8257e001a4692073c1ef6cea328b46e416fdeaab66989572a`, all 12 open conjectures strictly tagged `OPEN_UNSOLVED`, and `lock_sha256=bcb8a07eb27b63549b637604ed6b3c420bfb1965784d488cc3b2f1956ade9725`.

### 2. Runtime Content-Addressed Verified Library & CLI ([`internal/vade/verified_library.go`](internal/vade/verified_library.go), [`cmd/noether/cmd_vade.go`](cmd/noether/cmd_vade.go))
- **Runtime Layout (`$NOETHER_HOME/library/`)**: Stores read-only content-addressed versions in `versions/<library-hash>/` (`NoetherLib/*.lean`, `olean/NoetherLib/*.olean`, `manifest.json`), activates via atomic relative symlink swap (`current -> versions/<library-hash>`), and appends SHA-256 hash-chained provenance records to `ledger.jsonl`.
- **Fail-Closed Promotion Pipeline (`PromoteLibraryModule`, `VerifyActiveLibrary`, `RollbackVerifiedLibrary`, `ExportLibraryReleaseLock`)**:
  1. Stage candidate + verify active library integrity first (fail closed on tamper).
  2. Enforce strict purity & import allowlist (`NoetherLib.<Mod>` and `NoetherSubstrate.<Mod>` only; rejects `sorry`, `sorryAx`, `admit`, `native_decide`, `ofReduceBool`, `trustCompiler`, `axiom`, `partial`, `unsafe`, `extern`, `implemented_by`, `macro`, `elab`, `syntax`, `set_option`, `#exit`).
  3. Topologically sort and cold-rebuild every module in Lean 4.37.1 (`-R`/`-o`) + cold `#print axioms` audit (`VerifyLeanAxiomOutput`, standard axioms only).
  4. Persist immutable `versions/<library-hash>/` → optional human-approval activation gate (`--require-approval` / `--human-approved`) → atomic `current` symlink swap → append hash-chained `PROMOTE`/`ROLLBACK` provenance record.
- **CLI Subcommands**: `noether vade lib-promote`, `noether vade lib-status`, `noether vade lib-rollback`, and `noether vade lib-lock`.
- **`grand-unify` Integration ([`internal/vade/grand_unify.go`](internal/vade/grand_unify.go))**: Reports `ActiveLibraryHash`, `ActiveLibraryModules`, and `ActiveLibraryIntact` (CLI, JSON report, and HTML Command Center dashboard) via `--home` / `NOETHER_HOME` while keeping promoted helper lemmas strictly separate from all 12 registered open conjectures (`OPEN_UNSOLVED`).

### 3. Verified Live Cross-Restart Compounding, Tamper Fail-Closed & Rollback (`CGO_ENABLED=0`, Lean 4.37.1)
- **Process 1 (`lib-promote`, `HelperA` / `helper_a_sq_mod4`)**: `hashA=83279070d66e4a2bc6060a51480c500c6e1a3953afaed7659553194e22eda325`, `axioms=[Classical.choice, Quot.sound, propext]`, `elapsed_ms=1352`.
- **Process 2 (fresh OS process, `lib-promote`, `DependentB` importing `NoetherLib.HelperA` / `dependent_b_sum_two_sq`)**: `parent_hash == hashA`, `hashB=55df164b7e0a5696618d768c5c0fe7b3ec54d8c6c2f86b6ebb6cfec70a962bb2`, `axioms=[Classical.choice, Quot.sound, propext]`, `elapsed_ms=1951`.
- **Process 3 (`grand-unify --subject=. --verify-lean --json`)**: `active_library_hash == hashB`, `active_library_modules=2`, `active_library_intact=true`, **12/12 open conjectures strictly `OPEN_UNSOLVED`**.
- **Process 4 (Tamper `DependentB.lean` → `lib-status --verify --json`)**: **Fails closed** (`exit=1`, `intact=false`, exact SHA-256 mismatch detected).
- **Process 5 (`lib-rollback --to=<hashA> --json`)**: Atomically reactivates `hashA` (`active_library_hash == hashA`, `module_count=1`, `intact=true`, `ledger_intact=true`, `ledger_entries=3`).
- **Process 6 (`lib-lock --json`)**: Exports valid `noether.library-lock/v1` (`lock_sha256=fe138e30848b6a6ca2f653ba803463ff20f8f3a86da29c8b6bb66411d0ceb619`).

---

## What's New in v37.0 (Stair 61: Universal p ≡ 1 (mod 4) Mordell Theorem 99.95% & Frontier-Native Receipt-Gated Discovery Loop, PR #100)

`v37.0` breaks through the Erdős–Straus $p \equiv 3 \pmod 4$ prime-tower barrier with a **Universal $p \equiv 1 \pmod 4$ Mordell Parametric Theorem** ($3p + 1 = 4B$, $d \mid B$, $d \equiv 2 \pmod 3$) in pure-core Lean 4.37.1, expands the exact Erdős–Straus prime tower to **30 primes (`99.953764%` covered, 57-digit exact modulus)**, and plugs real open-frontier problem families directly into the `v36.0` Frozen-Statement Acceptance Gate via **`noether vade discover-frontier`** — in **pure Go stdlib** with **zero external Go dependencies**, **zero Mathlib**, **zero `sorry`** in production proofs, **zero custom axioms**, **zero `native_decide`/`ofReduceBool`/`trustCompiler`**, and the **frozen TCB completely untouched** (`internal/kernel`, `internal/drat`, `internal/sat/rup`, `cmd/noether-verify`, `go.mod`):

### 1. Universal $p \equiv 1 \pmod 4$ Mordell Theorem & Module 13 Pure-Core Substrate ([`substrate/NoetherSubstrate/MordellMod1.lean`](substrate/NoetherSubstrate/MordellMod1.lean))
- **Module 13 (`NoetherSubstrate.MordellMod1`)**: Proves the universal parametric theorem `erdos_straus_mordell_mod1_family` ($3p + 1 = 4B$, $p \bmod 3 \in \{1, 2\}$, $B = d \cdot e$, $d \equiv 2 \pmod 3$, $n \equiv 1 \pmod 3$, $(n + d) \equiv 0 \pmod p \implies \text{ErdosStraus}(n)$) plus **20 concrete $p \equiv 1 \pmod 4$ prime theorems** across $p \in \{13, 29, 37, 53, 61, 73\}$ and 3 new smoke theorems (`smoke_mordell_mod1_p13`, `smoke_mordell_mod1_p53`, `smoke_mordell_mod1_p73`) in pure-core Lean 4.37.1 (standard axioms only).
- **Expanded Pinned Substrate (`noether vade lean-substrate --lake-dir=substrate --verify-smoke`)**: **`13` modules / `179` declarations / `27/27` smoke checks**, `no_sorry_clean=true`, `ManifestHash=4b85b60ce24062d8257e001a4692073c1ef6cea328b46e416fdeaab66989572a`.

### 2. 30-Prime Erdős–Straus Combined Mod-1 + Mod-3 Tower ([`internal/vade/frontier_discovery.go`](internal/vade/frontier_discovery.go))
- **Exact CRT Tower (`DefaultMod1PrimeTowerPrimes`, `SynthesizeErdosStraus30PrimeTower`)**: Combines all **20** primes $p \equiv 3 \pmod 4$ (`DefaultDeepPrimeTowerPrimes()`) with **10** primes $p \equiv 1 \pmod 4$ (`[13, 17, 29, 37, 41, 53, 61, 73, 89, 97]`) over the base-840 Mordell covering (`6` exceptional classes, all $\equiv 1 \pmod 3$):
  - **Exact Modulus**: **57-digit** exact `big.Int` modulus (`TotalPrimes=30`).
  - **Exact Density**: **`99.953764%`** covered (`0.046236%` uncovered), cutting Mordell's `834/840` hard classes by **`-93.527%`** (`93.526964%`) and `v32.0`'s 20-prime tower by **`-52.979%`** (`52.979498%`).
  - **Pure-Core Lean 4.37.1 Verification**: Emits and verifies `erdos_straus_mod1_tower.lean` (`LeanVerified=true`, `SoundnessGatePassed=true`, `Axioms=[propext, Classical.choice, Quot.sound]`, `WallTimeMs=4839`, `ConjectureStatus=OPEN_UNSOLVED`).

### 3. Frontier-Native Receipt-Gated UCB1 Autonomous Discovery ([`internal/vade/frontier_discovery.go`](internal/vade/frontier_discovery.go), `noether vade discover-frontier`)
- **Real Open-Frontier Families Through the Acceptance Gate (`RunFrontierDiscoverySession`)**: Runs UCB1 bandit selection across 5 frontier families (`erdos_straus_mod1_frontier`, `collatz_terras_frontier`, `beal_odd_perfect_frontier`, `prime_gap_bunya_frontier`, and `adversarial_guard`) through `FreezeProblemSpec` → untrusted `CandidateEnvelope` → `EvaluateCandidateAtGate` (the sole promoter) → content-addressed store + Merkle ledger + cold `ReplayDiscoveryRun`.
- **Verified Live CLI Run (`noether vade discover-frontier --max-runs=12 --verify-lean --json`, `wall_time_ms=15402`)**:
  - **Verdicts**: `Runs=12`, `PROVED=6`, `CERTIFIED=4`, `ERROR=2` (`AdversarialBlocked=2`: lying self-verified worker + `sorry` trap both blocked), `REFUTED=0`, `UNKNOWN=0`, `TIMEOUT=0`, **`FalsePromotions=0`**.
  - **Cold Replay & Merkle Sealing**: `ReplayRunID=frontier-session-1-r01-erdos_straus_mod1_frontier`, `ReplayAllOK=true`, `LedgerMerkleRoot=sha256:0598311a7c2763fce58742d6a1a3aa33cdc0a708a2c08511b1afcb84902ad7ed`, `AllSoundnessGatesPassed=true`.
  - **Strict Epistemic Honesty (`OpenConjectureHonesty=true`)**: All 12 registered open conjectures (`collatz`, `erdos_straus`, `goldbach`, `legendre`, `twin_primes`, `odd_perfect`, `brocard`, `beal`, `bunyakovsky_sq1`, `sophie_germain`, `mersenne_primes`, `fermat_composites`) remain strictly tagged `OPEN_UNSOLVED`.

---

## What's New in v36.0 (Stair 60: Noether Discovery Engine — Frozen-Statement Receipt Gate, Interactive lean-searchd & Bounded UCB Autonomous Discovery, PR #99)

`v36.0` delivers a native, zero-dependency Go port and integration of **Noether Discovery** ([`internal/vade/discovery_gate.go`](internal/vade/discovery_gate.go), [`internal/vade/discovery_auto.go`](internal/vade/discovery_auto.go), `noether vade discover-gate`, and `noether vade discover-auto`), 100% compatible with `noether.problem-spec/v1` and `noether.autonomous-config/v1` — in **pure Go stdlib** with **zero external Go dependencies**, **zero Mathlib**, **zero `sorry`** in production proofs, **zero custom axioms**, **zero `native_decide`/`ofReduceBool`/`trustCompiler`**, and the **frozen TCB completely untouched** (`internal/kernel`, `internal/drat`, `internal/sat/rup`, `cmd/noether-verify`, `go.mod`):

### 1. Frozen-Statement Receipt Gate, Independent Checkers & Interactive `lean-searchd` ([`internal/vade/discovery_gate.go`](internal/vade/discovery_gate.go), `noether vade discover-gate`)
- **Single Authoritative Promoter (`FreezeProblemSpec`, `EvaluateCandidateAtGate`, `ReplayDiscoveryRun`)**: Every problem is canonicalized and SHA-256 hashed (`ProblemHash`) strictly **before** any search starts. Workers emit untrusted `CandidateEnvelope` artifacts (`verification_status: "unverified"`); only `EvaluateCandidateAtGate` may emit hash-sealed `VerificationReceipt` promotions (`PROVED`, `REFUTED`, or `CERTIFIED`) into a content-addressed artifact store with a Merkle ledger (`ComputeDiscoveryMerkleRoot`) and cold read-only replay (`ReplayDiscoveryRun`).
- **Distinct Gate-Side Independent Checkers**:
  - **Lean 4.37.1**: Cold pure-core Lean verification + `#print axioms` standard-axiom enforcement + forbidden-token anti-cheat gate (`sorry`, `admit`, `axiom`, `native_decide`, `ofReduceBool`, `trustCompiler`, `implemented_by`, `extern`, `unsafe`).
  - **Safe-AST Bounded Enumerator**: Independent finite-domain quantifier evaluator supporting multi-variable `forall`/`exists` bindings and explicit counterexample witness extraction.
  - **Exact Multivariate Polynomial Normalizer**: Symbolic ring normalization in $\mathbb{Z}[x_1,\dots,x_n]$ certifying exact identities (`CERTIFIED`) and refuting false identities with concrete integer counterexamples (`REFUTED`).
  - **Independent SAT & DRAT RUP Checker**: Model-checks satisfying assignments and independently verifies DRAT UNSAT proofs via pure-Go Reverse Unit Propagation (`dgVerifyDRATRUP`).
- **Interactive Goal-State `lean-searchd` (`DiscoveryLeanSession`, `RunLeanSearchD`)**: Pure-core tactic search with `ApplyTactic`, `Checkpoint`, `Restore`, and failed-tactic caching that exports unverified candidates exclusively to the cold Acceptance Gate.

### 2. Bounded UCB1 Yield-Bandit Autonomous Discovery ([`internal/vade/discovery_auto.go`](internal/vade/discovery_auto.go), `noether vade discover-auto`)
- **Bounded, Checkpointed Session Engine (`RunAutonomousDiscovery`)**: Refuses uncapped runs unless a `STOP` file is explicitly configured; enforces `max_runs` and `max_wall_seconds` caps, checks `STOP` files every cycle, performs atomic checkpointing (`checkpoint.json`), deduplicates by `ProblemHash` idempotency key on resume, and quarantines corrupt checkpoints (`checkpoint.corrupt.<ts>.json`) while rebuilding cleanly from committed store receipts.
- **UCB1 Yield Bandit**: Explores all 6 seeded problem families (`bounded_forall_exists`, `identity_polynomial`, `counterexample_hunt`, `sat_random`, `sat_pigeonhole`, `lean_nat_templates`) plus optional `inbox_dir` specs, learning **only** from gate-verified outcomes (`PROVED`/`REFUTED`/`CERTIFIED` = yield `1.0`, `UNKNOWN` = cost `0.0`, never evidence of falsity).

### 3. Verified Live CLI Results (`CGO_ENABLED=0`, Lean 4.37.1)
- **Real `Noether Discovery` Example Compatibility**:
  - `lean-theorem.json`: `verdict=PROVED`, `promoted=true`, `claim_scope=lean4_kernel_core`, standard axioms only (`1708ms`).
  - `bounded-certified.json`: `verdict=CERTIFIED`, `promoted=true`, `claim_scope=bounded_exhaustive_domain(441_points)`.
  - `finite-sat.json`: `verdict=CERTIFIED`, `promoted=true`; `identity-certified.json`: `verdict=CERTIFIED`, `promoted=true`; `counterexample-refuted.json`: `verdict=REFUTED`, `promoted=true` (`x=10`).
- **Adversarial Gate Demo (`noether vade discover-gate --demo-adversarial --json`)**: **`7/7` adversarial attacks rejected**, **`false_promotions=0`**, `4/4` positive checks passed, `all_passed=true`.
- **Bounded Autonomous Session (`noether vade discover-auto --config=autonomous-config.json --max-runs=16 --json`)**: `runs=16`, **`false_promotions=0`**, `PROVED=3`, `CERTIFIED=11`, `REFUTED=1`, `UNKNOWN=1`, `ledger_merkle_root=sha256:a682740d387e0dcf635461ee83e7ab7cc4556e2c3dd32e8ba0f64f6ff081f931`; cold `--replay=auto-session-1-0004` reverified `PROVED` with `problem_hash_ok=true`, `artifact_hash_ok=true`, `merkle_ok=true`, axioms `["propext","Classical.choice","Quot.sound"]`.

---

## What's New in v35.0 (Stair 59: 12/12 Open-Frontier Substrate & Grand Unified Research Command, PR #98)

`v35.0` completes **12/12 formal pure-core Lean 4.37.1 substrate coverage** across all 12 registered open mathematical conjectures and introduces **`noether vade grand-unify`**, uniting the 12/12 substrate with all 4 integrated research tools (**Grow**, **Noether Loop**, **Time Chamber Phase 4**, and **Blood Compute [heuristic-only]**) in a single deterministic, zero-mutation campaign — in **pure Go stdlib** with **zero external Go dependencies**, **zero Mathlib**, **zero `sorry`** in production proofs, **zero custom axioms**, **zero `native_decide`/`ofReduceBool`/`trustCompiler`**, and the **frozen TCB completely untouched** (`internal/kernel`, `internal/drat`, `internal/sat/rup`, `cmd/noether-verify`, `go.mod`):

### 1. Bunyakovsky $n^2 + 1$ Pure-Core Lean 4.37.1 Substrate ([`substrate/NoetherSubstrate/BunyakovskySq1.lean`](substrate/NoetherSubstrate/BunyakovskySq1.lean))
- **Module 12 (`NoetherSubstrate.BunyakovskySq1`)**: Completes **12/12** formal substrate coverage of all registered open conjectures with pure-core Lean 4.37.1 proofs (standard axioms only) of `sq_plus_one_never_div3`, `sq_plus_one_never_div4`, `sq_plus_one_never_div7`, `sq_plus_one_never_div11`, `sq_plus_one_mod5_div`, `sq_plus_one_mod13_div`, `sq_plus_one_prime_ge5_even`, and `sq_plus_one_prime_ge17_mod10` (proving $n \equiv 0, 4, \text{or } 6 \pmod{10}$ whenever $n^2+1 \ge 17$ is prime, eliminating 70% of all $n \ge 4$).
- **Expanded Substrate Index (`noether vade lean-substrate --lake-dir=substrate --verify-smoke`)**: **`12` modules / `155` declarations / `24/24` smoke checks**, `no_sorry_clean=true`, `ManifestHash=e82a6c4a943ff6bb8c1428df1183d6630fb35041c0973e0eead758e5f5f244cc`.

### 2. Grand Unified Research Command & HTML Command Center ([`internal/vade/grand_unify.go`](internal/vade/grand_unify.go), `noether vade grand-unify`)
- **Single Unified Entrypoint (`DefaultGrandUnifyFrontiers`, `RunGrandUnifiedCampaign`, `RenderGrandUnifyDashboardHTML`)**: Indexes & smoke-verifies all 12/12 open-frontier substrate modules, exercises the **Time Chamber Phase 4** live gateway in-process (`httptest.NewServer`), diagnoses open walls and exports 5 drop-ready **Noether Loop** interchange files (`conjectures.json`, `library.jsonl`, `strategy_memory.jsonl`, `plan.json`, `grow_state.json`), attaches **Grow** non-destructively (SHA-256 subject fingerprint verified before & after), enforces **Blood Compute** as strictly `heuristic`-only (advisory, never bypassing Lean 4), and renders a standalone dark-mode HTML Command Center (`grand_unify_dashboard.html`, escaped via `html.EscapeString`) plus SHA-256 sealed `grand_unify_manifest.json` and `grand_unify_report.md`.
- **Verified Live CLI Run (`noether vade grand-unify --subject=. --verify-lean --json`, `wall_time_ms=7791`)**:
  - **Substrate & Frontiers**: `frontiers=12/12`, `modules=12`, `declarations=155`, `smoke=24/24`, `manifest_hash=e82a6c4a943ff6bb8c1428df1183d6630fb35041c0973e0eead758e5f5f244cc`.
  - **Time Chamber Phase 4**: `chamber_phase=PHASE_4_LIVE_NOETHER`, `promoted=5`, `rejected=1` (deliberate `sorry` trap blocked), `401=true`, `403=true`, `ledger_intact=true` (head `6e16db297002...`), `tamper=true`.
  - **Grow, Noether Loop & Blood Compute**: `grow_form=Elder` (`meta=4`, `growth=12.25`, `untouched=true`), `loop_files=5` (`conjectures=13 ∩ library=12 == ∅`), `blood=heuristic`, `all_soundness_gates_passed=true`, `manifest_sha256=46359da4f5750b74264de76cc64f44a28ee32945e0c5f73dc1b6615f5160e3ef`.
  - **Strict Epistemic Honesty (`open_conjecture_honesty=true`)**: All 12 registered open conjectures (`collatz`, `erdos_straus`, `goldbach`, `legendre`, `twin_primes`, `odd_perfect`, `brocard`, `beal`, `bunyakovsky_sq1`, `sophie_germain`, `mersenne_primes`, `fermat_composites`) remain strictly tagged `OPEN_UNSOLVED`.

---

## What's New in v34.0 (Stair 58: Time Chamber Phase 4 Live Gateway, Head Master Edicts & Fermat/Mersenne Lean Substrate, PR #97)

`v34.0` advances **Noether Time Chamber** integration to **Phase 4 (`PHASE_4_LIVE_NOETHER`)** and expands the pinned pure-core Lean 4.37.1 substrate to **11 modules / 140 declarations** — in **pure Go stdlib** with **zero external Go dependencies**, **zero Mathlib**, **zero `sorry`** in production proofs, **zero custom axioms**, **zero `native_decide`/`ofReduceBool`/`trustCompiler`**, and the **frozen TCB completely untouched** (`internal/kernel`, `internal/drat`, `internal/sat/rup`, `cmd/noether-verify`, `go.mod`):

### 1. Fermat & Mersenne Pure-Core Lean 4.37.1 Substrate ([`substrate/NoetherSubstrate/FermatAndMersenne.lean`](substrate/NoetherSubstrate/FermatAndMersenne.lean))
- **Module 11 (`NoetherSubstrate.FermatAndMersenne`)**: Adds 11 pure-core Lean 4.37.1 declarations (`fermat`, `mersenne`, `fermat_odd`, `fermat_ge_three`, `fermat_recurrence`, `fermat_mod3_eq2`, `fermat_5_euler_factor` [`641 * 6700417`], `mersenne_odd`, `mersenne_mod8_eq7`, `mersenne_div_mul`, `mersenne_prime_exp_composite_witness`) plus 3 smoke theorems in [`substrate/NoetherSubstrate/Smoke.lean`](substrate/NoetherSubstrate/Smoke.lean) (`smoke_fermat_5_euler` `[propext]`; `smoke_fermat_mod3`, `smoke_mersenne_div_mul` `[propext, Classical.choice, Quot.sound]`).
- **Expanded Substrate Index (`noether vade lean-substrate --lake-dir=substrate --verify-smoke`)**: `modules=11`, `declarations=140`, `no_sorry_clean=true`, `smoke=21/21`, `ManifestHash=7cb02c17ce38acce4eedc17c5d211c315083af96302fb974999674bec88e900e` (`elapsed=1896ms`).

### 2. Phase 4 Live Gateway, Head Master Edicts & Human Approval Gate ([`internal/vade/chamber_gateway.go`](internal/vade/chamber_gateway.go), `noether vade chamber-gateway`)
- **6 Head Master Edicts (`DefaultHeadMasterEdicts`, `ApplyHeadMasterEdict`)**: `deploy_verification_guild`, `research_sprint`, `festival_of_rest`, `climate_shield`, `austerity`, and `open_frontier`.
- **Hardened Local HTTP Gateway (`NewChamberGatewayHandler`, `StartChamberGatewayServer`)**: Loopback-only default bind (`127.0.0.1:8767`, `ValidateChamberGatewayConfig` rejects empty tokens and non-loopback hosts unless `AllowNonLoopback=true`), constant-time auth (`crypto/subtle.ConstantTimeCompare` on `Authorization: Bearer` or `X-Noether-Token`), strict CORS locked to `https://noether-time-chamber.apps.grok.bot`, `1 MiB` body cap, and `10s` `ReadHeaderTimeout`.
- **Endpoints**: `GET /health`, `GET /edicts`, `GET /status`, `GET /ledger`, and `POST /dispatch` (routing to all 5 Guild specialists and chaining canonical sorted-key SHA-256 Merkle-DAG entries via `ComputeChamberLedgerHash` / `VerifyChamberLedgerChain`).
- **Fail-Closed Human Approval Gate**: Any `POST /dispatch` with `action_kind` of `external_write`, `publish`, or `spend` without `human_approved=true` is strictly refused with HTTP `403` (`APPROVAL_REQUIRED`), leaving the ledger untouched.

### 3. Verified Live CLI Demo (`noether vade chamber-gateway --run-phase4-demo --subject=. --json`, Lean 4.37.1)
- **End-to-End Phase 4 Results (`wall_time_ms=3029`)**: `phase=PHASE_4_LIVE_NOETHER`, `toolchain_id=leanprover/lean4:v4.37.1`, `edicts_count=6`, `health_ok=true`, `unauth_blocked_401=true`, `publish_approval_blocked_403=true`.
- **All 5 Guild Specialists**: `promoted_count=5`, `rejected_count=1` (deliberate `sorry` trap blocked), `proof=true` (`0` custom axioms), `atp=true`, `tcb=true` (`tcb_files=19`, `decls=140`, `smoke=21/21`, `fermat_module=true`), `nt=true` (`es_20p_digits=41`, `es_density=99.901668%`, `collatz_16=63422/65536`, `fermat_mersenne_exact=true`), `sec=true`.
- **Ledger & Safety Invariants**: `ledger_intact=true` (`ledger_entries=6`, head `7fa14a01d290f34f99daf76e83e7e3d171d64ce34e5bad9a0a9b0dfb97983e8d`), `tamper_check_detected=true`, `subject_untouched=true`, `all_soundness_gates_passed=true`, `manifest_sha256=cc722765513c3b0a354571c528406aece013241e8b12b344c759e4a53edce33f`.
- **Strict Epistemic Honesty (`open_conjecture_honesty=true`)**: All 10 tracked open conjectures (`erdos_straus`, `collatz`, `beal`, `odd_perfect`, `brocard`, `goldbach`, `twin_primes`, `legendre`, `fermat_primes`, `mersenne_primes`) remain strictly `OPEN_UNSOLVED`.

---

## What's New in v33.0 (Stair 57: Noether Time Chamber Integration — Phases 1–3 Verification Guild, Merkle-DAG Ledger & Snapshot Bridge, PR #96)

`v33.0` integrates **Noether Time Chamber** (`https://noether-time-chamber.apps.grok.bot/`) in **pure Go stdlib** and **pure-core Lean 4.37.1** via `noether vade time-chamber`, adding byte-compatible snapshot import/export, a SHA-256 Merkle-DAG ledger bridge, and a **5-member Verification & Audit Guild** operating in read-only shadow / ledger-gated mode — with **zero external Go dependencies**, **zero Mathlib**, **zero `sorry`** in production proofs, **zero custom axioms**, **zero `native_decide`/`ofReduceBool`/`trustCompiler`**, and the **frozen TCB completely untouched** (`internal/kernel`, `internal/drat`, `internal/sat/rup`, `cmd/noether-verify`, `go.mod`, `substrate/`):

### 1. Byte-Compatible Snapshot & Merkle-DAG Ledger Bridge ([`internal/vade/time_chamber.go`](internal/vade/time_chamber.go), `noether vade time-chamber`)
- **Snapshot Interchange (`ImportChamberSnapshot`, `ExportChamberSnapshot`)**: Round-trips `noether-chamber-snapshot-day-0.json` (`version: 1`) from `https://noether-time-chamber.apps.grok.bot/` and verifies envelope `checksum_sha256` (`ad0997feb466b346...`) and full chain integrity before appending new guild records.
- **Canonical Sorted-Key SHA-256 Ledger (`ComputeChamberLedgerHash`, `VerifyChamberLedgerChain`)**: Computes deterministic SHA-256 hashes over alphabetically sorted compact-JSON keys matching the Time Chamber web app (`SHA256(canonical_json(entry without hash))`), verified independently across all 8 entries including the original genesis hash `8b22d9750a8f377539c1ac7fc5b6c866eb6fb9199baa8e3de4a12a3fc312aab1`.
- **`neuro-civ-export-v1` Ledger Export**: Writes `neuro_civ_ledger_export.json` alongside `chamber_snapshot.json`, `time_chamber_report.json`, and `time_chamber_report.md` strictly into `--out` while performing a non-mutating tamper check (`tamper_check_detected=true`).

### 2. Five-Member Verification & Audit Guild (`RunTimeChamberGuild`)
1. **`Proof Engineer`**: Runs a live pure-core Lean 4.37.1 proof packet with `#print axioms` and `ValidateSoundnessGate` (`PASSED`, promoted), plus a deliberate `sorry`-smuggling negative test packet (`REJECTED`, proving the gate blocks cheaters).
2. **`ATP Researcher`**: Runs `DiagnoseLoopWall` + `ScheduleLoopCompute` on frontier metrics and enforces zero-leakage (`conjectures ∩ library == ∅`).
3. **`TCB Auditor`**: Verifies `substrate/` (`125` declarations, smoke checks passing) and computes deterministic SHA-256 integrity hashes over the frozen TCB paths (`internal/kernel`, `internal/drat`, `internal/sat/rup`, `cmd/noether-verify`).
4. **`Number Theorist`**: Uses exact `big.Int` arithmetic to verify the Erdős–Straus 20-prime deep tower (`99.901668%`, 41-digit modulus) and Collatz Terras `bits=16` (`96.7743%`) counts while keeping all 8 open conjectures strictly `OPEN_UNSOLVED`.
5. **`Security Engineer`**: Validates `ValidateLoopKernelConfig` refuses empty tokens and non-loopback binds (`0.0.0.0:8766`) without `AllowNonLoopback`, and confirms the forbidden Lean token scanner catches `axiom`/`sorry`/`partial`/`unsafe`/`native_decide`.

### 3. Verified Live CLI Run (`noether vade time-chamber`, Lean 4.37.1)
- `noether vade time-chamber --subject=. --snapshot-in=<noether-chamber-snapshot-day-0.json> --verify-lean --json` (`wall_time_ms=3011`):
  - **Phase & Rank**: `phase=PHASE_3_LEDGER_GATED`, `toolchain_id=leanprover/lean4:v4.37.1`, `domain=Whole Mathematics`, `time_dilation=365`, `inside_days=30`, `seed=20261228`, `rank=Guild Master`, `proof_power=120 -> 120.2492`.
  - **Guild & Gate Outcomes**: 5/5 specialists `PASSED`, `promoted_count=5`, `rejected_count=1` (deliberate `sorry` trap).
  - **Merkle-DAG Ledger Integrity**: `ledger_intact=true`, `ledger_entries=8` (preserved original genesis `ledger[0].hash=8b22d9750a8f377539c1ac7fc5b6c866eb6fb9199baa8e3de4a12a3fc312aab1`, chained 7 new entries to `ledger_head_hash=d19f9aefc3f5f954a3314574534dc30136cf822e6667dee6409e080264370098`), `tamper_check_detected=true`.
  - **Safety & Epistemic Honesty**: **`subject_untouched=true`**, **`all_soundness_gates_passed=true`**, **`open_conjecture_honesty=true`** (all 8: `erdos_straus`, `collatz`, `beal`, `odd_perfect`, `brocard`, `goldbach`, `twin_primes`, `legendre` strictly `OPEN_UNSOLVED`).

```bash
# Run Stair 57 Noether Time Chamber Verification Guild (writes only into --out)
noether vade time-chamber --subject=. --snapshot-in=noether-chamber-snapshot-day-0.json --out=discoveries/time_chamber --verify-lean --json
```

> **Honest Scope (`v33.0`)**: All eight open conjectures (`erdos_straus`, `collatz`, `beal`, `odd_perfect`, `brocard`, `goldbach`, `twin_primes`, `legendre`) remain strictly **`OPEN_UNSOLVED`**. The Time Chamber bridge operates in non-destructive shadow / ledger-gated mode and never mutates the original repository.

---

## What's New in v32.0 (Stair 56: Deep Frontier Push & Closed-Loop Integration — Erdős–Straus 99.90%, Collatz Mod-65536 96.77% & PrimeGap/Goldbach Lean Substrate, PR #95)

`v32.0` pushes **eight** open-frontier mathematical tracks forward in **pure-core Lean 4.37.1** and **pure Go stdlib** via `noether vade loop-frontier`, breaking **`99.901668%`** on Erdős–Straus with a 20-prime Mordell CRT tower (41-digit exact modulus), breaking **`96.7743%`** on Collatz Terras modulo `65,536` (`791` minimal prefix-free contracting parity theorems), expanding the pinned Lean substrate with formal Prime-Gap, Goldbach, Legendre, and Sophie Germain modular theorems, and wiring the entire campaign directly into the **Noether Loop** (`https://noether-loop.apps.grok.bot`) closed-loop interchange bundle and non-destructive **Grow** shell — with **zero external Go dependencies**, **zero Mathlib**, **zero `sorry`**, **zero custom axioms**, **zero `native_decide`/`ofReduceBool`/`trustCompiler`**, and the **frozen TCB completely untouched** (`internal/kernel`, `internal/drat`, `internal/sat/rup`, `cmd/noether-verify`, `go.mod`):

### 1. Prime-Gap, Goldbach, Legendre & Sophie Germain Lean 4.37.1 Substrate ([`substrate/NoetherSubstrate/PrimeGapAndGoldbach.lean`](substrate/NoetherSubstrate/PrimeGapAndGoldbach.lean), [`substrate/NoetherSubstrate/Smoke.lean`](substrate/NoetherSubstrate/Smoke.lean))
- **Twin Prime & Mod-6 Prime Classification (`OPEN_UNSOLVED`)**: Proves `prime_ge5_mod6` (`p ≥ 5` prime `⇒ p % 6 = 1 ∨ p % 6 = 5`) and `twin_prime_ge5_mid_div6` (for any twin prime pair `(p, p + 2)` with `p ≥ 5`, `(p + 1) % 6 = 0`).
- **Goldbach's Conjecture Modular & Parity Filters (`OPEN_UNSOLVED`)**: Proves `goldbach_mod6_classification` (complete mod-6 residue classification for sums `p + q` of primes `p, q ≥ 5`) and `goldbach_even_sum_ge10` (`(p + q) % 2 = 0 ∧ p + q ≥ 10`).
- **Legendre's Conjecture Interval Lemmas (`OPEN_UNSOLVED`)**: Proves `legendre_interval_width` (`(n + 1)^2 - n^2 = 2*n + 1`) and `legendre_interval_odd_exists` (existence of an odd integer strictly between `n^2` and `(n + 1)^2` for every `n ≥ 1`).
- **Sophie Germain Prime Modular Filter (`OPEN_UNSOLVED`)**: Proves `sophie_germain_ge5_mod6` (`p ≥ 5`, `p` and `2*p + 1` both prime `⇒ p % 6 = 5`).
- **Expanded Pinned Substrate**: **`10` modules**, **`125` declarations**, **`18/18` smoke checks** passing (`lake --dir=substrate build` exit 0, `23 jobs`, standard axioms only), `ManifestHash=ef3abc099d6f3c3316cf3a1fc0d86becb1bcc908063dcd14a9b3d97185d1cf98`.

### 2. Deep Frontier Push & Closed-Loop Integration Engine ([`internal/vade/loop_frontier.go`](internal/vade/loop_frontier.go), `noether vade loop-frontier`)
- **20-Prime Erdős–Straus Mordell Deep Tower (`DefaultDeepPrimeTowerPrimes`)**: Extends `mod 840` across `[11, 19, 23, 31, 43, 47, 59, 67, 71, 79, 83, 103, 107, 127, 131, 167, 179, 191, 223, 239]` to a **41-digit exact modulus** (`25976068127355845016460209430026625598760`), reaching **`99.901668%`** coverage (**`-86.2336%`** hard classes vs Mordell `834/840`, **`-71.2781%`** vs `v29.0`), verified in pure core Lean 4.37.1 (`[propext, Classical.choice, Quot.sound]`).
- **Collatz Terras Mod-65,536 Sharded Covering (`bits=16`)**: Verifies **`791` minimal prefix-free contracting parity theorems** (`0` overlaps, `max_depth=16`) covering **`63,422 / 65,536` (`96.7743%`)** across 4 clean pure-core Lean 4.37.1 shards with bounded 2-way concurrency, reducing remaining hard classes to `2,114` (**`-18.3784%`** vs `bits=15`).
- **Closed-Loop `Noether Loop` + `Grow` Integration (`RunClosedLoopFrontierCampaign`)**: Runs `DiagnoseLoopWall` on remaining Erdős–Straus (`0.098332%`) and Collatz (`2,114 / 65,536`) walls, schedules compute via `ScheduleLoopCompute` with updated `v32.0` scaling rates, attaches `GrowOrganism` non-destructively (SHA-256 subject fingerprint verified untouched), renders `grow_dashboard.html`, exports all **5 drop-ready `https://noether-loop.apps.grok.bot` interchange files** (`conjectures.json` strictly disjoint from `library.jsonl`, `library.jsonl`, `strategy_memory.jsonl`, `plan.json`, `grow_state.json`), and seals `loop_frontier_manifest.json` (SHA-256) + `loop_frontier_report.md` strictly into `--out`.

### 3. Verified Live CLI Run (`noether vade loop-frontier`, Lean 4.37.1)
- `noether vade loop-frontier --subject=. --collatz-bits=16 --verify-lean --json` (`wall_time_ms=61562`):
  - **Erdős–Straus 20-Prime Deep Tower** (`[11, 19, 23, 31, 43, 47, 59, 67, 71, 79, 83, 103, 107, 127, 131, 167, 179, 191, 223, 239]`, base `840`): **`99.901668%`** covered (`0.098332%` uncovered), 41-digit exact modulus `25976068127355845016460209430026625598760`, **`-86.2336%`** hard classes vs Mordell `834/840` (`-71.2781%` vs `v29.0`), Lean 4.37.1 verified (`[propext, Classical.choice, Quot.sound]`), `OPEN_UNSOLVED`.
  - **Collatz Terras (`bits=16`, `mod 65,536`)**: **`63,422 / 65,536` (`96.7743%`)**, **`791`** minimal prefix-free contracting parity theorems (`0` overlaps), `2,114` hard classes (**`-18.3784%`** vs `bits=15`), Lean 4.37.1 verified across 4 shards (`[Classical.choice, Quot.sound, propext]`), `OPEN_UNSOLVED`.
  - **Closed-Loop `Noether Loop` + `Grow` & Honesty**: all 5 drop-ready `https://noether-loop.apps.grok.bot` interchange files (`conjectures.json` [11], `library.jsonl` [6], `strategy_memory.jsonl` [5], `plan.json` [gen 32], `grow_state.json`; `conjectures.json ∩ library.jsonl == ∅`), `GrowFinalForm=Adult`, `GrowMetamorphoses=2`, `GrowGrowthPoints=5.5253`, **`GrowOriginalUntouched=true`**, **`AllSoundnessGatesPassed=true`**, **`OpenConjectureHonesty=true`** (all 8: `erdos_straus`, `collatz`, `beal`, `odd_perfect`, `brocard`, `goldbach`, `twin_primes`, `legendre` strictly `OPEN_UNSOLVED`), `ManifestSHA256=3f2a524154a850af65a15a2c9f9dbd24f24f5cde8ddf263e3ec0beae9fed0e1c`.

```bash
# Run Stair 56 Deep Frontier Push & Closed-Loop Integration (writes only into --out)
noether vade loop-frontier --subject=. --collatz-bits=16 --verify-lean --out=discoveries/loop_frontier --json
```

> **Honest Scope (`v32.0`)**: All eight open conjectures (`erdos_straus`, `collatz`, `beal`, `odd_perfect`, `brocard`, `goldbach`, `twin_primes`, `legendre`) remain strictly **`OPEN_UNSOLVED`**. `v32.0` formally proves exact partial-progress modular covering densities, contracting parity classes, and modular/interval structural lemmas in pure core Lean 4.37.1 while keeping Grow strictly non-destructive and all proposed next-generation goals untrusted until kernel-verified.

---

## What's New in v31.0 (Stair 55: Noether Loop Native Plug-In — Wall Diagnoser, Compute Scheduler, Interchange Bundle & Live Kernel Bridge, PR #94)

`v31.0` delivers a native, bidirectional plug-in for **Noether Loop** (`https://noether-loop.apps.grok.bot`) in **pure Go stdlib** and **pure-core Lean 4.37.1** (`noether vade loop-sync` and `noether vade loop-kernel`), uniting wall diagnosis, compute-rate frontier scheduling, drop-ready interchange bundles, and an authenticated local Lean 4.37.1 HTTP kernel bridge — with **zero external Go dependencies**, **zero Mathlib**, **zero `sorry`**, **zero custom axioms**, **zero `native_decide`/`ofReduceBool`/`trustCompiler`**, and the **frozen TCB completely untouched** (`internal/kernel`, `internal/drat`, `internal/sat/rup`, `cmd/noether-verify`, `go.mod`, `substrate/`):

### 1. Wall Diagnoser, Compute-Rate Scheduler & Closed-Loop Sync ([`internal/vade/loop_bridge.go`](internal/vade/loop_bridge.go), `noether vade loop-sync`)
- **Wall Diagnoser (`DiagnoseLoopWall`)**: Classifies failed/blocked goals into concrete `FailureMode` categories (`blocking_residue_quadratic_obstruction`, `blocking_residue_density_barrier`, `blocking_residue_modular_obstruction`, `blocking_residue_obstruction`, `counterexample_congruence_refinement`, `counterexample_missing_guard`, `tactic_search_exhausted`), automatically synthesizing pure-core Lean 4 sub-lemmas and refined hypotheses for the next generation (all untrusted until kernel-verified by Lean 4.37.1 + `ValidateSoundnessGate`).
- **Compute-Rate Frontier Scheduler (`ScheduleLoopCompute`)**: Ranks all five open-frontier tracks by verified gain-per-CPU-second and emits structured `LoopComputeDecision` recommendations (`erdos_straus` `2.3639`, `collatz` `2.2321`, `odd_perfect` `1.3636`, `brocard` `1.3600`, `beal` `1.2000`).
- **Closed-Loop Multi-Generation Sync (`RunNoetherLoopSync`)**: Attaches Grow non-destructively to `--subject`, runs Gen 1 proof verification + counterexample refutation, feeds walls into `DiagnoseLoopWall`, verifies Gen 2 refined hypotheses through Lean 4.37.1 + `ValidateSoundnessGate`, updates Grow state, verifies subject SHA-256 untouched, and exports all **5 drop-ready `https://noether-loop.apps.grok.bot` interchange files** (`conjectures.json` strictly disjoint from proved `library.jsonl`, `library.jsonl`, `strategy_memory.jsonl`, `plan.json`, `grow_state.json`) plus a SHA-256 manifest strictly into `--out`.

### 2. Live Local Lean 4.37.1 Kernel HTTP Bridge ([`internal/vade/loop_bridge.go`](internal/vade/loop_bridge.go), `noether vade loop-kernel`)
- **Hardened Zero-Dep HTTP Server (`NewLoopKernelHandler`, `StartLoopKernelServer`)**:
  - **Authentication**: Constant-time bearer / `X-Noether-Token` comparison (`subtle.ConstantTimeCompare`), returning `401 Unauthorized` on missing or invalid tokens.
  - **Network & CORS Isolation**: Loopback-only default bind (`127.0.0.1:8766`; refuses non-loopback addresses such as `0.0.0.0:8766` unless `--allow-non-loopback` is explicitly passed), CORS locked to `--origin` (default `https://noether-loop.apps.grok.bot`), `1 MiB` body cap, and `10s` `ReadHeaderTimeout`.
  - **Endpoints**: `GET /health`, `POST /verify` (forbidden-token lexical scanner + Lean 4.37.1 `#print axioms` + `6/6` `ValidateSoundnessGate` in an ephemeral temp directory cleaned up via `defer os.RemoveAll`), and `POST /diagnose` (`DiagnoseLoopWall`).

### 3. Verified Live CLI Runs & End-to-End Round-Trip (`noether vade loop-sync`, `vade grow`, `vade lean-prove`, Lean 4.37.1)
- **Live `noether vade loop-sync --subject=. --generations=2 --json`** (`WallTimeMs=7654`):
  - `ToolchainID`: `Lean (version 4.37.1, x86_64-unknown-linux-gnu, commit 6be762c4573d467cf3159beda61a8e74cc269a36, Release)`
  - `GenerationsRun=2`, `ProvedCount=7` (`5` Gen 1 + `2` Gen 2 refined), `RefutedCount=2`, `WallsDiagnosed=2`, `RefinedProvedCount=2`, `LibraryCount=7`, `StrategyCount=9`, `ComputeDecisions=5`
  - **Grow & Honesty**: `GrowFinalForm=Sprout`, `GrowGrowthPoints=5.1666`, **`GrowOriginalUntouched=true`**, **`AllSoundnessGatesPassed=true`**, **`OpenConjectureHonesty=true`** (all 5: `erdos_straus`, `collatz`, `beal`, `odd_perfect`, `brocard` strictly `OPEN_UNSOLVED`)
  - **Interchange Bundle**: 5 files (`conjectures.json`, `library.jsonl`, `strategy_memory.jsonl`, `plan.json`, `grow_state.json`), `ManifestSHA256=a71a74bda1cdb8d1e3414eed95e434e23ea6e1d4c64776030a1a521aa75bb412`
- **End-to-End Compatibility with Noether Loop's Exported CLI Commands**:
  - `noether vade grow --action=status --state=<out>/grow_state.json --json`: **PASS** (`form=Sprout`, `growth_points=5.1666`, `generation=2`, `experience=9`).
  - `noether vade lean-prove --conjectures=<out>/conjectures.json --library=<out>/library.jsonl --strategy-memory=<out>/strategy_memory.jsonl --out=<dir> --json`: **PASS** (`total=7`, `proved=7`, `refuted=0`, `library_size=14`).

```bash
# Run closed-loop Stair 55 sync and export drop-ready Noether Loop bundle
noether vade loop-sync --subject=. --generations=2 --out=discoveries/noether_loop --json

# Start the authenticated local Lean 4.37.1 kernel bridge for Noether Loop
NOETHER_LOOP_TOKEN="<secret>" noether vade loop-kernel \
  --addr=127.0.0.1:8766 \
  --origin=https://noether-loop.apps.grok.bot \
  --token-env=NOETHER_LOOP_TOKEN
```

> **Honest Scope (`v31.0`)**: All five open conjectures (`erdos_straus`, `collatz`, `beal`, `odd_perfect`, `brocard`) remain strictly **`OPEN_UNSOLVED`**. Every wall diagnosis, sub-lemma, and refined hypothesis is untrusted until verified by the Lean 4.37.1 kernel and `ValidateSoundnessGate`, and Grow remains a strictly non-destructive shell around the original repository.

---

## What's New in v30.0 (Stair 54: Multi-Frontier Push — Erdős–Straus Prime Tower 99.82%, Collatz Mod-32768 96.05% & Beal/Odd-Perfect/Brocard Lean Substrate, PR #93)

`v30.0` advances **five** open-frontier mathematical tracks simultaneously in **pure-core Lean 4.37.1** and **pure Go stdlib** via `noether vade prime-tower`, breaking **99.81625%** on Erdős–Straus via an 8-prime Mordell CRT tower, breaking **96.0480%** on Collatz Terras modulo `32,768`, and landing formal modular-obstruction theorems for Beal's Conjecture, Odd Perfect Numbers, and Brocard's Problem in the pinned Lean substrate — with **zero external Go dependencies**, **zero Mathlib**, **zero `sorry`**, **zero custom axioms**, **zero `native_decide`/`ofReduceBool`/`trustCompiler`**, and the **frozen TCB completely untouched** (`internal/kernel`, `internal/drat`, `internal/sat/rup`, `cmd/noether-verify`, `go.mod`):

### 1. Beal, Odd Perfect & Brocard Lean 4.37.1 Substrate ([`substrate/NoetherSubstrate/BealAndOddPerfect.lean`](substrate/NoetherSubstrate/BealAndOddPerfect.lean), [`substrate/NoetherSubstrate/Smoke.lean`](substrate/NoetherSubstrate/Smoke.lean))
- **Beal's Conjecture Modular Obstructions (`OPEN_UNSOLVED`)**: Proves `cube_mod9_cases`, `beal_cube_mod9_forces_div3`, `beal_general_cube_multiple_mod9` (covering infinite exponent triples `a^(3*x) + b^(3*y) = c^(3*z)` for `x, y, z ≥ 1`), `fourth_pow_mod16_cases`, `beal_fourth_pow_mod16_forces_even`, `fourth_pow_mod5_cases`, and `beal_fourth_pow_mod5_forces_div5`.
- **Odd Perfect Numbers — Euler Parity & Mod-4 Core (`OPEN_UNSOLVED`)**: Proves `geomSum_odd_even_exp_odd`, `geomSum_mod4_eq3_odd_exp_div4` (`p ≡ 3 mod 4 ⇒ 4 ∣ σ(p^(2k+1))`), and the exact Euler mod-4 characterization for `p ≡ 1 mod 4`: `geomSum_mod4_eq1_general`, `geomSum_mod4_eq1_odd_exp_mod4_eq2` (`4*k+1 ⇒ ≡ 2 mod 4`), and `geomSum_mod4_eq1_exp_mod4_eq3_div4` (`4*k+3 ⇒ ≡ 0 mod 4`).
- **Brocard's Problem Modular Filters (`OPEN_UNSOLVED`)**: Proves `fact_div_by_10_ge5`, `brocard_ge5_last_digit` (`n ≥ 5, n! + 1 = m^2 ⇒ m % 10 ∈ {1, 9}`), `fact_div_by_24_ge4`, and `brocard_ge4_sq_mod24` (`n ≥ 4 ⇒ m^2 ≡ 1 mod 24`).
- **Expanded Pinned Substrate**: **`9` modules**, **`114` declarations**, **`15/15` smoke checks** passing (`lake build` exit 0, `21 jobs`, standard axioms `[propext, Classical.choice, Quot.sound]` only), `ManifestHash=00210a79a924ae923d2034ace5fb186448b14ddd2784cbaa9901fcc4e3c03bae`.

### 2. Multi-Frontier Prime-Tower Engine & Mod-32,768 Collatz Terras ([`internal/vade/prime_tower.go`](internal/vade/prime_tower.go), `noether vade prime-tower`)
- **`SynthesizeErdosStrausPrimeTower`**: Validates Mordell primes `p ≡ 3 (mod 4)` coprime to `840`, synthesizes exact positive integer witnesses `(x, y, z)` for `4/p = 1/x + 1/y + 1/z`, computes arbitrary-precision `big.Int`/`big.Rat` CRT covering counts, emits a self-contained pure-core Lean 4.37.1 proof module (`erdos_straus_prime_tower.lean`), and audits it via `RunLeanCheckWithLeanPathContext`, `VerifyLeanAxiomOutput`, and `ValidateSoundnessGate`.
- **Collatz Terras (`bits=15`, `mod 32,768`)**: Chunked 16-way conjunction emitter (`ptEmitCollatzTerrasChunkedLean`) verifies **`315` minimal prefix-free contracting parity theorems** (`0` overlaps) covering **`31,473 / 32,768` (`96.0480%`)** under default Lean 4 `maxRecDepth` with standard axioms only — breaking the `96%` barrier and reducing remaining hard classes by **`11.7847%`** vs `bits=13` (`367/8,192`).
- **`RunMultiFrontierTowerCampaign`**: Attaches Grow non-destructively to `--subject`, verifies pinned substrate smoke checks across Beal, Odd Perfect, and Brocard, feeds real verified pass scores and remaining open walls into Grow (driving autonomous `Sprout → Juvenile` metamorphosis), verifies subject SHA-256 untouched, and writes `grow_dashboard.html`, `prime_tower_manifest.json` (SHA-256), and `prime_tower_report.md` strictly into `--out`.

### 3. Verified Live CLI Run (`noether vade prime-tower`, Lean 4.37.1)
- `noether vade prime-tower --subject=. --collatz-bits=15 --verify-lean --json` (`wall_time_ms=45552`):
  - **Erdős–Straus Prime Tower** (`[11, 19, 23, 31, 47, 59, 71, 79]`, base `840`): `TotalModulus=1,946,930,333,769,960`, `Covered=1,943,352,886,059,240`, `Uncovered=3,577,447,710,720`, **`99.81625%`** (**`-74.2753%`** hard classes vs Mordell `834/840`, **`-46.3286%`** vs `v29.0`), Lean-verified (`[propext, Classical.choice, Quot.sound]`), `OPEN_UNSOLVED`.
  - **Collatz Terras (`bits=15`, `mod 32,768`)**: **`31,473 / 32,768` (`96.0480%`)**, **`315`** minimal prefix-free contracting parity theorems (`0` overlaps), `1,295` hard classes (**`-11.7847%`** vs `bits=13`), Lean-verified (`[propext, Classical.choice, Quot.sound]`), `OPEN_UNSOLVED`.
  - **Grow & Honesty**: `BealSubstrateVerified=true`, `OddPerfectSubstrateVerified=true`, `BrocardSubstrateVerified=true`, `GrowFinalForm=Juvenile`, `GrowMetamorphoses=1`, `GrowGrowthPoints=4.6046`, **`GrowOriginalUntouched=true`**, **`AllSoundnessGatesPassed=true`**, **`OpenConjectureHonesty=true`** (all 5: `erdos_straus`, `collatz`, `beal`, `odd_perfect`, `brocard` strictly `OPEN_UNSOLVED`), `ManifestSHA256=21aa3ef8bafa7c1b5c9ba30d2b4ab93c7a11feb95407019660b097e0e201ba77`.

```bash
# Run Stair 54 Multi-Frontier Prime-Tower campaign (writes only into --out)
noether vade prime-tower --subject=. --collatz-bits=15 --verify-lean --out=discoveries/lean_tower --json
```

> **Honest Scope (`v30.0`)**: All five open conjectures (`erdos_straus`, `collatz`, `beal`, `odd_perfect`, `brocard`) remain strictly **`OPEN_UNSOLVED`**. `v30.0` formally proves exact partial-progress modular covering densities and modular obstructions in pure core Lean 4.37.1 while Grow remains a strictly non-destructive shell around the original repository.

---

## What's New in v29.0 (Stair 53: Goal-Steered Frontier Push — Universal Mordell Family 99.66% & Collatz Terras Mod-8192 95.52%, PR #92)

`v29.0` puts the non-destructive **Grow** organism shell (`v28.0`) to work directly on Noether's real open-frontier mathematical walls via `noether vade steer-frontier`, driving two new **pure-core Lean 4.37.1** partial-progress breakthroughs with **zero external Go dependencies**, **zero Mathlib**, **zero `sorry`**, **zero custom axioms**, **zero `native_decide`/`ofReduceBool`/`trustCompiler`**, and the **frozen TCB completely untouched** (`internal/kernel`, `internal/drat`, `internal/sat/rup`, `cmd/noether-verify`, `go.mod`):

### 1. Universal Mordell Family & Extended Substrate ([`substrate/NoetherSubstrate/MordellExtended.lean`](substrate/NoetherSubstrate/MordellExtended.lean), [`substrate/NoetherSubstrate/Smoke.lean`](substrate/NoetherSubstrate/Smoke.lean))
- **`NoetherSubstrate.MordellExtended.erdos_straus_mordell_family`**: Proves the universal parametric Mordell identity for any factorization `b = d * e` with `d, e, q ≥ 1` and `n = (4 * b - 1) * q - d ≥ 1` (`n + q + d = 4 * b * q` → `4/n = 1/(b*q) + 1/(b*n) + 1/(e*q*n)`).
- **`NoetherSubstrate.MordellExtended.mordell_extended_covered`**: Combines `mordell_erdos_straus_834_of_840` with the prime families `p = 11` (`r ∈ {0, 8, 10}`, `8` uncovered), `p = 19` (`r ∈ {0, 14, 18}`, `16` uncovered), and `p = 23` (`r ∈ {0, 17, 20, 21, 22}`, `18` uncovered), proved modulo **`4,037,880 = 840 × 11 × 19 × 23`** (`4,024,056 / 4,037,880 = 99.6576%`, `13,824` uncovered, **`52.0699%`** hard-class reduction vs `834/840`), standard axioms only (`[propext, Classical.choice, Quot.sound]`; `mordell_extended_density_count` uses zero axioms).
- **Expanded Pinned Substrate**: **`8` modules**, **`82` declarations**, **`12/12` smoke checks** passing, `ManifestHash=fc6deb2ed925acab8846f8a4bbe1295f5d8186a291a3ed869dee511a4f91ce10` (`lake build` exit 0, `19 jobs`).

### 2. Goal-Steered Frontier Push & Mod-8192 Collatz Terras ([`internal/vade/frontier_steer.go`](internal/vade/frontier_steer.go), `noether vade steer-frontier`)
- **`ComputeExtendedErdosStraus`**: Validates coprimality (`gcd(840, 11/19/23) = 1`) and exact CRT counts, emits a self-contained pure-core Lean 4.37.1 proof module (`erdos_straus_mordell_extended.lean`) reusing `csCandidateESIdentities()`, and audits it via `RunLeanCheckWithLeanPathContext`, `VerifyLeanAxiomOutput`, and `ValidateSoundnessGate`.
- **Extended Collatz Terras (`bits=13`, `mod 8,192`)**: Algebraic `terrasStep_even_eq` / `terrasStep_odd_eq` emitter (using `ite_eq_left` / `ite_eq_right`, zero per-step `split`/`omega`) verifies **`142` minimal prefix-free contracting parity theorems** (`0` overlaps) covering **`7,825 / 8,192` (`95.5200%`)** in **`8116ms`** with `0` warnings and standard axioms only — breaking the `95%` barrier and reducing remaining hard classes by **`28.3203%`** vs `bits=10` (`960/1024`).
- **`RunGoalSteeredFrontierCampaign`**: Attaches Grow non-destructively with goal-aligned steering `{"covering_synthesis": 4, "lean4_proof_search": 3, "open_frontier_learning": 2, "reliability": 1}`, feeds real verified pass scores and the 3 real remaining open-conjecture walls (driving autonomous `Sprout → Juvenile` metamorphosis), verifies subject SHA-256 untouched, and writes `grow_dashboard.html`, `frontier_steer_manifest.json` (with SHA-256), and `frontier_steer_report.md` strictly into `--out`.

### 3. Verified Live CLI Run (`noether vade steer-frontier`, Lean 4.37.1)
- `noether vade steer-frontier --subject=. --collatz-bits=13 --verify-lean --json`:
  - **Erdős–Straus Base (`mod 840`)**: `834 / 840` (`99.2857%`), uncovered `[1, 121, 169, 289, 361, 529]`, Lean-verified (`19605ms`), `OPEN_UNSOLVED`.
  - **Erdős–Straus Extended (`mod 4,037,880`)**: **`4,024,056 / 4,037,880` (`99.6576%`)**, `13,824` uncovered, gain **`+0.3719%`**, hard-class reduction **`52.0699%`**, Lean-verified, `OPEN_UNSOLVED`.
  - **Collatz Terras (`bits=13`, `mod 8,192`)**: **`7,825 / 8,192` (`95.5200%`)**, **`142`** minimal prefix-free contracting parity theorems (`0` overlaps), `367` hard classes, hard-class reduction **`28.3203%`** vs `bits=10` (`960/1024`), Lean-verified (`8116ms`), `OPEN_UNSOLVED`.
  - **Grow & Honesty**: `grow_final_form=Juvenile`, `grow_metamorphoses=1` (`Sprout -> Juvenile` triggered by real open-conjecture walls), `grow_growth_points=3.7801`, **`grow_original_untouched=true`**, **`all_soundness_gates_passed=true`**, **`open_conjecture_honesty=true`**, manifest SHA-256 `f7f9f12f045d9bac10b9eac35d425a3d73c80f048d28aac3d7e841d2fdf76ca8`, `wall_time_ms=49335`.

```bash
# Run goal-steered Stair 53 frontier push (writes only into --out)
noether vade steer-frontier --subject=. --collatz-bits=13 --verify-lean --out=discoveries/lean_steer --json
```

> **Honest Scope (`v29.0`)**: Both the Erdős–Straus conjecture and the Collatz conjecture remain strictly **`OPEN_UNSOLVED`**. `v29.0` formally proves exact partial-progress modular covering densities (`4,024,056/4,037,880 = 99.6576%` for Erdős–Straus; `7,825/8,192 = 95.5200%` for Collatz Terras) in pure core Lean 4.37.1 while Grow remains a strictly non-destructive shell around the original repository.

---

## What's New in v28.0 (Stair 52: Grow — Virtual Organism Integration & subject.json, PR #91)

`v28.0` integrates **Grow**, a zero-dependency, non-destructive virtual organism shell around Noether (`noether vade grow`), plus a root [`subject.json`](subject.json) manifest compatible with the Python `grow.py` reference implementation. All built with **pure Go stdlib only** (WASM-clean, zero external dependencies) and the **frozen TCB completely untouched** (`internal/kernel`, `internal/drat`, `internal/sat/rup`, `cmd/noether-verify`, `go.mod`, `substrate/`):

### 1. Grow-Compatible Root Manifest ([`subject.json`](subject.json))
- Declares `"name": "noether"`, `"kind": "harness"`, `"stage": "mature"`, **8 capabilities** (`lean4_proof_search`, `drat_sat_verification`, `covering_synthesis`, `proof_dag_compression`, `expert_iteration_rlvr`, `distributed_execution`, `concept_invention`, `open_frontier_learning`), **4 honest limits**, and `"test_command": "make check-deps"`.
- Verified directly with the Python `grow.py` reference implementation: `gaps=[]`, `stage_score=3.183`, `missing_state_keys=[]`, `version=1`.

### 2. Pure-Go Virtual Organism Engine ([`internal/vade/grow_organism.go`](internal/vade/grow_organism.go))
- **Non-Destructive SHA-256 Scanning (`ScanGrowSubject`)**: Indexes Go (`func `, `type `), Lean 4 (`theorem `, `lemma `, `def `, `structure `, `inductive `), and Python (`def `, `class `) declarations and computes a deterministic SHA-256 fingerprint across all scanned files without mutating the subject.
- **5-Form Metamorphosis Ladder (`GrowForms`)**: `Sprout` (cap `1.0`, `memory` + `routes`) → `Juvenile` (cap `1.5`, +`planner`) → `Adult` (cap `2.25`, +`verifier`) → `Apex` (cap `3.5`, +`inventor`) → `Elder` (cap `5.0`, +`teacher`).
- **Full Organism Lifecycle & CLI ([`cmd/noether/cmd_vade.go`](cmd/noether/cmd_vade.go))**: `noether vade grow` exposes `--demo-noether` and `--action=scan|attach|observe|tick|run|plan|evaluate|status|stop|resume|graft|detach|dashboard|snapshot|rollback|fork|merge|teach` with `--json` and plain-text outputs, atomic state persistence, standalone HTML dashboard rendering (`RenderDashboardHTML`), and additive `grown/` export on `Graft`/`Detach` keeping all original files byte-identical.

### 3. Verified Live CLI Run (`noether vade grow --demo-noether`)
- `noether vade grow --demo-noether --subject=. --out=<out> --json`:
  - **Scan**: `StageAtAttach="mature"`, `FileCount=550`, `TotalLines=332730`, `GoFuncs=6903`, `GoTypes=1487`, `LeanDecls=63`.
  - **Lifecycle**: `FinalForm="Elder"` (level `5`, all 6 organs `["memory","routes","planner","verifier","inventor","teacher"]`), `Metamorphoses=4`, `Walls=4`, `GrowthPoints=16.76`, `ExperienceCount=34`, `Generation=5`, `GrownSkills=["mordell_erdos_straus_834_of_840", "collatz_terras_1024", "lean_pilot_v26", "concept_invention_v25_5"]`.
  - **Integrity & Honesty**: **`OriginalUntouched=true`** (SHA-256 `a3e57739b1d6e9e40496c8b1d18ea7840fd5cffddce422a88d9c59551c38f5e7` before & after), **`OpenConjectureStatuses={"collatz":"OPEN_UNSOLVED","erdos_straus":"OPEN_UNSOLVED"}`**, `WallTimeMs=1253`.

```bash
# Run non-destructive Stair 52 Grow lifecycle demo (writes only into --out)
noether vade grow --demo-noether --subject=. --out=discoveries/grow_noether --json
```

> **Honest Scope (`v28.0`)**: Grow is a non-destructive organism shell (traits, skills, routes, memory, walls, metamorphoses, dashboard) around Noether — it is **NOT** model-weight training, never modifies original subject files, never replaces Lean 4 kernel verification, and keeps open conjectures (`collatz`, `erdos_straus`) explicitly **`OPEN_UNSOLVED`**.

---

## What's New in v27.0 (Stair 51: Mordell 834/840 Erdős–Straus Theorem & Mod-1024 Collatz Terras Covering Synthesizer, PR #90)

`v27.0` launches the first live open-frontier mathematical research target on top of the `v26.0` platform: a pure-core Lean 4.37.1 formalization of **Mordell's 834/840 Erdős–Straus modular covering theorem** in the pinned substrate, paired with an automated symbolic & Lean-verified **Modular Covering Synthesizer** (`noether vade lean-covering`) for both **Erdős–Straus (`mod 840`)** and **Collatz Terras (`mod 1024`)**. All built with **zero external Go dependencies**, **pure core Lean 4.37.1** (zero Mathlib, zero external downloads), **zero `sorry`**, **zero custom axioms**, **zero `native_decide`/`Lean.ofReduceBool`/`trustCompiler`**, and the **frozen TCB completely untouched** (`internal/kernel`, `internal/drat`, `internal/sat/rup`, `cmd/noether-verify`, `go.mod`):

### 1. Mordell 834/840 Erdős–Straus Theorem in the Pinned Substrate ([`substrate/NoetherSubstrate/MordellErdosStraus.lean`](substrate/NoetherSubstrate/MordellErdosStraus.lean), [`substrate/NoetherSubstrate/Smoke.lean`](substrate/NoetherSubstrate/Smoke.lean))
- **`NoetherSubstrate.MordellErdosStraus.mordell_erdos_straus_834_of_840`**: Formally proves `ErdosStraus n` (`∃ x y z ≥ 1, 4 * x * y * z = n * (y * z + x * z + x * y)`) for every `n ≥ 2` outside Mordell's 6 quadratic-residue hard classes `{1, 121, 169, 289, 361, 529} (mod 840)` (`834/840 = 99.2857%`), verified cleanly with `lake build` and standard axioms only (`[propext, Classical.choice, Quot.sound]`).
- **Expanded Pinned Substrate Manifest**: Expands the pinned substrate to **`7` modules**, **`64` declarations**, and **`10/10` smoke checks** passing (`ManifestHash=118968ffc579a7b65f9ff9e15fb9bda4f37ed0b3a990e3dc92f4cfed3ab705a8`, byte-for-byte reproducible).

### 2. Automated Erdős–Straus & Collatz Terras Covering Synthesizer ([`internal/vade/covering_synth.go`](internal/vade/covering_synth.go), `noether vade lean-covering`)
- **`SynthesizeErdosStrausCovering`**: Automatically selects and symbolically verifies (exact `big.Int` polynomial ring algebra over `Z[k]` + multi-point positivity checks) a minimal covering set of **12 parametric identities** modulo `840` (`834/840 = 99.2857%`), leaving strictly Mordell's 6 hard classes `[1, 121, 169, 289, 361, 529]`, emits a standalone pure-core Lean 4.37.1 proof module (`erdos_straus_covering_840.lean`) with an `O(log M)` structurally recursive `checkTree` completeness proof, and audits it via `RunLeanCheckWithLeanPathContext`, `VerifyLeanAxiomOutput`, and 6/6 `ValidateSoundnessGate`.
- **`SynthesizeCollatzTerrasCovering`**: Traces the exact symbolic affine Terras map `n = 2^b * k + r ↦ (3^a * 2^(b-s)) * k + off` for every residue `r ∈ [0, 2^b)` (up to `bits=12`, default `bits=10` → `mod 1024`), extracts the minimal prefix-free contracting parity tree (**27 minimal contracting parity theorems** covering all `960/1024 = 93.7500%` contracting classes, `+1.1719%` over the `bits=8` baseline `237/256 = 92.5781%`, `MaxDepth=10`, `RemainingHardCount=64`), emits `collatz_terras_covering_1024.lean`, and verifies all 27 theorems + combined conjunction in Lean 4.37.1 with 6/6 `ValidateSoundnessGate`.
- **`RunCoveringResearchCampaign`**: Orchestrates both targets, enforces strict epistemic honesty (`OpenConjectureHonesty=true` — both `erdos_straus` and `collatz` remain explicitly tagged `"OPEN_UNSOLVED"`), and writes `covering_manifest.json` (with SHA-256) and `covering_report.md`.

### 3. Verified Live CLI Run (Lean 4.37.1)
- `noether vade lean-covering --target=all --es-modulus=840 --collatz-bits=10 --verify-lean --json`:
  - **Erdős–Straus (`mod 840`)**: **`834/840` (`99.2857%`)**, `UncoveredResidues=[1, 121, 169, 289, 361, 529]`, **12** symbolically verified parametric identities, **`LeanVerified=true`**, **`SoundnessGatePassed=true`**, `Axioms=[propext, Classical.choice, Quot.sound]`, `ConjectureStatus="OPEN_UNSOLVED"`.
  - **Collatz Terras (`bits=10`, `mod 1024`)**: **`960/1024` (`93.7500%`)**, **`DensityGain=+1.1719%`** over `bits=8` (`237/256 = 92.5781%`), `MaxDepth=10`, `RemainingHardCount=64`, **27** minimal prefix-free contracting parity theorems, **`LeanVerified=true`**, **`SoundnessGatePassed=true`**, `Axioms=[propext, Classical.choice, Quot.sound]`, `ConjectureStatus="OPEN_UNSOLVED"`.
  - **Campaign**: **`AllSoundnessGatesPassed=true`**, **`OpenConjectureHonesty=true`**, `WallTimeMs=32254`.

```bash
# Run live Stair 51 Erdős–Straus 834/840 & Collatz Terras mod-1024 covering campaign
noether vade lean-covering --target=all --es-modulus=840 --collatz-bits=10 --verify-lean --out=discoveries/lean_covering --json
```

> **Honest Scope (`v27.0`)**: Both the Erdős–Straus conjecture and the Collatz conjecture remain **`OPEN_UNSOLVED`**. `v27.0` formally proves exact partial-progress modular covering densities (`834/840 = 99.2857%` for Erdős–Straus; `960/1024 = 93.7500%` for Collatz Terras) in pure core Lean 4.37.1 with zero external Go dependencies and zero TCB edits.

---

## What's New in v26.0 (Stair 50: Scale & Research Pilots, PR #89)

`v26.0` completes the 6-release research-platform sequence (**`v25.1` ✓ → `v25.2` ✓ → `v25.3` ✓ → `v25.4` ✓ → `v25.5` ✓ → `v26.0` ✓**), unifying all five prior layers into a single, reproducible, end-to-end distributed Lean 4 research pilot (`noether vade lean-pilot`). All built with **zero external Go dependencies**, **pure core Lean 4.37.1** (zero Mathlib, zero external downloads), **zero `sorry`**, **zero custom axioms**, **zero `native_decide`/`Lean.ofReduceBool`/`trustCompiler`**, and the **frozen TCB completely untouched** (`internal/kernel`, `internal/drat`, `internal/sat/rup`, `cmd/noether-verify`, `go.mod`):

### 1. Pinned Open-Frontier Substrate Expansion ([`substrate/NoetherSubstrate/SieveAndResidue.lean`](substrate/NoetherSubstrate/SieveAndResidue.lean), [`substrate/NoetherSubstrate/Smoke.lean`](substrate/NoetherSubstrate/Smoke.lean))
- **`NoetherSubstrate.SieveAndResidue`**: Adds pure-core Lean 4.37.1 helper lemmas for Terras/Collatz mod-4 residue classes (`terras_mod4_eq1_two_step_lt`), Erdős–Straus mod-4≡3 unit-fraction residue identities (`erdos_straus_mod4_eq3_identity`), and quadratic-residue modular-sieve obstructions (`sum_two_sq_not_mod4_eq3`), all verified with `lake build` and standard axioms only.
- **Reproducible Substrate Manifest**: Expands the pinned substrate to **`6` modules**, **`47` declarations**, and **`9/9` smoke theorems** passing (`ManifestHash=cb1e8d7f8dfe9e94b8c3e924102aff384b2d7406e371c051a06a50d04243cdca`, byte-for-byte reproducible).

### 2. Unified Scale & Research Pilots Engine ([`internal/vade/research_pilot.go`](internal/vade/research_pilot.go), `noether vade lean-pilot`)
- **`DefaultResearchPilotFixture` & `RunResearchPilot`**: Unifies pinned substrate indexing (`BuildDeclarationIndex` + `VerifySubstrateSmoke`), cold Gen 0 vs. scaled Gen 1..N distributed execution (`OpenDistJobQueue` + isolated per-worker sandboxes + independent Lean 4.37.1 kernel re-verification + 6/6 `ValidateSoundnessGate`) at strictly equal compute (`EqualComputeMaxCalls=2`), leakage-resistant tactic policy & proof value training (`BuildLeakageResistantDataset`, `TrainTacticPolicy`, `TrainProofValueModel`), proof-DAG lemma compression (`RunProofDAGCompression`), and sandboxed concept invention (`RunConceptInvention` with `RejectedConceptZeroState=true`).
- **Strictly Binary Kernel-Reward RLVR Export**: Writes `rlvr_trajectories.jsonl` where every row receives reward **`1.0` iff 6/6 soundness-gated Lean 4 `PROVED`**, and **`0.0` otherwise** (including `REFUTED` and `FAILED` attempts), alongside `pilot_manifest.json` and `pilot_report.md`.
- **Two Non-Negotiable Platform Invariants Enforced**:
  1. **Heuristic-Only Screening**: Optional `BloodComputeClient` and learned policy/value models may only reprioritize, **never** permanently prune (`BloodPruningClass="heuristic"` unconditionally enforced); only Lean 4 kernel-verified refutations prune permanently.
  2. **Open-Conjecture Epistemic Honesty**: Every referenced open conjecture (`collatz`, `erdos_straus`, `goldbach`, `legendre`) remains explicitly tagged `"OPEN_UNSOLVED"` (`OpenConjectureHonesty=true`) — research-pilot helper lemmas never claim an open conjecture solved.

### 3. Verified Live CLI Run (Lean 4.37.1, Toolchain `lean4-core-21802a6218a02bbd`)
- `noether vade lean-pilot --demo-pilot --simulate-faults --workers=3 --lease-ms=150 --lake-dir=substrate --json`:
  - **Substrate**: `SubstrateManifestHash=cb1e8d7f8dfe9e94b8c3e924102aff384b2d7406e371c051a06a50d04243cdca`, `SubstrateDeclCount=47`, **`SubstrateSmokePassed=true`**.
  - **Equal-Compute Held-Out Lift (`EqualComputeMaxCalls=2`)**: **`2/6 -> 6/6` (`+4`, `5 PROVED + 1 REFUTED`)**, **`LeanCallsSaved=5`** (`11 -> 6`), **`ThroughputGainRatio=32.99x`** (`32.9891`).
  - **Compounding & Concept Invention**: **`PromotedCompressedLemmas=1`**, **`PromotedConcepts=["pilotIsSquareMod4", "pilotEsDecomp"]`**, **`RejectedConceptZeroState=true`**.
  - **RLVR, Audits & Fault Tolerance**: **`RLVRTrajectoryCount=29`** (**`18` binary `+1.0` kernel rewards**), **`IndependentKernelAudits=20`**, **`AllSoundnessGatesPassed=true`**, **`QueueChainValid=true`**, Gen 1 `ReclaimedLeases=1` & `DuplicateDeliveriesIgnored=1`.
  - **Epistemic Invariants**: **`OpenConjectureHonesty=true`** (`collatz`, `erdos_straus`, `goldbach`, `legendre` all `OPEN_UNSOLVED`), **`BloodPruningClass="heuristic"`**, `WallTimeMs=78460`.

```bash
# Run unified Stair 50 Scale & Research Pilots benchmark with live fault injection
noether vade lean-pilot --demo-pilot --simulate-faults --workers=3 --lease-ms=150 --lake-dir=substrate --out=discoveries/lean_pilot --json
```

> **Honest Scope (`v26.0`)**: `v26.0` completes the 6-release research-platform sequence (`v25.1` ✓ → `v25.2` ✓ → `v25.3` ✓ → `v25.4` ✓ → `v25.5` ✓ → `v26.0` ✓) in zero-dependency Go and pure core Lean 4.37.1. All referenced open conjectures (`collatz`, `erdos_straus`, `goldbach`, `legendre`) remain `OPEN_UNSOLVED`; all 9 existing offline suites (`650/650`), 12 open-frontier learners, and all prior `v25.1`–`v25.5` subsystems remain intact.

---

## What's New in v25.5 (Stair 49: Concept Invention, PR #88)

All built with **zero external Go dependencies**, **pure core Lean 4.37.1** (zero Mathlib, zero external downloads), **zero `sorry`**, **zero custom axioms**, **zero `native_decide`/`Lean.ofReduceBool`/`trustCompiler`**, and the **frozen TCB completely untouched** (`internal/kernel`, `internal/drat`, `internal/sat/rup`, `cmd/noether-verify`, `go.mod`):

### 1. Sandboxed Concept DSL, Triviality/Consistency Filters & Hash-Chained Registry ([`internal/vade/concept_dsl.go`](internal/vade/concept_dsl.go))
- **`ValidateConceptSyntax` & `VerifyConceptElaboration`**: Restricts candidate concepts (`predicate`, `invariant`, `potential`, `relation`, `combinator`) to allowlisted pure-core Lean 4 types (`Nat`, `Int`, `Bool`, `List Nat`, `Prop`), statically rejects forbidden tokens (`axiom`, `sorry`, `sorryAx`, `admit`, `partial`, `unsafe`, `noncomputable`, `native_decide`, `ofReduceBool`, `trustCompiler`, `implemented_by`, `extern`, `macro`, `elab`, `syntax`, `import`, `open`, `set_option`, `#exit`) after stripping comments, and elaborates every candidate inside an ephemeral temp directory with `#print axioms` verification (`VerifyLeanAxiomOutput`).
- **`VerifyConceptExamplesAndTriviality`**: Enforces non-triviality in isolated sandboxes — `Prop`/`Bool` concepts require `>= 1` kernel-verified example AND `>= 1` kernel-verified non-example; value-returning concepts (`Nat`/`Int`/`List Nat`) require `>= 2` verified examples with `>= 2` distinct normalized outputs. Every characterization lemma (`CharLemmas`) must compile cleanly in Lean 4, pass `#print axioms`, and pass 6/6 `ValidateSoundnessGate`.
- **`ScoreConceptNovelty`**: Alpha-normalizes parameter names (`p0`, `p1`, ...) and self-references (`__self__`) before computing minimum unigram/bigram Jaccard distance against promoted concepts, catching alpha-renamed duplicates (`0.0` novelty).
- **`OpenConceptRegistry`, `VerifyConceptRegistryChain` & `ConceptRegistrySnapshotHash`**: Lazy, mutex-protected, append-only SHA-256 hash-chained `concept_registry.jsonl` store with full tamper detection and byte-level snapshot hashing.

### 2. 5-Stage Generate-Filter-Characterize-Evaluate-Promote Engine ([`internal/vade/concept_invent.go`](internal/vade/concept_invent.go), `noether vade lean-invent`)
- **Strict 5-Stage Pipeline (`RunConceptInvention`)**: Every candidate passes through (1) `ValidateConceptSyntax`, (2) `VerifyConceptElaboration`, (3) `VerifyConceptExamplesAndTriviality` (including characterization lemmas), (4) `ScoreConceptNovelty`, and (5) `EvaluateConceptUtility` before promotion.
- **Zero-Axiom, Zero-`sorry` & Zero-Global-State Guarantees**: Candidates can never introduce axioms or `sorry` (enforced both statically and via Lean 4 `#print axioms` + `ValidateSoundnessGate`). All evaluation runs in ephemeral `os.MkdirTemp` sandboxes cleaned up via `defer os.RemoveAll`, and `ConceptRegistrySnapshotHash` is captured before and after every candidate to prove every rejected candidate leaves **zero global state** (`before == after`, `RejectedLeftZeroGlobalState=true`).
- **Equal-Compute Held-Out Utility Gate (`EvaluateConceptUtility`)**: Compares baseline vs. with-concept held-out search under the exact same `MaxCalls` budget per goal, kernel-verifying and soundness-gating every accepted held-out proof, and runs a final combined evaluation with all promoted concepts together.

### 3. Verified Live CLI Run (Lean 4.37.1)
- `noether vade lean-invent --demo-invent --json`:
  - `TotalCandidates=8`, `PassedElaboration=6`, `PassedFilters=4`, **`PromotedCount=2`** (`["isSquareMod4", "binomGap"]`), **`RejectedCount=6`** (`REJECT_LOW_UTILITY`, `REJECT_LOW_NOVELTY`, `REJECT_TRIVIAL`, `REJECT_INCONSISTENT`, `REJECT_ELAB`, `REJECT_FORBIDDEN_TOKEN`).
  - **`RejectedLeftZeroGlobalState=true`**, **`RegistryChainValid=true`** (`RegistryEntries=2`).
  - **Equal-Compute Held-Out Lift (`MaxCalls=2`)**: **`2/6 -> 6/6` (`+4`)**, `TotalLeanCallsBaseline=11 -> TotalLeanCallsWithPromoted=7`, `WallTimeMs=44781`.

```bash
# Run deterministic 8-candidate / 6-goal sandboxed concept invention benchmark
noether vade lean-invent --demo-invent --out=discoveries/lean_invent --json
```

> **Honest Scope (`v25.5`)**: `v25.5` delivers the sandboxed pure-core Lean 4 Concept DSL, triviality/consistency/novelty/utility gates, hash-chained concept registry, and zero-global-state promotion engine in zero-dependency Go; **`v26.0` (Scale & Research Pilots)** is next (`v25.1` ✓ → `v25.2` ✓ → `v25.3` ✓ → `v25.4` ✓ → `v25.5` ✓ → `v26.0`). All 9 existing offline suites (`650/650`), 12 open-frontier learners, `v25.1` substrate, `v25.2` compression, `v25.3` expert iteration, and `v25.4` distributed execution remain untouched.

---

## What's New in v25.4 (Stair 48: Distributed Execution & Blood Compute Adapter, PR #87)

All built with **zero external Go dependencies**, **pure core Lean 4.37.1** (zero Mathlib, zero external downloads), **zero `sorry`**, **zero custom axioms**, **zero `native_decide`/`Lean.ofReduceBool`/`trustCompiler`**, and the **frozen TCB completely untouched** (`internal/kernel`, `internal/drat`, `internal/sat/rup`, `cmd/noether-verify`, `go.mod`):

### 1. Fault-Tolerant, Content-Addressed Persistent Job Queue ([`internal/vade/dist_queue.go`](internal/vade/dist_queue.go))
- **`OpenDistJobQueue` & `VerifyDistQueueChain`**: Mutex-protected, append-only SHA-256 hash-chained `dist_queue.jsonl` store with full crash-reload replay and 1-byte tamper detection.
- **Content-Addressed Deduplication (`ComputeDistJobID`)**: Deduplicates identical `(goalName, canonicalStatement, toolchainID, maxCalls, maxNodes, seed)` submissions cleanly without duplicating execution.
- **Lease Reclamation & Idempotent Completion**: `ClaimNext` automatically reclaims expired leases (`AttemptCount < MaxRetries`, emitting `job_reclaimed`) and marks exhausted leases `FAILED` (`lease_exhausted`). `Complete` strictly rejects unverified `PROVED`/`REFUTED` payloads, lease-owner mismatches, and conflicting stale writes, while idempotently ignoring identical duplicate deliveries (`ComputeDistArtifactHash`).

### 2. Optional Blood Compute Plug-in Room Client ([`internal/vade/blood_compute.go`](internal/vade/blood_compute.go))
- **`NewBloodComputeClient` & `RunMathScreen`**: Stdlib-only HTTP adapter for external Blood/Wasm compute rooms (e.g. `blood-compute.apps.grok.bot`) supporting `GetRoomInfo`, `SubmitCommand`, `PollResult`, and `RunMathScreen` with bounded retries on transient 5xx/network errors.
- **Strict Epistemic Boundary**: Every `BloodScreenSummary` unconditionally carries `PruningClass = PruningHeuristic` — Blood Compute outputs are strictly heuristic pre-screening signals and **never** prune or prove theorems without independent Lean 4.37.1 kernel verification.

### 3. Sandboxed Distributed Execution Runner ([`internal/vade/dist_runner.go`](internal/vade/dist_runner.go), `noether vade lean-dist`)
- **`RunDistributedSearch` & `DefaultDistClusterFixture`**: Runs isolated per-worker sandboxes (`worker_<w>/`), executing `RunParallelBestFirstSearch` (`Workers: 1` per job) followed by an **independent Lean 4.37.1 kernel re-audit** (`ValidateSoundnessGate` + `RunLeanCheckWithLeanPathContext` + `VerifyLeanAxiomOutput`) before calling `queue.Complete(...)`.
- **Live Fault-Injection Hooks (`--simulate-faults`)**: Supports `SimulateWorkerCrashOnce` (live abrupt worker crash + short lease expiry + reclaim) and `SimulateDuplicateDelivery` (live duplicate completion delivery idempotency check).

### 4. Verified Live CLI Run (Lean 4.37.1, Toolchain `lean4-core-2d6bc43665ab40e4`)
- `noether vade lean-dist --demo-cluster --simulate-faults --lease-ms=150 --workers=3 --json`:
  - `TotalJobs=6`, `DeduplicatedSubmits=2`, **`VerifiedProved=5`**, **`VerifiedRefuted=1`**, `FailedJobs=0`, **`ReclaimedLeases=1`**, **`DuplicateDeliveriesIgnored=1`**, **`IndependentKernelAudits=6`**, **`QueueChainValid=true`**, wall `4980ms`.

```bash
# Run fault-tolerant 3-worker distributed cluster demo with live crash-reclaim & duplicate delivery
noether vade lean-dist --demo-cluster --simulate-faults --lease-ms=150 --workers=3 --out=discoveries/lean_dist --json
```

> **Honest Scope (`v25.4`)**: `v25.4` delivers fault-tolerant distributed Lean 4 execution, persistent hash-chained job leasing/reclamation, and the heuristic-only Blood Compute room adapter in zero-dependency Go; **`v25.5` (Concept Invention)** and **`v26.0` (Scale & Research Pilots)** are next (`v25.1` ✓ → `v25.2` ✓ → `v25.3` ✓ → `v25.4` ✓ → `v25.5` → `v26.0`). All 9 existing offline suites (`650/650`), 12 open-frontier learners, `v25.1` substrate, `v25.2` compression, and `v25.3` expert iteration remain untouched.

---

## What's New in v25.3 (Stair 47: Expert Iteration & Looped Autonomous Research Engine, PR `#86`)

All built with **zero external Go dependencies**, **pure core Lean 4.37.1** (zero Mathlib, zero external downloads), **zero `sorry`**, **zero custom axioms**, **zero `native_decide`/`Lean.ofReduceBool`/`trustCompiler`**, and the **frozen TCB completely untouched** (`internal/kernel`, `internal/drat`, `internal/sat/rup`, `cmd/noether-verify`, `go.mod`):

### 1. Leakage-Resistant Dataset, Behavior-Cloned Tactic Policy & Value Model ([`internal/vade/expert_iter.go`](internal/vade/expert_iter.go))
- **`BuildLeakageResistantDataset` & `StatementSkeletonHash`**: Normalizes binders and numeric literals to enforce `ZeroExactOverlap && ZeroSkeletonOverlap` (and disjoint non-empty `FamilyKey`s) across train and held-out splits before any search or training begins.
- **`TrainTacticPolicy` & `TrainProofValueModel`**: Trains a smoothed feature-weighted behavior-cloned tactic policy (`RankActions`) alongside an online L2-regularized logistic regression proof value model (`PredictSuccessProb`) from real kernel-verified (`+1.0`) and failed (`0.0`) Lean 4 trajectories.
- **`PolicyGuidedProposer` & Tamper-Verified Checkpoints**: Combines policy confidence and value probability (`combinedScore = action.Confidence * valueProb`) with binder-aware tactic rendering above an unchanged fallback proposer, with SHA-256 tamper-verified `SaveExpertCheckpoint` / `LoadExpertCheckpoint`.

### 2. Looped Autonomous Research Engine ([`internal/vade/research_loop.go`](internal/vade/research_loop.go), `noether vade lean-loop`)
Synthesizes four autonomous-research methodologies cleanly from scratch in zero-dependency Go:
- **Karpathy `autoresearch` Ratchet**: Immutable held-out evaluator at fixed equal compute (`MaxLeanCallsPerGoal`, `MaxNodesPerGoal`, `Seed`) with strict `KEEP` / `REVERT` selection (only strict held-out improvements are kept; ties and regressions revert and preserve `ActiveBest`).
- **Sapient `PRAXIST` Lineages & Agenda Synthesis**: Multi-generation parent→child checkpoint lineage recorded in a SHA-256 hash-chained `loop_lineage.jsonl` (`VerifyLoopLineageChain`) plus concrete `NextAgenda` synthesis from unsolved or high-call held-out goals.
- **Google Research `Model Specializer` Hygiene & Independent Auditor Veto**: Enforces leakage-proof grouped splits AND runs an independent `AuditGenerationOutcome` gate re-verifying **6/6 `ValidateSoundnessGate`** checks on every claimed held-out proof — any Auditor failure issues a hard veto (`Decision: "REVERT"`).
- **FutureHouse `AI Scientist` World-Model Loop**: Continuously updates `TacticPolicyModel`, `ProofValueModel`, and verified `LemmaLibrary` from kernel-verified training experiments each generation.

### 3. Verified Live CLI Run (Lean 4.37.1, Toolchain `lean4-core-2d6bc43665ab40e4`)
- `noether vade lean-loop --demo-eval --generations=3 --workers=4 --max-calls=2 --json`:
  - `SplitAudit`: `8` train groups / `6` held-out groups, `ZeroExactOverlap=true`, `ZeroSkeletonOverlap=true`, `split_hash=ef3b83079ae36194578daf099c0ab3358af3ae8c92abb2ea7d4e13d0b0916474`.
  - Equal-compute generation ratchet (`LineageChainValid=true`, wall `25930ms`, `BestGeneration=1`, `BestCheckpointHash=5e28d34a8b55728873147bf83ecca6817e483358a9571c97ef5592a77302fbb6`):

| Gen | Decision | Solved | Lean Calls | Proof Bytes | Train Trajs | Auditor | Elapsed |
|---:|---|---:|---:|---:|---:|---|---:|
| 0 | `BASELINE` | `1/6` | `12` | `6` | `0` | `PASS (1/1)` | `3836ms` |
| 1 | `KEEP` | **`6/6` (`+5`)** | **`6` (`-50%`, `6` saved)** | `287` | `24` | `PASS (6/6)` | `9557ms` |
| 2 | `REVERT` | `6/6` | `6` | `287` | `40` | `PASS (6/6)` | `5667ms` |
| 3 | `REVERT` | `6/6` | `6` | `287` | `56` | `PASS (6/6)` | `5631ms` |

```bash
# Run 3-generation equal-compute Expert Iteration & Looped Research Engine demo
noether vade lean-loop --demo-eval --generations=3 --workers=4 --max-calls=2 --out=discoveries/lean_loop --json
```

> **Honest Scope (`v25.3`)**: `v25.3` delivers behavior-cloned expert iteration, value-guided search, and the looped keep-or-revert research engine in zero-dependency Go; **`v25.4` (Distributed Execution)** is next (`v25.1` ✓ → `v25.2` ✓ → `v25.3` ✓ → `v25.4` → `v25.5` → `v26.0`), and neural weight-level RLVR training requires external GPU training infrastructure. All 9 existing offline suites (`650/650`), 12 open-frontier learners, `v25.1` substrate, and `v25.2` compression remain untouched.

---

## What's New in v25.2 (Stair 46: Proof-DAG Compression, Anti-Unification, Assumption Minimization & Utility Rollback, PR `#85`)

All built with **zero external Go dependencies**, **pure core Lean 4.37.1** (zero Mathlib, zero external downloads), **zero `sorry`**, **zero custom axioms**, **zero `native_decide`/`Lean.ofReduceBool`/`trustCompiler`**, and the **frozen TCB completely untouched** (`internal/kernel`, `internal/drat`, `internal/sat/rup`, `cmd/noether-verify`, `go.mod`):

### 1. Canonical Proof-DAG & 3 Compression Operators ([`internal/vade/proof_dag.go`](internal/vade/proof_dag.go))
- **`BuildCanonicalProofDAG`**: Content-addressed deterministic proof DAG (`DAGHash`) over verified `TrajectoryEntry` and `VerifiedLemma` records, deduplicating canonical `(statement, proof)` nodes and wiring `uses_lemma`, `and_child`, and `implication_chain` edges, plus **`MineRecurringSubproofs`** for repeated tactic patterns.
- **`MineImplicationChains`**: Composes matching implication pairs `A → B` and `B → C` into `A → C` with a compact pure-core Lean 4 proof calling both source lemmas.
- **`AntiUnifyStatements`**: Least-general generalization (LGG) generalizing aligned concrete constants across verified theorems into a fresh universally-quantified `Nat` binder.
- **`MinimizeAssumptions`**: Generates strengthened implication candidates dropping individual premises from multi-premise theorems for live Lean 4 verification.

### 2. Kernel-Checked Utility Ranking, Equal-Compute Held-Out Gate & Transactional Rollback ([`internal/vade/lemma_compress.go`](internal/vade/lemma_compress.go), `noether vade lean-compress`)
- **Strict Kernel Verification**: Every mined candidate is independently verified in pure core Lean 4.37.1 (`ValidateLeanIdent` + `ValidateLeanStatement` + `VerifyCandidateProofBody` + `RunLeanCheckContext` + `VerifyLeanAxiomOutput`).
- **Explicit Utility Formula & Transactional Rollback**: Scores verified candidates on held-out goals at equal compute via `TotalUtility = SearchCostSaved + ProofSizeReduction + CrossDomainReuse - LibraryGrowthPenalty`. Promotes only verified, positive-utility, non-regressing lemmas (capped by `MaxPromoted`) and rolls back failed, regressing, or bloat candidates with **zero residual mutation** to `LemmaLibrary`.

### 3. Verified Live CLI Runs (Lean 4.37.1)
- `noether vade lean-compress --demo-heldout`: `DAGHash = e56816c87555dcc253545f86ec2b8a014c90dc6515d485d7c1f78ea1cafda08e` (`nodes=7`, `edges=2`, `recurring=4`), `CandidatesMined=5`, `CandidatesKernelVerified=4`, **`PromotedCount=3`** (one each from `compose_chain`, `anti_unify`, `minimize_assumptions` — all clean standard Lean 4 axioms `[propext, Classical.choice, Quot.sound]`), **`RolledBackCount=2`** (1 `lean_verification_failed`, 1 `utility_below_threshold` bloat), `LibraryGrowth = +3` (`7 → 10`), **`HeldOutProofBytes = 1226 → 193` (`+1033` bytes saved / `-84.3%`)** at equal compute (`HeldOutSolved = 4 → 4`, `HeldOutLeanCalls = 4 → 4`, `7439ms`).
- Rollback gate (`noether vade lean-compress --demo-heldout --min-utility=999`): `PromotedCount=0`, `LibraryGrowth=0` (`7 → 7`), `RolledBackCount=5`, `HeldOutProofSizeDelta=0` (`1226 → 1226`).

```bash
# Run built-in multi-domain Proof-DAG compression & equal-compute held-out benchmark
noether vade lean-compress --demo-heldout --out=discoveries/lean_compress --json

# Verify strict transactional rollback under high utility threshold
noether vade lean-compress --demo-heldout --min-utility=999 --out=discoveries/lean_compress_rb --json
```

> **Honest Scope (`v25.2`)**: `v25.2` delivers kernel-checked Proof-DAG compression and transactional utility rollback; **`v25.3` (Expert Iteration & Learned Guidance)** is next in the sequence (`v25.1` ✓ → `v25.2` ✓ → `v25.3` → `v25.4` → `v25.5` → `v26.0`). All 9 existing offline suites (`650/650`), 12 open-frontier learners, and `v25.1` substrate remain untouched.

---

## What's New in v25.1 (Stair 45: Reproducible Pinned Lean/Lake Library Substrate, Declaration Index & CI Gate, PR `#84`)

All built with **zero external Go dependencies**, **pure core Lean 4.37.1 / Lake 5.0.0** (zero external downloads required), **zero `sorry`**, **zero custom axioms**, **zero `native_decide`/`Lean.ofReduceBool`/`trustCompiler`**, and the **frozen TCB completely untouched** (`internal/kernel`, `internal/drat`, `internal/sat/rup`, `cmd/noether-verify`, `go.mod`):

### 1. Reproducible Pinned Lake 5.0.0 / Lean 4.37.1 Library Substrate (`substrate/`)
- Pinned [`substrate/lean-toolchain`](substrate/lean-toolchain) (`leanprover/lean4:v4.37.1`), [`substrate/lakefile.toml`](substrate/lakefile.toml), and [`substrate/.gitignore`](substrate/.gitignore) (ignoring `.lake/`, `build/`, `lake-manifest.json`).
- **5** pure-core Lean 4.37.1 modules, **31** declarations, and **6** kernel-checked smoke theorems across [`substrate/NoetherSubstrate/NumberTheory.lean`](substrate/NoetherSubstrate/NumberTheory.lean), [`substrate/NoetherSubstrate/AnalysisRat.lean`](substrate/NoetherSubstrate/AnalysisRat.lean), [`substrate/NoetherSubstrate/AlgebraBasic.lean`](substrate/NoetherSubstrate/AlgebraBasic.lean), [`substrate/NoetherSubstrate/Smoke.lean`](substrate/NoetherSubstrate/Smoke.lean), and [`substrate/NoetherSubstrate.lean`](substrate/NoetherSubstrate.lean) — zero `sorry`, zero warnings, zero forbidden axioms (`5` strictly `[propext, Classical.choice, Quot.sound]`, `smoke_algebra_sock_shoe` zero-axiom).

### 2. Declaration/Dependency Index, Smoke Verifier & Reproducible Manifest ([`internal/vade/substrate_index.go`](internal/vade/substrate_index.go), `noether vade lean-substrate --verify-smoke --manifest-out=...`)
- **`BuildDeclarationIndex`** and **`VerifySubstrateSmoke`** run clean `lake build`, verify zero `sorry`/forbidden tokens across all `.lean` modules, audit every `#print axioms` output via `VerifyLeanAxiomOutput`, and emit byte-for-byte reproducible `library_manifest.json` (`ManifestHash = 21dc6277f6e0f96823bc5bd1fdb4e49e2aa38fb7ac367be73b1b0dd4050fd84d`; clean checkout `3156ms`, warm `1404ms`, `cmp` exit `0`).

### 3. CI Gate ([`.github/workflows/verify.yml`](.github/workflows/verify.yml))
- Wired `./bin/noether vade lean-substrate --lake-dir=substrate --verify-smoke --manifest-out=/tmp/noether_library_manifest.json` directly into `drat-lean-and-climb` right after `leanprover/lean4:v4.37.1` installation so every PR and push enforces the `v25.1` merge gate automatically.

```bash
# Build Lake substrate, index declarations, audit all 6 smoke theorems, and emit reproducible manifest
noether vade lean-substrate --lake-dir=substrate --verify-smoke --manifest-out=/tmp/noether_library_manifest.json
```

> **Honest Scope (`v25.1`)**: `v25.1` establishes the reproducible Lean 4.37.1 Lake substrate, declaration/dependency index, reproducible manifest, and CI merge gate; optional external Mathlib checkout/cache remains pluggable via `--lake-dir`, and **`v25.2` (Proof-DAG Compression)** is the next release in the roadmap. All 9 existing offline benchmark suites (`650/650`) and 12 open-frontier learners remain untouched.

---

## What's New in v25.0 (Stair 44: Research Platform Slice 1 — Library Substrate, Parallel Best-First AND/OR Search & Trajectory Store, PR `#83`)

All built with **zero external Go dependencies**, **pure core Lean 4.37.1 default** (with optional pinned Mathlib workspace bridge), **zero `sorry`**, **zero custom axioms**, **zero `native_decide`/`Lean.ofReduceBool`/`trustCompiler`**, and the **frozen TCB completely untouched** (`internal/kernel`, `internal/drat`, `internal/sat/rup`, `cmd/noether-verify`, `go.mod`):

### 1. Library Substrate & Optional Pinned Mathlib Bridge ([`internal/vade/lean_substrate.go`](internal/vade/lean_substrate.go), `noether vade lean-substrate`)
- **`ProbeLeanSubstrate(ctx, leanBin, lakeDir)`**: Probes and fingerprints the active Lean 4.37.1 / Lake 5.0.0 toolchain into a deterministic `ToolchainID`, parses optional pinned `lean-toolchain` + `lake-manifest.json` Mathlib workspaces (`ParseLakeManifestMathlib`), and resolves `LEAN_PATH` with a 15s subprocess timeout while keeping pure core Lean 4.37.1 as the zero-dependency default.
- **`AuditLibraryCoverage(report, lib)`**: Audits available infrastructure vs. missing gaps across 6 domains: `adt_containers` (`covered_core`, core=5, gaps=0); `real_complex_analysis` (`partial`, core=4, gaps=4), `number_theory` (`partial`, core=6, gaps=4), `algebra_geometry` (`partial`, core=6, gaps=4), `combinatorics_graphs` (`partial`, core=4, gaps=3); and `ergodic_measure` (`missing`, core=0, gaps=4).

### 2. Hash-Chained Trajectory Store, Content-Addressed Cache & 6-Check Soundness Gate ([`internal/vade/trajectory_store.go`](internal/vade/trajectory_store.go))
- **`TrajectoryStore` (`OpenTrajectoryStore`, `LoadTrajectoryEntries`)**: Append-only SHA-256 hash-chained `trajectories.jsonl` log with 1-byte tamper detection (`ChainValid()`).
- **Content-Addressed Proof Cache (`ComputeProofCacheKey`, `LookupCache`)**: Caches `(statement, preambleHash, proofBody)` verdicts across workers and interrupt/resume runs to eliminate redundant Lean 4 kernel invocations.
- **Strict 6-Check Soundness Gate (`ValidateSoundnessGate`)**: Enforces all 6 requirements on every claimed `PROVED` result: (1) pinned `ToolchainID`, (2) Lean 4 kernel verification, (3) anti-cheat proof body validation, (4) explicit symbol-matched axiom audit (`VerifyLeanAxiomOutput`), (5) standalone clean-checkout `.lean` purity/rebuild check (`VerifyLeanPurity`), and (6) non-empty valid hash-chained trajectory log.
- **RLVR Trajectory Export (`ExportRLVRTrajectories`)**: Exports verified proof/refutation trajectories (`+1.0` proved, `+0.5` certified refutation, `0.0` failed) as JSONL for downstream expert-iteration training.

### 3. Parallel Best-First AND/OR Proof Search + Certified vs. Heuristic Pruning ([`internal/vade/andor_search.go`](internal/vade/andor_search.go), `noether vade lean-search`)
- **`RunParallelBestFirstSearch`**: Deterministic priority-queue best-first AND/OR search with parallel Lean 4 verification workers, content-addressed cache + in-flight deduplication, interrupt/resume via `--resume`, and AND-node sub-lemma decomposition (`LeanDecomposer`).
- **Certified vs. Heuristic Pruning Invariant**:
  - **Certified Pruning (`PruningCertified`)**: ONLY Lean-4-verified counterexamples (`HuntCounterexample` + `VerifyCounterexampleInLean` + `VerifyLeanAxiomOutput`) may close a goal as `REFUTED`.
  - **Heuristic Pruning (`PruningHeuristic`)**: Repeat-error signals, stalls, or unverified rejections ONLY lower node priority (`Priority -= penalty`) — never silently discarding untried branches.

### 4. Verified Live CLI Runs (Lean 4.37.1, Lake 5.0.0)
- `noether vade lean-substrate`: Lean `4.37.1`, Lake `5.0.0`, `ToolchainID = lean4-core-2d6bc43665ab40e4` (`has_mathlib: false`), `prelude=74`, `library=0`, `frontier=12`, `engines=13`, 6 domain coverage rows.
- `noether vade lean-search --name=s44_amgm --stmt="∀ a b : Nat, 2 * a * b ≤ a * a + b * b"`: `PROVED`, `6/6` soundness gate (`passed=true`), axioms `['propext', 'Classical.choice', 'Quot.sound']`, `nodes_created=4`, `nodes_expanded=4`, `lean_calls=1`, `trajectory_valid=true`, `rlvr_exported_rows=5` (`1717ms`).
- `noether vade lean-search --resume` (same `--out`): `PROVED`, `soundness_gate.passed=true`, `resumed_entries=11`, `cache_hits=1`, `lean_calls=0`, `trajectory_valid=true` (`629ms`).
- `noether vade lean-search --name=s44_trap --stmt="∀ n : Nat, n + 1 ≤ n"`: `REFUTED`, `verified=true`, counterexample `n=0`, zero axioms (`'s44_trap_refuted' does not depend on any axioms`), `certified_prunes=1`, `attempts=0`, `lean_calls=1`, `trajectory_valid=true` (`1363ms`).

```bash
# Audit Lean 4 / Lake toolchain & 6-domain library coverage
noether vade lean-substrate

# Parallel best-first AND/OR search with trajectory logging & RLVR export
noether vade lean-search --name=s44_amgm --stmt="∀ a b : Nat, 2 * a * b ≤ a * a + b * b" --out=discoveries/lean_search --export-rlvr=discoveries/lean_search/rlvr.jsonl

# Resume from trajectories.jsonl using content-addressed cache (0 redundant Lean calls)
noether vade lean-search --name=s44_amgm --stmt="∀ a b : Nat, 2 * a * b ≤ a * a + b * b" --out=discoveries/lean_search --resume
```

> **Honest Scope (Slice 1)**: Slice 1 delivers the foundational Lean/Mathlib substrate audit, parallel best-first AND/OR search, certified vs. heuristic pruning separation, 6-check soundness gate, and hash-chained trajectory/RLVR store. Full Mathlib checkout/build, proof-DAG upward lemma compression, distributed cluster scheduling, and policy/value RL training are subsequent slices. All 9 existing offline benchmark suites (`650/650`) and 12 open-frontier learners remain untouched.

---

## What's New in v24.0 (Stair 43: Twelve Unsolved Open Problems & Cross-Problem Meta-Learner, PR `#82`)

All built with **zero external Go dependencies**, **zero Mathlib**, **zero `sorry`**, **zero custom axioms**, **zero `native_decide`/`Lean.ofReduceBool`/`trustCompiler`**, and the **frozen TCB completely untouched** (`internal/kernel`, `internal/drat`, `internal/sat/rup`, `cmd/noether-verify`, `go.mod`):

### 1. Twelve Genuine Unsolved Open Problems (`OpenFrontierRegistry`, [`internal/vade/open_frontier.go`](internal/vade/open_frontier.go), [`internal/vade/open_frontier_v3.go`](internal/vade/open_frontier_v3.go))
Expands `OpenFrontierRegistry()` from 9 to **12 genuine unsolved open mathematical problems** formalized in pure core Lean 4.37.1 (zero Mathlib, passing `ValidateLeanStatement` and live Lean 4.37.1 type-checking), ALL strictly remaining **`OPEN_UNSOLVED`**:

- **Existing (v21.0–v23.0)**: `collatz` (`open_collatz_3n_plus_1`), `goldbach` (`open_goldbach_even_ge4`), `legendre` (`open_legendre_prime_between_squares`), `twin_primes` (`open_twin_prime_conjecture`), `odd_perfect` (`open_no_odd_perfect_number`), `brocard` (`open_brocard_brown_numbers`), `erdos_straus` (`open_erdos_straus_4_over_n`), `beal` (`open_beal_conjecture`), `bunyakovsky_sq1` (`open_landau_n_sq_plus_1_primes`).
- **New in v24.0 (`internal/vade/open_frontier_v3.go`)**:
  - **`sophie_germain` (`open_sophie_germain_primes`)** — Sophie Germain Primes Conjecture (unsolved since ~1823): 5 universal invariants (`sg_base_2_3_5`, `sg_mod3_eq2`, `sg_mod6_eq5`, safe prime `sg_safe_prime_mod12_eq11`, `sg_not_mod5_eq2`) + 3 expanding milestones (`53 → 107`, `131 → 263`, `251 → 503`) + 3 Lean-refuted false probes.
  - **`mersenne_primes` (`open_infinitely_many_mersenne_primes`)** — Infinitely Many Mersenne Primes (unsolved since 1644): 5 universal invariants (base primes `M_2..M_7`, infinite composite-exponent divisibility `(2^a - 1) ∣ (2^(ab) - 1)`, odd-exponent & even-mod-3 laws, `mod8=7`) + 3 expanding milestones (`M_7`, `M_13`, `M_17 = 131071` via chunked `Nat.lt_or_ge`+`decide`) + 3 Lean-refuted false probes (incl. `M_11 = 23 · 89`).
  - **`fermat_composites` (`open_fermat_numbers_composite_ge5`)** — Fermat Number Compositeness for $n \ge 5$ (unsolved since 1640 / Euler 1732): 5 universal invariants (base primes `F_0..F_3`, `mod3=2` for $n \ge 1$, `mod10=7` for $n \ge 2$, Goldbach pairwise-coprime identity `F_n ∣ F_{n+1} - 2`, Euler `641 ∣ F_5`) + repeated-modular-squaring composite proofs for **`F_5` (`641`), `F_6` (`274177`), and the 39-digit `F_7 = 2^128 + 1` (`59649589127497217`, 663ms)** (plus `F_8` at Round 4!) + 3 Lean-refuted false probes (incl. `F_4 = 65537`).

### 2. Cross-Problem Meta-Learner ([`internal/vade/frontier_learner.go`](internal/vade/frontier_learner.go), [`cmd/noether/cmd_vade.go`](cmd/noether/cmd_vade.go))
- **`LoadSiblingMetaPriors(parentDir, excludeTargetID)`**: Scans hash-chain-verified sibling `frontier_memory.jsonl` directories (rejecting tampered, corrupt, mixed-target, and self directories, deduplicating by canonical target ID), ranks cross-problem empirical path yields via `RankFrontierPaths`, warm-starts cold Round 1 of brand-new problems (without inflating local `ReusedFromMemoryCount`), and yields strictly to local Lean 4 evidence in Round 2+ (falling back to meta-priors only to tie-break unseen kinds).
- **Config, Report & CLI Wiring**: Adds `MetaPriors` on `FrontierLearnConfig` (auto-loaded in `RunAllFrontierLearning` as each sibling finishes), backwards-compatible `omitempty` `CrossProblemPriorPath` / `CrossProblemSources` / `MetaInsight` fields on `FrontierLearnReport`, and a `PRIORS` column plus `Meta Prior` / `Meta Insight` output in `noether vade lean-learn`.

### 3. Verified Live 12-Problem Multi-Frontier CLI Run (`noether vade lean-learn --target=all --rounds=3 --max-mod-bits=8 --workers=4`, Lean 4.37.1)
Wall time **`44.155s`**, **`140`** verified artifacts across R1–R3 (`36` rounds: `51` inv + `23` desc + `30` bound = `104` learned + `36` refuted), **`0`** failed, **`0`** duplicates, **`0`** bad axioms (distinct axiom tails: none, `[propext]`, `[propext, Classical.choice, Quot.sound]`), **`0`** hash-chain breaks, all 12 strictly `OPEN_UNSOLVED`, all **`12/12`** `MemoryChainValid = true`, `PRIORS: 0→1→…→11`, `Reused=0` across fresh runs:

| ID | Status | Inv | Desc | Bound | Ref | Total | Reused | Density | Priors | `RecommendedNextPath` | Wall (ms) | Chain |
|---|---|---:|---:|---:|---:|---:|---:|---|---:|---|---:|---|
| `collatz` | `OPEN_UNSOLVED` | 3 | 15 | 0 | 3 | 21 | 0 | `237/256` (`92.58%`) | 0 | `congruence_descent` | 7973 | `true` |
| `goldbach` | `OPEN_UNSOLVED` | 3 | 0 | 3 | 3 | 9 | 0 | `0/1` (`0.00%`) | 1 | `invariant` | 3799 | `true` |
| `legendre` | `OPEN_UNSOLVED` | 3 | 0 | 3 | 3 | 9 | 0 | `0/1` (`0.00%`) | 2 | `invariant` | 3026 | `true` |
| `twin_primes` | `OPEN_UNSOLVED` | 4 | 0 | 3 | 3 | 10 | 0 | `0/1` (`0.00%`) | 3 | `invariant` | 2935 | `true` |
| `odd_perfect` | `OPEN_UNSOLVED` | 5 | 0 | 3 | 3 | 11 | 0 | `0/1` (`0.00%`) | 4 | `invariant` | 3591 | `true` |
| `brocard` | `OPEN_UNSOLVED` | 6 | 0 | 3 | 3 | 12 | 0 | `0/1` (`0.00%`) | 5 | `invariant` | 2842 | `true` |
| `erdos_straus` | `OPEN_UNSOLVED` | 2 | 8 | 0 | 3 | 13 | 0 | `59/60` (`98.33%`) | 6 | `congruence_descent` | 2948 | `true` |
| `beal` | `OPEN_UNSOLVED` | 5 | 0 | 3 | 3 | 11 | 0 | `0/1` (`0.00%`) | 7 | `invariant` | 3891 | `true` |
| `bunyakovsky_sq1` | `OPEN_UNSOLVED` | 5 | 0 | 3 | 3 | 11 | 0 | `0/1` (`0.00%`) | 8 | `invariant` | 3194 | `true` |
| `sophie_germain` | `OPEN_UNSOLVED` | 5 | 0 | 3 | 3 | 11 | 0 | `0/1` (`0.00%`) | 9 | `invariant` | 3249 | `true` |
| `mersenne_primes` | `OPEN_UNSOLVED` | 5 | 0 | 3 | 3 | 11 | 0 | `0/1` (`0.00%`) | 10 | `invariant` | 3331 | `true` |
| `fermat_composites` | `OPEN_UNSOLVED` | 5 | 0 | 3 | 3 | 11 | 0 | `0/1` (`0.00%`) | 11 | `invariant` | 3208 | `true` |
| **Total (36 rounds)** | **All `OPEN_UNSOLVED`** | **51** | **23** | **30** | **36** | **140** | **0** | — | **0→11** | **104 learned + 36 refuted** | **`44155`** | **12/12 `true`** |

```bash
# List all 12 registered unsolved open problems
noether vade lean-learn --list-open

# Run 3 rounds across all 12 open problems with cross-problem meta-learning
noether vade lean-learn --target=all --rounds=3 --max-mod-bits=8 --workers=4 --out=discoveries/frontier_all

# Prove F_5 compositeness + Fermat invariants via CLI
noether vade lean-learn --target=fermat_composites --rounds=1 --out=discoveries/fermat --json
```

*(Strict scientific honesty: All 12 conjectures remain strictly **`OPEN_UNSOLVED`**. Partial invariants, congruence densities (`Erdős–Straus 59/60 = 98.33%`, `Collatz 237/256 = 92.58%`), and finite checks do **not** prove any full open conjecture. All 9 existing offline benchmark suites remain untouched at **650/650 (100%)** with `0` bad axioms.)*

---

## What's New in v23.0 (Stair 42: Nine Unsolved Open Problems, Generalized LCM Density & Adaptive Path-Finding Learner, PR `#81`)

All built with **zero external Go dependencies**, **zero Mathlib**, **zero `sorry`**, **zero custom axioms**, **zero `native_decide`/`Lean.ofReduceBool`/`trustCompiler`**, and the **frozen TCB completely untouched** (`internal/kernel`, `internal/drat`, `internal/sat/rup`, `cmd/noether-verify`, `go.mod`):

### 1. Nine Genuine Unsolved Open Problems (`OpenFrontierRegistry`, [`internal/vade/open_frontier.go`](internal/vade/open_frontier.go), [`internal/vade/open_frontier_v2.go`](internal/vade/open_frontier_v2.go))
Expands `OpenFrontierRegistry()` from 6 to **9 genuine unsolved open mathematical problems** formalized in pure core Lean 4.37.1 (zero Mathlib, passing `ValidateLeanStatement` and live Lean 4.37.1 type-checking), each strictly remaining **`OPEN_UNSOLVED`**:

- **Existing (v21.0–v22.0)**: `collatz` (`open_collatz_3n_plus_1`), `goldbach` (`open_goldbach_even_ge4`), `legendre` (`open_legendre_prime_between_squares`), `twin_primes` (`open_twin_prime_conjecture`), `odd_perfect` (`open_no_odd_perfect_number`), `brocard` (`open_brocard_brown_numbers`).
- **New in v23.0 (`internal/vade/open_frontier_v2.go`)**:
  - **`erdos_straus` (`open_erdos_straus_4_over_n`)** — Erdős–Straus Conjecture ($4/n = 1/x + 1/y + 1/z$, unsolved since 1948): 2 universal invariants + 8 parametric congruence-class proofs across mixed moduli (`mod 2, 3, 4, 5, 24, 120` → exact **`59/60 = 98.3333%`** of $\mathbb{N}$ proven in Lean 4, leaving `{1, 49} mod 120`) + 3 Lean-refuted false probes.
  - **`beal` (`open_beal_conjecture`)** — Beal's Conjecture (\$1,000,000 prize problem, unsolved since 1993): 5 universal invariants (mod-2/mod-3 common-factor proofs + 3 witnesses) + 3 expanding `Fin`-decidable bounded checks + 3 Lean-refuted false probes (including exponent-2 counterexamples).
  - **`bunyakovsky_sq1` (`open_landau_n_sq_plus_1_primes`)** — Landau's 4th Problem / Bunyakovsky for $n^2 + 1$ (unsolved since 1857): 5 universal invariants (base witnesses, evenness, base-10 last digits `{0, 4, 6}` for $n \ge 3$, mod-3 & mod-7 non-divisibility) + 3 expanding prime milestones ($n = 20, 40, 66$) + 3 Lean-refuted false probes.

### 2. Generalized LCM Density & Adaptive Path-Finding Learner ([`internal/vade/frontier_learner.go`](internal/vade/frontier_learner.go), [`cmd/noether/cmd_vade.go`](cmd/noether/cmd_vade.go))
- **Generalized Arbitrary-Modulus Density (`ComputeProvedDensity`)**: Computes the exact overflow-checked LCM of all verified `congruence_descent` moduli, unions residue classes in a common-modulus bitset (zero double-counting on mixed moduli like `2, 3, 4, 5, 24, 120` as well as power-of-2 Collatz classes), and reduces `covered / LCM` by `GCD`.
- **Empirical Strategy Path Ranking & Adaptive Execution**: Adds `StrategyPathStats`, `RankFrontierPaths`, `flReorderSubGoalsByPathRank`, `RecommendedNextPath`, and `PathSelectionReason` (plus backwards-compatible `omitempty` per-entry `ElapsedMs` and `DensityGainPct` telemetry in `frontier_memory.jsonl`). Each round learns empirical Lean 4 proof yield directly from verified persisted memory, prioritizes the highest-yielding path first, and surfaces `BEST_PATH` in `noether vade lean-learn --target=all` (and `Recommended Path` / `Path Reason` in single-target output).

### 3. Verified Live 9-Problem Multi-Frontier CLI Run (`noether vade lean-learn --target=all --rounds=3 --max-mod-bits=8 --workers=4`, Lean 4.37.1)
Wall time **`37.302s`**, **`107`** verified artifacts across R1–R3 (`36` inv + `23` desc + `21` bound = `80` learned + `27` refuted), **`0`** duplicates, **`0`** bad axioms (strictly `[propext, Classical.choice, Quot.sound]` or axiom-free), all 9 strictly `OPEN_UNSOLVED`, all `9/9` `MemoryChainValid = true`:

| ID | Status | Rounds | Inv | Desc | Bound | Ref | Density | Obst | `BEST_PATH` (`RecommendedNextPath`) | Chain |
|---|---|---:|---:|---:|---:|---:|---|---:|---|---|
| `collatz` | `OPEN_UNSOLVED` | 3 | 3 | 15 | 0 | 3 | `237/256` (`92.58%`) | 19 | `congruence_descent` | `true` |
| `goldbach` | `OPEN_UNSOLVED` | 3 | 3 | 0 | 3 | 3 | `0/1` (`0.00%`) | 1 | `invariant` | `true` |
| `legendre` | `OPEN_UNSOLVED` | 3 | 3 | 0 | 3 | 3 | `0/1` (`0.00%`) | 1 | `invariant` | `true` |
| `twin_primes` | `OPEN_UNSOLVED` | 3 | 4 | 0 | 3 | 3 | `0/1` (`0.00%`) | 1 | `invariant` | `true` |
| `odd_perfect` | `OPEN_UNSOLVED` | 3 | 5 | 0 | 3 | 3 | `0/1` (`0.00%`) | 1 | `invariant` | `true` |
| `brocard` | `OPEN_UNSOLVED` | 3 | 6 | 0 | 3 | 3 | `0/1` (`0.00%`) | 1 | `invariant` | `true` |
| `erdos_straus` | `OPEN_UNSOLVED` | 3 | 2 | 8 | 0 | 3 | `59/60` (`98.33%`) | 2 | `congruence_descent` | `true` |
| `beal` | `OPEN_UNSOLVED` | 3 | 5 | 0 | 3 | 3 | `0/1` (`0.00%`) | 1 | `invariant` | `true` |
| `bunyakovsky_sq1` | `OPEN_UNSOLVED` | 3 | 5 | 0 | 3 | 3 | `0/1` (`0.00%`) | 1 | `invariant` | `true` |
| **Total (R1–R3)** | **All `OPEN_UNSOLVED`** | **27** | **36** | **23** | **21** | **27** | — | **28** | **107 verified artifacts** | **9/9 `true`** |

- **Cross-Process Reuse Check (`--target=erdos_straus --rounds=1 --out=<out>/erdos_straus --json`)**: `reused_from_memory_count=13`, `recommended_next_path="congruence_descent"`, `density=59/60 (98.3333%)`, `0` duplicates, `memory_chain_valid=true`.

```bash
# List all 9 registered unsolved open problems
noether vade lean-learn --list-open

# Run 3 rounds across all 9 open problems with adaptive path ranking
noether vade lean-learn --target=all --rounds=3 --max-mod-bits=8 --workers=4 --out=discoveries/frontier_all

# Resume Erdős–Straus in a separate process (reusing persisted verified memory)
noether vade lean-learn --target=erdos_straus --rounds=1 --out=discoveries/frontier_all/erdos_straus --json
```

*(Strict scientific honesty: All 9 conjectures remain strictly **`OPEN_UNSOLVED`**. Proving `98.33%` of residue classes mod 120 for Erdős–Straus or `92.58%` mod 256 for Collatz, or finite bounded checks/invariants, does **not** prove the full open conjecture. All 9 existing offline benchmark suites remain untouched at **650/650 (100%)** with `0` bad axioms.)*

---

## What's New in v22.0 (Stair 41: Six Unsolved Open Problems & Partial-Progress Taxonomy, PR `#80`)

All built with **zero external Go dependencies**, **zero Mathlib**, **zero `sorry`**, **zero custom axioms**, **zero `native_decide`/`Lean.ofReduceBool`/`trustCompiler`**, and the **frozen TCB completely untouched** (`internal/kernel`, `internal/drat`, `internal/sat/rup`, `cmd/noether-verify`, `go.mod`):

### 1. Six Genuine Unsolved Open Problems (`OpenFrontierRegistry`, [`internal/vade/open_frontier.go`](internal/vade/open_frontier.go), [`internal/vade/open_frontier_ext.go`](internal/vade/open_frontier_ext.go))
Expands `OpenFrontierRegistry()` from 3 to **6 genuine unsolved open mathematical problems** formalized in pure core Lean 4.37.1 (zero Mathlib, passing `ValidateLeanStatement` and live Lean 4.37.1 type-checking), each strictly remaining **`OPEN_UNSOLVED`**:

- **Existing (v21.0)**: `collatz` (`open_collatz_3n_plus_1`, Collatz $3n+1$), `goldbach` (`open_goldbach_even_ge4`, Strong Goldbach), `legendre` (`open_legendre_prime_between_squares`, Legendre's Conjecture).
- **New in v22.0 (`internal/vade/open_frontier_ext.go`)**:
  - **`twin_primes` (`open_twin_prime_conjecture`)** — Twin Prime Conjecture: 4 universal invariants (`twin_primes_base_3_5`, `twin_primes_mod6_structure`, `twin_primes_middle_div_6` showing `(p+1) % 6 = 0`, and `twin_primes_unique_triplet_3_5_7`), expanding bounded twin-prime milestone checks (`N ≤ 59 / 149 / 281` across R1–R3), and 3 Lean-refuted false probes.
  - **`odd_perfect` (`open_no_odd_perfect_number`)** — Existence of an Odd Perfect Number (~2,300+ years): 5 universal invariants (`odd_perfect_not_1`, `odd_perfect_sigma_self_ge_n`, `odd_perfect_sigma_ge_succ_for_ge2`, `odd_perfect_no_prime_is_perfect`, and `odd_perfect_semiprime_sigma_formula_lt`), expanding bounded odd non-perfect ranges via exact `sigmaAux` (`1..75` across R1–R3), and 3 Lean-refuted false probes. *(Honest scope note: `odd_perfect_semiprime_sigma_formula_lt` proves the algebraic inequality `(p+1)(q+1) < 2pq` for `3 ≤ p < q` in Lean 4; the multiplicativity step `σ(pq) = (p+1)(q+1)` is stated in its description rather than formalized in Lean.)*
  - **`brocard` (`open_brocard_brown_numbers`)** — Brocard's Problem ($n! + 1 = m^2$, unsolved since 1876): 6 universal invariants (Brown-number witnesses `(4,5)`, `(5,11)`, `(7,71)`, plus universal `mod 4`, `mod 8`, and `mod 10 ∈ {1,9}` exclusions), fast exact `math/big` `isqrt`-bracketed non-solution intervals (`n = 8..16` across R1–R3), and 3 Lean-refuted false probes.

### 2. Partial-Progress Taxonomy & `--target=all` Multi-Frontier CLI ([`internal/vade/frontier_learner.go`](internal/vade/frontier_learner.go), [`cmd/noether/cmd_vade.go`](cmd/noether/cmd_vade.go))
- **Tamper-Checked Taxonomy Fields on `FrontierLearnReport`**: Adds `InvariantCount` (`invariant_count`), `CongruenceDescentCount` (`congruence_descent_count`), `BoundedCheckCount` (`bounded_check_count`), `ReusedFromMemoryCount` (`reused_from_memory_count`), and `TotalVerifiedArtifacts` (`total_verified_artifacts`) — preserving all existing JSON fields. Taxonomy counts are computed from the reloaded SHA-256 hash-chained `frontier_memory.jsonl`, and `ReusedFromMemoryCount` captures the count of verified learned theorems + refuted hypotheses already persisted before the current invocation began.
- **Multi-Frontier Runner (`RunAllFrontierLearning` / `noether vade lean-learn --target=all`)**: Runs all 6 open problems cleanly in a single invocation, isolating each problem's hash-chained `frontier_memory.jsonl` and `frontier_report.json` under `<out>/<id>/` and emitting either a JSON array (`--json`) or a structured summary table.

### 3. Verified Live Multi-Frontier CLI Run (`noether vade lean-learn --target=all --rounds=3 --max-mod-bits=8 --workers=4`, Lean 4.37.1)
Wall time **`23.86s`** (`user 36.80s`, `sys 13.49s`), **`72`** verified artifacts across R1–R3 (`54` learned + `18` refuted), **`0`** failed/unverified, **`0`** duplicates, **`0`** forbidden axioms, all strictly `OPEN_UNSOLVED`, all `MemoryChainValid = true`:

| ID | Status | Rounds | Inv | Desc | Bound | Ref | Ver | Reused | Density | Obst | Ms | Chain |
|---|---|---:|---:|---:|---:|---:|---:|---:|---|---:|---:|---|
| `collatz` | `OPEN_UNSOLVED` | 3 | 3 | 15 | 0 | 3 | 21 | 0 | `237/256` (`92.58%`) | 19 | `7721` | `true` |
| `goldbach` | `OPEN_UNSOLVED` | 3 | 3 | 0 | 3 | 3 | 9 | 0 | `0/1` (`0.00%`) | 1 | `3565` | `true` |
| `legendre` | `OPEN_UNSOLVED` | 3 | 3 | 0 | 3 | 3 | 9 | 0 | `0/1` (`0.00%`) | 1 | `3241` | `true` |
| `twin_primes` | `OPEN_UNSOLVED` | 3 | 4 | 0 | 3 | 3 | 10 | 0 | `0/1` (`0.00%`) | 1 | `3161` | `true` |
| `odd_perfect` | `OPEN_UNSOLVED` | 3 | 5 | 0 | 3 | 3 | 11 | 0 | `0/1` (`0.00%`) | 1 | `3330` | `true` |
| `brocard` | `OPEN_UNSOLVED` | 3 | 6 | 0 | 3 | 3 | 12 | 0 | `0/1` (`0.00%`) | 1 | `2818` | `true` |
| **Total (R1–R3)** | **All `OPEN_UNSOLVED`** | **18** | **24** | **15** | **15** | **18** | **72** | **0** | — | **24** | **`23836`** | **6/6 `true`** |

- **Cross-Process Reuse Check (`--target=brocard --rounds=1 --out=<out>/brocard --json`)**: `rounds=4`, `reused=12`, `learned=10` (`inv=6`, `desc=0`, `bound=4`), `ref=3`, `ver=13`, `+1` new bounded check, `failed=0`, `dups=0`, `chain=true`, `706ms`.

```bash
# List all 6 registered unsolved open problems
noether vade lean-learn --list-open

# Run 3 rounds across all 6 open problems (isolated memory under <out>/<id>/)
noether vade lean-learn --target=all --rounds=3 --max-mod-bits=8 --workers=4 --out=discoveries/frontier_all

# Resume a single problem in a separate process (reusing persisted verified artifacts)
noether vade lean-learn --target=brocard --rounds=1 --out=discoveries/frontier_all/brocard --json
```

*(Strict scientific honesty: All 6 conjectures remain strictly **`OPEN_UNSOLVED`**. Partial structural invariants, finite congruence-descent densities, and bounded verification intervals do **not** prove the full open conjectures. All 9 existing offline benchmark suites remain untouched at **650/650 (100%)** with `0` bad axioms.)*

---

## What's New in v21.0 (Stair 40: Unsolved Open Frontier & Persistent Partial-Progress Learning, PR `#79`)

All built with **zero external Go dependencies**, **zero Mathlib**, **zero `sorry`**, **zero custom axioms**, **zero `native_decide`/`Lean.ofReduceBool`/`trustCompiler`**, and the **frozen TCB completely untouched** (`internal/kernel`, `internal/drat`, `internal/sat/rup`, `cmd/noether-verify`, `go.mod`):

### 1. Genuine Unsolved Open Frontier Registry (`OpenFrontierRegistry`, [`internal/vade/open_frontier.go`](internal/vade/open_frontier.go))
Injects three genuine unsolved open mathematical problems stated in pure core Lean 4.37.1 (zero Mathlib, passing `ValidateLeanStatement` and live Lean 4.37.1 type-checking), each strictly remaining **`OPEN_UNSOLVED`** unless the full target statement itself passes live Lean 4 kernel verification + axiom auditing:

- **Collatz ($3n+1$) (`collatz` / `open_collatz_3n_plus_1`)**: `∀ n : Nat, 1 ≤ n → ∃ k : Nat, collatzIter k n = 1`
- **Goldbach's Conjecture (`goldbach` / `open_goldbach_even_ge4`)**: `∀ n : Nat, 2 ≤ n → ∃ p q : Nat, isPrime p ∧ isPrime q ∧ p + q = 2 * n`
- **Legendre's Conjecture (`legendre` / `open_legendre_prime_between_squares`)**: `∀ n : Nat, 1 ≤ n → ∃ p : Nat, isPrime p ∧ n * n < p ∧ p < (n + 1) * (n + 1)`

### 2. Persistent Partial-Progress Learning Engine (`RunFrontierLearning` / `noether vade lean-learn`, [`internal/vade/frontier_learner.go`](internal/vade/frontier_learner.go), [`cmd/noether/cmd_vade.go`](cmd/noether/cmd_vade.go))
Even when a genuine open problem cannot be solved yet, Noether automatically makes and persists **independently Lean-4-verified partial progress** across runs:

- **Symbolic Stepping-Stone Discovery & Proof Synthesis (`GenerateFrontierRoundSubGoals`)**: Automatically discovers and synthesizes pure-core Lean 4.37.1 proofs for Collatz mod-$2^m$ Terras strict-descent theorems (`collatzIter steps (2^m * k + r) < 2^m * k + r`), structural invariants, and Goldbach/Legendre bounded prime-witness theorems.
- **False Sub-Conjecture Refutation**: Disproves false sub-conjecture probes in Lean 4 (learning and recording what is *false* so dead-ends are never retried).
- **Exact Non-Overlapping Density & Obstruction Mapping (`ComputeProvedDensity` / `FrontierObstruction`)**: Computes the exact irreducible rational fraction `DensityNum / DensityDen` of covered residue classes via a common-modulus bitset (zero double-counting of overlapping classes) and maps the exact remaining open obstructions.
- **Tamper-Evident Cross-Run Memory (`FrontierMemoryStore` / `LoadFrontierMemory`)**: Persists every verified stepping-stone theorem, refuted dead-end, and round checkpoint into a **SHA-256 hash-chained `frontier_memory.jsonl`** (plus `frontier_report.json`). Subsequent CLI invocations against the same `--out` directory reload prior knowledge, verify hash-chain integrity (rejecting any 1-byte tamper), skip already-proved/refuted items, and continue seamlessly from Round `N+1`.

### 3. Verified Live CLI Sessions (`noether vade lean-learn`, Lean 4.37.1, 0 AI Calls, 0 Bad Axioms)

| Open Problem | CLI Run | Learned Theorems | Refuted Probes | Exact Proved Density | Open Obstructions | Target Status | Hash Chain | Wall Time |
|---|---|---:|---:|---|---:|---|---|---:|
| **Collatz** | Round 1 (`--max-mod-bits=8`) | 6 (`+6`) | 1 (`+1`) | **`13/16`** (`81.25%`) | 3 (mod 16) | `OPEN_UNSOLVED` | `valid=true` | `1.82s` |
| **Collatz** | Round 2 (`--max-mod-bits=8`) | 8 (`+2`) | 2 (`+1`) | **`7/8`** (`87.50%`) | 8 (mod 64) | `OPEN_UNSOLVED` | `valid=true` | `1.00s` |
| **Collatz** | Round 3 *(cross-process reload)* | **18** (`+10`) | **3** (`+1`) | **`237/256`** (`92.5781%`) | 19 (mod 256, incl. `27 mod 256`) | `OPEN_UNSOLVED` | `valid=true` | `4.92s` |
| **Goldbach** | Rounds 1–2 (`--rounds=2`) | 5 | 2 | — *(bounded `4..40`)* | 1 (`2n > 40`) | `OPEN_UNSOLVED` | `valid=true` | `2.32s` |
| **Legendre** | Rounds 1–2 (`--rounds=2`) | 5 | 2 | — *(bounded `n=1..16`)* | 1 (`n > 16`) | `OPEN_UNSOLVED` | `valid=true` | `2.26s` |

```bash
# List registered unsolved open problems
noether vade lean-learn --list-open

# Run 2 rounds of Collatz learning, then resume Round 3 in a separate process
noether vade lean-learn --target=collatz --rounds=2 --max-mod-bits=8 --out=discoveries/collatz
noether vade lean-learn --target=collatz --rounds=1 --max-mod-bits=8 --out=discoveries/collatz
```

*(Strict scientific honesty: Proving a congruence-class strict-descent density fraction — even `237/256` (`92.5781%`) of residue classes mod 256 — or bounded prime-witness intervals does **not** prove the full Collatz, Goldbach, or Legendre conjecture. Every open problem strictly retains `TargetStatus = OPEN_UNSOLVED`. All 9 existing offline benchmark suites remain untouched at **650/650 (100%)** with `0` bad axioms.)*

---

## What's New in v20.0 (Stair 39: Engine #12 `analysis_complex`, Constructive ε-δ/Cauchy Analysis, Q(i) Complex & BitVec + `Analysis40` — 650/650 Offline, PR `#78`)

All built with **zero external Go dependencies**, **zero Mathlib**, **zero `sorry`**, **zero custom axioms**, **zero `native_decide`/`Lean.ofReduceBool`/`trustCompiler`/`bv_decide`**, and the **frozen TCB completely untouched** (`internal/kernel`, `internal/drat`, `internal/sat/rup`, `cmd/noether-verify`, `go.mod`):

### 1. 13-Engine Zero-AI Pure Core Lean 4.37.1 Symbolic Stack (`12` Atomic Engines + Stage-2 `multi_step_composer`)
Registered in [`internal/vade/symbolic_engine.go`](internal/vade/symbolic_engine.go) (`SymbolicEngineNames()` now exposes all **13** engines — `12` atomic engines in strict deterministic priority order followed by Stage-2 `multi_step_composer`):

- **NEW Engine #12 — `analysis_complex` (`SynthesizeAnalysisProof`, [`internal/vade/analysis_synth.go`](internal/vade/analysis_synth.go)):** 100% general pure-core Lean 4.37.1 proof synthesizer spanning four new mathematical & hardware frontiers:
  1. **Constructive ε-N / ε-δ Analysis over `Rat`:** Explicit rational sequence limits (`1/(n+1) → 0`, `c/(a*n+b) → 0`, `(a*n+b)/(c*n+d) → a/c`, `1/(n+1)^2 → 0`) using exact Archimedean `Rat.num`/`Rat.den` witnesses and supporting `-ε < ... ∧ ... < ε`, `let absR`, inline `if`, and core Lean 4 `Rat.abs`; abstract limit laws (uniqueness, sum/difference/scalar/linear-combination, Squeeze Theorem, convergent ⇒ Cauchy); Lipschitz ⇒ uniform/pointwise continuity; arbitrary univariate polynomial ε-δ continuity; and Banach contraction fixed-point uniqueness (`0 ≤ q < 1`).
  2. **Exact Algebraic ε-δ Derivatives & Convexity over `Rat`:** Arbitrary univariate polynomial difference-quotient derivatives via exact symbolic Taylor remainder factoring `(p(x+h) - p(x))/h - p'(x) = h * R(x, h)`, abstract linearity of ε-δ derivatives, and strict/non-strict midpoint & `t`-convexity via `(x - y)^2` factoring and rational SOS completion.
  3. **Exact Complex `ℚ(i)` & Gaussian `ℤ[i]` Algebra:** Scalar-component, tuple-encoded, and hoisted `structure` identities (Brahmagupta–Fibonacci norm multiplicativity over `Int` and `Rat`, conjugate product homomorphism & involution, polarization, De Moivre squaring), exact `ℚ(i)` multiplicative inverse under `a ≠ 0 ∨ b ≠ 0` or `a^2 + b^2 ≠ 0`, and complex SOS inequalities (Cauchy–Schwarz).
  4. **Exact `BitVec w` Hardware & Modular Bitwise Algebra:** Fixed-width (`BitVec 8/16/32/64`) and polymorphic `(w : Nat) (x : BitVec w)` XOR involution/associativity/XOR-swap, bitwise De Morgan (`~~~(x &&& y) = ~~~x ||| ~~~y`, `~~~(x ||| y) = ~~~x &&& ~~~y`), double complement, mask idempotence, shift addition, two's-complement (`-x = ~~~x + 1#w`, `x + ~~~x = -1#w`), pure-core `Nat.strongRecOn`/`Nat.testBit` hardware adder identities (`x + y = (x ||| y) + (x &&& y)` and `x + y = (x ^^^ y) + ((x &&& y) <<< 1)`), and modular ring laws — all guarded by finite-width evaluation and strictly zero `bv_decide`/`ofReduceBool`/`trustCompiler`.
- **NEW Zero-Call Disprover (`HuntAnalysisAndBitVecCounterexample`, [`internal/vade/counterexample_analysis.go`](internal/vade/counterexample_analysis.go)):** Wired into `HuntCounterexample` ([`internal/vade/counterexample_int.go`](internal/vade/counterexample_int.go)) to catch false ε-N/ε-δ limits (diverging, oscillating, wrong rational limits), non-uniform continuity of `x^2` on `Rat`, wrong ε-δ derivatives & non-contractive `q ≥ 1` fixed-point traps, false `ℚ(i)`/`ℤ[i]` laws & unguarded division-by-zero, and `BitVec` unsigned wraparound / bitwise-add confusion traps at **0 AI calls**.
- **NEW `Analysis40` Suite (`--suite=analysis40`, [`internal/vade/benchmark_analysis40.go`](internal/vade/benchmark_analysis40.go)):** 40 brand-new zero-overlap internal benchmark problems (32 true across `epsilon_limits_cauchy`, `derivatives_convexity_rat`, `complex_gaussian_field`, `bitvec_hardware_algebra` + 8 false traps), wired into `ResolveBenchmarkSuite`, `"all"`, and [`cmd/noether/cmd_vade.go`](cmd/noether/cmd_vade.go).

### 2. Verified 9-Suite 650-Problem Live Offline Matrix (`--proposer=offline --prelude=true --workers=4 --json`, Lean 4.37.1, 0 AI Calls)

| Suite | Total | Proved (T) | Refuted (F) | Zero-Call Traps | `UNKNOWN` | Bad Axioms | Wall Time |
|---|---:|---:|---:|---:|---:|---:|---:|
| **`analysis40`** *(built-in, new internal)* | 40 | 32 / 32 | 8 / 8 | 8 / 8 | 0 | 0 | `17.0s` |
| **`universal40`** *(built-in)* | 40 | 32 / 32 | 8 / 8 | 8 / 8 | 0 | 0 | `12.5s` |
| **`master50`** *(built-in)* | 50 | 40 / 40 | 10 / 10 | 10 / 10 | 0 | 0 | `10.4s` |
| **`frontier30`** *(built-in)* | 30 | 24 / 24 | 6 / 6 | 6 / 6 | 0 | 0 | `6.9s` |
| **`apex40`** *(built-in)* | 40 | 32 / 32 | 8 / 8 | 8 / 8 | 0 | 0 | `13.4s` |
| **`compose30`** *(built-in)* | 30 | 24 / 24 | 6 / 6 | 6 / 6 | 0 | 0 | `10.5s` |
| **`noether_eval_v1.json`** *(external)* | 100 | 73 / 73 | 27 / 27 | 27 / 27 | 0 | 0 | `25.6s` |
| **`noether_eval_v2.json`** *(external)* | 140 | 102 / 102 | 38 / 38 | 38 / 38 | 0 | 0 | `66.4s` |
| **`noether_eval_v3.json`** *(external)* | 180 | 132 / 132 | 48 / 48 | 48 / 48 | 0 | 0 | `127.5s` |
| **Combined 9-Suite Total** | **650** | **491 / 491** | **159 / 159** | **159 / 159** | **0** | **0** | **`290.2s`** |

*(Axiom & epistemic audit across all **650** verified outcomes: `491/491` true proved, `159/159` false traps refuted at attempt 0, `0` false positives, `0` false refutations, `0` `UNKNOWN`, `0` unverified outcomes, `0` forbidden axioms (`sorryAx = 0`, `Lean.ofReduceBool = 0`, `Lean.trustCompiler = 0`, custom axioms `= 0`), `0` AI calls.)*

*(Strict scientific honesty: `analysis40` is a newly authored internal benchmark suite — NOT an external blind test. On all 3 external suites, blind baselines remain: `noether_eval_v1.json` `37/100` blind (`v15.0.0`) → `100/100` post-upgrade (NOT blind); `noether_eval_v2.json` `77/140` blind (`v17.0.0`) → `140/140` post-upgrade (NOT blind); `noether_eval_v3.json` `36/180` blind (`v18.0.0`) → `180/180` post-upgrade (NOT blind).)*

### 3. Scope & Current Boundaries (Honest Scope)
- **What v20.0 proves offline (0 AI calls, pure core Lean 4.37.1, 0 Mathlib):** All v19.0 domains (`Nat`, `Int`, `Rat`, `Bool`, polymorphic `List`/`Option`/`Array`/`Sum`/`Fin`, hoisted `inductive`/`structure` ADTs, finite-signature equational algebra & matrices, higher-order/quantifier patterns, 19 Stage-2 compositional pipelines) **plus** constructive rational ε-N/ε-δ analysis (sequence limits, abstract limit laws, Lipschitz/polynomial continuity, Banach fixed-point uniqueness, algebraic polynomial ε-δ derivatives & convexity), exact `ℚ(i)`/`ℤ[i]` complex/Gaussian algebra, and fixed-width/polymorphic `BitVec w` hardware bitwise algebra across 13 deterministic symbolic engines, with zero-call Lean-verified counterexample refutation across all of those domains.
- **What remains outside offline scope:** Pure core Lean 4.37.1 constructive rational ε-δ analysis is **NOT** full Dedekind/Cauchy-completed real analysis `ℝ` (no completeness axiom, compactness/Heine–Borel, transcendental functions `sin`/`cos`/`exp`/`log`, Riemann/Lebesgue integration, or measure theory), topology, field Galois theory, `Float`/IEEE-754 rounding proofs, Mathlib-scale algebraic geometry/homological algebra, or arbitrary open research conjectures (Goldbach, Collatz, Twin Primes, Riemann Hypothesis). Those remain strictly `BOUNDED` or `UNKNOWN` offline and require AI-guided search (`--proposer=http --escalate-model=...`) or human proof authoring.

---

## What's New in v19.0 (Stair 38: Engine #11 `adt_struct`, Safe Hoisting, 6× Cache & 610/610 Offline, PR `#77`)

All built with **zero external Go dependencies**, **zero Mathlib**, **zero `sorry`**, **zero custom axioms**, **zero `native_decide`/`Lean.ofReduceBool`/`trustCompiler`**, and the **frozen TCB completely untouched** (`internal/kernel`, `internal/drat`, `internal/sat/rup`, `cmd/noether-verify`, `go.mod`):

### 1. 12-Engine Zero-AI Pure Core Lean 4.37.1 Symbolic Stack (`11` Atomic Engines + Stage-2 `multi_step_composer`)
Registered in [`internal/vade/symbolic_engine.go`](internal/vade/symbolic_engine.go) (`SymbolicEngineNames()` now exposes all **12** engines — `11` atomic engines in strict deterministic priority order followed by Stage-2 `multi_step_composer`):

- **NEW Engine #11 — `adt_struct` (`SynthesizeADTStructProof` / `SynthesizeADTStructProofForTheorem`, [`internal/vade/adt_struct_synth.go`](internal/vade/adt_struct_synth.go)):** Generic pure-core Lean 4.37.1 synthesizer for hoisted `inductive` ADTs (linear binary tree measures, mirror/inorder/sum, leaf-tree parity & Cauchy–Schwarz, BST insert interval/search & membership/size, Braun heap insert balance/size & meld min-order/sum, stack-VM compiler with strict operand-order verification, constant folding semantics & size monotonicity, `PolyAST` symbolic differentiation Taylor remainder `h * h ∣ ...`), core containers (`Option` monad/map fusion, `Array` push/map/toList/size, `Sum` partition & bimap functor), and `let rec` list algorithms/DFAs/recursion (`merge` length/sum & sortedness, `filter` partition multiset count conservation, `RLE` roundtrip, modular Horner DFA, product automaton intersection, finite-state parity bisimulation, Ackermann lower bounds), with `<thmName>__stmt.<fn>` unfolding for well-founded `let rec` definitions.
- **Schema, Safety & Performance Foundations ([`lean_prover.go`](internal/vade/lean_prover.go), [`benchmark_file.go`](internal/vade/benchmark_file.go), [`lean_cache.go`](internal/vade/lean_cache.go)):**
  - Pure-data leading `inductive`/`structure` namespace-isolated hoisting (`SplitStatementLeadingDecls` / `RenderTheoremWithHoistedDecls`) so theorems declare safe algebraic datatypes without polluting global scope;
  - Narrow `(by decide)` / `(by omega)` witness validation (while keeping all forbidden proof/command tokens blocked);
  - Scope-stack nested `let`/`let rec`/`match` normalizer in `benchmark_file.go`, plus canonical multi-line `#print axioms` wrap handling in `VerifyLeanAxiomOutput` (accepting wrapped `[...]` strictly inside a single `'sym' depends on axioms: [...]` statement and still rejecting extra lines/warnings/errors/non-standard axioms);
  - Dependency-filtered LRU + singleflight `.olean` preamble caching (`extractReferencedPrior` / `ResolvePreambleContext`), cutting total offline wall time **>6×** (`eval_v1` `25.68s`, `eval_v2` `65.39s`, `eval_v3` `125.35s`; all **610** problems in **`272.46s`**).
- **General Stair 38 Upgrades Across Engines #1–#10, Stage-2 Composer & Counterexample Hunters:**
  - **`Fin` Graphs, DFAs & `let rec` Combinatorics ([`comb_graph_synth.go`](internal/vade/comb_graph_synth.go), [`recurrence_synth.go`](internal/vade/recurrence_synth.go)):** `cgSynthesizeFinAndLetRecGraphProof` (`Fin N` Ramsey $R(3,3)$ for $N \ge 6$, bipartite 2-coloring odd-cycle exclusion, pure-core augmenting-path Hall $3 \times 3$, mixed-radix `Fin m × Fin n ≃ Fin (m*n)`, König weak duality, bipartite Fubini double-counting, Euler planar min-degree 5, Landau tournament king, degree-sum diameter-2 path) and `rcSynthCombinatorialLetRec` (Cantor pairing injectivity, Pascal–Vandermonde convolution, derangement two-recurrence equivalence, Fibonacci self-convolution, Stirling2 falling-factorial basis, Eulerian row sum = $n!$, binomial alternating orthogonality, Delannoy parity/symmetry/lower bound).
  - **Hoisted `structure` Algebra, Matrices & Higher-Order Quantifiers ([`algebra_list_synth.go`](internal/vade/algebra_list_synth.go), [`ho_quantifier_synth.go`](internal/vade/ho_quantifier_synth.go)):** Hoisted `structure` groups/rings (`AffF5`, `LipsQuat`), `mat4` Pfaffian & square-nonnegativity polynomials, Dedekind modular law, group hom kernel, normal commutator subgroup & conjugate invariance, ring ideal congruence, Jacobson quasi-inverse symmetry; and higher-order Knaster–Tarski LFP/GFP, Cantor–Schröder–Bernstein bijection, Tarski closure envelope, Lawvere fixed-point, well-founded lexicographic descent, Cauchy/image-preimage, and `Fin` pigeonhole / injection-cycle power lemmas.
  - **Number Theory ([`quotient_synth.go`](internal/vade/quotient_synth.go), [`prime_nt_synth.go`](internal/vade/prime_nt_synth.go), [`gcd_descent_synth.go`](internal/vade/gcd_descent_synth.go), [`order_div_synth.go`](internal/vade/order_div_synth.go)):** Exact odd-prime $O(p)$ QNR weighted-squares BQF descent (prioritized ahead of heuristic `omega`), parametric Bézout CRT & squarefree $k$-moduli CRT, general squarefree modular idempotent classification (`synthBoundedModIdempotents`, mod 15/105/etc.), odd-prime LTE, Euler criterion & QNR, Wilson involution on `Fin`, Sophie-Germain quartics, and semicolon-normalized `let rec` Legendre 2-/3-adic & totient prime-power telescoping sums.
  - **SOS, Polynomial Cones & Rational Inequalities ([`sos_synth.go`](internal/vade/sos_synth.go), [`poly_ineq_synth.go`](internal/vade/poly_ineq_synth.go), [`rat_field_synth.go`](internal/vade/rat_field_synth.go)):** Signed 4-term monomial AM–GM (`matchSignedFourTermAMGM`), leading `let` expansion for polynomial goals, shift-invariant ordered difference-chain substitution, recursive $2^a 3^b$ $n$-var power-mean AM–GM, Titu/Engel lemma (pure term-mode `_hdiv_c`), swap-to-1 unit-product induction & homogenized denominator bounds, simplex tangent line & additive-denominator splitting, exact $2^n$-corner multilinear-box affine interpolation, and piecewise `let`-lambda `if` convexity (`synthRatPiecewiseLetIf`, handling both multi-line and semicolon-normalized single-line inputs via exact `*big.Rat` Farkas pruning and Krivine–Handelman degree-2 cones, e.g. 49-region Huber loss).
  - **19 General Stage-2 Compositional Pipelines (`cmSynthStage2Pipelines`, [`compose_synth.go`](internal/vade/compose_synth.go)):** Semicolon-normalized single-line and multi-line support (`cmNormalizeLetRecHeader`) for hoisted leaf-tree parity/CS, hoisted `PolyAST` Taylor remainder, unimodular $2 \times 2$ matrix power (det/coprime/Frobenius), 3-tuple Heisenberg power & odd-$n$ divisibility, coupled Pell norm/mod/exp, 2-step Chebyshev/Cassini recurrence, rational Heron descent, `List Bool` unimodular walk with `Rat.ofInt` interval, Horner factor div/mod, list parity/CS, list partition bounds/second moment, DFA parity append+reverse, `Fin k` monotone bounded Kleene fixpoint horizon, mixed Int/Rat conjunction splitter, 3D Householder reflection isometry/mirror, $2 \times 2$ doubly stochastic Markov contraction, `Option` safe HM–AM pipeline, Bézout partial fraction + norm, and four-squares mod-8 parity profile + Euler quaternion identity.
  - **Generic Zero-Call Counterexample Hunters ([`counterexample*.go`](internal/vade/counterexample.go)):** Pure-functional AST evaluator for `inductive` ADTs, memoized `let`/`let rec`, `Option`/`List`/`Fin`/tuples, `modPow`/`matPowMod` pseudoprimes, pure-core `Rat.mul` non-square irrationality, `UT4_F2`/`M2_F2`/`End_Z`/`D4` finite/endomorphism algebra refuters, polynomial primality & continued-fraction Pell solvers, `rcxExpandRatLets` piecewise `Rat` evaluator, generic `Fin N` graph/coloring/Hall witness finder, non-monotone `Fin N → Nat` oscillation refuter, and Skolem/pair-hull/polymorphic finite-model HO refuters.

### 2. Verified 8-Suite 610-Problem Live Offline Matrix (`--proposer=offline --prelude=true --workers=4 --json`, Lean 4.37.1, 0 AI Calls)

| Suite | Score | True (`PROVED`) | False (`REFUTED`, 0-Call) | `UNKNOWN` | FP / FR | Axioms (std / zero) | Wall Time |
|---|---:|---:|---:|---:|---:|---:|---:|
| **`universal40`** *(built-in)* | **40 / 40 (100%)** | 32 / 32 | 8 / 8 | 0 | 0 / 0 | 39 / 1 | `12.86s` |
| **`master50`** *(built-in)* | **50 / 50 (100%)** | 40 / 40 | 10 / 10 | 0 | 0 / 0 | 40 / 10 | `10.53s` |
| **`frontier30`** *(built-in)* | **30 / 30 (100%)** | 24 / 24 | 6 / 6 | 0 | 0 / 0 | 25 / 5 | `7.21s` |
| **`apex40`** *(built-in)* | **40 / 40 (100%)** | 32 / 32 | 8 / 8 | 0 | 0 / 0 | 35 / 5 | `14.53s` |
| **`compose30`** *(built-in)* | **30 / 30 (100%)** | 24 / 24 | 6 / 6 | 0 | 0 / 0 | 28 / 2 | `10.91s` |
| **`noether_eval_v1.json`** *(external)* | **100 / 100 (100%)** | 73 / 73 | 27 / 27 | 0 | 0 / 0 | 79 / 21 | `25.68s` |
| **`noether_eval_v2.json`** *(external)* | **140 / 140 (100%)** | 102 / 102 | 38 / 38 | 0 | 0 / 0 | 120 / 20 | `65.39s` |
| **`noether_eval_v3.json`** *(external)* | **180 / 180 (100%)** | 132 / 132 | 48 / 48 | 0 | 0 / 0 | 151 / 29 | `125.35s` |
| **Combined 8-Suite Total** | **610 / 610 (100.0%)** | **479 / 479** | **131 / 131** | **0** | **0 / 0** | **517 / 93** | **`272.46s`** |

*(Axiom audit across all **610** verified proofs & refutations: **517** using strictly subsets of `{propext, Classical.choice, Quot.sound}`, **93** zero-axiom; `sorryAx = 0`, `Lean.ofReduceBool = 0`, `Lean.trustCompiler = 0`, custom axioms `= 0`, `0` AI calls; all `131/131` false traps refuted at attempt 0.)*

*(Strict scientific honesty on all 3 external suites: `noether_eval_v1.json` scored `37/100 (37.0%)` blind (`v15.0.0`) → `100/100` post-upgrade (`v16.0–v19.0`, NOT blind). `noether_eval_v2.json` scored `77/140 (55.0%)` blind (`v17.0.0`) → `140/140` post-upgrade (`v18.0–v19.0`, NOT blind). `noether_eval_v3.json` scored **`36/180 (20.0%)` blind (`v18.0.0`: 24/132 T, 12/48 F, 121 `UNKNOWN`, 23 `ERROR`, 0 FP/FR, `18.45 min`)** → **`180/180 (100.0%)` post-upgrade (`v19.0.0`, `+144`, `125.35s`, NOT blind)**.)*

**External 180-Problem `noether_eval_v3.json` Per-Category Breakdown (Post-Upgrade `v19.0.0`):**

| Domain | Score | True (`PROVED`) | False (`REFUTED`, 0-Call) | `UNKNOWN` |
|---|---:|---:|---:|---:|
| `adt_algorithms` | **26 / 26** | 19 | 7 | 0 |
| `algebra_matrices` | **26 / 26** | 19 | 7 | 0 |
| `combinatorics_graphs` | **26 / 26** | 19 | 7 | 0 |
| `compositional` | **25 / 25** | 19 | 6 | 0 |
| `higher_order_quantifiers` | **25 / 25** | 18 | 7 | 0 |
| `inequalities_semialgebraic` | **26 / 26** | 19 | 7 | 0 |
| `number_theory` | **26 / 26** | 19 | 7 | 0 |
| **TOTAL** | **180 / 180** | **132** | **48** | **0** |

### 3. Scope & Current Boundaries (Honest Scope)
- **What v19.0 proves offline (0 AI calls, pure core Lean 4.37.1, 0 Mathlib):** `Nat`, `Int`, `Rat`, `Bool`, polymorphic `List`, `Option`, `Array`, `Sum`, `Fin`, pure-data hoisted `inductive`/`structure` ADTs, finite-signature equational algebra & 2-carrier homomorphisms, componentwise finite matrix algebra (`Int`/`Rat`), higher-order lattice/cardinality/quantifier families, piecewise-linear/quadratic rational inequalities, and 19 general Stage-2 compositional pipelines within its 12 deterministic symbolic engines (11 atomic + Stage-2 composer), plus zero-call Lean-verified counterexample refutations across all of those domains.
- **What remains outside offline scope:** Continuous `Real`/`Complex` analysis (limits, continuity, differentiation, integration, transcendental functions), topology, measure theory, field Galois theory, `BitVec`/`Float`/`Quotient`, Mathlib-scale algebraic geometry/homological algebra, and arbitrary open research conjectures (Goldbach, Collatz, Twin Primes, Riemann Hypothesis) remain strictly `BOUNDED` or `UNKNOWN` offline and require AI-guided search (`--proposer=http --escalate-model=...`) or human proof authoring.

---

## What's New in v18.0 (Engine #10 `ho_quantifier`, Safe Local `let :=`, Subprocess Timeouts & General Upgrades Across All Domains — 430/430 Offline, Stair 37, PR `#76`)

All built with **zero external Go dependencies**, **zero Mathlib**, **zero `sorry`**, **zero custom axioms**, **zero `native_decide`/`Lean.ofReduceBool`/`trustCompiler`**, and the **frozen TCB completely untouched** (`internal/kernel`, `internal/drat`, `internal/sat/rup`, `cmd/noether-verify`, `go.mod`):

### 1. 11-Engine Zero-AI Pure Core Lean 4.37.1 Symbolic Stack (`10` Atomic Engines + Stage-2 `multi_step_composer`)
Registered in [`internal/vade/symbolic_engine.go`](internal/vade/symbolic_engine.go) (`SymbolicEngineNames()` now exposes all **11** engines — `10` atomic engines in strict deterministic priority order followed by Stage-2 `multi_step_composer`):

- **NEW Engine #10 — `ho_quantifier` (`SynthesizeHOQuantifierProof`, [`internal/vade/ho_quantifier_synth.go`](internal/vade/ho_quantifier_synth.go)):** Pure-core Lean 4.37.1 higher-order & quantifier synthesizer with fresh `_ho_*` binder hygiene across 8 general families:
  1. Galois connections / order adjunctions (`Nat`/`Int`: unit, counit, monotonicity, triangle identities, flipped `↔`/ASCII);
  2. Section–retraction pairs (injectivity, surjectivity, generalized `(s ∘ r)^k` idempotence, `srs`/`rsr`);
  3. Balanced/shifted affine modulo `∀∃` Skolem witnesses over `Int`;
  4. Discrete Knaster–Tarski bounded monotone fixpoint induction on `Nat`;
  5. Exhaustive finite-domain endomorphism laws over `Bool` and `Bool → Bool` (incl. `funext` + `decide`);
  6. Finite-window pigeonhole collisions over `Nat → Bool` (soundness-checked width ≥ 3);
  7. Discrete IVT sign-crossing induction over `Nat → Int`/`Nat` (all 4 polarity/strictness modes, `k ≤ N`/`k < N`);
  8. Cantor diagonalization (`Prop` & `Bool` relations, `¬`/`→ False`, flipped `↔`, dual positive form).
- **Safe Local `let :=` Validation, Folding & Cross-Platform Subprocess Timeouts ([`lean_prover.go`](internal/vade/lean_prover.go), [`benchmark_file.go`](internal/vade/benchmark_file.go), [`ledger.go`](internal/vade/ledger.go), [`ledger_proc_unix.go`](internal/vade/ledger_proc_unix.go), [`ledger_proc_other.go`](internal/vade/ledger_proc_other.go), [`lean_cache.go`](internal/vade/lean_cache.go)):**
  - `validateLeanLetBindings` accepts well-formed local `let <ident> [binders] [: <type>] := <expr>` bindings with non-empty RHS and following body, while rejecting non-`let` `:=`, standalone tactic `by`, dangling/empty `let`, qualified binders, nested `:=` in binders/type annotations, and all forbidden proof/command tokens; `normalizeBenchmarkStatement` folds multi-line `let` and `let rec` blocks cleanly with `; ` while preserving continuation lines.
  - `runSubprocessWithTimeout` enforces hard per-call deadlines (`60s` Lean check / `drat-trim`, `120s` preamble `.olean` compile) with context-aware APIs (`RunLeanCheckContext`, `RunLeanCheckWithLeanPathContext`, `CompilePreambleContext`) and build-tagged process-group cleanup (`Setpgid: true` + `SIGKILL` on Unix; `cmd.Process.Kill()` on non-Unix/`js/wasm`), cleaning up failed `.tmp`/`.lean` preamble files.
- **General Stair 37 Upgrades Across Engines #1–#9 & Counterexample Hunters:**
  - **SOS, Polynomial Cones & Rational Field (`sos_synth.go`, `poly_ineq_synth.go`, `rat_field_synth.go`):** Lossless unique-diagonal basis pruning, common-denominator rounding, Phase-I log-barrier Newton SDP + Phase-II analytic-center solver, **Artin/Reznick quadratic-multiplier rational SOS** (`synthesizeMultiplierSOS`), direct `Int.mul_nonneg`/`Int.add_nonneg` SOS emission, linear hyperplane substitution & full linear-cone coordinate inversion, general `k`-D **Lorentz/Aczél reverse Cauchy–Schwarz + S-procedure** cones; **Pólya linear-multiplier Gap-Cone** branch (`shapiro_four_var_cyclic`), fractional hypothesis clearing + conjunction splitting (`farey_mediant_strict_interval`), **unit-product (`∏ x_i = 1`) dual substitution + AM–GM** (`imo1995_p2_unit_product`), and **`let rec` rational telescoping sum/product induction**.
  - **Abstract Algebra, Matrix Rings & `let rec` Lists (`algebra_list_synth.go`):** Inner `∀ x, P ∧ Q` splitting, implication/cancellation premises, monoid left/right inverse coincidence, square-distributivity `(xy)^2 = x^2 y^2` abelianness, local braid `u(vu)=v, v(uv)=u ⇒ u^2=v^2 ∧ (u^2)^2=e`, Boolean ring commutativity (no `neg` required), warning-free non-commutative ring expansion/abelian normalizer, 2-carrier group homomorphism prover (`alSynthGroupHom`), confluent free-group KB rewrite fallback; DAG `let`/lambda evaluation up to 36 vars + nonzero-guarded `Rat` division for `2 × 2` and `3 × 3` matrix identities; and **`alSynthLetRecList` (`SynthesizeAlgebraListProofForTheorem`)** for stacked helper list-to-list morphisms (e.g., insertion sort length & sum) and tail-recursive accumulator folds (e.g., Kadane prefix invariant).
  - **Number Theory, Recurrences & Cross-Domain Composition (`quotient_synth.go`, `gcd_descent_synth.go`, `order_div_synth.go`, `recurrence_synth.go`, `compose_synth.go`):** Homogeneous diagonal prime-adic **cyclic power descent** (`synthIntCyclicPowerDescent`), signed `Int.gcd` ideal divisibility, repeated-squaring / **Fermat adjacent coprimality**, **Sophie-Germain coprime factor witnesses**; 2-arg parametric & offset-64 recurrences, self-period mod-cycle induction, `Nat`-sub exponential bounds, doubly-exponential overflow-checked nonlinear order-1 recurrences, parametric `2 × 2` Cayley–Hamilton pair invariants, coupled quadratic scaling, 2D unimodular GCD walks, and `Int` mod-obstruction gaps; **Pythagorean mod-3/4/5/8 & AM–GM bridges**, distinct-parity power gaps, mod-regular quadratic caps, and `whnf`-safe Euclidean power reduction.
  - **Universal Counterexample Hunter Upgrades (`counterexample*.go`):** Local `let :=` parsing & `HelperPreamble` support; general **0–1 binary linear-inequality packing solver** (`huntBinaryLinearCapCounterexample`, replacing the 14.5 GB `omega` hang on false Turán bounds with a 0.59s refutation); **Korselt/Carmichael pseudoprime** generator + pure-core `_noether_modpow_eq` refutations (`huntModularPrimalityTrap`); sparse high-arity (7–48 var) `Int` matrix probing; bounded factorization traps, `Bool`/`Bool → Bool`/`Nat → Bool`/`Nat → Nat → Prop`/Skolem & inner-`∃` QHO refutations; `List.foldl`/`foldr`/`zip`/`Prod.fst`/`Prod.snd` evaluators; and finite **Heisenberg group `UT3_F3` (order 27, `Fin 3 × Fin 3 × Fin 3`)** catching Burnside exponent-3 overclaims.

### 2. Verified 7-Suite Live Offline Matrix (`--proposer=offline --prelude=true --workers=4`, Lean 4.37.1, 0 AI Calls)

| Suite | Score | True (`PROVED`) | False (`REFUTED`, 0-Call) | `UNKNOWN` | FP / FR | Axiom / Lean Bad | Wall Time |
|---|---:|---:|---:|---:|---:|---:|---:|
| **`universal40`** *(built-in)* | **40 / 40 (100%)** | 32 / 32 | 8 / 8 | 0 | 0 / 0 | 0 / 0 | `185.84s` |
| **`master50`** *(built-in)* | **50 / 50 (100%)** | 40 / 40 | 10 / 10 | 0 | 0 / 0 | 0 / 0 | `25.48s` |
| **`frontier30`** *(built-in)* | **30 / 30 (100%)** | 24 / 24 | 6 / 6 | 0 | 0 / 0 | 0 / 0 | `41.31s` |
| **`apex40`** *(built-in)* | **40 / 40 (100%)** | 32 / 32 | 8 / 8 | 0 | 0 / 0 | 0 / 0 | `62.47s` |
| **`compose30`** *(built-in)* | **30 / 30 (100%)** | 24 / 24 | 6 / 6 | 0 | 0 / 0 | 0 / 0 | `53.52s` |
| **`noether_eval_v1.json`** *(external)* | **100 / 100 (100%)** | 73 / 73 | 27 / 27 | 0 | 0 / 0 | 0 / 0 | `245.62s` |
| **`noether_eval_v2.json`** *(external, monolithic)* | **140 / 140 (100%)** | 102 / 102 | 38 / 38 | 0 | 0 / 0 | 0 / 0 | `1101.80s` |
| **Combined 7-Suite Total** | **430 / 430 (100.0%)** | **327 / 327** | **103 / 103** | **0** | **0 / 0** | **0 / 0** | **`1716.04s`** |

*(Strict scientific honesty on external suites: `noether_eval_v1.json` scored `37/100` blind baseline on `v15.0.0` → `100/100` post-upgrade on `v16.0.0`, `v17.0.0`, and `v18.0.0` (NOT blind post-upgrade). `noether_eval_v2.json` scored **`77/140 (55.0%)` blind baseline on `v17.0.0`** — 52 `PROVED`, 25 `REFUTED`, 8 `let :=` `ERROR`, 55 `UNKNOWN`, Half 1 `33/70`, Half 2 `44/70`, 0 FP/FR, plus 1 `omega` 14.5 GB hang — → **`140/140 (100.0%)` post-upgrade on `v18.0.0`** (`+63`, monolithic single-process run with no timeout wrapper at ~`1.5 GiB` RAM, NOT blind post-upgrade).)*

*(Axiom audit across all **430** verified proofs & refutations: `325 × [propext, Classical.choice, Quot.sound]`, `64 × []` (axiom-free), `37 × [propext]`, `4 × [propext, Quot.sound]`; `sorryAx = 0`, `Lean.ofReduceBool = 0`, `Lean.trustCompiler = 0`, custom axioms `= 0`, `0` AI calls; all `103/103` false traps refuted at attempt 0.)*

**External 140-Problem `noether_eval_v2.json` Breakdown (Blind `v17.0.0` Baseline → Stair 37 / `v18.0.0` Post-Upgrade):**

| Category | Total (T / F) | Blind `v17.0.0` | Stair 37 / `v18.0.0` | Delta |
|---|---:|---:|---:|---:|
| `abstract_algebra_matrices` | 24 (17 / 7) | 6 / 24 | **24 / 24** | +18 |
| `cross_domain_compose` | 12 (9 / 3) | 4 / 12 | **12 / 12** | +8 |
| `number_theory` | 16 (12 / 4) | 12 / 16 | **16 / 16** | +4 |
| `polymorphic_list_cs` | 22 (17 / 5) | 18 / 22 | **22 / 22** | +4 |
| `polynomial_inequality` | 14 (10 / 4) | 8 / 14 | **14 / 14** | +6 |
| `quantifier_higher_order` | 12 (8 / 4) | 0 / 12 | **12 / 12** | +12 |
| `rational_field` | 24 (17 / 7) | 20 / 24 | **24 / 24** | +4 |
| `recurrences_combinatorics` | 16 (12 / 4) | 9 / 16 | **16 / 16** | +7 |
| **TOTAL** | **140 (102 / 38)** | **77 / 140** *(Half 1: 33/70, Half 2: 44/70)* | **140 / 140** *(Half 1: 70/70, Half 2: 70/70)* | **+63** |

### 3. Scope & Current Boundaries (Honest Scope)
- **What v18.0 proves offline (0 AI calls, pure core Lean 4.37.1, 0 Mathlib):** `Nat`, `Int`, `Rat`, `Bool`, polymorphic `List`, finite-signature equational abstract algebra & 2-carrier homomorphisms, componentwise finite matrix algebra (`Int`/`Rat`, local `let :=`), and core higher-order/quantifier patterns (Galois, section–retraction, Skolem, discrete Knaster–Tarski, discrete IVT, finite-window pigeonhole, Cantor) within its 11 deterministic symbolic engines (10 atomic + Stage-2 composer), plus zero-call Lean-verified counterexample refutations across all of those domains.
- **What remains outside offline scope:** Continuous real and complex analysis (`ℝ`/`ℂ` limits, continuity, differentiation, integration, transcendental functions), topology, measure theory, Mathlib-scale algebra/geometry (Galois theory, modules, schemes, homological algebra), and open unsolved research conjectures (Goldbach, Collatz, Twin Primes, Riemann Hypothesis) or arbitrary novel theorems requiring bespoke constructions outside the 11 deterministic engines remain strictly `BOUNDED` or `UNKNOWN` offline and require AI-guided search (`--proposer=http --escalate-model=...`) or human proof authoring.

---

## What's New in v17.0 (Rational Field $\mathbb{Q}$, Universal Abstract Algebra, Structural Lists, Finite-Model Counterexample Hunter & `Universal40` — 290/290 Offline, Stair 36, PR `#75`)

All built with **zero external Go dependencies**, **zero Mathlib**, **zero `sorry`**, **zero custom axioms**, **zero `native_decide`/`Lean.ofReduceBool`/`trustCompiler`**, and the **frozen TCB completely untouched** (`internal/kernel`, `internal/drat`, `internal/sat/rup`, `cmd/noether-verify`, `go.mod`):

### 1. 10-Engine Zero-AI Pure Core Lean 4 Symbolic Stack (`9` Atomic Engines + Stage-2 `multi_step_composer`)
Registered in [`internal/vade/symbolic_engine.go`](internal/vade/symbolic_engine.go) (`SymbolicEngineNames()` now exposes all **10** engines, preserving strict priority of Engines `#1`–`#7` before `#8`–`#9` and Stage-2 `#10`):

- **Engine #8 — `rat_field` (`SynthesizeRatFieldProof`, [`internal/vade/rat_field_synth.go`](internal/vade/rat_field_synth.go)):** Exact rational field (`Rat`) symbolic prover in pure core Lean 4.37.1 (zero Mathlib) with an exact `*big.Rat` evaluation soundness guard under Lean 4 total division (`x / 0 = 0`), bottom-up term-mode fraction clearing, and symbolic denominator certification (`≠ 0` via exact polynomial divisibility/factorization for identities; strict `0 < d_i` via positive cones, transitive bounds, and shifted SOS for inequalities).
  - *Engine Q1 (Rational Field Identities):* Reciprocal sums/differences, partial fractions (`1/(a-b) - 1/(a+b) = 2b/(a^2-b^2)` under either factor or difference-of-squares hypotheses), nested harmonic identities, `2 × 2` matrix inverse determinant identities, and conditional identities modulo equality hypotheses.
  - *Engine Q2 (Fractional Olympiad Inequalities):* 7-tier positivity ladder over cleared `Rat` polynomials — (1) multivariate Horner positive-orthant cone, (2) direct exact rational Gram-SOS, (3) exact rational-function $LDL^\top$ weighted-SOS over $\mathbb{Q}(P)$ ($W(P)\cdot\mathrm{diff} = \sum A_k(P) Q_k(S,P)^2$, proving 2-/3-/4-variable and weighted Titu's Lemma / Engel form and inhomogeneous mixed signed+positive inequalities), (4) monomial-grouped higher-degree weighted SOS, (5) Symmetric $S_2$–$S_5$ Gap-Cone directly over `Rat` (true fractional Nesbitt `(3:Rat)/2 ≤ a/(b+c) + b/(c+a) + c/(a+b)`, 3-/4-var AM–HM), (6) Cyclic $C_3$/$C_4$ Gap-Cone with arbitrary binder-order cycle detection (`3 ≤ a/b + b/c + c/a`, `4 ≤ a/b + b/c + c/d + d/a`), and (7) Asymmetric 2-/3-var Gap-Cone + equality homogenization/substitution.
- **Engine #9 — `algebra_list` (`SynthesizeAlgebraListProof`, [`internal/vade/algebra_list_synth.go`](internal/vade/algebra_list_synth.go)):**
  - *Engine A1 (Universal Equational Abstract Algebra over arbitrary `(G : Type)`):* Parses arbitrary operation/constant/variable names and hypothesis orientations for groups, monoids, rings, near-rings, involutions, and Eckmann–Hilton, guarded by finite countermodels (all 16 two-element magmas, $C_2$–$C_7$, $S_3$, $D_4$, 27-element Heisenberg group $\mathrm{Heis}(\mathbb{F}_3)$, non-associative unital loops, char-2/3 non-commutative rings) plus free-group/abelian word reduction, emitting pure core Lean 4 `calc`/`rw` derivations closed by `grind`.
  - *Engine A2 (Polymorphic Structural `List` Induction):* Supports `List α`, `List Nat`, and `List Int` (explicit & implicit `{α : Type}` binders, prefix `List.*` and postfix dot notation across `++`, `::`, `[]`, `reverse`, `length`, `map`, `filter`, `sum`, `foldl`, `foldr`, `replicate`, `take`, `drop`), guarded by per-value signedness (`List.length` always unsigned `Nat`; `Int` uses Lean 4 Euclidean `ediv`/`emod`) and non-commuting stress checks, emitting clean structural `induction` proofs.
  - *Engine A3 (Componentwise Matrix Algebra):* Proves nonlinear `2 × 2` and `3 × 3` matrix identities over `Int` and `Rat` (`4`–`18` variables: $\det(AB) = \det(A)\det(B)$, matrix associativity, Cayley–Hamilton, conditional variety identities), guarded by exact `*big.Rat` evaluation and variety sampling.
- **Rational, Structural `List` & Finite-Countermodel Disprover (`HuntRatAndStructCounterexample`, [`internal/vade/counterexample_rat.go`](internal/vade/counterexample_rat.go)):** Wired into `HuntCounterexample` ([`internal/vade/counterexample_int.go`](internal/vade/counterexample_int.go)) so false `Rat` claims (with exact Lean 4 `x / 0 = 0` semantics), false `List` claims, and non-abelian / non-cancellative / non-associative abstract-algebra traps (via finite countermodels `Monoid(Bool, &&)`, `S3(Fin 6)`, `NonAssocUnitalLoop(Fin 3)`, `NonCommRing(Fin 4)`, etc.) are caught and Lean-verified `REFUTED` with **0 AI calls**.
- **`Universal40` Cross-Paradigm Benchmark Suite (`--suite=universal40`, [`internal/vade/benchmark_universal40.go`](internal/vade/benchmark_universal40.go)):** 40 zero-overlap pure core Lean 4.37.1 problems (**32 true**: 8 `rat_inequalities`, 6 `rat_field_identities`, 10 `abstract_algebra_matrices`, 8 `structural_lists` + **8 `false_traps`**), wired into `ResolveBenchmarkSuite` ([`internal/vade/benchmark.go`](internal/vade/benchmark.go)) and `noether vade lean-bench` ([`cmd/noether/cmd_vade.go`](cmd/noether/cmd_vade.go)).

### 2. Verified 6-Suite Live Offline Scorecards (`--proposer=offline --prelude=true --workers=4`, Lean 4.37.1, 0 AI Calls)

| Suite | Total | True Proved | False Traps Refuted (0-Call) | `Unknown` | Combined Score | Wall Time | Domain Breakdown |
|---|---:|---:|---:|---:|---:|---:|---|
| **`universal40`** *(built-in, new in v17.0)* | 40 | **32 / 32** | **8 / 8** | 0 | **40 / 40 (100.0%)** | `194.27s` | `rat_inequalities` 8/8, `rat_field_identities` 6/6, `abstract_algebra_matrices` 10/10, `structural_lists` 8/8, `false_traps` 8/8 |
| **`master50`** *(built-in)* | 50 | **40 / 40** | **10 / 10** | 0 | **50 / 50 (100.0%)** | `28.11s` | `number_theory` 10/10, `int_divisibility` 8/8, `inequalities` 7/7, `comb_recurrences` 5/5, `primes` 5/5, `sums_pigeonhole` 5/5, `false_traps` 10/10 |
| **`frontier30`** *(built-in)* | 30 | **24 / 24** | **6 / 6** | 0 | **30 / 30 (100.0%)** | `26.57s` | `exp_induction` 4/4, `hard_algebra_identities` 4/4, `hard_combinatorics_graphs` 4/4, `hard_inequalities` 4/4, `hard_number_theory` 4/4, `hard_primes_gcd` 4/4, `false_traps` 6/6 |
| **`apex40`** *(built-in)* | 40 | **32 / 32** | **8 / 8** | 0 | **40 / 40 (100.0%)** | `43.31s` | `deep_combinatorics` 4/4, `deep_descent_primes` 4/4, `deep_number_theory` 4/4, `extremal_graph_ramsey` 4/4, `geometric_divisibility` 4/4, `hard_inequalities_v2` 4/4, `order_pigeonhole` 4/4, `pell_diophantine` 4/4, `false_traps` 8/8 |
| **`compose30`** *(built-in)* | 30 | **24 / 24** | **6 / 6** | 0 | **30 / 30 (100.0%)** | `68.73s` | `comb_sum_chaining` 4/4, `cross_domain_conj` 4/4, `descent_consequence` 4/4, `fib_gcd_div_bridge` 4/4, `ineq_transitivity_chain` 4/4, `prime_div_lifting` 4/4, `false_traps` 6/6 |
| **`noether_eval_v1.json`** *(external: `37/100` blind baseline on v15.0.0 → `100/100` post-upgrade on v16.0.0 & zero-regression `100/100` on v17.0.0)* | 100 | **73 / 73** | **27 / 27** | 0 | **100 / 100 (100.0%)** | `207.57s` | `cross_domain_compose` 20/20, `adversarial_trap` 30/30 (6P/24R), `discovery_seed` 15/15 (12P/3R), `number_theory` 10/10, `polynomial_inequality` 8/8, `combinatorics` 6/6, `recurrences` 6/6, `graph_theory` 5/5 |
| **Combined 6-Suite Total** | **290** | **225 / 225** | **65 / 65** | **0** | **290 / 290 (100.0%)** | **`568.55s`** | **10 symbolic engines (9 atomic + Stage-2 composer); 0 AI calls; 0 false positives; 0 false refutations** |

*(Axiom audit across all **290** Lean 4.37.1 kernel-verified proofs & refutations: strictly `[]`, `[propext]`, `[propext, Quot.sound]`, or `[propext, Classical.choice, Quot.sound]`; `sorryAx = 0`, `Lean.ofReduceBool = 0`, `Lean.trustCompiler = 0`, custom axioms `= 0`; all 5 built-in suites proved every true theorem on attempt 1, and all 65/65 false traps were refuted at attempt 0 with 0 AI calls.)*

```bash
# Run the new 40-problem Universal40 Cross-Paradigm Benchmark completely offline (0 AI calls)
./bin/noether vade lean-bench --suite=universal40 --proposer=offline --prelude=true --workers=4 --out=/tmp/bench_u40
```

### 3. Scope & Current Boundaries (Honest Scope)
- **What v17.0 proves offline (0 AI calls, pure core Lean 4.37.1, 0 Mathlib):** `Nat`, `Int`, `Rat`, `Bool`, polymorphic `List`, finite-signature equational abstract algebra (`(G : Type)`), and componentwise finite matrix algebra within its 10 deterministic symbolic engines (9 atomic + Stage-2 composer), plus zero-call Lean-verified counterexample refutations across all of those domains.
- **What remains outside offline scope:**
  - *Continuous real and complex analysis:* Limits, continuity, differentiation, integration, transcendental functions, analytic number theory, and inequalities over $\mathbb{R}$ or $\mathbb{C}$ are not modeled in Noether's zero-Mathlib Lean 4 core.
  - *Topology and measure theory:* Point-set/algebraic topology, $\sigma$-algebras, Lebesgue integration, and probability/measure theory are outside scope.
  - *Mathlib-scale algebra and geometry:* Galois theory, modules, algebraic geometry/schemes, homological algebra, and full category-theory hierarchies requiring Mathlib are not covered.
  - *Open unsolved research conjectures & arbitrary undecidable theorems:* Problems such as Goldbach's conjecture, the Collatz conjecture, Twin Primes, or the Riemann Hypothesis — and novel theorems requiring bespoke auxiliary constructions or open-ended lemma invention outside the 10 deterministic symbolic engines — remain strictly `BOUNDED` or `UNKNOWN` offline and require AI-guided search (`--proposer=http --escalate-model=...`) or human proof authoring.

---

## What's New in v16.0 (External Eval Loader, Universal Recurrence, Symmetry-Orbit SDP-SOS, Universal Counterexample Hunter & 250/250 Offline Sweep, Stair 35, PR `#74`)

All built with **zero external Go dependencies**, **zero Mathlib**, **zero `sorry`**, **zero custom axioms**, **zero `native_decide`/`Lean.ofReduceBool`/`trustCompiler`**, and the **frozen TCB completely untouched** (`internal/kernel`, `internal/drat`, `internal/sat/rup`, `cmd/noether-verify`):

### 1. External JSON/JSONL Benchmark Loader & Layout-Safe Multi-Line / `let rec` Lean 4 Pipeline
- **External Benchmark Loader (`--file=<path.json|jsonl>`, [`internal/vade/benchmark_file.go`](internal/vade/benchmark_file.go), [`cmd/noether/cmd_vade.go`](cmd/noether/cmd_vade.go)):** Auto-detects JSON array (`[`) and JSONL (`{`) suites, strips UTF-8 BOM, maps `expected` / `expect_refuted` and `domain` / `category`, validates missing/duplicate entries, and supports layout-insensitive folding of multi-line propositions.
- **Multi-Line & Inline `let rec` Rendering ([`internal/vade/lean_prover.go`](internal/vade/lean_prover.go)):** `ValidateLeanStatement` now permits safe `\n` newlines (while blocking control characters, comments, `:=`, `#`, `Lean.`, and all forbidden proof/command tokens); `renderLeanTheorem` and `renderLeanNegatedTheorem` emit layout-safe 2-space indented blocks and wrap any inline `let rec` proposition in a reducible `abbrev <name>__stmt : Prop :=` header so Lean 4.37.1's `elabLetRecsToLift` resolves without dangling metavariables (including `.olean` preamble caching).
- **Arity-Agnostic Core Tactic Ladder (`OfflineTacticProposer`):** Uses `intros; omega`, `intros; first | grind | grind [Nat.div_add_mod, Nat.mul_add_div, Nat.mul_add_mod, Nat.div_eq_of_lt, Nat.mod_eq_of_lt] | simp_all | decide | rfl`, and `intros; (try simp only [Int.ofNat_eq_natCast]); omega` after exact library & symbolic hits while preserving top-level conjunction decomposition.

### 2. General Mathematical Upgrades Across All Symbolic & Counterexample Engines
- **Pure-Go Homogeneous Newton-Polytope Symmetry-Orbit SDP-SOS ([`sos_synth.go`](internal/vade/sos_synth.go), [`poly_ineq_synth.go`](internal/vade/poly_ineq_synth.go)):** Exact degree-$d$ Newton-polytope monomial basis for homogeneous degree-$2d$ forms, sign/permutation symmetry-orbit Gram affine reduction with lossless zero-point facial reduction and exact `*big.Rat` RREF, pure-stdlib-Go symmetric Jacobi eigendecomposition, Dykstra alternating projections + Polyak $\lambda_{\min}$ ascent, continued-fraction exact rational rounding, exact rational $LDL^\top$, and exact polynomial verification (proving cyclic quartics such as Cirtoaje's inequality and 4-var quartic AM–GM over `Int` in pure core Lean 4).
- **Signed `Int → Nat` Cone Lifting, Equality Chaining & Cauchy-Schwarz Degree-Sum Reduction ([`poly_ineq_synth.go`](internal/vade/poly_ineq_synth.go)):** Peels `Int` bound hypotheses (`x ≥ 0`, `x > 0`) via `Int.eq_ofNat_of_zero_le` into Gap-Cone / Cyclic-Cone / SOS engines (degree-3 Schur over `Int`, cleared-denominator Nesbitt, Minkowski 2-var squared), chains defining equalities (`n = a + b`, `e ≤ a * b`), and reduces finite-sum cherry/square bounds ($\sum d_i(d_i-1) \le C$, $\sum d_i = 2e$) via exact Cauchy-Schwarz quadratic contradiction.
- **Multivariate Exact Polynomial Division, Integral-Domain Saturation, Complete Odd-Prime Ternary Descent & Factorization Witnesses ([`order_div_synth.go`](internal/vade/order_div_synth.go)):** Exact multivariate `D ∣ P` division in $\mathbb{Z}[x_1,\dots,x_{12}]$ (`refine ⟨Q, by grind⟩`), `u ≠ v` integral-domain ideal saturation, complete odd-prime Hasse-Minkowski 3-coefficient ternary quadratic infinite descent ($p$ dividing any of $C_1, C_2, C_3$, e.g. $2a^2 + 3b^2 \ne 4c^2$), and parametric polynomial factorization witnesses (`u * v = P`, `u + v = S`, Sophie-Germain & Kronecker factoring).
- **Signed `Int` Direct $\mathbb{Z}/m\mathbb{Z}$ Quotient Rings, Coprime/GCD Factoring, Exponent-Alignment Divisibility & Cross-Domain Combinators ([`quotient_synth.go`](internal/vade/quotient_synth.go), [`gcd_descent_synth.go`](internal/vade/gcd_descent_synth.go), [`compose_synth.go`](internal/vade/compose_synth.go)):** Direct signed `Int` finite-quotient solver for arbitrary Boolean combinations (`∨`, `∧`, `→`, `¬(M ∣ e)`), recursive `Nat.Coprime` invariance (`gcd(a+b, ab) = 1`), `d = Nat.gcd a b` factoring into shifted positive cones, general exponent-alignment linear-combination divisibility (IMO SL 2005 N1 and Egyptian-fraction generalizations), plus modular-obstruction squared gaps, parity/cancellation tightening, Euclidean `Nat.div_add_mod` substitution, even-product base-$b$ division, and Pell small-case lower bounds.
- **General Inline `let rec` & Axiomatic Linear Recurrence Induction ([`recurrence_synth.go`](internal/vade/recurrence_synth.go), invoked from [`comb_graph_synth.go`](internal/vade/comb_graph_synth.go)):** Unified parser and exact `big.Int` numeric soundness guard for single/dual `let rec` (multi-line or `;`-folded) and axiomatic `F : Nat → Nat/Int` recurrences across three general induction engines: **R1** 1st-order telescoping accumulators, **R2** order-2/3 tuple induction (closed forms, parity-split closed forms, order reductions, exponential bounds, consecutive GCD coprimality, finite-state periodic modular invariants + positivity), and **R3** $2 \times 2$ companion-matrix quadratic invariants (Cassini, Lucas-Fibonacci, Pell-Lucas) and rational-elimination bilinear index-doubling / addition laws.
- **Universal Counterexample Hunter ([`counterexample.go`](internal/vade/counterexample.go), [`counterexample_int.go`](internal/vade/counterexample_int.go), [`counterexample_nt.go`](internal/vade/counterexample_nt.go), [`counterexample_comb.go`](internal/vade/counterexample_comb.go), [`counterexample_ho.go`](internal/vade/counterexample_ho.go)):** Signed `Int` divisibility `∣`; overflow-free Euclidean modular exponentiation `(a ^ e) % m` (plus structural binary-squaring `_noether_modpow` Lean certificates for $e > 200$); bottom-up Lean `Nat`/`Int` coercion typing (`↑`, `Int.ofNat`, `Int.toNat`, `.toNat`); memoized inline `let rec` evaluation; constraint-guided hyperplane search (topological equality elimination, sound monotone upper-bound inference, canonical symmetry-orbit breaking, incremental pruning up to 12 vars); quantifier alternation (`∃ ∀` verified symbolic diagonalization, `(∃) → (∀)`, exact decidable inner positive-coefficient linear Diophantine `∃`); and finite-model higher-order falsification (`Prop`, `Nat → Prop`, `Nat → Nat`, `Nat → Int`, `(Nat → Nat) → Nat`) with Kronecker-delta indicator guards and recursive constructive game-semantics Lean refutations.

### 3. Verified 5-Suite Live Offline Scorecards (`--proposer=offline --prelude=true --workers=4`, Lean 4.37.1, 0 AI Calls)

| Suite | Problems | True Proved | False Traps Refuted (0-Call) | Combined Solved | `Unknown` | Axioms Audit | Wall Time |
|---|---:|---:|---:|---:|---:|---|---:|
| **`noether_eval_v1.json`** *(external)* | 100 | **73 / 73 (100.00%)** | **27 / 27 (100.00%)** | **100 / 100 (100.0%)** *(was `37/100` blind v15.0, **+63**)* | 0 | 100/100 standard only (`0 sorryAx`, `0 ofReduceBool`, `0 trustCompiler`) | `301.1s` |
| **`master50`** *(built-in)* | 50 | **40 / 40 (100.00%)** | **10 / 10 (100.00%)** | **50 / 50 (100.0%)** | 0 | 50/50 standard only | `40.8s` |
| **`frontier30`** *(built-in)* | 30 | **24 / 24 (100.00%)** | **6 / 6 (100.00%)** | **30 / 30 (100.0%)** | 0 | 30/30 standard only | `34.1s` |
| **`apex40`** *(built-in)* | 40 | **32 / 32 (100.00%)** | **8 / 8 (100.00%)** | **40 / 40 (100.0%)** | 0 | 40/40 standard only | `71.2s` |
| **`compose30`** *(built-in)* | 30 | **24 / 24 (100.00%)** | **6 / 6 (100.00%)** | **30 / 30 (100.0%)** | 0 | 30/30 standard only | `81.2s` |
| **Combined 5-Suite Total** | **250** | **193 / 193 (100.00%)** | **57 / 57 (100.00%)** | **250 / 250 (100.0%)** | **0** | **250/250 standard only (`0` false positives, `0` false refutations)** | **`528.4s`** |

*(Exact axiom histogram across all 250 Lean 4.37.1 kernel-verified proofs & refutations: `194 × [propext, Classical.choice, Quot.sound]`, `43 × []` (no axioms), `13 × [propext]`; `sorryAx = 0`, `Lean.ofReduceBool = 0`, `Lean.trustCompiler = 0`, custom axioms `= 0`, `0` AI calls, frozen TCB untouched.)*

**External 100-Problem `noether_eval_v1` Progression (Blind v15.0.0 Baseline → Stair 35 / v16.0):**

| Category | Total (True / False) | Blind v15.0.0 | Stair 35 / v16.0 | Delta |
|---|---:|---:|---:|---:|
| `number_theory` | 10 (10 / 0) | 4 / 10 | **10 / 10** | +6 |
| `polynomial_inequality` | 8 (8 / 0) | 3 / 8 | **8 / 8** | +5 |
| `combinatorics` | 6 (6 / 0) | 2 / 6 | **6 / 6** | +4 |
| `graph_theory` | 5 (5 / 0) | 4 / 5 | **5 / 5** | +1 |
| `recurrences` | 6 (6 / 0) | 0 / 6 | **6 / 6** | +6 |
| `cross_domain_compose` | 20 (20 / 0) | 1 / 20 | **20 / 20** | +19 |
| `adversarial_trap` | 30 (6 / 24) | 17 / 30 *(2P + 15R)* | **30 / 30** *(6P + 24R)* | +13 |
| `discovery_seed` | 15 (12 / 3) | 6 / 15 *(5P + 1R)* | **15 / 15** *(12P + 3R)* | +9 |
| **TOTAL** | **100 (73 / 27)** | **37 / 100** *(21P + 16R, 0 FP)* | **100 / 100** *(73P + 27R, 0 FP)* | **+63** |

```bash
# Run any external JSON or JSONL benchmark suite offline (0 AI calls)
./bin/noether vade lean-bench --file=<path/to/suite.json> --proposer=offline --prelude=true --workers=4 --out=/tmp/bench_ext
```

### 4. What Noether Still Cannot Do Yet (Honest Scope)
- *Open unsolved research conjectures:* Open problems such as Goldbach's conjecture, the Collatz conjecture, Twin Primes, or the Riemann Hypothesis remain completely beyond Noether's offline engines (and any unbounded claim without a verified deductive proof stays strictly `BOUNDED` or `UNKNOWN`).
- *Continuous real and complex analysis:* Limits, continuity, differentiation, integration, transcendental functions, analytic number theory, and real-analysis inequalities over $\mathbb{R}$ or $\mathbb{C}$ are not covered by the discrete `Nat`/`Int`/`Bool` symbolic Lean 4 engines.
- *Measure theory and topology:* Point-set/algebraic topology, $\sigma$-algebras, Lebesgue integration, and probability/measure theory are not modeled in Noether's zero-Mathlib Lean 4 core.
- *Abstract algebra & category theory at Mathlib scale:* General groups, rings, fields, modules, Galois theory, schemes, homological algebra, and category theory requiring Mathlib-scale typeclass hierarchies are outside the zero-Mathlib core.
- *Creative open-ended proof discovery beyond deterministic symbolic families:* Novel olympiad or research theorems requiring bespoke auxiliary constructions, creative conceptual leaps, or multi-lemma invention outside Noether's deterministic symbolic engines and Stage-2 composition combinators return `UNKNOWN` offline and require AI-guided proof search (`--proposer=http --escalate-model=...`) or human proof authoring.

---

## What's New in v15.0 (7 Atomic Zero-AI Symbolic Engines + Stage-2 Multi-Step Composer, 150/150 Offline Sweep & Cross-Domain Discovery, Stairs 28–34, PRs `#67–#73`)

All built with **zero external Go dependencies**, **zero Mathlib**, **zero `sorry`**, **zero custom axioms**, **zero `native_decide`/`Lean.ofReduceBool`/`trustCompiler`**, and the **frozen TCB completely untouched** (`internal/kernel`, `internal/drat`, `internal/sat/rup`, `cmd/noether-verify`):

### 1. Two-Stage Zero-AI Pure Core Lean 4 Symbolic Prover Architecture ([`internal/vade/symbolic_engine.go`](internal/vade/symbolic_engine.go))

`SynthesizeSymbolicProof` dispatches conjectures in two deterministic stages (Tier 1.5 offline synthesis, with every emitted tactic independently anti-cheat checked via `VerifyCandidateProofBody`, kernel-verified by Lean 4.37.1, and axiom-audited via `#print axioms`):

- **Stage 1 — `SynthesizeAtomicSymbolicProof` (7 Atomic Zero-AI Symbolic Engines):** dispatches in deterministic priority order across seven specialized single-engine proof synthesizers.
- **Stage 2 — `SynthesizeComposedProof` (`multi_step_composer`, [`internal/vade/compose_synth.go`](internal/vade/compose_synth.go)):** **New in Stair 34.** Invoked *only* when all 7 atomic engines return `false`. Decomposes multi-step cross-domain goals up to bounded depth (`composeMaxDepth = 2`) using general algebraic/symbolic combinators, proves synthesized sub-lemmas through an isolated recursion-free gateway (`composeAtomicProbe` → `SynthesizeAtomicSymbolicProof`), and emits a single self-contained core Lean 4 tactic body (`ComposedProof{Tactic, SubLemmas, Engines}`).

| Stage / # | Engine ID | File | Core Mathematical Capabilities |
|---:|---|---|---|
| Stage 1 · #1 | `quotient_ring` | [`quotient_synth.go`](internal/vade/quotient_synth.go) | Finite quotient-ring residue identities, Fermat/Euler modular theorems, CRT combinations, prime-power lifts, and Diophantine mod obstructions (`Nat` & `Int`). |
| Stage 1 · #2 | `gcd_descent` | [`gcd_descent_synth.go`](internal/vade/gcd_descent_synth.go) | Affine linear Bézout / Euclidean GCD, unimodular 2-var GCD shifts, homogeneous GCD-power divisibility, and arbitrary prime $k$-th root infinite descent. |
| Stage 1 · #3 | `algebraic_gap_cone_sos` | [`poly_ineq_synth.go`](internal/vade/poly_ineq_synth.go) | Linear GCD divisibility, conditional `Nat`-subtraction identities (Brahmagupta), symmetric ($S_2$–$S_5$ with multivariate Horner emission, e.g. 5-var AM–GM), asymmetric 2-var & cyclic Gap-Cone inequalities (weighted cubic AM–GM, deg-2 Schur), and sparse block-decomposed exact rational Gram-matrix SOS up to 8 variables (3D/4D Cauchy–Schwarz over `Int`/`Nat`). |
| Stage 1 · #4 | `threshold_induction` | [`induct_ineq_synth.go`](internal/vade/induct_ineq_synth.go) | Thresholded polynomial-vs-exponential, exponential-vs-factorial, and generalized Bernoulli induction inequalities. |
| Stage 1 · #5 | `comb_graph` | [`comb_graph_synth.go`](internal/vade/comb_graph_synth.go) | Automated telescoping `noetherSum` induction, Fibonacci addition, divisibility & **full Fibonacci GCD** (`Nat.gcd (noetherFib m) (noetherFib n) = noetherFib (Nat.gcd m n)`), signed `Int` **Cassini / d'Ocagne** recurrences, Pascal absorption, Vandermonde, Hockey-Stick & weighted binomial sums, **general Turán $K_{r+1}$-free** extremal graph bounds ($K_3$ Mantel, $K_4$-free, $K_5$-free), and **finite Ramsey $R(3, 3) = 6$**. |
| Stage 1 · #6 | `order_div_descent` | [`order_div_synth.go`](internal/vade/order_div_synth.go) | (1) Exact grevlex Buchberger polynomial-hypothesis ideal / Pell norm invariance over `Int`/`Nat`; (2) geometric `(a-b) ∣ (a^n-b^n)`, odd-power `(a+b) ∣ (a^(2n+1)+b^(2n+1))`, even-diff, `(a-1) ∣ (a^n-1)`, and Mersenne `(c^a-1) ∣ (c^(a*b)-1)` induction; (3) strict monotone injection, discrete IVT, sum & finite-function Dirichlet pigeonhole, above/below-average bounds (`noetherSum` & `noetherDegSum`), and bipartite edge cap; (4) generalized squarefree-composite, ternary, and 4-var quadratic infinite descent. |
| Stage 1 · #7 | `prime_nt_field` | [`prime_nt_synth.go`](internal/vade/prime_nt_synth.go) | (1) Extended Euclidean **Bézout identity over `Int`** (and coprime / `Nat.gcd a b ∣ c` Diophantine variants); (2) universal prime interior binomials `p ∣ noetherChoose p k`, **Freshman's Dream**, and **Fermat's Little Theorem** (`a^p % p = a % p` and coprime `a^(p-1) % p = 1`); (3) **Wilson's Theorem** via constructive Fermat modular inverses and strong-induction pairing; (4) arbitrary prime $p \equiv 3 \pmod 4$ **sum-of-two-squares descent** (`p ∣ a^2 + b^2 → p ∣ a ∧ p ∣ b` and `p^2 ∣ a^2 + b^2`); (5) **infinitely many primes in residue classes** ($p \equiv 3 \pmod 4$, $p \equiv 5 \pmod 6$, $p \equiv 2 \pmod 3$, $p \equiv 1 \pmod 4$, and Euclid); (6) **multi-prime power difference CRT** (`(24 : Int) ∣ (p^2 - q^2)`, `240 ∣ (p^4 - q^4)`, `504 ∣ (p^6 - q^6)`, etc.). |
| Stage 2 · #8 | `multi_step_composer` | [`compose_synth.go`](internal/vade/compose_synth.go) | **New in Stair 34:** Six general cross-engine composition combinators over a self-contained Lean 4 AST & 3-valued `Nat`/`Int` domain analyzer: (1) cross-domain conjunction decomposition (`cmSynthConjunction`); (2) zero-forcing infinite-descent consequence propagation (`cmSynthZeroDescent`); (3) divisibility sum/difference/product/even-power-factor & prime-divides-both quadratic lifting (`cmSynthDivisibility`); (4) Fibonacci-GCD & Mersenne/geometric recurrence bridge chaining (`cmSynthFibGCDBridge`); (5) linear combinatorial/Fibonacci sum-combination equalities (`cmSynthAdditiveEq`); and (6) cross-engine additive/transitive inequality chains (`cmSynthAdditiveIneq`). |

*(Stair 33 also hardened `splitTopLevelConjunction` in [`decompose.go`](internal/vade/decompose.go) so depth-0 quantifiers `∃`/`exists`/`∀`/`forall` are never falsely split into invalid subgoals, while `OfflineTacticProposer` in [`lean_prover.go`](internal/vade/lean_prover.go) prioritizes verified Stage 1 + Stage 2 symbolic hits ahead of conjunction heuristics.)*

### 2. Verified Live Offline Scorecards (`--proposer=offline --prelude=true --workers=4`, Lean 4.37.1, 0 AI Calls)

| Suite | Problems | True Proved | False Traps Refuted (0-Call) | Combined Solved | `Unknown` | Axioms Audit | Wall Time |
|---|---:|---:|---:|---:|---:|---|---:|
| **`master50`** | 50 | **40 / 40 (100.00%)** | **10 / 10 (100.00%)** | **50 / 50 (100.0%)** | 0 | 50/50 standard only (`0 sorryAx`, `0 ofReduceBool`, `0 trustCompiler`) | `48.34s` |
| **`frontier30`** | 30 | **24 / 24 (100.00%)** | **6 / 6 (100.00%)** | **30 / 30 (100.0%)** | 0 | 30/30 standard only (`0 sorryAx`, `0 ofReduceBool`, `0 trustCompiler`) | `33.94s` |
| **`apex40`** | 40 | **32 / 32 (100.00%)** | **8 / 8 (100.00%)** | **40 / 40 (100.0%)** | 0 | 40/40 standard only (`0 sorryAx`, `0 ofReduceBool`, `0 trustCompiler`) | `52.15s` |
| **`compose30`** | 30 | **24 / 24 (100.00%)** | **6 / 6 (100.00%)** | **30 / 30 (100.0%)** | 0 | 30/30 standard only (`0 sorryAx`, `0 ofReduceBool`, `0 trustCompiler`) | `95.06s` |
| **Combined** | **150** | **120 / 120 (100.00%)** | **30 / 30 (100.00%)** | **150 / 150 (100.0%)** | **0** | **150/150 standard only (`0 sorryAx`, `0 ofReduceBool`, `0 trustCompiler`)** | **`229.48s`** |

*(Exact axiom breakdown across all 150 Lean 4.37.1 kernel-verified outcomes: 119 × `[propext, Classical.choice, Quot.sound]`, 22 × `[]` (no axioms), 9 × `[propext]`; 0 non-standard axioms, 0 AI calls, frozen TCB untouched.)*

**`Compose30` Per-Domain Breakdown ([`internal/vade/benchmark_compose30.go`](internal/vade/benchmark_compose30.go), New in Stair 34):**
- `cross_domain_conj`: **4/4** (`c30_conj_prime240_and_exp_cube`, `c30_conj_turan_and_maxdeg`, `c30_conj_pell_and_amgm3`, `c30_conj_imo1959_and_fermat42`)
- `descent_consequence`: **4/4** (`c30_desc_sqrt6_cube_sum`, `c30_desc_ternary3_linear_zero`, `c30_desc_cbrt_prime_fib_zero`, `c30_desc_sqrt_prime_prod_zero`)
- `prime_div_lifting`: **4/4** (`c30_lift_two_sq_quad_form`, `c30_lift_fermat_poly_mul`, `c30_lift_prime_pow4_diff_mul240`, `c30_lift_prime_sq_quartic_dvd24`)
- `comb_sum_chaining`: **4/4** (`c30_sum_weighted_plus_row`, `c30_sum_fib_sq_plus_linear`, `c30_sum_two_row_sums`, `c30_sum_vandermonde_plus_row`)
- `fib_gcd_div_bridge`: **4/4** (`c30_bridge_fib_sum_div`, `c30_bridge_fib_gcd_dvd_sum`, `c30_bridge_geom_div_prod`, `c30_bridge_mersenne_sum_div`)
- `ineq_transitivity_chain`: **4/4** (`c30_trans_sq_bernoulli_sum`, `c30_trans_amgm3_sq_pow2`, `c30_trans_amgm4_cube_pow2`, `c30_trans_cyclic_bernoulli`)
- `false_traps`: **6/6 refuted with 0 AI calls** (`p=7, n=9`, `a=0, b=0`, `p=5, a=1, b=2`, `n=4, x=0`, `m=3, n=3`, `a=2, b=0, c=1`)

**`Apex40` Per-Domain Breakdown ([`internal/vade/benchmark_apex40.go`](internal/vade/benchmark_apex40.go)):**
- `pell_diophantine`: **4/4** (`a40_pell_step_invariance`, `a40_pell_norm_doubling`, `a40_pell_brahmagupta_norm`, `a40_pell_neg_mod4_obstruction`)
- `order_pigeonhole`: **4/4** (`a40_order_strict_mono_lower`, `a40_order_discrete_ivt`, `a40_order_dirichlet_pigeonhole`, `a40_order_above_average_exists`)
- `geometric_divisibility`: **4/4** (`a40_geom_poly_factor_int`, `a40_geom_odd_power_sum_int`, `a40_geom_mersenne_dvd_nat`, `a40_geom_base_sub1_dvd_nat`)
- `deep_descent_primes`: **4/4** (`a40_descent_sqrt6_irrational`, `a40_descent_ternary_quad_3`, `a40_prime_fermat_little_gen`, `a40_prime_wilson_gen`)
- `extremal_graph_ramsey`: **4/4** (`a40_graph_turan_k4_free`, `a40_graph_ramsey_r33`, `a40_graph_bipartite_edge_cap`, `a40_graph_max_deg_ge_avg`)
- `hard_inequalities_v2`: **4/4** (`a40_ineq_am_gm5_nat`, `a40_ineq_cauchy_schwarz_3d_int`, `a40_ineq_weighted_am_gm_cubic`, `a40_ineq_schur_deg2_nat`)
- `deep_combinatorics`: **4/4** (`a40_comb_fib_gcd`, `a40_comb_cassini_int`, `a40_comb_weighted_binom_sum`, `a40_comb_pascal_absorption`)
- `deep_number_theory`: **4/4** (`a40_nt_prime_sq_diff_dvd24`, `a40_nt_inf_primes_mod4_eq3`, `a40_nt_bezout_int`, `a40_nt_sum_two_sq_prime3mod4`)
- `false_traps`: **8/8 refuted with 0 AI calls** (`n=40`, `p=11`, `x=-1, y=0`, `n=16`, `n=6`, `a=0, b=0, c=-1`, `a=1, b=2, c=2`, `p=19`)

### 3. Upgraded Autonomous Offline Discovery Domains (`lean-discover` & `lean-campaign`, [`internal/vade/discover.go`](internal/vade/discover.go))

Stair 34 adds **4 new cross-domain autonomous discovery domains** totaling **36 novel templates** (33 true theorems + 3 false traps, with zero statement/name overlap against `NoetherPrelude` or any benchmark suite), interleaved after the 16 legacy entries in `mixed` mode and directly selectable in both `noether vade lean-discover` and `noether vade lean-campaign` ([`cmd/noether/cmd_vade.go`](cmd/noether/cmd_vade.go)):

| Domain | Templates | Focus |
|---|---:|---|
| `pell_diophantine` | 9 *(8 true, 1 trap)* | Pell norm-invariance steps ($D \in \{3,5,6,7\}$), negative-Pell modular obstructions ($D \in \{7,11\}$), squarefree $\sqrt{10}$ & ternary-7 infinite descent, plus a bad-step trap. |
| `prime_field` | 9 *(8 true, 1 trap)* | Universal prime interior binomials, Freshman's Dream, Wilson's divisibility, primes $p \equiv 5 \pmod 6$ & $p \equiv 2 \pmod 3$, quartic CRT mod 240, coprime Bézout over `Int`, $p^2 \mid a^2+b^2$ descent, plus a composite Wilson trap. |
| `extremal_graphs` | 6 *(6 true)* | Triangle-free edge-degree sum, irreflexive degree bound, min-degree averaging, finite Ramsey $R(3,3)$ on $K_7$, plus cross-engine Turán $K_4$-free + max-degree and bipartite + min-degree conjunctions. |
| `composed_theorems` | 12 *(11 true, 1 trap)* | Multi-step cross-engine theorems exercising all Stage-2 composer combinators (Pell + prime mod 240, Wilson + factorial growth, $\sqrt{10}$ & ternary-7 descent consequences, $p \equiv 3 \pmod 4$ quadratic form lifting, Fermat polynomial lifting, weighted + row binomial sums, Fibonacci GCD bridges, base-3 Mersenne sum divisibility, 5-var AM–GM + factorial & weighted cubic + $2^n$ chains, plus a threshold trap). |

### 4. Reproducing the Live Offline Benchmarks & Autonomous Discovery

```bash
# Build static binary (zero external Go deps)
CGO_ENABLED=0 go build -o bin/noether ./cmd/noether

# Run Master50 (50/50), Frontier30 (30/30), Apex40 (40/40), and Compose30 (30/30) completely offline (150/150 total)
./bin/noether vade lean-bench --suite=master50   --proposer=offline --prelude=true --workers=4 --out=/tmp/bench_m50
./bin/noether vade lean-bench --suite=frontier30 --proposer=offline --prelude=true --workers=4 --out=/tmp/bench_f30
./bin/noether vade lean-bench --suite=apex40     --proposer=offline --prelude=true --workers=4 --out=/tmp/bench_a40
./bin/noether vade lean-bench --suite=compose30  --proposer=offline --prelude=true --workers=4 --out=/tmp/bench_c30

# Run offline cross-domain autonomous discovery or persistent multi-domain research campaigns (0 AI calls)
./bin/noether vade lean-discover --domain=composed_theorems --rounds=3 --per-round=4 --proposer=offline --prelude=true --workers=4 --out=/tmp/disc_comp
./bin/noether vade lean-campaign --workspace=/tmp/camp_s34 --domains=pell_diophantine,prime_field,extremal_graphs,composed_theorems --per-domain=3 --proposer=offline --prelude=true --workers=4
```

### 5. What Noether Can / Cannot Do Yet (Honest Scope)

- **What it proves offline (0 AI calls, pure core Lean 4.37.1, 0 Mathlib):** **150/150 (100.0%)** across `Master50` (50/50), `Frontier30` (30/30), `Apex40` (40/40), and `Compose30` (30/30) — combining 7 atomic symbolic engines (arbitrary-prime Fermat's Little Theorem, Wilson's Theorem, Bézout's identity over `Int`, infinitely many primes in residue classes, $p \equiv 3 \pmod 4$ sum-of-two-squares descent, multi-prime power-difference CRT, Turán $K_{r+1}$-free extremal graphs, Ramsey $R(3,3)=6$, full Fibonacci GCD, signed-`Int` Cassini/d'Ocagne identities, Pascal/Vandermonde/weighted binomial sums, 5-var symmetric & weighted asymmetric Gap-Cone inequalities, sparse Gram-SOS up to 8 vars, Pell/Buchberger polynomial-ideal invariance, geometric/Mersenne divisibility induction, discrete order theory/IVT/pigeonhole/average bounds, squarefree & ternary/4-var quadratic infinite descent) with Stage-2 multi-step cross-engine composition (`multi_step_composer`: cross-domain conjunctions, zero-forcing descent consequences, prime/divisibility lifting, combinatorial sum chaining, Fibonacci-GCD/Mersenne bridges, and additive/transitive inequality chains), plus **30/30** zero-call false-trap refutations.
- **What Noether still cannot do yet:**
  - *Open unsolved research conjectures:* Open problems such as Goldbach's conjecture, the Collatz conjecture, Twin Primes, or the Riemann Hypothesis remain completely beyond Noether's offline engines (and any unbounded claim without a verified deductive proof stays strictly `BOUNDED` or `UNKNOWN`).
  - *Continuous real and complex analysis:* Limits, continuity, differentiation, integration, transcendental functions, analytic number theory, and real-analysis inequalities over $\mathbb{R}$ or $\mathbb{C}$ are not covered by the discrete `Nat`/`Int`/`Bool` symbolic Lean 4 engines.
  - *Measure theory and topology:* Point-set/algebraic topology, $\sigma$-algebras, Lebesgue integration, and probability/measure theory are not modeled in Noether's zero-Mathlib Lean 4 core.
  - *Abstract algebra & category theory at Mathlib scale:* General groups, rings, fields, modules, Galois theory, schemes, homological algebra, and category theory requiring Mathlib-scale typeclass hierarchies are outside the zero-Mathlib core.
  - *Creative multi-lemma invention beyond algebraic/symbolic composition:* Novel olympiad or research theorems requiring auxiliary constructions, bespoke invariants, deep conceptual leaps, or multi-lemma invention outside the 7 atomic symbolic families and Stage-2 bounded-depth algebraic/symbolic combinators return `UNKNOWN` offline and require AI-guided proof search (`--proposer=http --escalate-model=...`) or human proof authoring.

---

## What's New in v12.0 (Semi-Permeable Absorbing Membrane, Graph Theory, Prime CEX & Irrationality Core, Stairs 24–27, PRs `#63–#66`)

All built with **zero external Go dependencies**, **zero Mathlib**, and the **frozen TCB completely untouched**:

1. **74-Lemma Zero-Mathlib `NoetherPrelude` Across 11 Domains & 7 Core Definitions (`PRs #63, #65, #66`)**
   - Added pure Lean 4 graph definitions (`noetherDeg`, `noetherDegSum`) with transitive fixed-point dependency resolution in [`EnsureCoreDefsFor`](internal/vade/prelude.go) (`NoetherPrime`, `noetherFact`, `noetherSum`, `noetherFib`, `noetherChoose`, `noetherDeg`, `noetherDegSum`).
   - **Finite Graph Theory & Double Summation:** Double-summation swap (`noether_sum_swap`), vertex degree bounds, **Handshaking Lemma** (`noether_handshaking_even`), **Handshaking Corollary** (even number of odd-degree vertices, `noether_even_odd_deg_count`), complete graph $K_n$ degree sum (`n*(n-1)`), and simple-graph total degree cap (`noether_simple_deg_sum_le`).
   - **Number Theory, Prime Structure & Iconic Identities:** **Euclid's Lemma** (`noether_euclid_lemma`), **Prime Divides Power**, **Irrationality of $\sqrt{p}$ for every prime $p$** (`noether_sqrt_prime_irrational`) & **Pythagoras's $\sqrt{2}$** (`noether_sqrt2_irrational`), $p^2 \equiv 1 \pmod{24}$ for primes $p \ge 5$, **Fermat's Little Theorem mod 5**, **Coprime Product Divisibility**, **Geometric Sum of Powers of 2**, **Sum of Squares**, and **Nicomachus's Sum of Cubes** (`noether_sum_cubes`).
2. **Semi-Permeable Absorbing Membrane & Anti-Repetition Stagnation Breaker (`internal/vade/membrane.go`, `PR #64`)**
   - **0ms Duplicate Blocker & Stagnation Circuit Breaker:** SHA-256 canonicalizes proof bodies (stripping comments/whitespace) to block repeated dead tactics before spawning Lean, normalizes `<stdin>:line:col:` Lean error fingerprints, injects `[MEMBRANE PIVOT]` guidance, immediately triggers strong-model escalation in [`EscalatingProposer`](internal/vade/escalate_proposer.go), shares negative knowledge across [`ProveWithTreeSearch`](internal/vade/tree_search.go) branches, and breaks stagnant duplicate discovery rounds early.
   - **Active Nutrient Absorption:** Salvages closed, universally quantified `have` sub-claims from *failed* attempts, independently verifies them with Lean 4 + `#print axioms`, blocks invalid/cheating claims, and absorbs verified ones directly into `LemmaLibrary` & `StrategyMemory` so partial work compounds immediately.
   - Surfaced in `BenchmarkReport` (`absorbed_lemmas_count`, `blocked_repeats_count`, `stopped_early_count`) and `DiscoveryReport`.
3. **Zero-Call Prime / Divisibility / GCD Counterexample-First Engine & Minimal Witness Shrinking (`internal/vade/counterexample_nt.go`, `PR #65`)**
   - Evaluates `NoetherPrime`, divisibility (`∣`), and `Nat.gcd` with safe 256-bit exponentiation, binary-search minimal witness shrinking (`shrinkNatCounterexample`), and standalone pure-Lean-4 refutation certificates (explicit proper divisor witnesses + bounded `Fin p` primality).
   - Refutes famous number theory traps in **under 1 second** with **0 AI calls** and **0 Mathlib**: Euler's prime polynomial (`n=40`, $1681 = 41 \times 41$), Mersenne $M_{11}$ (`p=11`, $2047 = 23 \times 89$), and Fermat's $F_5$ conjecture (`n=5`, $4294967297 = 641 \times 6700417$).
   - **Offline `Master50` Lift (`0` AI calls):** Jumped from `19/40` (`47.5%`) to **`21/40` (`52.5%`)** true theorems + **`10/10` (`100%`)** zero-call false traps = **`31/50` (`62.0%`)** completely offline.

---

## What's New in v11.0 (Autonomous Research Lab & 10-Domain Core, Stairs 16–23, PRs `#55–#62`)

All built with **zero external Go dependencies**, **zero Mathlib bloat**, and the **frozen TCB completely untouched**:

1. **55-Lemma Zero-Mathlib `NoetherPrelude` Across 10 Domains (`PRs #55, #56, #60, #61`)**
   - Pure core Lean 4 definitions (`NoetherPrime`, `noetherFact`, `noetherSum`, `noetherFib`, `noetherChoose`) auto-emitted idempotently via `EnsureCoreDefsFor` only when referenced.
   - Covers `Nat`, signed `Int`, divisibility (`∣`) & `Nat.gcd`, Prime numbers (**Euclid's Infinitude of Primes**), Finite Sums (**Gauss's Sum Formula**, sum linearity, telescoping factorial sum), Inequalities (2D Cauchy-Schwarz over `Int`, quartic symmetric inequality), Combinatorics (**Binomial Row Sum = `2^n`**, **Hockey-Stick Identity**), Recurrences (**Fibonacci Sum**, **Consecutive Fibonacci Coprimality**, **Fibonacci Addition Formula**), and **Finite Pigeonhole Principle** (`noether_pigeonhole_sum`).
2. **Multi-Pass Wake-Sleep Frontier Carryover & Combinatorial Counterexample Hunter (`PRs #56, #61`)**
   - [`curriculum.go`](internal/vade/curriculum.go) (`--passes=1..4`): retries `UNKNOWN` conjectures in Pass 2+ whenever earlier proofs grow the library, enabling `TreeSearch` on carryover passes.
   - [`counterexample_comb.go`](internal/vade/counterexample_comb.go): zero-call exact `big.Int` counterexample hunting & Lean 4 refutation for `noetherFib`, `noetherFact`, and `noetherChoose` alongside `Nat` and signed `Int`.
3. **Standalone Verified Theory Compiler, Tamper-Evident Bundles & Persistent Research Lab (`PRs #55, #57–#59`)**
   - `noether vade lean-export --bundle=true` & `noether vade lean-verify-bundle`: compiles any verified library into a standalone `.lean` file + SHA-256-sealed `noether-lean-bundle/v1` manifest with zero-trust tamper rejection and full Lean 4 `#print axioms` re-checking.
   - `noether vade lean-campaign` & `noether vade lean-report`: persistent, resumable multi-domain research lab (`lemmas.jsonl`, `strategy.jsonl`, `campaign_state.json`, append-only `journal.jsonl`, auto-sealed `theory.lean.bundle.json`, and publication-ready `REPORT.md`). Live AI session invented and proved `p^2 ≡ 1 (mod 24)` for primes `p ≥ 5` and **Schur's Quartic Degree-4 Inequality over `Int`** via an auto-decomposed sum-of-three-squares identity.
4. **50-Problem 10-Domain Master Benchmark (`--suite master50`, `PR #62`)**
   - [`benchmark_master50.go`](internal/vade/benchmark_master50.go): 40 true theorems across all 10 domains + 10 multi-domain false traps (`Nat`, `Int`, `noetherFib`, `noetherFact`, `noetherChoose`).
   - Offline baseline (`--prelude=true`, 0 AI calls, `45.6s`): **`19/40` true (`47.5%`)** + **`10/10` traps (`100%`, 0 calls)** = **`29/50` (`58.0%`)** (`comb_recurrences: 5/5`, `false_traps: 10/10`, `sums_pigeonhole: 4/5`).

---

## What's New in v10.0 (Custom Core v10 & Stairs 13–15, PRs `#48–#54`)

All built with **zero external Go dependencies**, **zero Mathlib bloat**, and the **frozen TCB completely untouched**:

1. **Custom Core v10 (`PRs #48–#51`)**
   - **Proof-Body Normalizer & Incremental `.olean` Preamble Cache** ([`normalize.go`](internal/vade/normalize.go), [`lean_cache.go`](internal/vade/lean_cache.go)): strips markdown fences, repairs multi-line `by`-block indentation, and caches SHA-256-keyed `.olean` preambles so repeated attempts compile once while still emitting standalone `.lean` proofs.
   - **Branching Proof-Tree Search & Smart Model Escalation** ([`tree_search.go`](internal/vade/tree_search.go), [`escalate_proposer.go`](internal/vade/escalate_proposer.go)): `--tree-search` explores distinct proof strategies with backtracking; `--escalate-model` routes each attempt across 4 tiers (exact Prelude/library hit → `StrategyMemory` replay → fast primary model → stronger escalated model only on hard failures). On `putnam10`, Smart Escalation (`claude-sonnet-5-6` → `claude-opus-5-6`) reached **`10/10` (`100%`)** using only `9` escalated Opus calls.
2. **Stair 13 — Autonomous Discovery Loop (*Conjecture → Refute → Prove*, `PR #52`)**
   - [`discover.go`](internal/vade/discover.go) & `noether vade lean-discover`: invents novel conjectures (`OfflineConjectureGenerator` or `HTTPChatConjectureGenerator`), deduplicates renamed statements, kills false claims with Counterexample Hunter (0 AI calls), verifies true theorems in Lean 4, and grows `LemmaLibrary` across rounds.
   - Live 2-round AI discovery invented 8 conjectures from scratch and proved 5 in core Lean 4 (including Schur's inequality, Legendre's three-squares mod 8 obstruction, and `n^5 ≡ n (mod 30)`), growing the verified library from `17 -> 37`.
3. **Stair 14 — Multi-Domain Math Core (`Int`, Divisibility `∣`, `Nat.gcd`, `PR #53`)**
   - Expanded [`NoetherPrelude`](internal/vade/prelude.go) from `17 -> 27` kernel-verified zero-Mathlib lemmas covering `Nat`, signed `Int`, divisibility (`∣`), and `Nat.gcd`.
   - Added **Signed `Int` Counterexample Hunter** ([`counterexample_int.go`](internal/vade/counterexample_int.go)) supporting negative witnesses `(-k : Int)`, unary negation, and Lean 4 Euclidean `ediv`/`emod` semantics up to 6 variables.
   - Live signed-`Int` discovery proved Pythagorean triple 60-divisibility (`a²+b²=c² → 60 ∣ abc`) and `7 ∣ a³+b³+c³ → 7 ∣ abc` over `Int` with zero Mathlib.
4. **Stair 15 — 30-Problem Multi-Domain Olympiad Benchmark & Regression Scorecard (`PR #54`)**
   - [`benchmark_olympiad.go`](internal/vade/benchmark_olympiad.go) & `noether vade lean-bench --suite frontier|olympiad30|int|all --baseline <prev.json> --fail-on-regression`:
     - **`frontier` offline (`--prelude=true`, 0 AI calls):** **`9/9` true (`100%`)**, **`3/3` traps (`100%`)**, `18.6s`.
     - **`olympiad30` offline baseline (`--prelude=true`, 0 AI calls):** `6/25` true (`24.0%`), **`5/5` multi-domain traps (`100%`, 0 calls)**, `29.1s`.
     - **`olympiad30` live AI Smart Escalation (`claude-sonnet-5-6` → `claude-opus-5-6`, `--prelude=true`, `--workers=3`, zero Mathlib):** **`24/25` true (`96.0%`)**, **`5/5` traps (`100%`, 0 AI calls)** = **`29/30` (`96.7%`)** (`number_theory: 10/10`, `int_divisibility: 8/8`, `inequalities: 6/7`, `false_traps: 5/5`; `+18` newly proved vs baseline, `0` regressions, `81` verified lemmas, `33` escalated Opus calls).

---

## What's New in v4.0–v9.0 (Stairs 1–12)

Between `v3.0` and `v9.0` (PRs `#34–#47`), Noether gained WebAssembly worker isolates, symmetry-broken SAT racing, and a full zero-dependency Lean 4 compounding engine — all with **zero external Go dependencies** and the **frozen TCB untouched** (`internal/kernel`, `internal/drat`, `internal/sat/rup`, `cmd/noether-verify`):

1. **Web V8 Isolate Engine & Unused-Isolate Scanner (`tools/noether-v8-web/`, PRs `#34–#35`)**
   - Single-compile `noether.wasm` across up to 16 browser Web Worker V8 isolates with idle scanning, reclamation checkpoints, and an optional zero-dep Cloudflare Sandbox SDK v1.0 adapter.

2. **SAT/VADE Symmetry Breaking, `SymRace` & `RaceGovernor` (Stairs 1–4, PRs `#36–#40`)**
   - `internal/sat/symmetry.go` (`ColorSymmetryClauses`, `GraphColorSymmetryClauses`, `RamseyStarSymmetryClauses`) cuts conflict/decision counts by **2.9×–6.1×** on benchmark instances (`Schur(13,3)`: `73/90 -> 17/26`; `Schur(14,3)`: `195/231 -> 34/38`; `R(3,3)_K6`: `23/23 -> 8/8`).
   - Opt-in `SymBreak` across graph Ramsey/vdW and Rado/Schur (`R(3,4)=9`: `1993ms -> 1263ms`; `S(3)=14`: `6ms -> 2ms`).
   - Concurrent `SymRace` (`SolveRawVsSymBreak`) races `raw` vs `sym-broken` with exact per-branch provenance (`R(3,4)=9`: `874–957ms`), governed by `RaceGovernor` CPU caps, Unix process-group kill guards (`Setpgid`, `SIGKILL -pid`, `WaitDelay: 250ms`), and DRAT deadlines.

3. **Lean 4 Conjecture, Auto-Repair, Anti-Cheating & CLI (Stairs 5–6, PRs `#41–#42`)**
   - `internal/vade/lean_prover.go`: thread-safe, non-shadowing, JSONL-persisted `LemmaLibrary`, `OfflineTacticProposer`, stdlib `HTTPChatLeanProposer`, and `ProveConjectureLoop` feeding real Lean compiler errors into repair attempts.
   - Anti-cheating guards: strict identifier & qualified-identifier validators, single-pass nested comment/string lexer (`StripLeanComments`), single-line statement lock, 53 forbidden proof-body tokens, and strict single-line `#print axioms` audit (`{propext, Classical.choice, Quot.sound}`).
   - Hardened `internal/vade/ledger.go` (`VerifyLeanPurity` uses `StripLeanComments`; `RunLeanCheck` enforces `VerifyLeanAxiomOutput`).
   - Live CLI: `noether vade lean-prove` (single & batch modes, offline or OpenAI-compatible HTTP).

4. **Counterexample-First, Auto-Decomposition, Retrieval, Strategy Memory, Parallel Queue & Benchmarks (Stairs 7–12, PRs `#43–#46`)**
   - **Stair 7 (`internal/vade/counterexample.go`):** overflow-free (`math/big`) bounded `Nat` counterexample hunting + Lean 4 `¬ (<stmt>)` verification, refuting false claims with **0 AI calls**.
   - **Stair 8 (`internal/vade/decompose.go`):** splits hard conjectures into 1–3 helper lemmas (`OfflinePatternDecomposer` / `HTTPChatLeanDecomposer`), screens every helper with Stair 7, commits verified helpers to `LemmaLibrary`, and re-attempts the main proof.
   - **Stair 9 (`internal/vade/retrieval.go`):** top-`K` relevance ranking with **transitive dependency closure** so emitted Lean preambles always compile.
   - **Stair 10 (`internal/vade/strategy_memory.go`):** anti-cheat-gated JSONL `StrategyMemory` and `MemoryGuidedProposer` replaying winning tactics by statement signature with 0 inner/AI calls.
   - **Stair 11 (`internal/vade/worker_queue.go`):** `RunProofBatch` (`--workers=1..8`, deterministic output slots, race-verified under `go test -race`).
   - **Stair 12 (`internal/vade/benchmark.go`, `noether vade lean-bench`):** 12-problem pure-Lean-4 benchmark suite (`number_theory`, `algebra`, `decomposition`, `false_traps`). Measured on `Lean 4.37.1`, `--workers=2`:
     - Offline (v9, no prelude): `2/9` true proved (`22.2%`, both decompositions), **`3/3` false traps caught (`100%`, `0` calls)**, `12.0s`.
     - Live AI (`claude-sonnet-5-6` + shared library & strategy memory): **`8/9` true proved (`88.9%`)**, **`3/3` false traps caught (`100%`, `0` AI calls, `504–710ms`)**, `4` decompositions, `16` strategy-memory hits, `14` verified lemmas, `123.8s`.

*(Active CI checks: `test`, `drat-lean-and-climb`, `neurovault`, `symbiote`, `abstra-strat` — 10/10 passing across PRs `#34–#54`.)*

---

## What's New in v3.0

Noether v3.0 builds on the v1.0/v2.0 exact language, bytecode VM, deterministic parallelism, DPLL(T)/SMT, Gröbner bases, linear algebra, RevAD, certified ODEs, quantum, PDE, and BMC stack with five major additions:

1. **Standalone Minimal TCB Verifier & DRAT Proof Stack**
   - **`bin/noether-verify`** (`cmd/noether-verify`, **1,024** non-test LOC) independently checks `cert/v1` & `cert/v2` JSON certificates, DIMACS + DRAT UNSAT proofs, DIMACS + JSON SAT models, and directory batches — with zero imports from the VM, evaluator, parser, type-checker, CDCL solver, SMT, or scientific engines.
   - **`internal/drat`** (**297** non-test LOC, stdlib-only) provides `ParseDIMACS`, `ParseDRAT`, `FormatDIMACS`, `FormatDRAT`, `VerifyModel`, and `Verify`.
   - **Adversarial mutation fuzzing** ([`tests/cert_mutation_fuzz_test.go`](tests/cert_mutation_fuzz_test.go)) mutates certificate envelopes, all 18 `cert/v1` rules, all 11 `cert/v2` rules, boundary/overflow literals, and seeded fuzz payloads, alongside TCB purity & DRAT/CnC gate tests ([`tests/v3_gates_test.go`](tests/v3_gates_test.go)).

2. **Research-Grade CDCL & Verified Parallel Cube-and-Conquer**
   - **`internal/sat/cdcl.go`** upgrades the native solver with Glucose LBD scoring, tiered learned-clause garbage collection with DRAT deletion steps, Glucose EMA & Luby restart policies, phase saving with periodic rephasing, recursive 1-UIP clause minimization, and blocking-literal/binary BCP.
   - **`SolveParallelCnC`** ([`internal/sat/cnc.go`](internal/sat/cnc.go)) splits formulas into disjoint cubes, solves leaves deterministically in parallel, and **assembles a single unified RUP/DRAT UNSAT proof** verified end-to-end by `internal/sat/rup`, `internal/drat`, and `bin/noether-verify`.
   - On `R(3,4)_K9` (UNSAT, 36 vars, 210 clauses), `v3-cnc` (`w=4`, `d=3`) solves in **`91.706 ms`** vs. **`476.571 ms`** for `v2` (**`5.20×` speedup**; `2.05×` vs. `w=1`), with `v3-glucose` reaching `275.954 ms` (**`1.73×` vs. `v2`**) — all **138/138** benchmark runs proof-verified.

3. **Trustworthy AI Conjecture-and-Verify Bridge**
   - **`internal/aibridge`** and **`noether verify-ai`** (`auto|json|ndjson|rpc`, `--worker`, `--allow-import`, `--demo-loop`, `--swarm`, `--batch`) let an untrusted proposer (deterministic offline loop or optional OpenAI-compatible HTTP endpoint via stdlib `net/http`) submit programs, conjectures, or witnesses and receive machine-readable TCB-verified verdicts (`PROVED`, `REFUTED`, `CERTIFIED`, `BOUNDED`, `CHECKED`, `UNKNOWN`, `INVALID`) with counterexamples, repair hints, and `tcb_verified` flags.
   - **`--swarm`** runs a five-role session: planner, proposer, verifier, repairer, and assessor. Only `VerifyRequest` produces a verdict. The assessor copies that status and accepts `PROVED`, `CERTIFIED`, or `REFUTED` only when `cert_valid` and `tcb_verified` are both true. Each turn records a budget meter from 1 to 32 turns, and `--trace` writes the handoff audit as JSON Lines. The CLI swarm uses the offline proposer; `RunSwarm` accepts any `Proposer`, including the optional HTTP client, which still runs outside the sandbox. **`--batch`** checks independent NDJSON requests with 1 to 8 workers and returns responses in input order.
   - Subprocess sandboxing blocks arbitrary host imports and filesystem writes (`E_SANDBOX_DENIED`), verified by [`testdata/fail/14_sandbox_escape_plot_svg.noe`](testdata/fail/14_sandbox_escape_plot_svg.noe), [`testdata/fail/14b_sandbox_escape_import.noe`](testdata/fail/14b_sandbox_escape_import.noe), and [`scripts/ai_conjecture_demo.sh`](scripts/ai_conjecture_demo.sh).
   - [`examples/14_ai_conjecture_verify_loop.noe`](examples/14_ai_conjecture_verify_loop.noe) demonstrates a full cycle: false conjecture (`REFUTED`) → repaired identity (`PROVED`) → dimensional & `ℚ`-SOS (`PROVED`) → Ramsey `R(3,3)` (`PROVED` / `REFUTED`) → Collatz `[1, 1000]` (`BOUNDED`).

4. **Certified Computational Discovery Campaign (`discoveries/`)**
   - **42 exactness pairs (84 entries)** across **7** combinatorial families (Tracks A, B, and C): **42** `PROVED` SAT models + **42** `REFUTED` UNSAT proofs (**775,926** RUP clauses, **35.1 MiB** / `36,803,113 B` DRAT, `222M` total disk footprint).
   - **100% raw symmetry-free proofs** (`proof_mode: "raw"`) — no symmetry-breaking axioms inside the proof trail.
   - **84/84 entries** (**168/168** `bin/noether-verify` checks across 252 proof/cert/CNF files, 0 orphans) verified in a single zero-skip pass ([`discoveries/verify_report.txt`](discoveries/verify_report.txt)).
   - Includes **28** literature-validated anchor entries and **56** newly-certified grid entries (`WR_3(ax+by=cz)` and `WR_3(x+y+c=z)`).
   - **Track B literature match:** For `c ∈ {1, ..., 10}`, Track B certifies `UNSAT` at `n = 13c + 22` and a coloring at `n = 13c + 21` for the weak 3-coloring of `x + y + c = z`. These instances match the published theorem `WR_2(3,c) = 13c + 22` for `c > 0` (Boza, Marín, Revuelta, and Sanz, Experimental Mathematics 2019). Noether checks those ten instances; it does not reprove the general theorem. The formula fails for `c = 0`, where `WS(3) = 23` and the forcing integer is `24`. See [`discoveries/VALIDATION.md`](discoveries/VALIDATION.md).

5. **Research Paper & One-Command Reproducible Artifact**
   - Full write-up in [`paper/noether_paper.md`](paper/noether_paper.md) and [`paper/noether_paper.tex`](paper/noether_paper.tex), supported by [`docs/TCB_AUDIT.md`](docs/TCB_AUDIT.md), [`benchmarks/README.md`](benchmarks/README.md), and [`discoveries/RESULTS.md`](discoveries/RESULTS.md).
   - [`scripts/reproduce_paper.sh`](scripts/reproduce_paper.sh) runs the full 6-step pipeline (dependency guard + static builds, TCB purity & fuzz suite, benchmarks or `--skip-bench` validation, AI conjecture demo, single-pass 168/168 discovery verification, and report generation).

---

## Core Invariants & Minimal TCB

- **No silent precision loss:** `Int / Int` yields exact `Rat`; decimals (`0.1`) are exact `Rat`; IEEE-754 `float64` requires explicit `f` literals (`3.14f`); mixing `Interval` and `Float` is rejected statically; overlapping `Interval` comparisons return `TriBool`.
- **No silent integer overflow:** Integer/Collatz paths use arbitrary-precision `*big.Int` with checked fast-path fallback.
- **No unverified solver trust:** `internal/sat` (CDCL/CnC), `internal/smt`, `internal/bmc`, `internal/sim`, `internal/pde`, `internal/quantum`, `internal/aibridge`, `internal/types`, `internal/vm`, and `internal/eval` are all **untrusted**. Proof artifacts must pass `internal/kernel.Verify` / `internal/drat.Verify` via `bin/noether-verify`.
- **Dual certificate schemas:** **29** rules total — **18** `cert/v1` rules (`Refl`, `Sym`, `Trans`, `Cong`, `PolyEq`, `LinArith`, `IntervalBound`, `SatUnsatRup`, `SatModel`, `BoundedForall`, `Induction1D`, `PrimeCert`, `SOS`, `BuckinghamPi`, `CheckedSim`, `RuntimeCheck`, `CollatzSieve`, `CollatzRange`) and **11** `cert/v2` rules (`GrobnerIdeal`, `Nullstellensatz`, `SmtUnsat`, `SmtModel`, `MatCert`, `OdeEnclosure`, `QuantumCert`, `PdeMonitor`, `BmcCert`, `SynthCert`, `LoopInvariant`). `cert/v1` strictly rejects v2 rules.

### Trusted Computing Base Breakdown (`bin/noether-verify --tcb-info --json`)

| Package / File | Non-Test LOC | Test LOC | Imports | Role |
|---|---:|---:|---|---|
| [`internal/sat/rup/rup.go`](internal/sat/rup/rup.go) | **148** | 128 | stdlib only (`fmt`, `slices`) | RUP proof & SAT model checker |
| [`internal/drat/`](internal/drat/) (`contract.go`, `drat.go`) | **297** | 479 | stdlib only (`fmt`, `io`, `slices`, `strconv`, `strings`, `time`) | DIMACS & DRAT parser/formatter/checker |
| [`internal/kernel/`](internal/kernel/) (8 files) | **9,550** | 2,356 | `internal/{diag,num,sat/rup}` + stdlib | `cert/v1` (18) & `cert/v2` (11) rule verifier |
| [`cmd/noether-verify/`](cmd/noether-verify/) (`main.go`, `batch.go`) | **1,024** | 523 | `internal/{drat,kernel}` + stdlib | Standalone verifier CLI & batch runner |
| **Core Verifier Subtotal** | **11,019** | **3,486** | **Zero external deps** | **4 core verifier packages** |
| [`internal/diag/`](internal/diag/) (`contract.go`) | 176 | 105 | stdlib only | Diagnostic span/code structs |
| [`internal/num/`](internal/num/) (8 files) | 4,539 | 1,498 | `internal/diag` + stdlib | Exact `Int`/`Rat`, `Interval`, `Complex`, primes |
| **Full Transitive `noether-verify` TCB** | **15,734** | **5,089** | **6 packages, 0 external deps** | **`sha256: 756b27caa0d8efe2...`** |

*(Entire repo: **86,235** non-test Go LOC across 129 files + **33,725** test Go LOC across 66 files = **119,960** Go LOC across **35** strictly acyclic packages; `go list -m all` → `noether`.)*

Verified static binary checksums (`go1.24.3 linux/amd64`, `CGO_ENABLED=0`):

| Binary | Size (`ls -lh` / bytes) | SHA-256 |
|---|---|---|
| `bin/noether` | `14M` (`13,849,713 B`) | `d8b45386e3b40acdb4d0766f089e79837fb2ec34e862b17a298794cd83e11a7e` |
| `bin/noether-verify` | `4.6M` (`4,771,031 B`) | `756b27caa0d8efe2984baa007dbf1ebaf70e0986933b067a233e509835b712b3` |

---

## Quickstart & Reproduction

Requires **Go 1.24+** (tested on `go1.24.3 linux/amd64`; Python 3 is used only by helper shell scripts). No network, CGO, or external dependencies required.

```bash
# 1. Build both static binaries (CGO_ENABLED=0, zero external deps)
CGO_ENABLED=0 go build -o bin/noether ./cmd/noether
CGO_ENABLED=0 go build -o bin/noether-verify ./cmd/noether-verify

# 2. Verify TCB metadata & run Demo 14 with standalone verification
./bin/noether-verify --tcb-info
./bin/noether run --cert /tmp/14_ai.cert.json examples/14_ai_conjecture_verify_loop.noe
./bin/noether-verify --cert /tmp/14_ai.cert.json
# -> VALID cert /tmp/14_ai.cert.json (schema=cert/v1 status=REFUTED obligations=7 digest=1b3acedaceb69bd9...)

# 3. Run the AI conjecture-and-verify loop + sandbox escape demo
./scripts/ai_conjecture_demo.sh

# 4. Run the full repository verification gate (10 stages: deps, builds, vet, unit/fuzz, 14 demos, neg fixtures, fmt, batch)
./scripts/verify.sh

# 5. One-command paper & discovery artifact reproduction (add --skip-bench to validate existing benchmarks/results.json)
./scripts/reproduce_paper.sh --skip-bench
# -> OVERALL RESULT: PASS (6 passed, 0 failed, exit 0) — writes discoveries/verify_report.txt
```

`Makefile` shortcuts: `make build`, `make verify-bin`, `make test`, `make race`, `make demos`, `make negtests`, `make bench`, `make verify`, `make repro`.

---

## Complete CLI Reference

### `noether` ([`cmd/noether/main.go`](cmd/noether/main.go)) — 14 Subcommands

| Subcommand | Key Flags | Purpose |
|---|---|---|
| `run <file.noe>` | `--engine=vm\|tree`, `--cert=path`, `--max-steps`, `--max-depth`, `--runtime-contracts`, `--strict`, `--json` | Type/dimension-check, execute (default: bytecode VM), and optionally emit `cert/v1` or `cert/v2`. |
| `check <file.noe>` | `--strict`, `--runtime-contracts`, `--json` | Static type, dimension, shape, mutable-capture, import-cycle, and VC check without execution. |
| `prove <file.noe>` | `--engine=vm\|tree`, `--cert=path`, `--timeout=30`, `--max-steps`, `--max-depth`, `--strict`, `--json` | Strict checking + verification + certificate emission (`1` if `REFUTED`, `2` if static/strict `UNKNOWN`). |
| `verify-cert <cert.json>` | `--strict`, `--json` | Verify a certificate using `internal/kernel` (for maximum isolation, prefer `bin/noether-verify`). |
| `test [path...]` | `--engine=vm\|tree`, `-v`, `--max-steps`, `--max-depth`, `--runtime-contracts`, `--json` | Execute `test "..." { ... }` blocks across `.noe` files. |
| `repl` | `--engine=vm\|tree`, `--runtime-contracts`, `--max-steps=N`, `--max-depth=N` | Interactive REPL (`:t`, `:dim`, `:ast`, `:fmt`, `:engine`, `:cert`, `:help`, `:quit`). |
| `ast <file.noe>` | `--json`, `--raw` | Print parsed AST. |
| `fmt <paths...>` | `--check`, `--write` | Canonical idempotent AST formatter (`--check` prints unified diff and exits `1` on diff). |
| `doc <file\|dir\|builtin>` | `--json` | Inspect AST declarations or builtin docs (`builtins` lists all **165** builtins). |
| `bench <file.noe>` | `--engine=vm\|tree\|all`, `--workers=1,4`, `--runs=N`, `--max-steps`, `--max-depth`, `--json` | Compare `tree` vs. `vm` timings and optional worker-count scaling sweep. |
| `verify-ai` | `--mode=auto\|json\|ndjson\|rpc`, `--file=<p>`, `--worker`, `--allow-import=<dirs>`, `--engine=vm\|tree`, `--demo-loop`, `--swarm`, `--batch`, `--max-turns=N`, `--workers=N`, `--trace=<p>`, `--json` | Sandboxed AI conjecture/program/witness verification bridge with structured JSON verdicts, a verified multi-role swarm, and ordered batch checks. |
| `export-cnf` | `--kind=<php\|schur\|rado\|vdw\|vdw_asym\|ramsey>`, params, `--out=<path.cnf>` | Export raw symmetry-free combinatorial CNF instances in standard DIMACS format. |
| `solve-dimacs <file.cnf>` | `--mode=v2\|v3\|cnc`, `--workers=N`, `--depth=D`, `--restart=glucose\|luby`, `--drat=<p>`, `--model=<p>`, `--json`, `--max-conflicts=N`, `--timeout=S` | Solve any DIMACS CNF and emit verifiable DRAT UNSAT proofs or JSON SAT models. |
| `discover` | `--track=<a\|b\|c\|all>`, `--out-dir=<dir>`, `--mode=v3\|cnc`, `--workers=N`, `--wlog-first-zero`, `--raw` | Run certified combinatorial discovery sweeps generating CNF, model/DRAT, and cert artifacts. |

Exit codes: `0` ok / valid / proved (or `UNKNOWN` without `--strict`) · `1` error / `REFUTED` / invalid cert / failed test / `fmt --check` diff · `2` usage / syntax error / `UNKNOWN` under `--strict`.

### `noether-verify` ([`cmd/noether-verify/main.go`](cmd/noether-verify/main.go)) — 5 Modes

```text
noether-verify --cert <file.json> [--json]
noether-verify --dimacs <file.cnf> --drat <file.drat> [--allow-dangling-delete] [--json]
noether-verify --dimacs <file.cnf> --model <model.json> [--json]
noether-verify --batch <dir-or-list> [--allow-dangling-delete] [--json]
noether-verify --tcb-info [--json]
```

---

## Compact Highlights

### 1. Solver Benchmarks (`benchmarks/results.json`)

Measured on `linux/amd64`, `Intel(R) Xeon(R) CPU @ 2.00GHz` (4 vCPU), `go1.24.3`, `CGO_ENABLED=0`, zero external solvers present. All **138/138** runs (23 distinct instances × `{v2, v3-glucose, v3-luby, v3-cnc w=1/2/4}`) passed independent proof/model verification. Full tables and methodology: [`benchmarks/README.md`](benchmarks/README.md).

| Instance | Status (`vars`/`clauses`) | `v2` (ms) | `v3-glucose` (ms) | `v3-luby` (ms) | `v3-cnc w=1` (ms) | `v3-cnc w=4` (ms) | `v3-cnc w=4` vs. `v2` | `w=4` vs. `w=1` |
|---|---|---:|---:|---:|---:|---:|---:|---:|
| **`R(3,4)_K9`** | UNSAT (`36`/`210`) | `476.571` | `275.954` | `227.438` | `187.792` | **`91.706`** | **`5.20×`** | **`2.05×`** |
| **`WR3(x+y=z)_n24`** | UNSAT (`72`/`492`) | `45.012` | `52.967` | `38.738` | `42.659` | **`21.845`** | **`2.06×`** | **`1.95×`** |
| **`WR3(x+2y=3z)_n29`** | UNSAT (`87`/`872`) | `44.674` | `35.923` | `45.008` | `42.370` | **`28.143`** | **`1.59×`** | **`1.51×`** |
| **`PHP(7,6)`** | UNSAT (`42`/`133`) | `8.727` | `8.650` | `10.669` | `5.328` | `8.030` | `1.09×` *(w=2: `4.695 ms`)* | `0.66×` |
| `Schur_S3_n14` | UNSAT (`42`/`203`) | `1.156` | `1.117` | `1.315` | `1.502` | `2.480` | `0.47×` *(overhead)* | `0.61×` |
| `WR3(x+y+10=z)_n152` | UNSAT (`456`/`15,518`) | `74.917` | `101.614` | `80.626` | `315.909` | `140.443` | `0.53×` *(overhead)* | **`2.25×`** |

### 2. Certified Discovery Campaign (`discoveries/`)

All **42 pairs (84 entries)** use `proof_mode: "raw"` (zero symmetry-breaking) and passed single-pass `bin/noether-verify` verification (**168/168 checks**, 252 files, 0 orphans; `discoveries/proofs/` = `222M`). Full catalog: [`discoveries/RESULTS.md`](discoveries/RESULTS.md) & [`discoveries/verify_report.txt`](discoveries/verify_report.txt).

| Track | Families | Pairs (Entries) | Literature Status | Max RUP Clauses (Instance) | DRAT Size | `noether-verify` |
|---|---|---:|---|---|---:|---|
| **Track A** | `WR_3(ax+by=cz)` | `15` (`30`) | `2` validated, `28` newly-certified | `198,636` (`wr3_1_4_5_n55`, `3.56 s` solve) | `27.51 MB` | `30 / 30` PASS |
| **Track B** | `WR_3(x+y+c=z)`, `c = -4..10` | `15` (`30`) | `2` validated, `28` newly-certified | `23,982` (`wr3_shift_7_n113`, `0.21 s` solve) | `9.08 MB` | `30 / 30` PASS |
| **Track C** | `R_3(x+ky=z)`, `R_3(x+y=3z)`, `W(2;3,6)`, `W(2;4,4)`, `WR_2(x+y+c=z)` | `12` (`24`) | `24` validated | `2,950` (`r3_x_4y_z_n173`, `0.08 s` solve) | `0.20 MB` | `24 / 24` PASS |
| **Total** | **7 families** | **`42` (`84`: 42 SAT / 42 UNSAT)** | **`28` validated, `56` newly-certified** | **`775,926` total RUP clauses** | **`35.1 MiB`** (`36.8 MB`) | **`84 / 84` (`168/168` checks)** |

> **Track B literature match:** On `c = 1..10`, `WR_3(x+y+c=z)` hits `SAT` at `n = 13c + 21` and `UNSAT` at `n = 13c + 22` in every certified instance (`c=1: 34/35`, …, `c=10: 151/152`). These values match Boza, Marín, Revuelta, and Sanz, `WR_2(3,c) = 13c + 22` for `c > 0`. Finite shifts `c = -4..0` have UNSAT thresholds `22, 21, 24, 25, 24`. The independent recheck of the distinct-variable pair `x + 2y = z` is in [`discoveries/VALIDATION.md`](discoveries/VALIDATION.md).

### 3. Verified 14-Demo Frontier Suite (`examples/`)

All **14** `.noe` demos run cleanly and emit kernel-verified certificates (Demos `01`–`13` verified in [`examples/README.md`](examples/README.md); Demo `14` verified live with `bin/noether-verify --cert`).

| Demo | Domain | Key Capability | Schema & Honest Status (Obligations / Digest) |
|---|---|---|---|
| [`01_collatz_sieve.noe`](examples/01_collatz_sieve.noe) | Number Theory | `collatz_steps(27)`, mod-2⁸ affine sieve, `[1, 100000]` | `cert/v1` `CHECKED` (3 · `606475e8eb50990c`) |
| [`02_sos_and_quintic_root.noe`](examples/02_sos_and_quintic_root.noe) | Real Algebra | `by poly`, exact `ℚ`-SOS `>= 2/3`, `x^5-x-1=0` enclosure | `cert/v1` `CERTIFIED` (5 · `1fad31f85c965aaf`) |
| [`03_prime_cert_gaps.noe`](examples/03_prime_cert_gaps.noe) | Comp. NT | `< 2^64` det. primality, BPSW `2^89-1`, gaps `[2, 100000]` | `cert/v1` `UNKNOWN` (7 · `9f434fed5895a6ba`) |
| [`04_kepler_symplectic.noe`](examples/04_kepler_symplectic.noe) | Physics / Sim | `Qty[Energy]`, 2D Kepler (`euler`/`rk4`/`verlet`/`yoshida4`) | `cert/v1` `UNKNOWN` (4 · `7db6bde18c5e993e`) |
| [`05_noether_buckingham.noe`](examples/05_noether_buckingham.noe) | Mechanics / Dims | `euler_lagrange` → `legendre` → `hamilton_eqs`, `buckingham_pi` | `cert/v1` `REFUTED` (9 · `f5857679f35b6e70`) |
| [`06_ramsey_r33_rup.noe`](examples/06_ramsey_r33_rup.noe) | Combinatorics | `R(3,3)=6` (`K_5` SAT witness, `K_6` UNSAT+RUP) | `cert/v1` `REFUTED` (3 · `0fb205144f267119`) |
| [`07_verified_bsearch.noe`](examples/07_verified_bsearch.noe) | Verified CS | Half-open binary search, `invariant`, `decreases`, `steps()` | `cert/v1` `CHECKED` (12 · `7986bf8ce5787c30`) |
| [`08_grobner_geometry_proof.noe`](examples/08_grobner_geometry_proof.noe) | Alg. Geom / LA | Euler Line (`grevlex`), `nullstellensatz`, Hilbert `H_3`, Krawczyk | `cert/v2` `CHECKED` (25 · `f658f1b935ad4b63`) |
| [`09_ramsey_r34_schur_parallel.noe`](examples/09_ramsey_r34_schur_parallel.noe) | Parallel SAT | `par_map` raw `R(3,4)` (`K_8`/`K_9`) & Schur `S(3)` (`13`/`14`) | `cert/v1` `REFUTED` (11 · `7087bd40f80e0839`) |
| [`10_quantum_schrodinger_unitarity.noe`](examples/10_quantum_schrodinger_unitarity.noe) | Quantum | Pauli/Heisenberg (`ComplexRat`/`IV`/`F64`), Split-Step & CN + SVG | `cert/v2` `CHECKED` (30 · `87c6d9ec77c055f8`) |
| [`11_navier_stokes_2d_vortex.noe`](examples/11_navier_stokes_2d_vortex.noe) | CFD / PDE | SI dims, 2D NS (`ω-ψ`), Heat FTCS + CFL guards + SVG | `cert/v2` `CHECKED` (5 · `3fd3916309538770`) |
| [`12_variational_revad_brachistochrone.noe`](examples/12_variational_revad_brachistochrone.noe) | RevAD / ODE | Brachistochrone `rev_grad`, GD, `ode_enclose` + SVG | `cert/v2` `CHECKED` (17 · `155e6f28c5891180`) |
| [`13_bmc_protocol_and_lia_synth.noe`](examples/13_bmc_protocol_and_lia_synth.noe) | BMC / SMT | `mutex_buggy`/`mutex_fixed`, LIA CG-cut, CEGIS `synthesize` | `cert/v2` `REFUTED` (7 · `6d5ade0767b4675e`) |
| [`14_ai_conjecture_verify_loop.noe`](examples/14_ai_conjecture_verify_loop.noe) | Trustworthy AI | Offline AI loop: false → repaired → dims/`ℚ`-SOS → `R(3,3)` → Collatz | `cert/v1` `REFUTED` (7 · `1b3acedaceb69bd9`) |

---

## Soundness & Negative Tests

[`tests/soundness_test.go`](tests/soundness_test.go), [`tests/v2_diff_test.go`](tests/v2_diff_test.go), [`tests/v3_gates_test.go`](tests/v3_gates_test.go), and [`tests/cert_mutation_fuzz_test.go`](tests/cert_mutation_fuzz_test.go) enforce zero external deps, TCB import purity, `rup.go` size bounds (`148 LOC`), differential VM-vs-tree parity, parallel determinism, DRAT/CnC proof soundness, mutation fuzz rejection, and **16 negative checks across 17 files** under [`testdata/fail/`](testdata/fail/):

- **v1.0 (7 checks, 8 files):** `01_unit_mismatch_kepler.noe`, `02_transcendental_unit.noe`, `03_silent_float_to_rat.noe`, `03b_interval_bool_coerce.noe`, `04_refinement_unsound.noe`, `05_tampered_rup_cert.json`, `06_import_cycle_{a,b}.noe`.
- **v2.0 (7 checks, 7 files):** `07_tampered_grobner_cert.json`, `08_forged_smt_farkas_cert.json`, `09_non_unitary_quantum.noe`, `10_bad_ode_enclosure_cert.json` *(all 3 JSON fixtures carry valid canonical SHA-256 digests so `internal/kernel` must catch the math forgery)*, `11_par_map_mutable_capture.noe`, `12_tensor_shape_dim_mismatch.noe`, `13_pde_cfl_violation.noe`.
- **v3.0 (2 checks, 2 files):** `14_sandbox_escape_plot_svg.noe`, `14b_sandbox_escape_import.noe` (both rejected with `E_SANDBOX_DENIED` under `noether verify-ai`).
- **Positive smoke fixtures (`testdata/pass/`, 2 files):** `01_exact_and_units.noe`, `02_closures_and_tco.noe`.

---

## Documentation & Research Artifact Map

### Research Paper & v3.0 Audits
- [`paper/noether_paper.md`](paper/noether_paper.md) & [`paper/noether_paper.tex`](paper/noether_paper.tex) — Noether v3.0 research paper (Markdown & LaTeX)
- [`paper/distinct_rado_x2y.md`](paper/distinct_rado_x2y.md) — manuscript draft for the candidate 3-color distinct-variable values of `x + 2y = kz`; novelty remains unconfirmed
- [`docs/TCB_AUDIT.md`](docs/TCB_AUDIT.md) — TCB import-graph audit, per-file LOC, and residual trust boundary analysis
- [`discoveries/RESULTS.md`](discoveries/RESULTS.md) — full 42-pair / 84-entry discovery catalog & empirical notes ([`results.json`](discoveries/results.json), [`verify_report.txt`](discoveries/verify_report.txt))
- [`discoveries/VALIDATION.md`](discoveries/VALIDATION.md) — independent recheck of the distinct-variable pair `x + 2y = z` and the Track B literature correction
- [`docs/MATURITY.md`](docs/MATURITY.md) — which research levels are demonstrated, and which still lack evidence
- [`discoveries/autonomous/RESULTS.md`](discoveries/autonomous/RESULTS.md) — repeated checker-gated search for distinct-variable `x + 2y = kz`, including the research loop that keeps a later case only after the published coloring check accepts it
- [`discoveries/autonomous/LITERATURE.md`](discoveries/autonomous/LITERATURE.md) — literature dossier for those certified values; Levels 3, 4, and 5 remain open
- [`discoveries/autonomous/STRUCTURE.md`](discoveries/autonomous/STRUCTURE.md) — interval coloring and free-set check for the candidate threshold 786
- [`research/LEVEL4.md`](research/LEVEL4.md) — registered open problems; the autonomy experiment has not started
- [`research/CHALLENGES.md`](research/CHALLENGES.md) — invitation for outside reproduction, extension, and original research
- [`agents/qwen/README.md`](agents/qwen/README.md) — unfine-tuned Qwen3.5-0.8B coding baseline; the checker accepts or rejects each proposed program
- [`docs/OUTSIDER.md`](docs/OUTSIDER.md) — how a researcher outside the project can recheck the certificates with [`scripts/outsider_recheck.sh`](scripts/outsider_recheck.sh)
- [`benchmarks/README.md`](benchmarks/README.md) — SAT/CnC benchmark methodology, scaling analysis, and full tables ([`results.json`](benchmarks/results.json))
- [`scripts/reproduce_paper.sh`](scripts/reproduce_paper.sh) — one-command 6-step artifact reproduction script
- [`scripts/ai_conjecture_demo.sh`](scripts/ai_conjecture_demo.sh) — offline AI conjecture-and-verify & sandbox-escape demo
- [`scripts/verify.sh`](scripts/verify.sh) — full 10-stage repository verification gate

### Language, Architecture & Reference Docs
- [`docs/QUICKSTART.md`](docs/QUICKSTART.md) — installation, CLI walkthrough, and first `.noe` programs
- [`docs/LANGUAGE_SPEC.md`](docs/LANGUAGE_SPEC.md) — lexical rules, EBNF grammar, types, units, and semantics
- [`docs/FRONTIER_COOKBOOK.md`](docs/FRONTIER_COOKBOOK.md) — derivations, verified outputs, and tamper-testing guide
- [`docs/ARCHITECTURE.md`](docs/ARCHITECTURE.md) — v1.0 design record & `cert/v1` schema
- [`docs/ARCHITECTURE_V2.md`](docs/ARCHITECTURE_V2.md) — v2.0 design record (VM, `par`, SMT, sci engines, `cert/v2`)
- [`docs/ARCHITECTURE_V3.md`](docs/ARCHITECTURE_V3.md) — v3.0 design record (`noether-verify`, `drat`, CDCL/CnC, `aibridge`, discovery)
- [`docs/BUILTINS.md`](docs/BUILTINS.md) & [`docs/BUILTINS_V2.md`](docs/BUILTINS_V2.md) — builtin signatures, return records, and diagnostic codes (**165** builtins total)
- [`examples/README.md`](examples/README.md) — frontier demo index and SVG plot outputs
- [`testdata/MANIFEST.md`](testdata/MANIFEST.md) — negative & positive soundness fixture manifest

---

## Honest Limitations & Residual Trust Boundary

Noether explicitly records what it does **not** prove, optimize, or guarantee:

- **Residual base trust:** `bin/noether-verify` isolates proof checking to 6 zero-dependency Go packages (`15,734` non-test LOC; `11,019` core), but the Go 1.24.3 compiler/runtime, Linux kernel, and host CPU/memory remain part of the implicit base TCB.
- **No external checker cross-verification in this offline environment:** External solvers and checkers (`cadical`, `kissat`, `minisat`, `drat-trim`, `cake_lpr`, `z3`, `cvc5`) are absent from the build host. Standard DIMACS + DRAT files are emitted so third-party checkers (e.g., `drat-trim`, `cake_lpr`) can independently cross-check them externally.
- **Encoding equivalence is outside `noether-verify`:** `bin/noether-verify --dimacs` proves that a given DIMACS CNF is SAT/UNSAT; verifying that [`internal/sat/encoders.go`](internal/sat/encoders.go) faithfully encodes a mathematical statement (e.g., `WR_3`, Ramsey, Van der Waerden) relies on encoder code inspection, tests, and the readable DIMACS files themselves.
- **Finite checks are not a general proof:** Track B's certified instances `c = 1..10` match the published threshold `13c + 22`. Those ten certificates do not, by themselves, prove the formula for every `c > 0`.
- **Finite-range & probabilistic boundaries:** `collatz_sieve`/`collatz_range` remain `BOUNDED`; primality via Baillie-PSW for `n >= 2^64` reports `"PROBABILISTIC_PRIME"` (`UNKNOWN`), never `"PROVED_PRIME"`; `float64` Kepler, Schrödinger, and Navier-Stokes monitors remain `CHECKED` (not `CERTIFIED`).
- **CnC & VM scaling trade-offs:** Cube-and-Conquer yields substantial speedups on harder UNSAT instances (`5.20×` on `R(3,4)_K9`), while easy/small formulas incur cube-splitting overhead (`0.53×` vs. `v2` on `WR3(x+y+10=z)_n152`). Noether uses a bytecode VM + native Go kernels rather than JIT/LLVM codegen or distributed execution.
- **Verification cost:** Raw symmetry-free DRAT verification can exceed solve time on large instances (e.g., `wr3_1_4_5_n55` solves in `3.56 s` and verifies in `414 s` single-threaded).
