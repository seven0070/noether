# Noether v2.0 Quickstart

Noether is a zero-dependency Go implementation of a verified scientific & mathematical programming language featuring compile-time SI dimensions, exact/interval/float numeric separation, refinement/contract checking, a bytecode VM with tree-walker parity oracle, deterministic parallel combinators, CDCL SAT/RUP + Gröbner + SMT/Farkas proofs, and an isolated proof-certificate kernel (`internal/kernel`).

---

## 1. Prerequisites & Building from Source

- **Go**: `1.24.3` (per [go.mod](file:///home/antigravity/noether/go.mod); verified with `go version go1.24.3 linux/amd64`).
- **External dependencies**: None. Standard library + `noether/...` only.
- **Static binary**: Built with `CGO_ENABLED=0` to `bin/noether`.

```bash
# Build static binary -> bin/noether
make build
# (equivalent to: CGO_ENABLED=0 go build -o bin/noether ./cmd/noether)

# Run full 8-stage verification suite (dep guard, build, go vet, unit tests,
# integration/soundness/VM-parity tests, 13 frontier demos + certs,
# 14 negative soundness fixtures, canonical fmt check)
./scripts/verify.sh
# (equivalent to: make verify)
```

### Makefile Targets

| Target | What it does |
| --- | --- |
| `make build` (`make all`) | Compiles static `CGO_ENABLED=0` binary to `bin/noether`. |
| `make unit` | Runs `go test ./internal/... ./cmd/...`. |
| `make test` | Runs `go test -v ./internal/... ./cmd/... ./tests/...`. |
| `make diff-test` | Builds and runs `TestVMDiffParity` and `TestParallelDeterminismAndSafety` in `./tests/...`. |
| `make race` | Runs `CGO_ENABLED=1 go test -race -count=1 ./...`. |
| `make fmt-check` | Builds and runs `./bin/noether fmt --check examples/ testdata/pass/`. |
| `make check-deps` | Verifies `go.mod` has no `require` directives and all imports are stdlib or `noether/...`. |
| `make demos` | Builds and runs all 13 `examples/*.noe` demos, writes certs to `/tmp/noether-certs/`, and verifies them (expects `prove` exit `1` / `REFUTED` on demo 06, exit `2` / `E_VC_UNPROVED` on demos 05/08/09, and exit `0` or `1` on demo 13). |
| `make negtests` | Builds and runs all 14 negative soundness fixtures in `testdata/fail/`. |
| `make bench` | Runs Go benchmarks (`./tests/...`) and CLI wall-clock timings on 6 demos (`--engine=all --workers=1,4 --runs=3`). |
| `make verify` | Executes `./scripts/verify.sh` end-to-end. |
| `make clean` | Removes `bin/` and `/tmp/noether-certs/`. |

---

## 2. Complete CLI Reference (All 10 Subcommands)

All subcommands accept flags **before or after** positional arguments (via `parseFlagsAndMultiPositional` in [cmd/noether/main.go](file:///home/antigravity/noether/cmd/noether/main.go#L820-L849)).

```text
usage: noether <run|check|prove|verify-cert|test|repl|ast|fmt|doc|bench> [flags] [path]
```

Help flags `help`, `-h`, and `--help` print usage to stderr and exit `0`. Unknown commands, invalid `--engine`/`--workers`/`--max-steps`/`--max-depth`/`--timeout`/`--runs`, or missing required arguments exit `2`.

| Subcommand | Arguments | Flags & Defaults | Behavior | Exit Codes |
| --- | --- | --- | --- | --- |
| `run` | `<file.noe>` | `--engine=vm` (`vm\|tree`)<br>`--max-steps=10000000`<br>`--max-depth=1024`<br>`--cert=""`<br>`--runtime-contracts=false`<br>`--strict=false`<br>`--json=false` | Loads, type/dim-checks, and evaluates program on the bytecode VM (default) or tree-walker oracle. Writes `cert/v1` or `cert/v2` JSON if `--cert` is set (auto-upgraded to `cert/v2` when v2 proof rules are present). | `0` ok<br>`1` load/type/runtime/write error<br>`2` usage/flag error, or `--strict` with only `UNKNOWN`/`E_VC_UNPROVED` |
| `check` | `<file.noe>` | `--strict=false`<br>`--runtime-contracts=false`<br>`--json=false` | Loads and statically type/dimension/VC-checks without executing. | `0` ok<br>`1` load/type/refuted error<br>`2` usage error, or `--strict` with only `UNKNOWN`/`E_VC_UNPROVED` |
| `prove` | `<file.noe>` | `--engine=vm` (`vm\|tree`)<br>`--cert=""`<br>`--timeout=30`<br>`--max-steps=10000000`<br>`--max-depth=1024`<br>`--strict=false`<br>`--json=false` | Loads, typechecks with `Strict: true` always, runs program with `--timeout` enforcement (`E_TIMEOUT` on expiry), prints obligation summary (or full cert JSON with `--json`), optionally writes `cert/v1` or `cert/v2` JSON. | `0` ok (including `UNKNOWN` without `--strict`)<br>`1` load/type/runtime/timeout error, or `overall_status == REFUTED`<br>`2` usage/flag error, static `UNKNOWN` only, or `overall_status == UNKNOWN` with `--strict` |
| `verify-cert` | `<cert.json>` | `--strict=false`<br>`--json=false` | Verifies a `cert/v1` or `cert/v2` JSON file using **`internal/kernel` only** (zero dependency on solver/eval/types). | `0` valid certificate<br>`1` invalid/unreadable/tampered certificate (`E_CERT_TAMPERED`, `E_CERT_INVALID`)<br>`2` usage error, or `--strict` with `overall_status == UNKNOWN` |
| `test` | `[path...]` (default `.`) | `--engine=vm` (`vm\|tree`)<br>`--json=false`<br>`--v=false`<br>`--max-steps=10000000`<br>`--max-depth=1024`<br>`--runtime-contracts=false` | Recursively collects `.noe` files and runs `test` blocks on the selected engine. | `0` all passed (or 0 files found)<br>`1` one or more failures / missing path<br>`2` usage/flag error |
| `repl` | *(none)* | `--engine=vm` (`vm\|tree`)<br>`--max-steps=10000000`<br>`--max-depth=1024`<br>`--runtime-contracts=false` | Starts interactive multi-line REPL on stdin/stdout (CLI defaults to `vm`; Go API `repl.Start` defaults to `tree`). | `0` clean exit<br>`1` REPL I/O error<br>`2` flag error |
| `ast` | `<file.noe>` | `--json=false`<br>`--raw=false` | Parses and prints the entry module AST (pretty-printed by default, compact JSON with `--json`, Go `%#v` with `--raw`). | `0` ok<br>`1` load error or empty module<br>`2` usage error |
| `fmt` | `<paths...>` | `--check=false`<br>`--write=false` | Canonically formats `.noe` files (prints formatted source to stdout by default; `--check` prints unified diff; `--write` updates in place; `--check` and `--write` are mutually exclusive). See [cmd/noether/fmt.go](file:///home/antigravity/noether/cmd/noether/fmt.go). | `0` formatted / already canonical<br>`1` `--check` found unformatted files<br>`2` usage/parse/read/write/no-files error |
| `doc` | `<file\|dir\|builtin>` | `--json=false` | Prints doc comments and signatures for a `.noe` file, directory, builtin name, or special keyword `builtins`. See [cmd/noether/doc.go](file:///home/antigravity/noether/cmd/noether/doc.go). | `0` ok (including empty dir)<br>`1` load error or unknown builtin/path<br>`2` usage error |
| `bench` | `<file.noe>` | `--engine=all` (`vm\|tree\|all`)<br>`--workers=""` (e.g. `1,4`)<br>`--runs=5`<br>`--max-steps=10000000`<br>`--max-depth=1024`<br>`--json=false` | Loads, typechecks, and times `--runs` executions. With `--engine=all` compares `tree` vs `vm`. With `--workers=1,4` sweeps `GOMAXPROCS` (`vm` when `--engine=all`). Note: stdout is suppressed only with `--json`. | `0` ok<br>`1` load/type/runtime error<br>`2` usage/flag error |

---

## 3. Interactive REPL Guide

Start the REPL with:

```bash
./bin/noether repl                # default engine: vm
./bin/noether repl --engine=tree  # tree-walker reference oracle
```

Multi-line input is supported automatically whenever `(`, `[`, or `{` remain unclosed (prompt switches from `noether> ` to `   ...> `). Meta-commands work only when the input buffer is empty:

| Command | Aliases | Description |
| --- | --- | --- |
| `:t <expr>` | `:type` | Inspect inferred value/type of expression (e.g., `Qty[Rat, M^1 L^2 T^-2]`). |
| `:dim <expr>` | — | Inspect physical dimension of expression (`1` for dimensionless values). |
| `:ast <expr>` | — | Print parsed AST representation. |
| `:fmt [code]` | — | Format expression/code canonically (defaults to session history). |
| `:engine [vm\|tree]` | — | Show or switch active execution engine mid-session. |
| `:cert [path]` | — | Show schema & session obligations, or write `cert/v1`/`cert/v2` JSON to `path`. |
| `:help` | `:h` | Show help message. |
| `:quit` | `:q`, `:exit` | Exit REPL. |

> **Notes:**
> - On `--engine=vm`, the CLI runs full `types.CheckProgram` on the combined session history for every line.
> - On `--engine=tree` (see [internal/repl/repl.go](file:///home/antigravity/noether/internal/repl/repl.go#L317-L330)), static typechecking runs only on the first line (`history.Len() == 0`).

### Sample Piped Transcript

```bash
printf 'let m: Qty[M] = 2.0 [kg]\nlet v: Qty[L/T] = 3.0 [m/s]\nlet ke = 0.5 * m * v^2\nke\n:t ke\n:dim ke\n:ast 1 + 2 * 3\n:fmt let x=1+2\n:engine\n:engine tree\n:cert\n:help\n:quit\n' | ./bin/noether repl
```

Actual output:

```text
Noether REPL — type :help for commands, :quit to exit.
noether> noether> noether> noether> 9 [M^1 L^2 T^-2]
noether> Qty[Rat, M^1 L^2 T^-2]
noether> M^1 L^2 T^-2
noether> (1 + (2 * 3));

noether> let x = 1 + 2
noether> engine: vm
noether> engine: tree
noether> schema: cert/v1
overall_status: UNKNOWN (0 obligations)
noether> REPL commands:
  :t <expr>        Inspect inferred value/type of expression
  :dim <expr>      Inspect physical dimension of expression
  :ast <expr>      Print parsed AST representation
  :fmt [code]      Format expression/code canonically (defaults to session history)
  :engine [vm|tree] Show or switch execution engine
  :cert [path]     Show session obligations or write cert/v1 or cert/v2 JSON to path
  :help            Show this help message
  :quit            Exit REPL
noether> 
```

---

## 4. Your First Programs (v2.0)

### Math: Collatz Parity Sieve & Bounded Exhaustion

From [examples/01_collatz_sieve.noe](file:///home/antigravity/noether/examples/01_collatz_sieve.noe): proves mod-2^8 affine contraction rules and exhaustively checks `[1, 100000]` with honest `BOUNDED` status.

```bash
./bin/noether run examples/01_collatz_sieve.noe
```

Output (exit `0`, after `W_VC_RUNTIME_GUARD` bounds-check warning on stderr):

```text
Collatz(27): steps = 111 peak = 9232
Collatz sieve (k = 8 ):
  rules: 237 covered: 237 / 256
  status: BOUNDED
  cert valid: true
  rule[ 0 ]: n = 2^8*t + 0 (n >= 2) -> 128*t + 0 < n in 1 steps
  rule[ 1 ]: n = 2^8*t + 1 (n >= 2) -> 192*t + 1 < n in 3 steps
  rule[ 2 ]: n = 2^8*t + 2 (n >= 2) -> 128*t + 1 < n in 1 steps
  rule[ 3 ]: n = 2^8*t + 3 (n >= 2) -> 144*t + 2 < n in 6 steps
  rule[ 4 ]: n = 2^8*t + 4 (n >= 2) -> 128*t + 2 < n in 1 steps
Collatz range [ 1 , 100000 ]:
  max_steps: 350 at n = 77031
  max_peak: 1570824736 at n = 77671
  status: BOUNDED
  cert valid: true
```

### Physics: SI Units & 2D Kepler Symplectic Integrators

From [examples/04_kepler_symplectic.noe](file:///home/antigravity/noether/examples/04_kepler_symplectic.noe): checks SI dimensions at compile time, converts `J` to `Erg`, and compares Euler, RK4, Velocity Verlet, and Yoshida-4 over 100 orbits.

```bash
./bin/noether run examples/04_kepler_symplectic.noe
```

Output (exit `0`):

```text
SI unit check: KE = 9 [J] = 90000000 [Erg]
Kepler 2D comparison (e = 0.6, a = 1, dt = 0.01, 100 orbits / 62832 steps):
method: euler | max_dh: 0.4888397107437521 | end_dh: 0.4880499798092793 | rel_drift: 0.4888397107437521 | drift_slope: 0.00024627960276875377 | max_dl: 0.30913374955879447 | liouville_err: 0.014832515575576966 | status: UNKNOWN
method: rk4 | max_dh: 1.1143257685475305e-06 | end_dh: 1.0876757106093038e-06 | rel_drift: 1.1143257685475305e-06 | drift_slope: 1.730537342666635e-09 | max_dl: 1.9318409427704353e-07 | liouville_err: 7.740467267147721e-09 | status: CHECKED
method: verlet | max_dh: 0.000370680664315004 | end_dh: 0.0003683388655523201 | rel_drift: 0.000370680664315004 | drift_slope: 2.746106889057199e-09 | max_dl: 1.099120794378905e-14 | liouville_err: 1.588951192843524e-12 | status: CHECKED
method: yoshida4 | max_dh: 2.049741765208779e-07 | end_dh: 7.292610959552803e-12 | rel_drift: 2.049741765208779e-07 | drift_slope: -1.7875877867998742e-12 | max_dl: 1.6431300764452317e-14 | liouville_err: 4.410916076835747e-10 | status: CHECKED
```

### CS: Verified Binary Search with Contracts & VM Step Metering

From [examples/07_verified_bsearch.noe](file:///home/antigravity/noether/examples/07_verified_bsearch.noe): uses `requires`, `invariant`, `decreases`, and runtime `steps()` metering on the bytecode VM.

```bash
./bin/noether run examples/07_verified_bsearch.noe
```

Output (exit `0`, after `W_VC_RUNTIME_GUARD` warnings on stderr):

```text
Sorted list length: 16 max iteration bound (ilog2(n)+1): 5
  target: 2 -> index: 0 | iters: 5 | steps: 157
  target: 23 -> index: 5 | iters: 4 | steps: 129
  target: 129 -> index: 11 | iters: 4 | steps: 132
  target: 225 -> index: 15 | iters: 4 | steps: 135
  target: 1 -> index: -1 | iters: 5 | steps: 170
  target: 50 -> index: -1 | iters: 4 | steps: 145
  target: 300 -> index: -1 | iters: 4 | steps: 151
```

### v2.0 Tooling Showcase: `bench`, `fmt`, `doc`, and SVG Export

```bash
# Compare tree vs VM + sweep parallel workers on Ramsey R(3,4) / Schur demo
./bin/noether bench --engine=all --workers=1,4 --runs=3 --json examples/09_ramsey_r34_schur_parallel.noe
```

Sample output (exit `0`):

```json
{
  "avg_run_ms": 1608.9766666666667,
  "engine": "all",
  "file": "examples/09_ramsey_r34_schur_parallel.noe",
  "runs": 3,
  "total_ms": 4826.93,
  "tree_avg_ms": 1608.9766666666667,
  "tree_ms": 4826.93,
  "vm_avg_ms": 1740.4966666666667,
  "vm_ms": 5221.49,
  "vm_speedup": 0.9244354234341404,
  "worker_results": [
    { "engine": "vm", "workers": 1, "total_ms": 7011.161, "avg_run_ms": 2337.0536666666667, "speedup": 1 },
    { "engine": "vm", "workers": 4, "total_ms": 5153.779, "avg_run_ms": 1717.9263333333336, "speedup": 1.3603922480960087 }
  ],
  "workers": [1, 4]
}
```

```bash
# Check canonical formatting across examples and pass fixtures (exit 0)
./bin/noether fmt --check examples/ testdata/pass/

# Look up a v2 builtin signature or extract docs from a .noe file
./bin/noether doc grobner
./bin/noether doc examples/07_verified_bsearch.noe
```

Output:

```text
grobner  [sym, v2]
  grobner(gens: List[Sym], vars: List[Sym|String][, order: String]) -> #{ order, vars, basis, count }
  Compute reduced Grobner basis over Q (grevlex|grlex|lex).
doc examples/07_verified_bsearch.noe (2 entries):
  type SearchResult = { index: Int, iters: Int, work_steps: Int }  // examples/07_verified_bsearch.noe:5
  fn bsearch(a: List[Int], target: Int) -> SearchResult requires sorted(a)  // examples/07_verified_bsearch.noe:7
```

**Standalone SVG export** (used in demos 10, 11, and 12 via `plot_curve_svg`, `plot_heatmap_svg`, and `plot_svg`):

```noether
let vortex_svg = plot_heatmap_svg(#{
    title: "2D Navier-Stokes Double-Shear Vorticity omega(x, y, T)",
    rows: ds.n, cols: ds.n, data: ds.omega, palette: "rdbu", width: 640, height: 560
})
let out_svg = plot_svg("/tmp/noether-certs/11_vortex.svg", vortex_svg)
```

---

## 5. Verifying Proof Certificates (`cert/v1` and `cert/v2`)

Emit a certificate with `--cert`, then validate it independently using `verify-cert` (`internal/kernel` only):

```bash
# cert/v1: Ramsey R(3,3) SAT/RUP demo (exit 0)
./bin/noether run --cert /tmp/ramsey.cert.json examples/06_ramsey_r33_rup.noe
./bin/noether verify-cert /tmp/ramsey.cert.json
# -> VALID: /tmp/ramsey.cert.json (REFUTED, 3 obligations, digest=0fb205144f267119)

# cert/v2: Grobner ideal membership & Krawczyk demo (exit 0)
./bin/noether run --cert /tmp/grobner.cert.json examples/08_grobner_geometry_proof.noe
./bin/noether verify-cert --json /tmp/grobner.cert.json
```

`verify-cert --json` output for the `cert/v2` file:

```json
{
  "digest": "f658f1b935ad4b639060f5ee09c0a359171766e9284b78ca960e26005ebdd607",
  "obligations": 25,
  "overall_status": "CHECKED",
  "schema": "cert/v2",
  "valid": true
}
```

Using `prove` prints the per-obligation summary and exits `1` when `overall_status` is `REFUTED`:

```bash
./bin/noether prove --cert /tmp/ramsey.prove.cert.json examples/06_ramsey_r33_rup.noe
```

```text
overall_status: REFUTED (3 obligations)
  [PROVED] sat_1 (SatModel): solve_cnf
  [REFUTED] unsat_2 (SatUnsatRup): solve_cnf
  [PROVED] sat_3 (SatModel): solve sat
```

Clean up temporary files: `rm -f /tmp/ramsey.cert.json /tmp/grobner.cert.json /tmp/ramsey.prove.cert.json`.

### Tamper & Forgery Rejection

`verify-cert` checks both the SHA-256 kernel digest (`E_CERT_TAMPERED`) and the mathematical validity of every proof rule (`E_CERT_INVALID`), even when a forged `cert/v2` carries a matching digest. All three commands below exit `1`:

```bash
# Digest mismatch (cert/v1)
./bin/noether verify-cert testdata/fail/05_tampered_rup_cert.json
# error[E_CERT_TAMPERED]: digest mismatch: expected e4e5894d9f5cf21fc3dbadcfc5019f71a3cad52a7558aa198316be74f33f3b3e, got deadbeefdeadbeefdeadbeefdeadbeefdeadbeefdeadbeefdeadbeefdeadbeef (:0:0)

# Digest-valid forged Grobner ideal certificate (cert/v2)
./bin/noether verify-cert testdata/fail/07_tampered_grobner_cert.json
# error[E_CERT_INVALID]: [grobner_ideal_tampered_1] GrobnerIdeal identity failed: target - Σ cofactors[j]*gens[j] != 0 (:0:0)

# Digest-valid forged SMT Farkas certificate (cert/v2)
./bin/noether verify-cert testdata/fail/08_forged_smt_farkas_cert.json
# error[E_CERT_INVALID]: [smt_farkas_forged_1] SmtUnsat lemma 0 (farkas): y^T A[0] = 1 != 0 (:0:0)
```

---

## 6. Reading Diagnostics

### Dimensional Analysis Mismatch (`E_DIM_MISMATCH`)

```bash
./bin/noether check testdata/fail/01_unit_mismatch_kepler.noe
```

```text
error[E_DIM_MISMATCH]: cannot apply "-" to incompatible dimensions L^2*M*T^-2 and L^2*T^-2
 --> /home/antigravity/noether/testdata/fail/01_unit_mismatch_kepler.noe:9:9
   |
 9 | let E = 0.5 * m * v^2 - G * M / r
   |         ^^^^^^^^^^^^^^^^^^^^^^^^^
   = expected: L^2*M*T^-2
   = actual:   L^2*T^-2
   = dim_diff: {M: +1}
   = hint: check missing/extra factor of dimension M^+1
```

(Exit `1`.)

### Refuted Theorem / Counterexample (`E_VC_REFUTED`)

```bash
./bin/noether check testdata/fail/04_refinement_unsound.noe
```

```text
error[E_VC_REFUTED]: verification condition (theorem) refuted: theorem bad: (x >= 0)
 --> /home/antigravity/noether/testdata/fail/04_refinement_unsound.noe:3:1
   |
 3 | theorem bad(x: Int) { x >= 0 } by auto
   | ^^^^^^^
   = proof_status: REFUTED
   = counterexample: {x = -1}
```

(Exit `1`, both with and without `--strict`.)

### Parallel Mutable Capture Safety (`E_PAR_MUTABLE_CAPTURE`)

```bash
./bin/noether check testdata/fail/11_par_map_mutable_capture.noe
```

```text
error[E_PAR_MUTABLE_CAPTURE]: closure passed to par_map captures outer mutable binding "acc"
 --> /home/antigravity/noether/testdata/fail/11_par_map_mutable_capture.noe:4:33
   |
 4 | let out = par_map([1, 2, 3, 4], |x: Int| {
   |                                 ^
   = hint: use an immutable `let` binding, pass state as a parameter, or use `par_reduce` instead
```

(Exit `1`.)

Pass `--json` to any checking/running command for machine-readable diagnostics.

---

## 7. Next Steps

- [docs/LANGUAGE_SPEC.md](file:///home/antigravity/noether/docs/LANGUAGE_SPEC.md) — Full grammar, type system, SI dimensions, and contract semantics.
- [docs/FRONTIER_COOKBOOK.md](file:///home/antigravity/noether/docs/FRONTIER_COOKBOOK.md) — End-to-end recipes for SAT/RUP, SOS, Gröbner, quantum, PDE, RevAD, and BMC/LIA.
- [docs/ARCHITECTURE_V2.md](file:///home/antigravity/noether/docs/ARCHITECTURE_V2.md) — v2.0 bytecode VM, parallel determinism, `cert/v2`, and formatter/doc architecture.
- [docs/BUILTINS_V2.md](file:///home/antigravity/noether/docs/BUILTINS_V2.md) — Complete v2.0 builtin function reference.
- [docs/BUILTINS.md](file:///home/antigravity/noether/docs/BUILTINS.md) — Core v1 builtin function reference.
- [docs/ARCHITECTURE.md](file:///home/antigravity/noether/docs/ARCHITECTURE.md) — v1 compiler pipeline, proof kernel boundary, and tree-walker internals.
- [examples/README.md](file:///home/antigravity/noether/examples/README.md) — Guide to all 13 frontier demo programs.
- [testdata/MANIFEST.md](file:///home/antigravity/noether/testdata/MANIFEST.md) — Inventory of positive and negative soundness fixtures.
