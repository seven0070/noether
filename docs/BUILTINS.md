# Noether — Canonical Builtins, Record Fields & Diagnostic Codes

> Companion contract to [ARCHITECTURE.md](ARCHITECTURE.md). All `dev-*`, `ops-demos`, and `ops-negtests` workers MUST match these exact names, argument orders, result record fields, and diagnostic codes.

## 1. Epistemic `ProofStatus` Literals
Built-in constants of type `ProofStatus`:
- `PROVED` — exact deductive proof verified by `internal/kernel` (or `SAT` model verified by `sat/rup.VerifyModel`).
- `REFUTED` — verified concrete counterexample witness (or `UNSAT` RUP trace verified by `sat/rup.VerifyUNSAT`).
- `CERTIFIED` — outward-rounded interval enclosure (`lo <= exact <= hi`).
- `BOUNDED` — exhaustive finite-range check ONLY (never promoted to unbounded `PROVED`).
- `CHECKED` — runtime assertion / float64 tolerance monitor (never promoted to `PROVED`/`CERTIFIED`).
- `UNKNOWN` — incomplete, budget exhausted, or unproved.

## 2. Reasoning & Solver Result Records

### `prove expr [by strategy]` / `certify expr [by strategy]` / `check expr [for x in range]`
Returns a record:
```noether
{
  status: ProofStatus,   // PROVED | REFUTED | CERTIFIED | BOUNDED | CHECKED | UNKNOWN
  rule: String,          // "PolyEq"|"LinArith"|"IntervalBound"|"SatUnsatRup"|"SatModel"|"BoundedForall"|"Induction1D"|"PrimeCert"|"SOS"|"Refl"|...
  goal: String,          // canonical goal string
  cert: Cert,            // kernel-verifiable proof certificate (usable with --cert & verify-cert)
  witness: String,       // human-readable counterexample / interval / root witness ("" if none)
}
```
Notice: `res.status` is a `ProofStatus`, `res.cert` is a `Cert`.

### `solve sat { vars a, b; ...; formula }`
Returns a record:
```noether
{
  status: ProofStatus,      // PROVED (SAT verified) | REFUTED (UNSAT RUP verified) | UNKNOWN
  sat: Bool,                // true if satisfiable, false if unsat
  model: Map[String, Bool], // satisfying assignment when sat == true (empty otherwise)
  cert: Cert,               // SatModel (when sat) or SatUnsatRup (when unsat)
  decisions: Int,           // CDCL decision count
  conflicts: Int,           // CDCL conflict count
  rup_clauses: Int,         // number of RUP clauses in UNSAT proof (0 when sat)
}
```
`solve csp { var x in lo..hi; ...; constraint }` returns the same shape with `model: Map[String, Int]`.

### `simulate H { method: ..., state: ..., params: ..., dt: ..., steps: ..., invariants: [...] }`
Allowed options in config block:
- `method`: string or ident `euler` | `rk4` | `verlet` | `yoshida4` (default `yoshida4`)
- `state`: map `#{ q: ..., p: ... }` (for 1-DOF) or `#{ q: [...], p: [...] }` / `#{ x: ..., y: ..., px: ..., py: ... }` (multi-DOF pairs `q_i, p_i` matching `H` coordinates). Quantities `Qty[D]` have their SI units validated against `H` and extracted to SI base floats for the float64 stepper.
- `params`: map `#{ m: ..., k: ... }` (optional; default `#{}`).
- `dt`: `Qty[T]` or `Float`/`Rat` time step.
- `steps`: `Int` number of steps (`> 0`).
- `invariants`: list of symbolic expressions (e.g. `[H]`) or `["H", "L", "P"]` (optional; `H` monitored by default).
- `tol`: float/rat drift tolerance (optional; default `1e-3`).

Returns a record:
```noether
{
  status: ProofStatus,        // CHECKED (within tol) or UNKNOWN (if DRIFT_VIOLATION)
  method: String,             // "euler" | "rk4" | "verlet" | "yoshida4"
  steps: Int,
  h0: Float,                  // initial Hamiltonian energy
  h_end: Float,               // final Hamiltonian energy
  max_dh: Float,              // max |H(t) - H(0)|
  end_dh: Float,              // |H(end) - H(0)|
  rel_drift: Float,           // max |dH| / max(1, |H0|)
  drift_slope: Float,         // linear slope of |dH(t)| vs t
  max_dp: Float,              // max |P(t) - P(0)| (0 if single body central potential)
  max_dl: Float,              // max |L(t) - L(0)| (angular momentum q x p)
  liouville_err: Float,       // |det(Phi) - 1|
  symplectic_err: Float,      // ||Phi^T J Phi - J||_inf
  drift_violation: Bool,      // true if max_dh > tol
  final_state: Map[String, Float],
  cert: Cert,                 // CHECKED record (never promoted to CERTIFIED)
}
```

## 3. Core Numeric, Interval & Number Theory Builtins
| Builtin | Signature | Description |
|---|---|---|
| `print(...)` / `println(...)` | `fn(...) -> ()` | Print values to stdout |
| `len(x)` | `fn(String\|List\|Map\|Tuple) -> Int` | Length |
| `str(x)` | `fn(T) -> String` | String representation |
| `assert(cond[, msg])` | `fn(Bool[, String]) -> ()` | Runtime assertion (exits non-zero on false) |
| `assert_eq(a, b[, msg])` | `fn(T, T[, String]) -> ()` | Exact equality assertion |
| `idiv(a, b)` | `fn(Int, Int) -> Int` | Truncated integer quotient (`b != 0`) |
| `floor_div(a, b)` | `fn(Int, Int) -> Int` | Floor integer quotient (`b != 0`) |
| `abs(x)` | `fn(Num\|Qty) -> Num\|Qty` | Absolute value (preserves type & dim) |
| `min(a, b)` / `max(a, b)` | `fn(Num, Num) -> Num` | Exact min/max |
| `floor(x)` / `ceil(x)` | `fn(Rat\|Float) -> Int` | Floor/ceiling to `Int` |
| `ilog2(n)` | `fn(Int) -> Int` | Exact `floor(log2(n))` for `n >= 1` |
| `int(x)` | `fn(Int\|Rat\|String\|Bool) -> Int` | Explicit conversion (truncates `Rat`) |
| `rat(p[, q])` | `fn(Int[, Int]) -> Rat` | Construct exact `Rat` (`p/q`, default `q=1`) |
| `num(q)` / `den(q)` | `fn(Rat) -> Int` | Numerator / denominator of canonical `Rat` |
| `to_float(x)` | `fn(Int\|Rat\|Float) -> Float` | Explicit lossy conversion to `Float` |
| `rat_exact_ieee(f)` | `fn(Float) -> Rat` | Explicit exact dyadic rational from IEEE-754 `f64` |
| `interval(lo[, hi[, prec]])` | `fn(Int\|Rat[, Int\|Rat[, Int]]) -> Interval` | Outward-rounded interval (default `hi=lo`, `prec=128`) |
| `interval_from_float(f)` | `fn(Float) -> Interval` | Explicit point interval from `Float` |
| `interval_ulp(f)` | `fn(Float) -> Interval` | Explicit `[next_down(f), next_up(f)]` enclosure |
| `lo(iv)` / `hi(iv)` / `midpoint(iv)` / `width(iv)` | `fn(Interval) -> Float` | Explicit endpoint/midpoint/width extraction |
| `iv_pi([prec])` / `iv_e([prec])` | `fn([Int]) -> Interval` | Certified outward-rounded `pi` / `e` |
| `sqrt(x)` | `fn(Float\|Interval\|Rat\|Qty\|Sym) -> ...` | Square root (halves dim exponent; `Interval` outward-rounded) |
| `pow(x, r)` | `fn(Num\|Qty\|Sym, Int\|Rat) -> ...` | Power (same as `x^r`) |
| `sin/cos/tan/exp/ln(x)` | `fn(Float\|Interval\|Dual\|Sym) -> ...` | Dimensionless only (`E_DIM_NOT_DIMENSIONLESS` on `Qty` with dim != 1) |
| `gcd(a, b)` / `xgcd(a, b)` | `fn(Int, Int) -> Int \| (Int, Int, Int)` | Exact GCD / extended GCD `(g, x, y)` |
| `mod_inv(a, m)` | `fn(Int, Int) -> Int` | Modular inverse (`gcd(a, m) == 1`) |
| `pow_mod(a, e, m)` | `fn(Int, Int, Int) -> Int` | Modular exponentiation |
| `is_prime(n)` | `fn(Int) -> { status: String, cert: Cert }` | `"PROVED_PRIME"` (`<2^64` det MR), `"PROBABILISTIC_PRIME"` (BPSW `>=2^64`), or `"COMPOSITE"` |
| `prime_cert(n[, witnesses])` | `fn(Int[, ...]) -> { status: ProofStatus, prime_status: String, cert: Cert }` | Kernel-verified Pratt/deterministic prime proof |
| `prime_gaps(lo, hi)` | `fn(Int, Int) -> { count: Int, max_gap: Int, gap_start: Int, gap_end: Int }` | Exact prime gap scan over `[lo, hi]` |
| `collatz_steps(n)` | `fn(Int) -> { steps: Int, peak: Int }` | Exact overflow-free Collatz trajectory stats |
| `collatz_sieve(k)` | `fn(Int) -> { k: Int, rule_count: Int, covered_residues: Int, total_residues: Int, rules: [String], status: ProofStatus, cert: Cert }` | Kernel-checked mod-2^k affine contraction rules |
| `collatz_range(lo, hi)` | `fn(Int, Int) -> { lo: Int, hi: Int, max_steps: Int, max_steps_n: Int, max_peak: Int, max_peak_n: Int, status: ProofStatus, cert: Cert }` | Exhaustive zero-overflow `BOUNDED` Collatz verification |
| `bisect_root(expr, var, lo, hi, tol)` | `fn(Sym, Sym\|String, Int\|Rat, Int\|Rat, Int\|Rat) -> { status: ProofStatus, root: Interval, width: Float, iters: Int, cert: Cert }` | Certified outward-rounded root isolation (Interval Newton + bisection) |
| `verify_sos(poly, terms, lower_bound)` | `fn(Sym, List[(Rat, Sym)], Rat) -> { status: ProofStatus, cert: Cert }` | Kernel-verified `Q`-SOS identity `poly - lower_bound == sum c_i * q_i^2` (`c_i >= 0`) |

## 4. Symbolic CAS, AD & Analytical Mechanics Builtins
| Builtin | Signature | Description |
|---|---|---|
| `diff(expr, var)` | `fn(Sym, Sym\|String) -> Sym` | Exact symbolic derivative |
| `grad(expr, vars)` | `fn(Sym, List[Sym]) -> List[Sym]` | Symbolic gradient |
| `jacobian(exprs, vars)` | `fn(List[Sym], List[Sym]) -> List[List[Sym]]` | Symbolic Jacobian |
| `hessian(expr, vars)` | `fn(Sym, List[Sym]) -> List[List[Sym]]` | Symbolic Hessian |
| `taylor(expr, var, x0, order)` | `fn(Sym, Sym\|String, Int\|Rat\|Sym, Int) -> Sym` | Exact Taylor polynomial |
| `simplify(expr)` | `fn(Sym) -> Sym` | Canonical simplification |
| `poly_eq(lhs, rhs)` | `fn(Sym, Sym) -> { status: ProofStatus, residual: Sym, witness: String, cert: Cert }` | Exact multivariate `Poly`/`Frac` zero test |
| `subst(expr, env_map)` | `fn(Sym, Map[String, Num\|Sym]) -> Sym\|Num` | Substitution |
| `eval_sym(expr, env_map)` | `fn(Sym, Map[String, Num]) -> Num` | Exact/interval/float evaluation |
| `dual(val, deriv)` | `fn(Num\|Qty, Num\|Qty) -> Dual` | Forward-mode unit-preserving dual number |
| `dual_val(d)` / `dual_deriv(d)` | `fn(Dual) -> Num\|Qty` | Extract value / derivative |
| `euler_lagrange(L, qs, qds)` | `fn(Sym, List[Sym], List[Sym]) -> List[Sym]` | `d/dt(dL/dqd) - dL/dq` |
| `legendre(L, qs, qds, ps)` | `fn(Sym, List[Sym], List[Sym], List[Sym]) -> Sym` | Exact Bareiss Legendre transform `L -> H` |
| `hamilton_eqs(H, qs, ps)` | `fn(Sym, List[Sym], List[Sym]) -> { qd: List[Sym], pd: List[Sym] }` | Hamilton's equations |
| `poisson(f, g, qs, ps)` | `fn(Sym, Sym, List[Sym], List[Sym]) -> Sym` | Canonical Poisson bracket `{f, g}` |
| `buckingham_pi(vars_map)` | `fn(Map[String, Qty]) -> { rank: Int, num_groups: Int, groups: List[Map[String, Rat]], formatted: List[String], status: ProofStatus, cert: Cert }` | Exact `Q` RREF dimensionless nullspace groups |

## 5. List / Collection / Complexity Builtins
- `push(list, val) -> List` (returns new list), `slice(list, lo, hi) -> List`, `range(lo, hi) -> List[Int]` (half-open `[lo, hi)`), `map(list, fn) -> List`, `filter(list, fn) -> List`, `fold(list, init, fn) -> T`, `sorted(list) -> Bool`
- `keys(map) -> List`, `values(map) -> List`, `has_key(map, k) -> Bool`, `get(map, k[, default]) -> V`, `set(map, k, v) -> Map`
- `steps() -> Int` — current execution meter step count (for CS complexity demos)
- `verify_cert(cert) -> Bool` — re-verifies a `Cert` inside `internal/kernel`
- `ramsey_cnf(n, r, s)` — helper building typed boolean SAT CNF for `R(r, s)` 2-coloring of `K_n` (returns `{ vars, clauses, num_vars, num_clauses }`)
- `solve_cnf(num_vars, clauses)` — runs built-in CDCL SAT + isolated RUP/model verification, returning the standard `solve sat` record
- `is_sat(res)` / `status_of(res)` — convenience accessors
- `append_str(a, b)` / `fmt(...)` — formatting

## 6. Canonical Diagnostic Codes
- Lexer/Parser/Loader: `E_LEX_INVALID`, `E_PARSE_SYNTAX`, `E_IMPORT_NOT_FOUND`, `E_IMPORT_CYCLE`
- Types/Promotion/Match: `E_TYPE_MISMATCH`, `E_PROMO_UNCERTIFIED`, `E_UNDEFINED`, `E_IMMUTABLE`, `E_ARITY`, `E_MATCH_NONEXHAUSTIVE`, `E_INTERVAL_COERCE`
- Dimensions: `E_DIM_MISMATCH` (`dim_diff` map required), `E_DIM_NOT_DIMENSIONLESS`, `E_DIM_NONCONST_EXP`, `E_DIM_UNKNOWN_UNIT`
- Verification/Contracts: `E_VC_UNPROVED` (`proof_status: UNKNOWN`), `E_VC_REFUTED` (`counterexample` map), `W_VC_RUNTIME_GUARD`
- Kernel/Cert: `E_CERT_INVALID`, `E_CERT_TAMPERED`, `E_CERT_UNKNOWN_RULE`, `E_CERT_PROMOTION_FORBIDDEN`
- Runtime: `E_RUNTIME_DIV_ZERO`, `E_RUNTIME_ASSERT`, `E_RUNTIME_DOMAIN`, `E_RUNTIME_BOUNDS`, `E_STEP_LIMIT`, `E_STACK_OVERFLOW`

## 7. Noether v2.0 Extensions (Cross-Reference)

> Full signatures, argument orders, return record fields, and optional config keys for v2.0 live in [BUILTINS_V2.md](BUILTINS_V2.md) (companion to [ARCHITECTURE_V2.md](ARCHITECTURE_V2.md)). Every v1.0 builtin, return shape, diagnostic code, and `cert/v1` rule above remains intact and backward-compatible.

### 7.1 v2.0 Builtin Groups Summary
| Group | Package(s) | Canonical Builtins |
|---|---|---|
| Deterministic Parallel | `internal/par` | `par_map`, `par_filter`, `par_reduce`, `par_range` |
| Complex & Certified Inverse-Trig/Hyperbolic | `internal/num` | `complex`, `complex_iv`, `complex_f64`, `c_re`, `c_im`, `c_conj`, `c_abs2`, `c_abs`, `c_arg`, `c_exp`, `c_sqrt`, `iv_atan`, `iv_atan2`, `iv_tanh` |
| Dimension-Aware Tensors & Radix-2 FFT | `internal/tensor` | `tensor`, `zeros`, `ones`, `eye`, `reshape`, `transpose`, `matmul`, `dot`, `einsum`, `t_norm`, `t_sum`, `t_mean`, `fft1d`, `ifft1d`, `fft2d`, `ifft2d` |
| Reverse-Mode AD | `internal/revad` | `rev_grad`, `rev_jacobian`, `rev_hessian` |
| Gröbner Basis & Exact/Certified Linear Algebra | `internal/sym`, `internal/linalg` | `grobner`, `ideal_mem`, `nullstellensatz`, `mat_det`, `mat_rref`, `mat_inv`, `mat_nullspace`, `mat_solve`, `mat_charpoly`, `krawczyk_solve` |
| Combinatorics, SMT, ODE Enclosure & BMC | `internal/smt`, `internal/ode`, `internal/bmc` | `schur_cnf`, `smt_solve`, `ode_enclose`, `bmc_check`, `synthesize` |
| Quantum & Continuum PDE | `internal/quantum`, `internal/pde` | `pauli_x`, `pauli_y`, `pauli_z`, `kron`, `is_hermitian`, `is_unitary`, `commutator`, `expect`, `heisenberg_check`, `schrodinger_split_step`, `schrodinger_cn`, `pde_heat_1d`, `pde_wave_1d`, `pde_burgers_1d`, `navier_stokes_2d` |
| Mathematical qubit and bioelectric models | `internal/eval` | `qubit_model`, `qubit_apply`, `bioelectric_model` (models that can represent those phenomena; not hardware or living cells) |
| Scientific Plot Export | `internal/plot` | `plot_svg`, `plot_curve_svg`, `plot_heatmap_svg` |

See [BUILTINS_V2.md](BUILTINS_V2.md) for exact parameter types, optional arguments, spec map fields, and return record schemas.

### 7.2 New `cert/v2` Kernel Rules
Certificates emitted with `"schema": "cert/v2"` add 11 independently verified rules in `internal/kernel` (strictly rejected inside `"schema": "cert/v1"` certificates with `E_CERT_INVALID`):
- **Algebra & Linear Algebra:** `GrobnerIdeal` (`PROVED`), `Nullstellensatz` (`PROVED`), `MatCert` (`PROVED` for exact `Q` witnesses / `CERTIFIED` for Krawczyk interval solve)
- **SMT & Loop Verification:** `SmtUnsat` (`PROVED`), `SmtModel` (`PROVED` / `REFUTED`), `LoopInvariant` (`Combine(...)` over sub-proofs)
- **ODE, Quantum & PDE:** `OdeEnclosure` (`CERTIFIED`), `QuantumCert` (`PROVED` for `ComplexRat` / `CERTIFIED` for `ComplexIV` / `CHECKED` for `ComplexFloat`), `PdeMonitor` (`CHECKED`)
- **Bounded Model Checking & Synthesis:** `BmcCert` (`REFUTED` / `BOUNDED` / `PROVED`), `SynthCert` (`PROVED` / `BOUNDED`)

### 7.3 New v2.0 Diagnostic Codes
- Parallelism: `E_PAR_MUTABLE_CAPTURE` — closure passed to `par_*` captures/writes an outer `let mut` binding
- Tensors & FFT: `E_SHAPE_MISMATCH` — incompatible tensor/matrix shapes; `E_FFT_SIZE` — FFT/IFFT size is not a positive power of 2
- Continuum & Quantum: `E_CFL_VIOLATION` — PDE/Navier-Stokes CFL stability condition exceeded; `E_UNITARY_VIOLATION` — non-unitary or non-Hermitian quantum operator check failed
- VM & RevAD: `E_OOM` — VM allocation budget exceeded; `E_REVAD_INVALID_VAR` — invalid tape variable passed to RevAD

See [BUILTINS_V2.md §1](BUILTINS_V2.md#1-new-v2-diagnostic-codes) for full diagnostic context.

