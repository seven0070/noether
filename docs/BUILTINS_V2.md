# Noether v2.0 — Canonical v2 Builtins, Return Fields & Diagnostic Codes

> Companion contract to [ARCHITECTURE_V2.md](ARCHITECTURE_V2.md) and v1 [BUILTINS.md](BUILTINS.md).
> All `dev2-*`, `ops2-demos-*`, `ops2-negtests`, and `ops2-docs-sync` workers MUST match these exact names, argument orders, return record fields, and diagnostic codes.

## 1. New v2 Diagnostic Codes
- `E_PAR_MUTABLE_CAPTURE` — closure passed to `par_*` captures/writes an outer `let mut` binding
- `E_SHAPE_MISMATCH` — incompatible tensor/matrix shapes
- `E_FFT_SIZE` — FFT/IFFT size is not a positive power of 2
- `E_CFL_VIOLATION` — PDE/Navier-Stokes CFL stability condition exceeded
- `E_UNITARY_VIOLATION` — non-unitary or non-Hermitian quantum operator check failed
- `E_OOM` — VM allocation budget exceeded
- `E_REVAD_INVALID_VAR` — invalid tape variable passed to RevAD

## 2. Deterministic Parallel Primitives (`internal/par`)
| Builtin | Signature | Behavior |
|---|---|---|
| `par_map(xs, fn[, workers])` | `fn(List[T], fn(T)->U[, Int]) -> List[U]` | Deterministic parallel map; rejects outer `let mut` capture (`E_PAR_MUTABLE_CAPTURE`) |
| `par_filter(xs, fn[, workers])` | `fn(List[T], fn(T)->Bool[, Int]) -> List[T]` | Deterministic parallel filter preserving order |
| `par_reduce(xs, init, combine[, workers])` | `fn(List[T], U, fn(U, U)->U[, Int]) -> U` | Balanced binary tree reduction over chunks + left-fold with `init` |
| `par_range(lo, hi, fn[, workers])` | `fn(Int, Int, fn(Int)->U[, Int]) -> List[U]` | Half-open `[lo, hi)` deterministic parallel map |

`workers` defaults to `0` (`min(GOMAXPROCS, 64)`); negative `workers` raises `E_RUNTIME_DOMAIN`.

## 3. Complex Numbers & Certified Inverse-Trig/Hyperbolic (`internal/num`)
| Builtin | Signature | Behavior |
|---|---|---|
| `complex(re, im)` | `fn(Int\|Rat, Int\|Rat) -> Complex` | Exact `ComplexRat` |
| `complex_iv(re, im)` | `fn(Interval\|Int\|Rat, Interval\|Int\|Rat) -> Complex` | Certified outward-rounded `ComplexIV` |
| `complex_f64(re, im)` | `fn(Float, Float) -> Complex` | Explicit IEEE-754 `ComplexFloat` |
| `c_re(z)` / `c_im(z)` | `fn(Complex) -> Rat\|Interval\|Float` | Real / imaginary part (preserves exactness) |
| `c_conj(z)` | `fn(Complex) -> Complex` | Complex conjugate |
| `c_abs2(z)` | `fn(Complex) -> Rat\|Interval\|Float` | Squared modulus `re^2 + im^2` |
| `c_abs(z)` | `fn(Complex) -> Interval\|Float` | Modulus `sqrt(re^2 + im^2)` |
| `c_arg(z)` | `fn(Complex) -> Interval\|Float` | Phase angle via `IVAtan2`/`atan2` |
| `c_exp(z)` / `c_sqrt(z)` | `fn(Complex) -> Complex` | Complex exponential / principal square root |
| `iv_atan(iv)` | `fn(Interval\|Int\|Rat) -> Interval` | Certified outward-rounded `atan` |
| `iv_atan2(y, x)` | `fn(Interval\|Int\|Rat, Interval\|Int\|Rat) -> Interval` | Certified outward-rounded `atan2` |
| `iv_tanh(iv)` | `fn(Interval\|Int\|Rat) -> Interval` | Certified outward-rounded `tanh` |

## 4. Dimension-Aware Tensors & Radix-2 FFT (`internal/tensor`)
| Builtin | Signature | Behavior |
|---|---|---|
| `tensor(data[, shape])` | `fn(List, [List[Int]]) -> Tensor` | Flat row-major tensor (1D or nested list inferred if `shape` omitted) |
| `zeros(shape)` / `ones(shape)` | `fn(List[Int]) -> Tensor` | Zero/one-filled tensor |
| `eye(n)` | `fn(Int) -> Tensor` | `n x n` identity tensor |
| `reshape(t, shape)` | `fn(Tensor, List[Int]) -> Tensor` | Reshape (supports one `-1`) |
| `transpose(t[, axes])` | `fn(Tensor[, List[Int]]) -> Tensor` | 2D or general axis permutation |
| `matmul(a, b)` | `fn(Tensor, Tensor) -> Tensor` | 2D or batched matrix multiplication (`E_SHAPE_MISMATCH`/`E_DIM_MISMATCH`) |
| `dot(a, b)` | `fn(Tensor, Tensor) -> Float` | 1D dot product |
| `einsum(spec, ...ts)` | `fn(String, ...Tensor) -> Tensor` | Einstein contraction (e.g. `"ij,jk->ik"`, `"ii->"`) |
| `t_norm(t)` / `t_sum(t)` / `t_mean(t)` | `fn(Tensor) -> Float` | L2 norm / sum / mean |
| `fft1d(xs)` / `ifft1d(xs)` | `fn(List[Complex\|Float]) -> List[Complex]` | 1D radix-2 Cooley-Tukey FFT/IFFT (`E_FFT_SIZE` if not `2^m`) |
| `fft2d(xs, rows, cols)` / `ifft2d(xs, rows, cols)` | `fn(List[Complex\|Float], Int, Int) -> List[Complex]` | 2D radix-2 FFT/IFFT (`E_FFT_SIZE` if not `2^m`) |

## 5. Reverse-Mode AD (`internal/revad`)
| Builtin | Signature | Return |
|---|---|---|
| `rev_grad(fn, x)` | `fn(fn(List[Var])->Var, List[Float\|Rat\|Int])` | `#{ value: Float, grad: List[Float], status: CHECKED }` |
| `rev_jacobian(fn, x)` | `fn(fn(List[Var])->List[Var], List[Float\|Rat\|Int])` | `#{ values: List[Float], jacobian: List[List[Float]], status: CHECKED }` |
| `rev_hessian(fn, x)` | `fn(fn(List[Var])->Var, List[Float\|Rat\|Int])` | `#{ hessian: List[List[Float]], status: CHECKED }` |

*(Inside `fn`, tape variables support `+`, `-`, `*`, `/`, `^`, `sqrt`, `sin`, `cos`, `exp`, `ln`, `tanh` transparently via the active tape!)*

## 6. Gröbner Basis & Exact/Certified Linear Algebra (`internal/sym`, `internal/linalg`)
All exact matrices are `List[List[Int|Rat]]`.
| Builtin | Signature | Return |
|---|---|---|
| `grobner(gens, vars[, order])` | `fn(List[Sym], List[Sym\|String][, String])` | `#{ order: String, vars: List[String], basis: List[Sym], count: Int }` (`order`: `"grevlex"`\|`"grlex"`\|`"lex"`) |
| `ideal_mem(gens, vars, target[, order])` | `fn(List[Sym], List[Sym\|String], Sym[, String])` | `#{ member: Bool, cofactors: List[Sym], remainder: Sym, status: ProofStatus, cert: Cert }` (`PROVED` w/ `RuleGrobnerIdeal` when `member == true`, `REFUTED` otherwise) |
| `nullstellensatz(gens, vars[, order])` | `fn(List[Sym], List[Sym\|String][, String])` | `#{ inconsistent: Bool, cofactors: List[Sym], status: ProofStatus, cert: Cert }` (`PROVED` w/ `RuleNullstellensatz` when `inconsistent == true`) |
| `mat_det(a)` | `fn(Mat)` | `#{ det: Rat, status: PROVED, cert: Cert }` (`MatCert` LU) |
| `mat_rref(a)` | `fn(Mat)` | `#{ rref: Mat, rank: Int, pivots: List[Int], status: PROVED, cert: Cert }` |
| `mat_inv(a)` | `fn(Mat)` | `#{ inv: Mat, status: PROVED, cert: Cert }` |
| `mat_nullspace(a)` | `fn(Mat)` | `#{ basis: Mat, nullity: Int, status: PROVED, cert: Cert }` |
| `mat_solve(a, b)` | `fn(Mat, Vec)` | `#{ x: Vec, status: PROVED, cert: Cert }` |
| `mat_charpoly(a)` | `fn(Mat)` | `#{ coeffs: List[Rat], status: PROVED, cert: Cert }` (`n+1` LU witnesses) |
| `krawczyk_solve(a_iv, b_iv[, prec])` | `fn(MatIV, VecIV[, Int])` | `#{ box: List[Interval], unique: Bool, iters: Int, status: ProofStatus, cert: Cert }` (`CERTIFIED` when `unique == true`, `UNKNOWN` otherwise) |

## 7. Combinatorics, SMT, Certified ODE Enclosure & BMC (`internal/smt`, `internal/ode`, `internal/bmc`)
| Builtin | Signature | Return |
|---|---|---|
| `schur_cnf(n, colors)` | `fn(Int, Int)` | `#{ vars: Int, num_vars: Int, num_clauses: Int, clauses: List[List[Int]] }` (raw, zero sym-break!) |
| `smt_solve(spec)` | `fn(Map)` | `#{ status: ProofStatus, sat: Bool, model: Map, rat_env: Map, lemmas: Int, rup_clauses: Int, cert: Cert }` (`PROVED` / `REFUTED` / `UNKNOWN`) |
| `ode_enclose(spec)` | `fn(Map)` | `#{ status: ProofStatus, verified: Bool, steps: Int, t_end: Interval, y_end: List[Interval], widths: List[Float], cert: Cert }` (`CERTIFIED` w/ `RuleOdeEnclosure`!) |
| `bmc_check(spec)` | `fn(Map)` | `#{ status: ProofStatus, mode: String, bound: Int, trace: List[Map], failing_step: Int, cert: Cert }` (`spec.model`: `"mutex_buggy"`\|`"mutex_fixed"` or custom; `spec.mode`: `"bmc"`\|`"k_induction"`; `spec.k`: `Int`) |
| `synthesize(spec)` | `fn(Map)` | `#{ status: ProofStatus, candidate: String, params: Map, iterations: Int, counterexamples: Int, cert: Cert }` |

*(Note on `ode_enclose(spec)`: `#{ rhs: List[Sym], vars: List[Sym|String], t_var: String?, t0: Interval|Rat|Int, y0: List[Interval|Rat|Int], dt: Rat|Int, steps: Int, order: Int?, prec: Int? }`.)*

## 8. Quantum & Continuum PDE Engines (`internal/quantum`, `internal/pde`)
| Builtin | Signature | Return |
|---|---|---|
| `pauli_x()` / `pauli_y()` / `pauli_z()` | `fn() -> MatComplex` | Exact 2x2 `ComplexRat` Pauli matrix (list of lists of `Complex`) |
| `kron(a, b)` | `fn(MatComplex, MatComplex) -> MatComplex` | Kronecker product |
| `is_hermitian(a)` | `fn(MatComplex)` | `#{ ok: Bool, status: ProofStatus, cert: Cert }` (`PROVED`/`CERTIFIED`/`CHECKED`/`REFUTED`) |
| `is_unitary(a)` | `fn(MatComplex)` | `#{ ok: Bool, status: ProofStatus, cert: Cert }` (`PROVED`/`CERTIFIED`/`CHECKED`/`REFUTED`; raises `E_UNITARY_VIOLATION` only under explicit assert/strict check) |
| `commutator(a, b)` | `fn(MatComplex, MatComplex) -> MatComplex` | `[A, B] = A*B - B*A` |
| `expect(psi, a)` | `fn(VecComplex, MatComplex) -> Complex` | `<psi | A | psi>` |
| `heisenberg_check(psi, a, b)` | `fn(VecComplex, MatComplex, MatComplex)` | `#{ ok: Bool, tight: Bool, status: ProofStatus, cert: Cert }` |
| `schrodinger_split_step(spec)` | `fn(Map)` | `#{ status: ProofStatus, steps: Int, max_norm_err: Float, unitarity_err: Float, energy0: Float, max_energy_drift: Float, mean_x: Float, prob: List[Float], x: List[Float], cert: Cert }` |
| `schrodinger_cn(spec)` | `fn(Map)` | Same shape as `schrodinger_split_step` (Crank-Nicolson Dirichlet) |
| `pde_heat_1d(spec)` | `fn(Map)` | `#{ status: ProofStatus, scheme: String, cfl: Float, cfl_limit: Float, exact_err: Float, u: List[Float], x: List[Float], cert: Cert }` (`E_CFL_VIOLATION` on instability) |
| `pde_wave_1d(spec)` | `fn(Map)` | Same shape (leapfrog) |
| `pde_burgers_1d(spec)` | `fn(Map)` | Same shape (Rusanov/upwind) |
| `navier_stokes_2d(spec)` | `fn(Map)` | `#{ status: ProofStatus, scheme: String, n: Int, adv_cfl: Float, diff_cfl: Float, max_div: Float, energy0: Float, energy_end: Float, energy_ratio: Float, enstrophy0: Float, enstrophy_end: Float, dissipation_err: Float, exact_err: Float, omega: List[Float], cert: Cert }` (`spec.init`: `"taylor_green"`\|`"double_shear"`, `spec.scheme`: `"rk4"`\|`"ab2_cn"`) |

## 8.1 Mathematical qubit and bioelectric models

These builtins are models. A qubit model can represent a qubit state. A bioelectric model can represent a membrane voltage. Neither result is a physical qubit, a hardware measurement, or a living cell. Every returned record says so: `actual_hardware` is `false` for qubits, and `actual_cell` is `false` for the membrane model.

| Builtin | Signature | Return |
|---|---|---|
| `qubit_model(alpha, beta)` | `fn(Complex, Complex)` | `#{ kind: "mathematical-qubit", actual_hardware: false, claim: String, ket: List[Complex], p0, p1, norm2, normalized: Bool, status: ProofStatus, cert: Cert }`. Exact `ComplexRat` normalization is `PROVED` or `REFUTED` by `PolyEq`. `ComplexIV` is `CERTIFIED` only when the kernel checks that the norm enclosure stays within `1e-12` of 1. `ComplexFloat` is at most `CHECKED`. |
| `qubit_apply(model, gate)` | `fn(Record, MatComplex)` | Applies a 2x2 model gate and returns a fresh `qubit_model` record with the same honesty fields. |
| `bioelectric_model(spec)` | `fn(Map)` | `#{ kind: "mathematical-bioelectric", actual_cell: false, claim: String, model: String, status: ProofStatus, verified: Bool, steps: Int, t_end: Interval, v_end: List[Interval], cert: Cert }`. `spec.model` is `"leak"` or `"gap"`. The leak equation is `V' = -(V - e_rest)/tau + drive`. The gap equation couples two model voltages with conductance `g_gap`. Both use `ode_enclose` and report `CERTIFIED` only after the `OdeEnclosure` certificate verifies. Required exact fields: `e_rest`, `tau > 0`, `dt > 0`, `steps`, plus `v0` for leak or `v1`, `v2`, and `g_gap >= 0` for gap. Optional `drive` defaults to 0. |

## 9. Scientific Plot Export (`internal/plot`)
| Builtin | Signature | Return |
|---|---|---|
| `plot_svg(path, svg)` | `fn(String, String)` | Writes SVG string to `path`, returns `path` |
| `plot_curve_svg(spec)` | `fn(Map)` | Returns standalone XML-escaped SVG string (`title`, `x_label`, `y_label`, `xs`, `ys`, `width`, `height`) |
| `plot_heatmap_svg(spec)` | `fn(Map)` | Returns standalone XML-escaped SVG string (`title`, `rows`, `cols`, `data`, `palette`: `"viridis"`\|`"rdbu"`, `width`, `height`) |
