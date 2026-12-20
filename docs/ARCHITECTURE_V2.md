# Noether v2.0 — Locked Mega-Upgrade Architecture & Wave 2A/2B Specification

> **Status:** LOCKED (v2.0 Wave 1 Complete)
> **Repo:** `/home/antigravity/noether/` | **CLI:** `noether` | **Ext:** `.noe`
> **Stack:** Go `1.24.3` (`CGO_ENABLED=0`, **zero external dependencies** — `go list -m all` → `noether`)

Noether v2.0 elevates the verified v1.0 baseline (30/30 checks, 18 packages, `-race` clean) to full research-scale execution, proof automation, physics/quantum/continuum simulation, and formal verification power — without compromising a single v1 soundness guarantee.

---

## 1. Non-Negotiable v1 Invariants (HARD GATES)

1. **Zero external dependencies:** `go.mod` stays `module noether` + `go 1.24.3` with zero `require` lines; `CGO_ENABLED=0` static build.
2. **`internal/sat/rup/rup.go` untouched:** stays **`148 LOC`** (`<150 LOC` ceiling, imports `fmt` and `slices` only). `TestRUPTCBBoundAndStdlibOnly` must keep passing.
3. **Strict TCB isolation:** `internal/kernel/` imports **strictly stdlib + `{noether/internal/diag, noether/internal/num, noether/internal/sat/rup}`**. Tighten `TestKernelImportIsolation` in `tests/soundness_test.go` to remove unused `noether/internal/sym`. Kernel MUST NEVER import `vm`, `smt`, `sat`, `sym`, `linalg`, `tensor`, `revad`, `ode`, `quantum`, `pde`, `bmc`, `types`, or `eval`.
4. **Backward compatibility:** ALL 30 existing `./scripts/verify.sh` checks (7 v1 demos, 7 v1 negative fixtures, all 18 packages + `CGO_ENABLED=1 go test -race -count=1 ./...`) and ALL `"cert/v1"` certificates remain 100% valid.
5. **Zero silent lying:** Every v2 proof, cofactor, Farkas/EUF/CG cut, matrix witness, ODE enclosure, quantum check, PDE CFL monitor, BMC trace, synthesized expression, and VM parity run is independently verified and honestly badged (`UNKNOWN < REFUTED < CHECKED < BOUNDED < CERTIFIED < PROVED`).

---

## 2. Exact Acyclic v2 Package Import DAG (0 Cycles)

Strict layering: Layer `i` may import ONLY layers `< i`.

- **L0 (stdlib only):** `internal/diag`, `internal/sat/rup` (**148 LOC, FROZEN**)
- **L1:** `internal/token`→`{diag}`; `internal/dim` (stdlib); `internal/num` (stdlib, adds `complex.go` + `IVAtan`/`IVAtan2`/`IVTanh`); `internal/par` (stdlib); `internal/plot` (stdlib)
- **L2:** `internal/lexer`→`{diag,token}`; `internal/ast`→`{diag}`; `internal/linalg`→`{diag,num}`; `internal/sym`→`{dim,num}` (adds `grobner.go`); `internal/sim`→`{dim}`; `internal/sat`→`{sat/rup}` (optional `Theory` hook in `cdcl.go`); **`internal/kernel`**→stdlib+`{diag,num,sat/rup}`
- **L3:** `internal/parser`→`{ast,diag,lexer,token}`; `internal/fmt`→`{ast,diag,lexer,token}`; `internal/tensor`→`{diag,dim,num}` (includes `fft.go`); `internal/ode`→`{diag,dim,num,sym}`; `internal/smt`→`{diag,num,sat,sat/rup,kernel}`
- **L4:** `internal/loader`→`{ast,diag,parser}`; `internal/revad`→`{diag,dim,num,sym,tensor}`; `internal/quantum`→`{diag,dim,num,tensor}`; `internal/pde`→`{diag,dim,num,tensor}`; `internal/bmc`→`{diag,num,sat,sat/rup,smt,kernel}`
- **L5:** `internal/value`→`{ast,diag,dim,kernel,num,sym,linalg,tensor,quantum}`; `internal/types`→`{ast,diag,dim,kernel,loader,num,sat,sat/rup,smt,bmc,sym}`
- **L6 (decoupled siblings for differential testing):**
  - `internal/vm`→`{ast,diag,dim,kernel,num,sym,sim,sat,sat/rup,linalg,tensor,revad,ode,quantum,pde,smt,bmc,par,plot,value}`
  - `internal/eval`→`{ast,diag,dim,kernel,loader,num,sat,sat/rup,sim,sym,linalg,tensor,revad,ode,quantum,pde,smt,bmc,par,plot,types,value}`
- **L7:** `internal/repl`→`{ast,diag,eval,fmt,kernel,loader,types,value,vm}`
- **L8:** `cmd/noether`→`{ast,diag,eval,fmt,kernel,loader,plot,repl,types,value,vm}`

*(Note: `internal/vm` does NOT import `internal/eval` — shared numeric/domain helpers live in `value`/`eval` callback hooks via `CallContext` so differential testing between `vm` and `tree` is cleanly decoupled.)*

---

## 3. Execution Scale: Bytecode VM (`internal/vm`) & Deterministic Parallelism (`internal/par`)

### 3.1 Stack Bytecode VM (`internal/vm`)
Addresses verified v1 eval bottlenecks (AST interface switch, per-eval literal re-parsing, `ast.PrintNode` in `QtyLit`/`UnitConvExpr`, per-block/iter/call `NewEnv` map churn, `Meter.CountOp` map hashing, materialized ranges up to 10M, non-tail recursion).

- **Chunk:** `Code []byte`, `Consts []value.Value` (pre-parsed `Int`/`Rat`/`Float`/`dim.Unit`/`String`), `Lines []LineSpan` (sorted PC→`diag.Span` table updated via `OpLine`), `NumLocals`, `NumParams`, `Upvalues []UpvalDesc{IsLocal bool; Index uint16; Mutable, IsConst bool}`.
- **Closures & Frames:** Heap `Upvalue{Slot *value.Value; Closed value.Value; Mutable, IsConst bool}` closed on frame exit (exact `let`/`let mut` aliasing & `E_IMMUTABLE` parity with `value.Env`). Preallocated `Stack []value.Value` + flat `[]Frame` slice (`MaxDepth=1024`, optional `AllocBytes`/`MaxAllocBytes` → `E_OOM`).
- **Opcodes (1-byte op + big-endian `u16`/`u32`):**
  - Data: `OpConst`, `OpUnit`, `OpTrue`, `OpFalse`, `OpStatus`, `OpPop`, `OpDup`, `OpLine`, `OpSymNew`.
  - Vars/Closures: `OpGetLocal`, `OpSetLocal`, `OpGetGlobal`, `OpSetGlobal`, `OpDefGlobal`, `OpGetUpval`, `OpSetUpval`, `OpClosure`, `OpCloseUpval`.
  - Containers/Units: `OpList`, `OpTuple`, `OpMap`, `OpRecord`, `OpADT`, `OpGetField`, `OpIndex`, `OpRange` (lazy iterator!), `OpQtyNew`, `OpUnitConv`.
  - Arith/Cmp/Logic: `OpNeg`, `OpNot`, `OpAdd`, `OpSub`, `OpMul`, `OpDiv`, `OpMod`, `OpPow`, `OpEq`, `OpNe`, `OpLt`, `OpLe`, `OpGt`, `OpGe`, `OpIn` (preserving `TriBool`, `E_PROMO_UNCERTIFIED`, `E_INTERVAL_COERCE`, `E_DIM_MISMATCH` with `DimDiff`, plus `Complex`/`Tensor`).
  - Unboxed Fast Paths: `OpAddI64`, `OpSubI64`, `OpMulI64`, `OpLtI64`, `OpAddF64`, `OpSubF64`, `OpMulF64`, `OpLoopIncI64` (parallel typed register hint with transparent overflow fallback to `*num.Int`).
  - Control/Match/Calls: `OpJump`, `OpJumpIfFalse`, `OpJumpIfTrue`, `OpLoop`, `OpIterInit`, `OpIterNext` (lazy range), `OpCall`, `OpTailCall` (in-place frame reuse, zero stack growth!), `OpReturn`, `OpTestADT`, `OpTestRecord`, `OpTestTuple`, `OpTestListLen`, `OpSliceRest`, `OpMatchLit`, `OpBindLocal`, `OpMatchFail` (`E_MATCH_NONEXHAUSTIVE`).
  - Domain Bridges (via `CallContext` hooks): `OpReason`, `OpTheorem`, `OpSolve`, `OpSimulate`, `OpMech`, `OpQuant`.
- **Metering:** Fixed `[opCount]int64` array inside VM loop flushed to `Meter.Ops` on exit (zero map hashing in hot loops).
- **Differential Parity Contract:** `vm.Run(prog, opts)` matches `eval.Run` identically on output repr, `RuntimeError.Diag.Code`/span, `Obligations`, stdout, and `kernel.Cert` SHA-256 digest (`TestVMDiffParity` runs all demos + `testdata/fail/*`).

### 3.2 Deterministic Parallel Primitives (`internal/par`)
- **Builtins:**
  - `par_map(xs: List[T], fn: fn(T)->U[, workers: Int]) -> List[U]`
  - `par_filter(xs: List[T], fn: fn(T)->Bool[, workers: Int]) -> List[T]`
  - `par_reduce(xs: List[T], init: U, combine: fn(U, U)->U[, workers: Int]) -> U` (balanced binary tree reduction over chunks, then folds left with `init`)
  - `par_range(lo: Int, hi: Int, fn: fn(Int)->U[, workers: Int]) -> List[U]` (half-open `[lo, hi)`)
- **Safety & Determinism (`-race` clean):** `workers` clamped to `[1, min(GOMAXPROCS(0), 64)]` (`<=0` → `E_RUNTIME_DOMAIN`); sequential fast-path when `len < 2*workers`. Each worker runs an isolated VM/evaluator clone over a read-only `Env`/`Globals` snapshot, private `*value.Meter`, private `Obligations`, and per-chunk stdout buffer, writing strictly to its own `results[i]`/`errs[i]`. After `sync.WaitGroup.Wait()`, merge `Meter`, `Obligations`, and stdout in ascending chunk order `0..w-1`; lowest failing index `i` error wins.
- **Mutable Capture Guard:** Static (`internal/types`) + runtime audit rejects any closure passed to `par_*` that captures/writes an outer `let mut` binding with **`E_PAR_MUTABLE_CAPTURE`**.

---

## 4. Next-Level Math, Proof & Automated Verification Engines

### 4.1 DPLL(T) / SMT-lite (`internal/smt` + minimal `Theory` hook in `internal/sat/cdcl.go`)
- **Lazy CDCL(T):** Optional `Theory` interface (`Push()`, `Pop(lvl)`, `Assert(lit) (confl, prop []int32)`, `Check() (model, confl []int32)`) hooked into `cdclSolver` without touching `sat/rup/rup.go`. Zero impact on v1 proof-emitting pure SAT (`PLE` remains disabled in proof mode).
- **EUF (`euf.go`):** Hash-cons term DAG + undo-logged union-find + undirected proof forest. `Explain(u, v)` walks to LCA yielding minimal transitivity/congruence lemma clauses `{¬l_1, ..., ¬l_k, u=v}`.
- **LIA/LRA (`lra.go`, `lia.go`):** Incremental `*big.Rat` Dual Simplex with `infRat` (`c + s*eps` for strict `<`), Bland's anti-cycling rule, sparse **Farkas cert** extraction (`y>=0, y^T A=0, y^T b<0` or `0` w/ strict row), bounded **Branch-and-Bound** (`x_i <= floor(v) || x_i >= ceil(v)`, removing v1's 6-var cap!) + **Gomory / Chvátal-Gomory cuts** (`c^T x <= floor(b')` from `y>=0, y^T A=c ∈ ℤ^n`).
- **BV-lite / Modular (`bv.go`):** Bounded width bit-blasted to `internal/sat` CNF+RUP; unbounded linear `a ≡ b (mod m)` lowered to `a - b = m*q` (with `0 <= r < m`).
- **Array Axioms (EUF + ground E-matching):** `select(store(a,i,v), i) = v`; `i != j => select(store(a,i,v), j) = select(a, j)`; `sorted(a) => ∀i,j. 0<=i<=j<len(a) => a[i]<=a[j]` instantiated on ground indices (`lo, hi, mid`).

### 4.2 Multivariate Gröbner Basis over `ℚ` (`internal/sym/grobner.go`)
- Reuses `sym.Poly`/`Monomial` (`OrderGrevlex` default, `OrderLex` for elimination).
- Buchberger algorithm with **sugar pair selection**, **Product criterion** (`gcd(LM_i, LM_j)=1`), **Chain criterion**, and full interreduction.
- Tracks generator-space cofactor row `g_k = Σ c_{k,j} f_j` (`S = u_i g_i - u_j g_j => c_S = u_i c_i - u_j c_j`; reduction `h -= q_k g_k => c_h -= q_k c_k`).
- **Ideal Membership (`p ∈ ⟨f_1..f_m⟩`):** emits exact cofactors `h_j` proving `p = Σ h_j f_j`.
- **Hilbert Nullstellensatz (`1 ∈ ⟨f_1..f_m, 1 - t*g⟩`):** Rabinowitsch trick emits `h_j` proving `1 = Σ h_j f_j` (no common complex/real zero!).

### 4.3 Exact `ℚ` & Certified Interval Linear Algebra (`internal/linalg`)
- **Exact `ℚ` (`matrix.go`):** `Det`, `RREF`, `Inv`, `Nullspace`, `Solve`, `Rank`, `IsSymmetric`, `LU` (with permutation `P*A = L*U`), **Faddeev-LeVerrier** `CharPoly` (`M_k = A*M_{k-1} + c_{n-k+1} I`, `c_{n-k} = -tr(A*M_k)/k`).
- **Krawczyk Certified Interval Solve (`krawczyk.go`):** `R ≈ mid(A)^-1`, `x̃ ≈ R*mid(b)`, `K(X) = x̃ - R*(A*x̃ - b) + (I - R*A)*(X - x̃)` outward-rounded (`prec >= 256` default) with optional interval Gauss-Seidel tightening. `K(X) ⊆_strict X` proves a unique nonsingular solution `x* ∈ K(X)`.

### 4.4 Closing `examples/07_verified_bsearch.noe` (`internal/types`)
Fixes exact v1 gaps (zero fake proofs):
1. `checkWhileStmt` (`check.go:1236-1249`): emit **`VCDecreases`** (`variant >= 0` & `variant' < variant` on non-returning loop paths).
2. `checkIf` (`check.go:2229-2251`): replace destructive post-`if` `HavocAbstract` inside loop inductive checking with path-sensitive WP (checking each non-returning exit branch preserves `invariant` & `decreases`).
3. `astToArith` (`check.go:3174-3187`): lower `idiv(a, d)` (`d > 0` const) to fresh Int var `q` with `d*q <= a && a < d*(q+1)` + `len(a) >= 0` axiom + `IntVars` propagation.
4. `checkIndex` (`check.go:2102-2122`): emit `VCPartialOp` `0 <= i && i < len(a)`.
5. `sorted(a)` (`builtins.go:223`): lower via array axiom + ground E-matching on `a[mid]` in `internal/smt`.
- **Honest verdict:** `0<=lo<=hi<=len(a)`, `lo<=mid<hi`, overflow-free midpoint, termination `decreases hi-lo`, bounds safety `a[mid]` → **`PROVED`**; nonlinear `iters <= ilog2(len(a))+1` and `work_steps` remain **`CHECKED`/`BOUNDED`**.

---

## 5. Next-Level Science, Physics, Quantum, Continuum & CS Engines

1. **`Complex` (`internal/num/complex.go`):** `ComplexRat{Re,Im *Rat}`, `ComplexIV{Re,Im *Interval}`, `ComplexFloat{Re,Im float64}` (no silent coercions). Ops: `Add/Sub/Mul/Div/Conj/Abs/Abs2/Arg/Exp/Sqrt/PowInt/Pow`. Add public `IVAtan`, `IVAtan2`, `IVTanh` to `internal/num/transcend.go`. `Qty[Complex[T], D]`: `Re, Im` share `D`; `Arg/Exp` require `D.IsDimensionless()`.
2. **Dimension-Aware N-D `Tensor` + Shared FFT (`internal/tensor`):** Flat row-major typed slices (zero boxing!), `Shape`, `Strides`, uniform `Dim dim.Vec` (optional `Dims []dim.Vec` for heterogeneous). Right-aligned NumPy broadcasting, `Zeros/Ones/Eye/Reshape/Transpose/Slice/Sum/Mean/Norm/Map/Add/Sub/Mul/Div/MatMul/Dot/Einsum`. Errors: `E_SHAPE_MISMATCH`, `E_DIM_MISMATCH`. **`fft.go`**: zero-dep iterative radix-2 Cooley-Tukey 1D/2D `FFT`/`IFFT` (power-of-2 guard `E_FFT_SIZE`) + Parseval monitor.
3. **Reverse-Mode AD (`internal/revad`):** Arena-allocated Wengert tape (`[]node`, zero per-node heap allocs). Scalar & tensor VJPs (`+,-,*,/,pow,sqrt,sin,cos,exp,ln,tanh,relu,matmul,sum,dot,norm2`). **SI invariant:** `Dim(Adj_i) = Dim(L) - Dim(Val_i)`. `RevGrad`, `RevJacobian`, `RevHessian` (forward-over-reverse via `sym.Dual`/`DualIV`, or explicitly labeled `CHECKED` central FD).
4. **Certified ODE Interval Enclosure (`internal/ode`):** For `y' = f(t,y), y(t0) ∈ [y0]`, step `h`, order `p`:
   - (a) A priori Picard-Lindelöf box `B`: verify `[y0] + [0,h]*f([t0,t0+h], B) ⊆_strict B` (inflate `B` or shrink `h`, else `UNKNOWN`).
   - (b) Interval Taylor AD recurrence `Y_{k+1} = f_k(t0+τ, Y_0..Y_k)/(k+1)`.
   - (c) Remainder `R = h^{p+1}*B_{p+1}`, `Y1 = Σ_{k=0}^p Y_k h^k + R`; optional Lohner QR preconditioning. Emits `OdeEnclosure` cert.
5. **Quantum (`internal/quantum`):** Hermitian (`A†==A`), Unitary (`U†U==I`), commutator `[A,B]`, anticommutator `{A,B}`, Pauli `X,Y,Z`, `Kron`, expectation `⟨ψ|A|ψ⟩`, variance `σ_A`, Heisenberg-Robertson `ΔA²·ΔB² >= ¼|⟨[A,B]⟩|²` (`PROVED` for `ComplexRat`, `CERTIFIED` for `ComplexIV`, `CHECKED` for `ComplexFloat`). 1D Schrödinger: **Strang Split-Step Fourier** (periodic, `|‖ψ‖₂-1| < 1e-13`) + **Crank-Nicolson** (non-periodic, `O(N)` Thomas tridiagonal).
6. **Continuum PDE (`internal/pde`):** 1D/2D Heat (FTCS w/ CFL `α*dt/dx² <= 1/(2d)` + CN), 1D Wave (leapfrog, `c*dt/dx <= 1`), 1D viscous Burgers (Rusanov/upwind), **2D Incompressible Navier-Stokes vorticity-streamfunction (`ω-ψ`) on `[0,2π)²`** (`∂ω/∂t + u·∇ω = ν∇²ω`, exact 2D FFT Poisson `ψ̂_k = ω̂_k/|k|²`, 2/3-rule dealiasing, RK4 or AB2+CN, CFL `dt*(max|u|/dx+max|v|/dy) < 0.5`, `νdt/dx² < 0.25` → `E_CFL_VIOLATION`, monitors `E`, `Ω`, `|dE/dt+2νΩ|`, `max|∇·u|`, Taylor-Green exact error, dims `[ω]=T^-1, [ψ]=[ν]=L^2 T^-1`).
7. **BMC & CEGIS-lite (`internal/bmc`):** Unrolls `Init(s_0) ∧ ⋀ Trans(s_t,s_{t+1}) ∧ ⋁ ¬Safe(s_t)` via `internal/sat`/`internal/smt`: `SAT` → verified trace (`REFUTED`), `UNSAT` → `BOUNDED(k)`; k-induction upgrades to `PROVED` when base + inductive step + safety close. `Synthesize(spec, grammar, depth)` runs CEGIS counterexample loop emitting `SynthCert`.

---

## 6. Kernel v2 Rules & Backward-Compatible Schema (`internal/kernel`)

Accepts **`SchemaV1 = "cert/v1"`** (existing 18 rules, untouched) AND **`SchemaV2 = "cert/v2"`** (v2 rules rejected under `"cert/v1"`!). Imports strictly stdlib + `{diag, num, sat/rup}` ONLY.

| Rule | Evidence Fields | Independent TCB Verification | Allowed Status |
|---|---|---|---|
| `GrobnerIdeal` | `{target, gens[], cofactors[]}` | Expand `target - Σ cofactors[j]*gens[j]` in `kPoly`, require `≡ 0` | `PROVED` |
| `Nullstellensatz` | `{gens[], cofactors[]}` | Expand `1 - Σ cofactors[j]*gens[j]` in `kPoly`, require `≡ 0` | `PROVED` |
| `SmtUnsat` | `{num_vars, clauses, atoms, lemmas[], trace}` | Independently verify each `TLemma` (`farkas`, `euf` LCA chain, `bb_split` Farkas-leaf tree, `cg_cut`, `bv_blast`), then `rup.VerifyUNSAT(orig ∪ lemmas, trace)` | `PROVED` |
| `SmtModel` | `{num_vars, clauses, atoms, model, rat_env, int_vars, euf_classes}` | `rup.VerifyModel` + re-eval every theory atom in `*big.Rat` (`IsInt()` for `int_vars`) + EUF congruence | `PROVED` / `REFUTED` |
| `MatCert` | `{op, a, ...witness}` | Exact `num.Rat`: `inv` (`A·B=I`), `solve` (`A·x=b`), `nullspace` (`A·N=0` + pivot indep), `det` (`P·A=L·U`), `rref` (`E·A=R`, `E_inv·E=I`, RREF axioms), **`charpoly` (`det(λ_i I - A) = P(λ_i)` at `n+1` distinct `λ_i` w/ LU witnesses!)**; `krawczyk`: outward-rounded `K(X) ⊆_strict X` | `PROVED` (`ℚ`) / `CERTIFIED` (`Krawczyk`) |
| `OdeEnclosure` | `{rhs, vars, steps[{t0,t1,y_in,y_hull,y_out,order}]}` | Check step contiguity, Picard-Lindelöf `[y_in]+[0,h]F([t0,t1],y_hull) ⊆ y_hull`, and recomputed interval Taylor jet + remainder `⊆ y_out` | `CERTIFIED` |
| `QuantumCert` | `{kind, a, b?, c?, psi?, ...}` | `hermitian`, `unitary`, `commutator`, `heisenberg` (`‖ψ‖²=1`, `ΔA²ΔB²>=¼|⟨[A,B]⟩|²`); rejects `PROVED`/`CERTIFIED` from float64 | `PROVED` (`ComplexRat`) / `CERTIFIED` (`ComplexIV`) / `CHECKED` (float) |
| `PdeMonitor` | `{scheme, cfl, cfl_limit, max_div, energy_ratio, norm_err, tol}` | Validates `cfl <= cfl_limit` and recorded conservation metrics `<= tol` | `CHECKED` |
| `BmcCert` | `{mode, k, init, trans, safe, trace?, sub_proofs}` | `refuted` replays `k`-step trace; `bounded` checks `SmtUnsat`/`SatUnsatRup` of `k`-unrolling; `k_induction` requires `PROVED` base+step+safety | `REFUTED` / `BOUNDED` / `PROVED` |
| `SynthCert` | `{spec, candidate, mode, sub_proofs}` | `smt` requires `PROVED` `SmtUnsat(¬spec(cand))`; `bounded` verifies finite inputs | `PROVED` / `BOUNDED` |
| `LoopInvariant` | `{pre, cond, trans, inv, post, variant, sub_proofs}` | Requires `base`, `step`, `post` (optional `termination`) sub-proofs; honest `Combine` | `Combine(...)` |

---

## 7. Developer Tooling, Canonical v2 Builtins & CLI

- **`internal/fmt`:** Idempotent canonical AST formatter (`noether fmt [--check|--write] <paths...>`) with lexer trivia comment side-table, precedence-aware minimal parens, sorted imports, 2-space indent; `fmt(fmt(x)) == fmt(x)`.
- **`internal/plot`:** Zero-dep stdlib SVG/JSON plot exporter (XML-escaped, Viridis/RdBu LUTs, rejects empty/NaN/Inf → `E_RUNTIME_DOMAIN`).
- **CLI additions (`cmd/noether`):**
  - `--engine=vm|tree` on `run`, `test`, `prove`, `repl` (flip default to `vm` ONLY after `TestVMDiffParity` passes 100%; `--engine=tree` stays permanently as reference oracle!).
  - `noether fmt [--check|--write] <paths...>` (exit `0` clean, `1` diff needed, `2` usage/syntax).
  - `noether doc [--json] <file|dir|builtin>`.
  - Upgraded `noether bench [--engine=vm|tree|all] [--workers=1,4] [--runs=N] [--json] <file.noe>` printing tree ms, VM ms, VM speedup ratio, and parallel speedup.
- **Canonical v2 Builtins (all exact names frozen for Wave 2):**
  - Parallel: `par_map`, `par_filter`, `par_reduce`, `par_range`
  - Complex: `complex`, `complex_iv`, `complex_f64`, `c_re`, `c_im`, `c_conj`, `c_abs`, `c_abs2`, `c_arg`, `c_exp`, `c_sqrt`, `iv_atan`, `iv_atan2`, `iv_tanh`
  - Tensor/FFT: `tensor`, `zeros`, `ones`, `eye`, `reshape`, `transpose`, `matmul`, `dot`, `einsum`, `t_norm`, `t_sum`, `t_mean`, `fft1d`, `ifft1d`, `fft2d`, `ifft2d`
  - RevAD: `rev_grad`, `rev_jacobian`, `rev_hessian`
  - Gröbner/LinAlg: `grobner`, `ideal_mem`, `nullstellensatz`, `mat_det`, `mat_rref`, `mat_inv`, `mat_nullspace`, `mat_solve`, `mat_charpoly`, `krawczyk_solve`
  - SMT/ODE/BMC: `smt_solve`, `ode_enclose`, `bmc_check`, `synthesize`
  - Quantum/PDE: `pauli_x`, `pauli_y`, `pauli_z`, `kron`, `is_hermitian`, `is_unitary`, `commutator`, `expect`, `heisenberg_check`, `schrodinger_split_step`, `schrodinger_cn`, `pde_heat_1d`, `pde_wave_1d`, `pde_burgers_1d`, `navier_stokes_2d`
  - Plot: `plot_svg`, `plot_curve_svg`, `plot_heatmap_svg`

---

## 8. Two-Phase Non-Overlapping Wave 2 File-Ownership Map (≤12 Slots Each)

**Wave 2A — Standalone v2 Engines + Kernel v2** *(Step 2A.0 by `build-lead`: tiny compiling `contract.go` stubs for new pkgs `linalg`, `tensor`, `revad`, `ode`, `quantum`, `pde`, `smt`, `bmc`, `fmt`, `plot`, `par` + `num/complex.go` & `num/transcend.go` sigs. ZERO edits to `rup.go`, `eval`, `types`, `parser`, `cmd`!)*

| # | Worker | Exclusive Owned Paths |
|---:|---|---|
| 1 | `dev2-num-complex` | `internal/num/` (`complex.go`, `transcend.go`, tests) |
| 2 | `dev2-linalg` | `internal/linalg/` (exact `ℚ` matrices, LU, Faddeev-LeVerrier, Krawczyk, tests) |
| 3 | `dev2-sym-grobner` | `internal/sym/` (`grobner.go` Buchberger + cofactors + Nullstellensatz, tests) |
| 4 | `dev2-tensor` | `internal/tensor/` (N-D Tensor + broadcast + MatMul/Einsum + `fft.go`, tests) |
| 5 | `dev2-revad` | `internal/revad/` (Wengert tape, scalar+tensor VJP, unit check, HVP, tests) |
| 6 | `dev2-ode` | `internal/ode/` (Interval Taylor jets, Picard-Lindelöf, Lohner QR, cert emitter, tests) |
| 7 | `dev2-quantum` | `internal/quantum/` (Pauli/commutator/Heisenberg, Split-Step & CN Schrödinger, tests) |
| 8 | `dev2-pde` | `internal/pde/` (Heat, Wave, Burgers, 2D NS `ω-ψ`, CFL/energy/enstrophy/TG, tests) |
| 9 | `dev2-smt` | `internal/sat/cdcl.go` (minimal `Theory` hook ONLY; **`rup/rup.go` UNTOUCHED!**), `internal/smt/` |
| 10 | `dev2-bmc` | `internal/bmc/` (k-BMC, k-induction, CEGIS-lite `Synthesize`, tests) |
| 11 | `dev2-fmt-plot-par` | `internal/fmt/`, `internal/plot/`, `internal/par/` |
| 12 | `dev2-kernel-v2` | `internal/kernel/` (`SchemaV2`, 11 new independent TCB rules, v1 compat, tests) |

**Wave 2B — Wiring, VM, Demos 08–13, Negative Fixtures & Diff/Verify Suite** *(after all Wave 2A workers pass & retire!)*

| # | Worker | Exclusive Owned Paths |
|---:|---|---|
| 1 | `dev2-frontend` | `internal/token/`, `internal/lexer/` (comment trivia side-table), `internal/ast/`, `internal/parser/` |
| 2 | `dev2-types-v2` | `internal/types/` (bsearch `decreases`/path-WP/`idiv`/`sorted(a)`/bounds, SMT, v2 builtins, `E_PAR_MUTABLE_CAPTURE`, `E_SHAPE_MISMATCH`, `E_CFL_VIOLATION`) |
| 3 | `dev2-value` | `internal/value/` (`ComplexVal`, `TensorVal`, immutable snapshot clone, op-array meter) |
| 4 | `dev2-vm` | `internal/vm/` (bytecode compiler, stack VM, upvalues, `OpTailCall`, `i64`/`f64` fast paths) |
| 5 | `dev2-eval` | `internal/eval/` (v2 builtins, `par_*` hook, tree-walker parity) |
| 6 | `dev2-cli-repl` | `internal/repl/`, `cmd/noether/` (`--engine=vm|tree`, `fmt`, `doc`, upgraded `bench`) |
| 7 | `ops2-demos-math` | `examples/07_verified_bsearch.noe` (if `ensures` added), `examples/08_grobner_geometry_proof.noe`, `examples/09_ramsey_r34_schur_parallel.noe` |
| 8 | `ops2-demos-phys` | `examples/10_quantum_schrodinger_unitarity.noe`, `examples/11_navier_stokes_2d_vortex.noe` |
| 9 | `ops2-demos-cs` | `examples/12_variational_revad_brachistochrone.noe`, `examples/13_bmc_protocol_and_lia_synth.noe` |
| 10 | `ops2-negtests` | `testdata/fail/07..13*`, `testdata/MANIFEST.md` |
| 11 | `ops2-verify-diff` | `scripts/verify.sh`, `Makefile`, `tests/soundness_test.go` (tighten `TestKernelImportIsolation` dropping `internal/sym`), `tests/v2_diff_test.go` (`TestVMDiffParity`, `-race` par tests, benchmarks) |
| 12 | `ops2-docs-sync` | `docs/BUILTINS.md`, `examples/README.md` |

---

## 9. Demos `08..13.noe` & v2 Negative Soundness Fixtures

### 6 New Frontier Demos (`examples/`)
1. **`08_grobner_geometry_proof.noe`** (`<0.5s`, `PROVED`): **Euler Line Collinearity** (`A=(0,0), B=(1,0), C=(u,v)`, `f1..f6` + Rabinowitsch `1 - t*v`, `g = (gx-ox)(hy-oy)-(gy-oy)(hx-ox)`) via Buchberger `grevlex` cofactor cert (`GrobnerIdeal`) + mini `Nullstellensatz` inconsistency proof (`1 = Σ r_j f_j`).
2. **`09_ramsey_r34_schur_parallel.noe`** (`<2s`, `PROVED` / `REFUTED`): Live-benchmarked dual parallel proof via `par_map` — **`R(3,4) = 9` raw** (`K_8` SAT 64µs, `K_9` UNSAT 36v/210c, 13,378 RUP clauses, **~1.06s zero symmetry-breaking trust gap!**) AND **`Schur S(3) = 13` raw** (`n=13` SAT 459µs, `n=14` UNSAT 42v/203c, 231 RUP, **~1.85ms**).
3. **`10_quantum_schrodinger_unitarity.noe`** (`<1s`, `PROVED`/`CERTIFIED`/`CHECKED`): Pauli commutators & Heisenberg-Robertson (`ComplexRat`/`ComplexIV` exact/certified) + 1D Split-Step Fourier & Crank-Nicolson Schrödinger wavepacket scattering monitoring `|‖ψ‖₂-1|`, unitarity, `⟨H⟩` drift + SVG `|ψ|²` plot.
4. **`11_navier_stokes_2d_vortex.noe`** (`<3s`, `CHECKED`): 2D incompressible Navier-Stokes (`ω-ψ`, `[0,2π)²`) Taylor-Green + vortex-merging simulation with SI dims, CFL guard, 2/3 dealiasing, `E`/`Ω`/`|dE/dt+2νΩ|`/`max|∇·u|` monitors, and SVG vorticity export (`/tmp/noether-certs/11_vortex.svg`).
5. **`12_variational_revad_brachistochrone.noe`** (`<1s`, `CHECKED`/`CERTIFIED`): Discrete brachistochrone functional `T(y) = Σ sqrt((Δx²+Δy²)/(2g·ȳ))`, exact unit-preserving `rev_grad` (`[∂T/∂y_i] = T L^-1`), parity check vs `Dual` & FD, gradient descent converging toward exact cycloid `x=r(θ-sinθ), y=r(1-cosθ)`.
6. **`13_bmc_protocol_and_lia_synth.noe`** (`<2s`, `REFUTED` / `BOUNDED` / `PROVED`): Mutual-exclusion / token-ring BMC (buggy version → verified counterexample trace `REFUTED`; fixed version → k-induction `PROVED` / `BOUNDED`) + DPLL(T)/LIA scheduling & CEGIS-lite invariant synthesis (`SynthCert`).

### 7 New Negative Soundness Fixtures (`testdata/fail/`)
1. `07_tampered_grobner_cert.json` → `verify-cert` exits `1` (`E_CERT_TAMPERED`).
2. `08_forged_smt_farkas_cert.json` → `verify-cert` exits `1` (`E_CERT_TAMPERED`).
3. `09_non_unitary_quantum.noe` → `check --strict` / `prove` fails (`E_UNITARY_VIOLATION` / `REFUTED`).
4. `10_bad_ode_enclosure_cert.json` → `verify-cert` exits `1` (`E_CERT_TAMPERED`).
5. `11_par_map_mutable_capture.noe` → `check` fails (`E_PAR_MUTABLE_CAPTURE`).
6. `12_tensor_shape_dim_mismatch.noe` → `check` fails (`E_SHAPE_MISMATCH` / `E_DIM_MISMATCH`).
7. `13_pde_cfl_violation.noe` → `check --strict` / `run` fails (`E_CFL_VIOLATION`).
