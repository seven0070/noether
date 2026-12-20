# Noether — Locked Architecture & Wave 2 Specification

> **Status:** LOCKED (Wave 1 Complete)
> **Language:** `noether` | **CLI:** `noether` | **Extension:** `.noe` | **Repo:** `/home/antigravity/noether/`
> **Implementation Stack:** Go `1.24.3` (`CGO_ENABLED=0`, **zero external dependencies** — zero `require` lines in `go.mod`)

Noether is a unified, statically typed, zero-dependency scientific and systems programming language built to eliminate the fragmentation blocking breakthroughs across **Mathematics** (exact arbitrary-precision arithmetic, certified outward-rounded intervals, symbolic algebra, kernel-verified proofs), **Physics** (compile-time rational-exponent SI/custom dimensions, Buckingham Π analysis, unit-preserving AD, Lagrangian/Hamiltonian mechanics, Poisson brackets, symplectic integrators), and **Computer Science / Systems** (ADTs, exhaustive pattern matching, closures, modules, refinement contracts, built-in CDCL SAT with independent RUP UNSAT proof verification, step/complexity metering).

**Core Design Law:** *Zero silent lying.* No silent float→Rat/Interval coercion, no silent 64-bit integer overflow, no probabilistic primality called `PROVED`, no bounded exhaustion called unbounded `PROVED`, no runtime-guarded contract called statically `PROVED`, no unverified solver output trusted by the TCB.

---

## 1. Host Stack Decision: Go 1.24.3 (Zero External Deps)

| Criterion (Weight) | Go 1.24.3 (`std`, `CGO_ENABLED=0`) | Rust 1.100.0 (`std`) | Python 3.12.16 (`std`) |
|---|---|---|---|
| Zero-dep `BigInt`/`BigRat`/directed `BigFloat` (25%) | **5/5** (`math/big`: `Int`, `Rat`, `ProbablyPrime`, `Float` with exact `ToNegativeInf`/`ToPositiveInf`) | 1/5 (no std BigInt/Rat/BigFloat) | 5/5 (`int`, `Fraction`, `Decimal`) |
| Parallel compile latency (~12 pkgs) (15%) | **5/5** (~0.2–0.5s incremental) | 2/5 (slow LLVM rebuilds) | N/A (no static check) |
| Cross-worker interface safety (20%) | **5/5** (strict package types, zero borrow friction) | 2/5 (lifetime friction across 9 parallel devs) | 1/5 (no typechecker/mypy) |
| Search/sim speed (Collatz/Kepler/CDCL) (15%) | **4/5** (compiled native, unboxed hot slices) | 5/5 (offset by hand-rolled BigInt) | 1/5 (CPython loop bottleneck) |
| Testing & benchmarks (10%) | **5/5** (`go test ./...`, `-race`, `testing.B`) | 4/5 (`cargo test`) | 3/5 (`unittest`) |
| CLI/REPL/static binary UX (10%) | **5/5** (single static binary) | 5/5 | 2/5 |
| Algebraic AST ergonomics (5%) | 3/5 (sealed marker interfaces + exhaustive test) | 5/5 (native `enum`) | 3/5 |

**Mitigations for Go weaknesses:**
- **Sum types:** sealed marker methods (`isExpr()`, `isStmt()`, `isDecl()`, `isTypeExpr()`, `isPattern()`, `isValue()`) + panic helper `exhaustive(v any)` in `default:` + unit tests asserting every node kind is handled.
- **GC / tight loops:** unboxed `[]int32` watch/clause slices in `internal/sat`, raw `[]float64` state slices in `internal/sim`, pooled `big.Int`/`big.Float` scratch registers inside `internal/num` loops.
- **No silent errors:** all compiler/kernel/runtime faults return structured `*diag.Diagnostic` / `*diag.RuntimeError`.

---

## 2. Canonical Lexical Rules & Formal EBNF Grammar

### 2.1 Lexical Rules (ASCII-first with optional Unicode aliases)
- **Comments:** `// ...` (line) and nested `/* ... */` (block).
- **Arithmetic clarity:** `/` is exact division (`Int / Int -> Rat`, VC `rhs != 0`); `%` is remainder; integer quotient is builtin `idiv(a, b)` (truncated toward zero matching `%`: `idiv(a,b)*b + a%b == a`) plus `floor_div(a, b)`.
- **Optional Unicode lex aliases** (produce the exact same token kinds as ASCII): `→`=`->`, `∀`=`forall`, `∃`=`exists`, `≠`=`!=`, `≤`=`<=`, `≥`=`>=`, `∧`=`&&`, `∨`=`||`, `¬`=`!`, `⇒`=`=>`, `∂`=`diff`. No 2D layout, no mixfix/user-defined operators, no implicit math juxtaposition (`2*x` required).
- **Numbers:**
  - `INT`: `0`, `42`, `1_000`, `0xFF`, `0b10` → arbitrary-precision exact `Int`.
  - `DEC`: `3.14`, `1e-5`, `0.01` → **exact `Rat`** (`0.1 + 0.2 == 0.3` is exact `true`!).
  - `FLOAT`: `3.14f`, `1e-6f`, `0.0f` → explicit IEEE-754 `Float` (`float64`).
- **ASI (Go-style):** A newline inserts an implicit `;` after `IDENT`, `INT`, `DEC`, `FLOAT`, `STRING`, `BOOL`, `PROOF_STATUS`, `)`, `]`, `}`, `return`, `break`, `continue` — **except** when the next token is `else`, `where`, `requires`, `ensures`, `invariant`, `decreases`, `by`, or `for` (after `check`).
- **Same-line unit brackets:** `NUMBER [UnitExpr]` requires `[` on the **same line** as `NUMBER` (`tok.Line == prev.Line`). Unit brackets never attach to `IDENT` or `]`.
- **Map literal bare keys:** Inside `#{ ... }`, `IDENT ":" Expr` treats the bare `IDENT` as a `String` key (so `#{ q: 1.0 [m], p: 0.0 [kg*m/s] }` works cleanly even when `sym q, p` is in scope!). Use `"expr": val` or `(keyExpr): val` for computed keys.
- **Reserved keywords:** `module import as pub let mut const fn type dimension unit match if else while for in break continue return sym lagrangian hamiltonian theorem prove check certify solve simulate sat csp by to where requires ensures invariant decreases forall exists true false`
- **Built-in `ProofStatus` literals:** `PROVED | REFUTED | CERTIFIED | BOUNDED | CHECKED | UNKNOWN`

### 2.2 Formal EBNF Grammar (LL(1) + Pratt)
```ebnf
Program      ::= ModuleDecl? ImportDecl* TopItem* EOF
ModuleDecl   ::= "module" ModPath ";"
ImportDecl   ::= "import" ( ModPath | STRING ) ( "as" IDENT | "{" IdentList "}" )? ";"
ModPath      ::= IDENT ( "." IDENT )*

TopItem      ::= "pub"? ( ConstDecl | LetDecl | FnDecl | TypeDecl | SymDecl
                        | TheoremDecl | TestDecl | BenchDecl | Stmt )

ConstDecl    ::= "const" IDENT ( ":" Type )? "=" Expr ";"
LetDecl      ::= "let" "mut"? IDENT ( ":" Type )? "=" Expr ";"
SymDecl      ::= "sym" IdentList ( ":" Type )? ";"
IdentList    ::= IDENT ( "," IDENT )* ","?

FnDecl       ::= "fn" IDENT TypeParams? "(" Params? ")" ( "->" Type )?
                 FnClause* Block
TypeParams   ::= "[" TypeParam ( "," TypeParam )* ","? "]"
TypeParam    ::= IDENT ( ":" IDENT )?             (* e.g. T, D: Dim *)
Params       ::= Param ( "," Param )* ","?
Param        ::= IDENT ( ":" Type )?
FnClause     ::= ( "where" | "requires" | "ensures" | "decreases" ) ExprNoStruct

TypeDecl     ::= "type" IDENT TypeParams? "=" TypeDef ";"
               | "dimension" IDENT "=" DimExpr ";"
               | "unit" IDENT "=" UnitDefExpr ";"
TypeDef      ::= "|"? Variant ( "|" Variant )*    (* ADT sum type *)
               | Type                             (* alias / record / refinement *)
Variant      ::= IDENT ( "(" TypeList ")" | "{" FieldTypes "}" )?

Type         ::= IDENT ( "[" TypeArgList "]" )?   (* primitives, generics, Qty[D] / Qty[T,D] *)
               | "(" TypeList? ")"                (* Unit () or Tuple *)
               | "[" Type "]"                     (* List[T] *)
               | "fn" "(" TypeList? ")" "->" Type
               | "{" IDENT ":" Type "|" Expr "}"  (* refinement: LL(1) on '|' *)
               | "{" FieldTypes? "}"              (* record: LL(1) on ',' or '}' *)
TypeArgList  ::= TypeArg ( "," TypeArg )* ","?
TypeArg      ::= Type | DimExpr
TypeList     ::= Type ( "," Type )* ","?
FieldTypes   ::= FieldType ( "," FieldType )* ","?
FieldType    ::= IDENT ":" Type

DimExpr      ::= DimTerm ( ( "*" | "/" ) DimTerm )*
DimTerm      ::= ( IDENT | "1" ) ( "^" SignedRat )? | "(" DimExpr ")"
UnitDefExpr  ::= UnitTerm ( ( "*" | "/" ) UnitTerm )*
UnitTerm     ::= ( NUMBER | IDENT ) ( "^" SignedRat )? | "(" UnitDefExpr ")"
UnitExpr     ::= UnitAtom ( ( "*" | "/" ) UnitAtom )*
UnitAtom     ::= IDENT ( "^" SignedRat )? | "1" | "(" UnitExpr ")"
SignedRat    ::= "-"? INT ( "/" INT )?

TheoremDecl  ::= "theorem" IDENT ( "(" Params? ")" )?
                 ( "requires" ExprNoStruct )?
                 "{" Expr "}" ( "by" Strategy )? ";"
TestDecl     ::= "test" STRING Block
BenchDecl    ::= "bench" STRING Block
Strategy     ::= "auto" | "poly" | "farkas" | "interval"
               | "sat" | "rup" | "bounded" | "induction" | "eq" | "prime"

Block        ::= "{" Stmt* Expr? "}"
Stmt         ::= LetDecl | ConstDecl | SymDecl | FnDecl | TypeDecl
               | ReturnStmt | BreakStmt | ContinueStmt
               | WhileStmt | ForStmt | AssignOrExpr ";"
ReturnStmt   ::= "return" Expr? ";"
BreakStmt    ::= "break" ";"
ContinueStmt ::= "continue" ";"
WhileStmt    ::= "while" ExprNoStruct LoopClause* Block
LoopClause   ::= ( "invariant" | "decreases" ) ExprNoStruct
ForStmt      ::= "for" IDENT "in" ExprNoStruct Block
AssignOrExpr ::= Expr ( "=" Expr )?               (* LHS checked as LValue *)

Primary      ::= NUMBER UnitAnnot?                (* same-line [UnitExpr] only *)
               | STRING | BOOL | PROOF_STATUS | IDENT
               | IDENT "{" FieldInits? "}"        (* suppressed if no_struct_lit *)
               | "#{" MapEntries? "}"             (* map literal; empty is #{} *)
               | "[" ExprList? "]"                (* list literal *)
               | "(" ")" | "(" Expr "," ")" | "(" Expr ( "," Expr )* ")"
               | Block | IfExpr | MatchExpr | LambdaExpr
               | QuantExpr | MechExpr | ReasonExpr | SolveExpr | SimulateExpr

UnitAnnot    ::= "[" UnitExpr "]"
FieldInits   ::= FieldInit ( "," FieldInit )* ","?
FieldInit    ::= IDENT ( ":" Expr )?
MapEntries   ::= MapEntry ( "," MapEntry )* ","?
MapEntry     ::= ( IDENT | Expr ) ":" Expr        (* bare IDENT => string key *)

IfExpr       ::= "if" ExprNoStruct Block ( "else" ( IfExpr | Block ) )?
MatchExpr    ::= "match" ExprNoStruct "{" MatchArm* "}"
MatchArm     ::= Pattern ( "if" Expr )? "=>" ( Block ","? | Expr ( "," | &"}" ) )
Pattern      ::= PatAtom ( "|" PatAtom )*
PatAtom      ::= "_" | IDENT | NUMBER | STRING | BOOL | PROOF_STATUS
               | IDENT "(" PatList? ")"
               | IDENT "{" FieldPats? "}"
               | "[" PatList? ( ".." IDENT? )? "]"
               | "(" PatList? ")"
PatList      ::= Pattern ( "," Pattern )* ","?
FieldPats    ::= IDENT ( ":" Pattern )? ( "," IDENT ( ":" Pattern )? )* ","?

LambdaExpr   ::= "||" ( "->" Type )? ( Block | Expr )
               | "|" Params? "|" ( "->" Type )? ( Block | Expr )
QuantExpr    ::= ( "forall" | "exists" ) IDENT "in" Expr ( ":" Expr | "=>" Expr )

MechExpr     ::= ( "lagrangian" | "hamiltonian" ) "(" Expr ( "," Expr )? ")" Block
               | "hamiltonian" "(" Expr ")"       (* Legendre transform L -> H *)
ReasonExpr   ::= ( "prove" | "certify" ) Expr ( "by" Strategy )?
               | "check" Expr ( "for" IDENT "in" Expr )?
SolveExpr    ::= "solve" ( "sat" | "csp" ) "{" SolveStmt* Expr "}"
SolveStmt    ::= ( "vars" IdentList | "var" IDENT "in" Expr ) ";"
SimulateExpr ::= "simulate" ExprNoStruct "{" FieldInits? "}"
```

### 2.3 Pratt Precedence Table (lowest → highest)
| Level | Operators / Forms | Fixity | `(lbp, rbp)` | Notes |
|---:|---|---|---|---|
| 1 | `prove`, `certify`, `check` | prefix | `rbp = 1` | Stops at `by`, `for`, `;`, `,`, `)`, `}` |
| 2 | `=>` (logical implies), `<=>` | infix-R | `(2, 1)` | Allowed inside predicates/clauses |
| 3 | `||` | infix-L | `(4, 5)` | Logical OR |
| 4 | `&&` | infix-L | `(6, 7)` | Logical AND |
| 5 | `==`, `!=`, `<`, `<=`, `>`, `>=`, `in` | non-assoc | `(8, 9)` | Relational / membership |
| 6 | `..`, `..=` | non-assoc | `(10, 11)` | Half-open / closed range |
| 7 | `to [UnitExpr]` | postfix | `lbp = 12` | Unit conversion |
| 8 | `+`, `-` | infix-L | `(14, 15)` | Exact / interval / qty / sym / dual |
| 9 | `*`, `/`, `%` | infix-L | `(16, 17)` | `Int / Int` is exact `Rat` |
| 10 | unary `-`, `!` | prefix | `rbp = 18` | `-x^2 == -(x^2)` |
| 11 | `^` | infix-R | `(20, 18)` | `2^3^2 == 2^(3^2)`, `2^-3 == 2^(-3)` |
| 12 | `.f`, `(args)`, `[idx]`, `::[Types]` | postfix | `lbp = 22` | Turbofish `::[T]` |
| 13 | `NUMBER [UnitExpr]`, literals, `()` | primary | atom | Tightest |

*(Wait: note `=>` inside `match` arms is consumed by `MatchArm` parser, not Pratt, so no conflict!)*

**Canonical epistemic status of `solve sat { F }`:**
- `SAT` (witness found & model-checked by `sat/rup.VerifyModel`) → `res.status == PROVED`, `res.sat == true`, `res.model: Map[String, Bool]`, `res.cert: SatModel`.
- `UNSAT` (RUP trace verified by `sat/rup.VerifyUNSAT`) → `res.status == REFUTED`, `res.sat == false`, `res.cert: SatUnsatRup`.
- Timeout/budget exceeded → `res.status == UNKNOWN`.
- In `theorem T { P } by sat`: validity proves `¬P` is `UNSAT` → `PROVED`; `¬P` is `SAT` → `REFUTED` with counterexample model.

---

## 3. Type, Dimension, Refinement & Diagnostic System

### 3.1 Core Type Lattice
- **Control / Logic:** `Never`, `Unit` (`()`), `Bool`, `TriBool` (`TriFalse | TriTrue | TriUnknown`, never silently coerces to `Bool`).
- **Numeric:** `Int` (`*big.Int`), `Rat` (`*big.Rat`, canonical reduced, denom `> 0`), `Float` (`float64`), `Interval` (outward-rounded `[lo, hi]` at `prec >= 53`, default `128`).
- **Physics / Symbolic / Linear:**
  - `Qty[T, D]` (`T ∈ {Int, Rat, Float, Interval}`, `D: dim.Vec`; `Qty[T, 1] ≡ T`; 1-arg surface `Qty[D]` accepts any numeric scalar `T` with dimension `D`, preserving exactness).
  - `Dual[T, D, W]` (forward-mode AD: `val: Qty[T, D]`, `deriv: Qty[T, D - W]`; surface `Dual[T, D]` defaults `W = 1`).
  - `Sym` (canonical symbolic DAG with optional `DimEnv: map[string]dim.Vec`).
  - `Vec[T, N]`, `Mat[T, M, N]` (homogeneous; heterogeneous `[q, p]` uses `Tuple`/`Record`).
- **Systems / Proof:** `String`, `List[T]`, `Tuple[...]`, `Map[K, V]` (`Float`, `Interval`, `Sym`, `Fn` excluded from `K`), `Record{...}`, nominal ADT `type`, `Fn[(...)->R]`, `Option[T]`, `Result[T, E]`, `ProofStatus`, `Cert`.
- **Refinements:** `{ x: T | P(x) } <: T`. Widening forgets `P`; narrowing emits VC `Γ ⊢ P(v)`.
- **No `Any` surface type.** Use parametric type/dim vars.

### 3.2 Strict Numeric Promotion Rules
- `Int → Rat`: lossless widening in mixed exact ops (`+`, `-`, `*`, `/`). `Int / Int → Rat` (VC: `rhs != 0`). `Int^n`: `n >= 0 -> Int`, `n < 0 -> Rat` (VC: `base != 0`).
- `Int | Rat → Interval`: lossless widening (`SetRat` with `ToNegativeInf`/`ToPositiveInf`).
- `Int | Rat → Float`: **EXPLICIT only** (`to_float(x)`). *(Exception: inside `simulate` config, `Int`/`Rat` literals for `dt`/`state`/`params` convert explicitly to float64 for float steppers, and simulation reports `CHECKED`, never `CERTIFIED`.)*
- `Float → Interval`: **NEVER silent**; explicit `interval_from_float(x)` or `interval_ulp(x)` (`[next_down, next_up]`).
- `Float → Rat`: **EXPLICIT only** (`rat_exact_ieee(x)`).
- `Interval → Float`: **EXPLICIT only** (`lo(iv)`, `hi(iv)`, `midpoint(iv)`).
- `(Interval, Float)` mixed op: **COMPILE ERROR** `E_PROMO_UNCERTIFIED`.

### 3.3 SI + Custom Rational-Exponent Dimensions (`internal/dim`)
- Base SI 7-vector: `(L, M, T, I, Theta, N, J)` stored as `[7]*big.Rat` + sorted sparse custom base dims `[]CustomDim{ID uint16, Exp *big.Rat}` (zero entries omitted, always reduced).
- Predeclared SI base units (`m, kg, s, A, K, mol, cd`) + common derived units (`N, J, W, Pa, Hz, C, V, km, cm, mm, g, ms, min, hr, inch, eV`) with exact `*big.Rat` scales; irrational scales (e.g., `deg = pi/180`) stored as `Certified(Interval)` scale (never rounded `f64`).
- Operators: `+`/`-`/comparisons require `D_x == D_y`; `*`/`/` add/sub `DimVec`; `pow(x, r)` requires compile-time `Rat` literal `r` if `D_x != 1`; `sqrt(x)` halves exponents (`(1/2)*D_x`); transcendentals (`sin, cos, tan, asin, acos, atan, sinh, cosh, tanh, exp, ln, log2, log10`) strictly require `D_x == 1` (`E_DIM_NOT_DIMENSIONLESS`); `atan2(y, x)` requires `D_y == D_x`; `diff(f, x)` gives `D_f - D_x`; `integrate(f, x)` gives `D_f + D_x`; `poisson(f, g, q, p)` checks uniform canonical action `A = D_{q_i} + D_{p_i}` and returns `D_f + D_g - A`.
- **Buckingham Π (`buckingham_pi`):** exact Gauss-Jordan RREF over `ℚ` on the `k × n` dimension matrix `A`, extracting primitive nullspace basis vectors `e^(m)` with kernel-checked verification `A e^(m) = 0`.

### 3.4 Path-Sensitive VC Generator & 4 Discharge Tiers
Every refinement narrowing, `requires`, `ensures`, `invariant`, `decreases`, `theorem`, `prove`, `certify`, and partial-op site (`rhs != 0`, `sqrt(x >= 0)`, `ln(x > 0)`, `0 <= i < len`) emits `VC{id, span, kind, Γ, goal}`. Loop bodies **havoc** mutated variables so only `invariant` + loop guard + unmodified outer assumptions survive.

- **Tier A (LRA/LIA + Interval):** Exact `*big.Rat` Simplex (Bland's rule) → infeasible emits exact **Farkas cert** (`y >= 0, y^T A = 0, y^T b < 0`, or `== 0` with strict row) → `PROVED`. Difference logic (Bellman-Ford negative cycle) + bounded branch-and-bound (`<= 256` nodes) for LIA. Outward-rounded `Interval` eval: `lo >= 0` → `CERTIFIED`, `hi < 0` → `REFUTED`, overlap → `TriUnknown` (fall through).
- **Tier B (Propositional / CDCL + RUP):** Tseitin-encode `Γ ∧ ¬goal` to CNF → `UNSAT` emits RUP trace verified by `internal/sat/rup` → `PROVED`; `SAT` verifies model against original formula → `REFUTED` with counterexample.
- **Tier C (Polynomial / Rational Equality):** Substitute equalities from `Γ`, canonicalize `lhs - rhs` as sparse `sym.Poly` (or cross-multiply `Frac` with `den != 0` guards) → `0` is `PROVED` (`PolyEq`); nonzero constant or verified small-int witness is `REFUTED`.
- **Tier D (Unproved / Undecidable / Nonlinear):** **NEVER silently pass.**
  - Under `--strict` / `prove` / `theorem`: compile error `E_VC_UNPROVED` (`proof_status: UNKNOWN`).
  - Under default `run` / `--runtime-contracts` (non-`theorem` contracts): insert runtime assertion, emit warning `W_VC_RUNTIME_GUARD`, mark `CHECKED` (never promoted to `PROVED`).
  - Finite domain exhaustion (`hi - lo <= LIMIT`): kernel verifies all cases and marks **`BOUNDED`** (never `PROVED`).

### 3.5 Structured Diagnostics (`internal/diag`)
```go
type Span struct {
    File   string `json:"file"`
    Line   int    `json:"line"`    // 1-indexed
    Col    int    `json:"col"`     // 1-indexed rune
    EndCol int    `json:"end_col"` // 1-indexed exclusive
}
type Diagnostic struct {
    Code           string            `json:"code"`
    Severity       string            `json:"severity"` // "error"|"warning"|"note"
    Span           Span              `json:"span"`
    Message        string            `json:"message"`
    Expected       string            `json:"expected,omitempty"`
    Actual         string            `json:"actual,omitempty"`
    DimDiff        map[string]string `json:"dim_diff,omitempty"`
    Counterexample map[string]string `json:"counterexample,omitempty"`
    ProofStatus    string            `json:"proof_status,omitempty"`
    Hint           string            `json:"hint,omitempty"`
}
```
Prefixes: `E_LEX_*`, `E_PARSE_*`, `E_IMPORT_*`, `E_TYPE_*`, `E_PROMO_*`, `E_DIM_*`, `E_VC_*`, `E_MATCH_*`, `E_CERT_*`, `W_VC_RUNTIME_GUARD`, `E_RUNTIME_*`, `E_STEP_LIMIT`, `E_STACK_OVERFLOW`.

---

## 4. Trusted Computing Base (TCB) & 5 Domain Engines

- **TCB packages:** `internal/num`, `internal/sat/rup` (<150 LOC), `internal/sym` (specifically canonical `Poly`/`Frac` + interval eval), `internal/kernel`.
- **Untrusted engines:** `internal/sat` (CDCL solver), `internal/sim` (float64 integrators), `internal/eval`, `internal/types` (discharge heuristics). Every proof claim must pass `internal/kernel.Verify`.

1. **Exact Numeric & Certified Interval (`internal/num`):**
   - `Int`, `Rat`, `gcd`, `xgcd`, `mod_inv`, `pow_mod`, `TriBool` (`TriFalse`, `TriTrue`, `TriUnknown`).
   - Primality (`PrimeStatus`: `PROVED_PRIME | PROBABILISTIC_PRIME | COMPOSITE`): `< 2^64` deterministic Miller-Rabin (12 bases `{2,3,5,7,11,13,17,19,23,29,31,37}` exact `< 3.317e24`); `>= 2^64` BPSW (`PROBABILISTIC_PRIME`); arbitrary `PROVED_PRIME` requires kernel-verified **Pratt** or **Pocklington** certificate tree.
   - `Interval[lo, hi]`: `lo, hi *big.Float` with **explicit `prec >= 53` (default 128; NEVER `prec=0`)**, `lo` rounded `ToNegativeInf`, `hi` rounded `ToPositiveInf`. Exact outward bounds for `+`, `-`, `*`, `/` (Kahan extended union for Interval Newton), `sqrt`, integer/real `pow`.
   - Transcendentals with rigorous truncation remainder bounds (`B < 2^(-(prec+16))`):
     - `e`: `Σ_{k=0}^N 1/k!`, `0 < R_N < 1/(N!·N)`.
     - `exp(x)`: halving `|r| = |x|/2^k <= 1/2`, square `k` times, `|R_N(r)| <= 2|r|^(N+1)/(N+1)!`.
     - `ln(x)`: `x = m·2^k`, `m ∈ [0.75, 1.5]`, `u = (m-1)/(m+1)`, `|u| <= 1/5`, `|R_N| <= (2|u|^(2N+3)/(2N+3))·(25/24)`; `ln(2)` via `2·atanh(1/3)`.
     - `pi`: Machin `16·atan(1/5) - 4·atan(1/239)`, alternating `0 <= (-1)^(N+1) R_N(x) <= x^(2N+3)/(2N+3)`.
     - `sin(x)/cos(x)`: wide-interval `[-1,1]`, critical-point clamping, quadrant reduction `|r| <= π/4 + ε <= 1`, alternating remainder `|r|^(2N+3)/(2N+3)!` / `|r|^(2N+2)/(2N+2)!`, clamp `[-1,1]`.
   - **Interval Newton** (`N(X) = m - f([m])/F'(X)`) & **Moore-Skelboe B&B** root/bound isolator.

2. **Symbolic CAS + Unit-Preserving AD + Analytical Mechanics (`internal/sym`):**
   - Canonical immutable `Expr` (`Const(*big.Rat)`, `Var`, `Add`, `Mul`, `Pow`, `Call`) + sparse multivariate `Poly` (exact zero-test) + `Frac` (cross-multiply equality `p1*q2 - p2*q1 == 0`, zero multivar GCD in TCB).
   - `Diff`, `Grad`, `Jacobian`, `Hessian`, `Taylor`, `SimplifyEq`.
   - Forward-mode `Dual[T]` (`Val, Deriv, DimVal, DimSeed`, invariant `DimDeriv = DimVal - DimSeed`).
   - `EulerLagrange` (`d/dt(∂L/∂q̇) - ∂L/∂q`), `Legendre` (`L -> H` via exact fraction-free Bareiss elimination for quadratic-in-`q̇` systems), `HamiltonEqs`, `Poisson` (`{f, g}` + conservation check `∂Q/∂t + {Q, H} == 0`).

3. **CDCL SAT + Independent Tiny RUP Checker (`internal/sat`, `internal/sat/rup`):**
   - DIMACS + Tseitin encoder (`O(|AST|)` gates).
   - CDCL: flat `[]int32` literals (`(var<<1)|sign`), 2-watched literals, 1-UIP learning, EVSIDS (`decay=0.95`), phase saving, Luby restarts (`base=100`). **Pure-literal elimination MUST be disabled in proof-emitting mode** (PLE is RAT, not RUP).
   - `internal/sat/rup` (<150 LOC, stdlib only): `VerifyUNSAT(orig, trace)` derives `[]` strictly by reverse unit propagation from `orig`; `VerifyModel(orig, assignment)` verifies every clause in `orig`.

4. **Tiny Trusted Proof Kernel (`internal/kernel`):**
   - Status enum: `PROVED | REFUTED | CERTIFIED | BOUNDED | CHECKED | UNKNOWN`.
   - Rules verified independently (failure returns error, never silent pass):
     `Refl`, `Sym`, `Trans`, `Cong`, `PolyEq`, `LinArith` (Farkas weights `y>=0`, `y^T A = 0`, `y^T b < 0` or strict `==0`), `IntervalBound` (gap-free split tree + outward interval re-eval), `SatUnsatRup` (delegates to `rup.VerifyUNSAT`), `SatModel` (delegates to `rup.VerifyModel`), `BoundedForall` (exhaustive finite range → **`BOUNDED`**, never `PROVED`), `Induction1D` (requires BOTH base & step `PROVED`), `PrimeCert` (deterministic `<2^64` or Pratt/Pocklington tree; rejects BPSW), `SOS` (`p - c = Σ c_i q_i^2`, `c_i ∈ Q >= 0` checked via `PolyEq`!).
   - Canonical JSON schema `cert/v1` with `sha256` digest verified by `noether verify-cert <cert.json>`.

5. **Symplectic Integrators & Invariant Monitor (`internal/sim`):**
   - `Euler` (baseline blow-up), `RK4` (non-symplectic baseline secular drift), `Verlet` (Velocity Verlet 2nd-order symplectic), `Yoshida4` (exact triple-jump `w1 = 1/(2 - 2^(1/3))`, `w0 = 1 - 2*w1`, fused `c1=c4=w1/2`, `c2=c3=(w0+w1)/2`, `d1=d3=w1`, `d2=w0`).
   - `Monitor`: `max|ΔH|`, `end|ΔH|`, linear secular drift slope, `max|ΔP|`, `max|ΔL|`, Liouville `|det(Φ)-1|`, symplecticity `‖Φ^T J Φ - J‖_∞`. Reports `CHECKED` (float64 within tol) or `DRIFT_VIOLATION` (`CERTIFIED` reserved strictly for interval enclosures).

---

## 5. Runtime, Modules, CLI & `cert/v1` Format

- **Evaluator:** Desugared typed AST tree-walker + native Go fast-paths (`sat.Solve`, `sim.Integrate`, `num.CollatzRange`, `num.PrimeSieve`, `num.BisectRoot`).
- **Control flow:** explicit `ctrlNone | ctrlReturn | ctrlBreak | ctrlContinue | ctrlTailCall` (tail-call trampoline, `maxCallDepth=1024`, `Meter` with `maxSteps=10_000_000` and per-op counters for CS complexity demos).
- **Modules:** `import "rel/path"` / `import math.foo`, canonicalized via `filepath.Abs`+`Clean`, 3-color DFS cycle detection emitting `E_IMPORT_CYCLE` with full chain.
- **CLI (`cmd/noether`):**
  - `run <file>` (`--max-steps`, `--max-depth`, `--cert <path>`, `--runtime-contracts`, `--json`)
  - `check <file>` (`--json`, `--strict`, `--runtime-contracts`)
  - `prove <file>` (`--cert <path>`, `--json`, `--timeout`)
  - `verify-cert <cert.json>` (`--json`, `--strict` — calls `internal/kernel` ONLY)
  - `test [path...]` (`--json`, `-v`)
  - `repl` (`:t`, `:dim`, `:ast`, `:cert`, `:quit`)
  - `ast <file>` (`--json`, `--raw`)
  - `bench <file>` (`--runs`, `--json`)
- **Exit codes:** `0` ok / valid / all proved, `1` error / refuted / invalid cert / failed test, `2` usage / `UNKNOWN` under `--strict`.
- **JSON `cert/v1`:** `{schema:"cert/v1", lang:"noether", source_sha256, generated_at, overall_status, obligations:[{id, span, status, rule, goal, evidence, sub_proofs}], kernel_digest_sha256}`.

---

## 6. Acyclic Package Import DAG

- **Layer 0 (stdlib only):** `internal/diag`, `internal/token`, `internal/dim`, `internal/num`, `internal/sat/rup`
- **Layer 1:** `internal/lexer`→`{diag,token}`, `internal/ast`→`{diag,token}`, `internal/sym`→`{num,dim}`, `internal/sim`→`{num,dim}`, `internal/sat`→`{sat/rup}`
- **Layer 2:** `internal/parser`→`{diag,token,lexer,ast}`, `internal/kernel`→`{diag,num,sym,sat/rup}` *(never imports `sat`, `types`, `eval`!)*
- **Layer 3:** `internal/loader`→`{diag,token,lexer,parser,ast}`, `internal/value`→`{diag,ast,dim,num,sym,kernel}`, `internal/types`→`{diag,ast,dim,num,sym,sat,kernel}`
- **Layer 4:** `internal/eval`→`{diag,ast,dim,num,sym,sat,kernel,sim,loader,value,types}`, `internal/repl`→`{diag,ast,loader,types,eval,value}`
- **Layer 5:** `cmd/noether`→`{diag,ast,loader,types,eval,repl,kernel,value}`

---

## 7. Exact Non-Overlapping Wave 2 File-Ownership Map (12 Concurrent Workers)

*(Read-only frozen file: `go.mod` — created in Wave 1, NEVER modified by Wave 2 workers.)*

| Worker | Role | Exclusive Owned Paths | Core Exported Contract |
|---|---|---|---|
| `dev-front` | Lexer & diagnostics | `internal/diag/*.go`, `internal/token/*.go`, `internal/lexer/*.go` | `diag.{Span,Diagnostic,Bag,RuntimeError}`; `token.{Kind,Token}`; `lexer.New(file,src)` |
| `dev-parser` | AST, parser, loader | `internal/ast/*.go`, `internal/parser/*.go`, `internal/loader/*.go` | `ast.{File,Decl,Stmt,Expr,TypeExpr,Pattern,DimExpr,UnitExpr}`; `parser.Parse(file,src)`; `loader.Load(path)` |
| `dev-num` | Exact & certified math | `internal/num/*.go` | `num.{TriBool,Int,Rat,PrimeStatus,PrimeCert,Interval,BisectRoot,CollatzRange,PrimeSieve}` |
| `dev-dim-sim` | Physics dims & integrators | `internal/dim/*.go`, `internal/sim/*.go` | `dim.{Vec,Unit,Registry,BuckinghamPi}`; `sim.{Method,State,Result,Monitor,Integrate}` |
| `dev-sym` | CAS, AD & mechanics | `internal/sym/*.go` | `sym.{Expr,Poly,Frac,Dual,Diff,Grad,Jacobian,Hessian,Taylor,SimplifyEq,EulerLagrange,Legendre,HamiltonEqs,Poisson}` |
| `dev-sat` | CDCL + tiny RUP checker | `internal/sat/*.go`, `internal/sat/rup/*.go` | `rup.{Clause,VerifyUNSAT,VerifyModel}`; `sat.{CNF,Tseitin,Result,Solve}` |
| `dev-kernel` | Tiny TCB proof kernel | `internal/kernel/*.go` | `kernel.{Status,Rule,Obligation,Cert,Verify,WriteJSON,ReadJSON}` |
| `dev-types` | Type/dim/VC checker | `internal/types/*.go` | `types.{Type,TypedProgram,Checker,CheckProgram}` |
| `dev-runtime` | Value, eval, REPL, CLI | `internal/value/*.go`, `internal/eval/*.go`, `internal/repl/*.go`, `cmd/noether/main.go` | `value.{Value,Env,Meter,CallContext}`; `eval.{Run,RunTests,RunBench}`; `repl.Start`; CLI `noether` |
| `ops-demos` | 7 Frontier demos | `examples/*.noe`, `examples/README.md` | 7 executable `.noe` demos below |
| `ops-negtests` | Soundness fixtures | `testdata/fail/*`, `testdata/pass/*` | Compile-fail, import-cycle & tampered-cert fixtures |
| `ops-qa-build` | Build, integration & bench | `Makefile`, `scripts/verify.sh`, `tests/*_test.go` | `go build`, `go test ./...`, zero-dep guard, CLI smoke & benchmarks |

**Wave 2 Build Order (Zero Circular Breaks):**
1. **Step 2.0 (pre-fanout, `build-lead`):** Create minimal compiling `contract.go` stubs ONLY for Layer 0–3 exported signatures above (or launch Layer 0–2 first, wait ~1 turn, then Layer 3–4 — even faster: stub-first lets all 12 workers edit disjoint files concurrently from minute 0!). Wait: after stub creation, assign **exclusive file ownership** so each `dev-*` owns and updates only its own directory's `.go` files (never touching another worker's directory!). Coordinate any contract signature adjustment exclusively through `build-lead`.
2. **Parallel Implementation:** All 12 workers write full implementations + package `*_test.go` unit tests.
3. **Integration:** `ops-qa-build` runs `go build -o bin/noether ./cmd/noether`, `go test ./...`, executes all 7 demos (emitting & verifying `--cert` JSON), and asserts every `testdata/fail/*` fixture fails with the exact expected diagnostic code / exit status.

---

## 8. Required Wave 2 Frontier Demos & Negative Soundness Tests

### 7 Frontier Demos (`examples/*.noe`)
1. `01_collatz_sieve.noe` — exact `Int`/`Rat` kernel-checked mod-2^k parity-sieve affine contraction rules + zero-overflow exhaustion `[1, 10^5]`, peak & max stopping-time witness, honest `BOUNDED` status.
2. `02_sos_and_quintic_root.noe` — exact `ℚ`-SOS proof `x^4 - x^3 + x^2 - x + 1 = (x^2 - x/2)^2 + 3/4*(x - 2/3)^2 + 2/3 >= 2/3` (`PROVED`) + outward-rounded bisection/Newton root of `x^5 - x - 1 = 0` to width `< 1e-12` (`CERTIFIED`).
3. `03_prime_cert_gaps.noe` — arbitrary-precision modular arith, Pratt/Pocklington primality certificate (`PROVED` vs BPSW `PROBABILISTIC_PRIME`), and prime gap scan.
4. `04_kepler_symplectic.noe` — Kepler 2D orbit (`e=0.6`, `dt=0.01`, 100 orbits / `62,832` steps) with compile-time SI dims comparing Euler vs RK4 vs Velocity Verlet vs Yoshida-4 (`max|ΔH|`, `end|ΔH|`, `max|ΔL|`).
5. `05_noether_buckingham.noe` — central-force Lagrangian → Euler-Lagrange → Hamiltonian, `{H, p_phi} == 0` (`PROVED`), `{H, p_r} != 0` (`REFUTED`), plus pendulum Buckingham Π `T^2 * g / l` (`T * g^(1/2) * l^(-1/2)`).
6. `06_ramsey_r33_rup.noe` — CDCL SAT `R(3,3)=6`: `n=5` verified `C_5` witness (`PROVED` / `SAT`) and `n=6` `UNSAT` (`REFUTED`) + standalone RUP proof verified by `noether verify-cert`.
7. `07_verified_bsearch.noe` — half-open `[lo, hi)` binary search with `requires`, `invariant`, `decreases hi - lo`, overflow-free midpoint, step bound `<= floor(log2(n)) + 1` (`PROVED` arithmetic bounds + `CHECKED` quantified array predicate).

### 6 Negative Soundness Fixtures (`testdata/fail/*`)
1. `01_unit_mismatch_kepler.noe` — drops `m` in `-G*M/|q|` → `E_DIM_MISMATCH` (`dim_diff: {"M":"+1"}`).
2. `02_transcendental_unit.noe` — `sin(3.0 [m])` → `E_DIM_NOT_DIMENSIONLESS`.
3. `03_silent_float_to_rat.noe` — assigns `Float` to `Rat` / mixes `Interval` & `Float` / treats overlapping `Interval` comparison as `Bool` → `E_TYPE_MISMATCH` / `E_PROMO_UNCERTIFIED`.
4. `04_refinement_unsound.noe` — claims `prove (x >= 0)` without hypothesis or promotes `BOUNDED` to `PROVED` → `E_VC_UNPROVED` / `UNKNOWN`.
5. `05_tampered_rup_cert.json` — valid `R(3,3)` UNSAT cert with 1 deleted/mutated RUP clause → `verify-cert` exits `1`.
6. `06_import_cycle_a.noe` (+ `06_import_cycle_b.noe`) — cycle `a -> b -> a` → `E_IMPORT_CYCLE`.
