# Noether Language Specification (v2.0)

**Language:** `noether` · **File extension:** `.noe` · **CLI:** `noether` · **Certificate schemas:** `cert/v1` | `cert/v2`  
**Execution engines:** `vm` (default, 74 opcodes) | `tree` (reference oracle) · **Implementation baseline:** Go `1.24.3` (`go.mod`, zero external dependencies, 29 `internal/` packages / 31 total)

Noether is a statically typed scientific and systems programming language unifying exact arbitrary-precision arithmetic, outward-rounded interval enclosures, exact/certified complex numbers, compile-time rational-exponent physical dimensions, dimension-aware N-D tensors and radix-2 FFT, reverse-mode AD, symbolic algebra (including Gröbner bases and Nullstellensatz cofactors), DPLL(T)/SMT, exact `ℚ` and Krawczyk linear algebra, certified ODE enclosures, quantum operators and Schrödinger solvers, continuum PDEs (incl. 2D Navier-Stokes `ω-ψ`), BMC/k-induction/CEGIS, deterministic parallel primitives, CDCL SAT with independent RUP UNSAT proof verification, and symplectic Hamiltonian integration.

**Core Design Law — Zero Silent Lying:** No silent `Float → Rat`/`Interval`/`Complex[Rat|Interval]` coercion, no silent 64-bit integer overflow, no probabilistic primality called `PROVED`, no finite-range exhaustion or bounded unrolling called unbounded `PROVED`, no runtime-guarded contract or `float64` simulation/quantum/PDE monitor called `PROVED`/`CERTIFIED`, and no unverified solver output trusted by the proof kernel (`29` rules: `18` `cert/v1` + `11` `cert/v2`).

---

## 1. Lexical Structure

Implemented in [internal/token/contract.go](file:///home/antigravity/noether/internal/token/contract.go) and [internal/lexer/contract.go](file:///home/antigravity/noether/internal/lexer/contract.go). Source text is UTF-8; invalid UTF-8 byte sequences emit `E_LEX_INVALID`.

### 1.1 Comments & Whitespace

- **Line comments:** `// ...` up to (not consuming) `\n` or `\r`, preserving the newline for automatic semicolon insertion (ASI).
- **Block comments:** `/* ... */`, arbitrarily **nested**. Unterminated block comments emit `E_LEX_INVALID`. Newlines inside block comments set the ASI flag.
- **Line endings:** `\n`, `\r\n`, and bare `\r` are normalized as newlines.
- **Horizontal whitespace:** space, `\t`, `\f`, `\v`, and other `unicode.IsSpace` runes.

### 1.2 Identifiers

ASCII-only identifier syntax (`isIdentStart`, `isIdentPart`):

```text
IDENT ::= [a-zA-Z_][a-zA-Z0-9_]*
```

Contextual keywords recognized by the parser without being reserved in `token`: `test`, `bench` (at top level when followed by `STRING`), `vars`, `var` (inside `solve`), and strategy names after `by`.

### 1.3 Reserved Keywords (40)

```text
module      import      as          pub         let         mut         const       fn
type        dimension   unit        match       if          else        while       for
in          break       continue    return      sym         lagrangian  hamiltonian theorem
prove       check       certify     solve       simulate    sat         csp         by
to          where       requires    ensures     invariant   decreases   forall      exists
```

Boolean literals `true` and `false` lex as token kind `BOOL` (not `IDENT`).

### 1.4 Built-in `ProofStatus` Literals (6)

Lexed as token kind `PROOF_STATUS`:

```text
PROVED   REFUTED   CERTIFIED   BOUNDED   CHECKED   UNKNOWN
```

### 1.5 Literals

| Token Kind | Syntax | Exact Semantic Type | Examples |
|---|---|---|---|
| `INT` | `[0-9][0-9_]*`, `0x`/`0X` hex, `0b`/`0B` bin | Arbitrary-precision exact `Int` (`*big.Int`) | `0`, `42`, `1_000_000`, `0xFF`, `0b1010` |
| `DEC` | digits with `.[0-9]` and/or `[eE][+-]?[0-9]+` | Exact canonical `Rat` (`*big.Rat`) | `0.1`, `3.14`, `1e-5`, `2.5e+3` |
| `FLOAT` | `INT` or `DEC` followed by suffix `f` | Explicit IEEE-754 `Float` (`float64`) | `0.0f`, `3.14f`, `1e-6f`, `2f` |
| `STRING` | `"..."` (single-line; escapes `\n \r \t \\ \" \0 \xHH \uHHHH`) | Immutable UTF-8 `String` | `"kepler"`, `"\u03c0"` |
| `BOOL` | `true` \| `false` | `Bool` | `true` |
| `PROOF_STATUS` | See §1.4 | `ProofStatus` | `PROVED`, `BOUNDED` |

Notes:
- A `.` after an integer is only consumed as a fractional point when immediately followed by an ASCII digit, so `1..10` lexes as `INT DOTDOT INT`.
- Invalid hex/binary literals (`0x`, `0b`), missing exponent digits (`1e+`), unterminated strings, newlines in strings, and invalid escape sequences emit `E_LEX_INVALID`.
- **Same-line unit annotation:** `NUMBER [UnitExpr]` attaches a unit only when `[` appears on the **same line** as `NUMBER`. Unit brackets never attach to `IDENT` or `]`.
- **No implicit multiplication:** `2*x` is required (`2x` is two tokens).

### 1.6 Operators, Delimiters & Unicode Aliases

ASCII tokens:

```text
->   =>   <=>   &&   ||   ==   !=   <    <=   >    >=   ..   ..=
+    -    *     /    %    ^    !    =    :    ,    .    ::
(    )    [     ]    {    }    #{   |    ;
```

Standalone `&` and `#` (not followed by `&` or `{`) emit `E_LEX_INVALID`.

Implemented **Unicode lex aliases** ([internal/lexer/contract.go:L317-L351](file:///home/antigravity/noether/internal/lexer/contract.go#L317-L351)):

| Unicode | Equivalent Token | Literal |
|---|---|---|
| `→` (U+2192) | `ARROW` | `->` |
| `∀` (U+2200) | `FORALL` | `forall` |
| `∃` (U+2203) | `EXISTS` | `exists` |
| `≠` (U+2260) | `NEQ` | `!=` |
| `≤` (U+2264) | `LE` | `<=` |
| `≥` (U+2265) | `GE` | `>=` |
| `∧` (U+2227) | `AND` | `&&` |
| `∨` (U+2228) | `OR` | `||` |
| `¬` (U+00AC) | `BANG` | `!` |
| `⇒` (U+21D2) | `FAT_ARROW` | `=>` |
| `∂` (U+2202) | `IDENT` | `diff` |

No other Unicode symbols, 2D layout, or user-defined/mixfix operators exist.

### 1.7 Automatic Semicolon Insertion (ASI)

Go-style ASI inserts a synthetic `;` (with `Span.Col == Span.EndCol`) across a newline when the previous token is one of:

```text
IDENT   INT   DEC   FLOAT   STRING   BOOL   PROOF_STATUS   )   ]   }   return   break   continue
```

**except** when the next token is one of:

```text
else   where   requires   ensures   invariant   decreases   by   for (when preceded by check on the same statement)
```

### 1.8 Comment Trivia Side-Table & Doc Comments (v2.0)

Implemented in [internal/lexer/trivia.go](file:///home/antigravity/noether/internal/lexer/trivia.go). `TokenizeWithTrivia()` records non-semantic comment trivia (`TriviaLineComment` for `// ...`, `TriviaDocComment` for `/// ...`, and `TriviaBlockComment` for `/* ... */`) alongside the token stream **without** altering `NextToken()`, `TokenizeAll()`, or ASI. [internal/fmt/](file:///home/antigravity/noether/internal/fmt/fmt.go) consumes trivia to preserve comments across formatting, and [internal/parser/parser.go](file:///home/antigravity/noether/internal/parser/parser.go) attaches leading `///` doc comments via `lexer.DocCommentSpan` for `noether doc`.

---

## 2. Formal EBNF Grammar & Precedence

Derived directly from [internal/parser/parser.go](file:///home/antigravity/noether/internal/parser/parser.go) (recursive-descent declarations/statements/types/patterns + Pratt expressions). Noether v2.0 adds **zero** new reserved keywords or grammar productions: `Complex[T]`, `Tensor[...]`, `Qty[Complex[T], D]`, and `par_*` reuse existing parameterized `Type` and call syntax.

### 2.1 Grammar

```ebnf
Program      ::= ModuleDecl? ImportDecl* TopItem* EOF
ModuleDecl   ::= "module" ModPath ";"
ImportDecl   ::= "import" ( ModPath | STRING ) ( "as" IDENT | "{" IdentList "}" )? ";"
ModPath      ::= IDENT ( "." IDENT )*

TopItem      ::= "pub"? ( ConstDecl | LetDecl | SymDecl | FnDecl | TypeDecl
                        | DimDecl | UnitDecl | TheoremDecl | TestDecl | BenchDecl )
               | Stmt

ConstDecl    ::= "const" IDENT ( ":" Type )? "=" Expr ";"
LetDecl      ::= "let" "mut"? IDENT ( ":" Type )? "=" Expr ";"
SymDecl      ::= "sym" IdentList ( ":" Type )? ";"
IdentList    ::= IDENT ( "," IDENT )* ","?

FnDecl       ::= "fn" IDENT TypeParams? "(" Params? ")" ( "->" Type )? FnClause* Block
TypeParams   ::= "[" TypeParam ( "," TypeParam )* ","? "]"
TypeParam    ::= IDENT ( ":" IDENT )?
Params       ::= Param ( "," Param )* ","?
Param        ::= IDENT ( ":" Type )?
FnClause     ::= ( "where" | "requires" | "ensures" | "decreases" ) ExprNoStruct

TypeDecl     ::= "type" IDENT TypeParams? "=" TypeDef ";"
TypeDef      ::= "|"? Variant ( "|" Variant )*           (* ADT sum type *)
               | Type                                    (* alias / record / refinement *)
Variant      ::= IDENT ( "(" TypeList ")" | "{" FieldTypes "}" )?
DimDecl      ::= "dimension" IDENT "=" DimExpr ";"
UnitDecl     ::= "unit" IDENT "=" UnitDefExpr ";"

TheoremDecl  ::= "theorem" IDENT ( "(" Params? ")" )?
                 ( "requires" ExprNoStruct )?
                 "{" Expr "}" ( "by" Strategy )? ";"
TestDecl     ::= "test" STRING Block                     (* contextual keyword *)
BenchDecl    ::= "bench" STRING Block                    (* contextual keyword *)
Strategy     ::= IDENT | "sat" | "csp"                   (* see §7.1 for recognized values *)

Type         ::= IDENT ( "[" TypeArgList "]" )?
               | "(" TypeList? ")"                       (* () or tuple type *)
               | "[" Type "]"                            (* list type *)
               | "fn" "(" TypeList? ")" "->" Type
               | "{" IDENT ":" Type "|" Expr "}"         (* refinement type *)
               | "{" FieldTypes? "}"                     (* record type *)
TypeArgList  ::= TypeArg ( "," TypeArg )* ","?
TypeArg      ::= DimExpr | Type                          (* DimExpr on `1`, `ID (^|*|/)`, or dim parens *)
TypeList     ::= Type ( "," Type )* ","?
FieldTypes   ::= FieldType ( "," FieldType )* ","?
FieldType    ::= FieldName ":" Type                      (* IDENT or any keyword *)

DimExpr      ::= DimTerm ( ( "*" | "/" ) DimTerm )*
DimTerm      ::= ( IDENT | "1" ) ( "^" SignedRat )? | "(" DimExpr ")"
UnitDefExpr  ::= UnitTerm ( ( "*" | "/" ) UnitTerm )*
UnitTerm     ::= ( IDENT | NUMBER ) ( "^" SignedRat )? | "(" UnitDefExpr ")"
UnitExpr     ::= UnitAtom ( ( "*" | "/" ) UnitAtom )*
UnitAtom     ::= ( IDENT | "1" ) ( "^" SignedRat )? | "(" UnitExpr ")"
SignedRat    ::= ( "(" "-"? INT ( "/" INT )? ")" ) | ( "-"? INT ( "/" INT )? )
                                                         (* `/` consumed iff followed by INT *)

Block        ::= "{" Stmt* Expr? "}"
Stmt         ::= LetDecl | ConstDecl | SymDecl | FnDecl | TypeDecl | DimDecl | UnitDecl
               | ReturnStmt | BreakStmt | ContinueStmt
               | WhileStmt | ForStmt | AssignOrExpr ";"
ReturnStmt   ::= "return" Expr? ";"
BreakStmt    ::= "break" ";"
ContinueStmt ::= "continue" ";"
WhileStmt    ::= "while" ExprNoStruct LoopClause* Block
LoopClause   ::= ( "invariant" | "decreases" ) ExprNoStruct
ForStmt      ::= "for" IDENT "in" ExprNoStruct Block
AssignOrExpr ::= Expr ( "=" Expr )?                      (* LHS restricted to IDENT, idx, or field *)

Primary      ::= NUMBER UnitAnnot?                       (* same-line `[UnitExpr]` only *)
               | STRING | BOOL | PROOF_STATUS | IDENT
               | IDENT "{" FieldInits? "}"               (* suppressed in ExprNoStruct *)
               | "{" FieldName ":" Expr ( "," FieldInit )* ","? "}"  (* anonymous record *)
               | "#{" MapEntries? "}"                    (* map literal; empty is #{} *)
               | "[" ExprList? "]"                       (* list literal *)
               | "(" ")" | "(" Expr "," ")" | "(" Expr ( "," Expr )* ","? ")"
               | "(" Expr ")"                            (* grouping *)
               | Block | IfExpr | MatchExpr | LambdaExpr
               | QuantExpr | MechExpr | ReasonExpr | SolveExpr | SimulateExpr

UnitAnnot    ::= "[" UnitExpr "]"
FieldInits   ::= FieldInit ( "," FieldInit )* ","?
FieldInit    ::= FieldName ( ":" Expr )?                 (* shorthand `x` allowed *)
MapEntries   ::= MapEntry ( "," MapEntry )* ","?
MapEntry     ::= ( FieldName ":" | Expr ":" ) Expr       (* bare FieldName => String key *)

IfExpr       ::= "if" ExprNoStruct Block ( "else" ( IfExpr | Block ) )?
MatchExpr    ::= "match" ExprNoStruct "{" MatchArm* "}"
MatchArm     ::= Pattern ( "if" ExprNoStructNoFatArrow )? "=>" ( Block ","? | Expr ( "," | ";" | &"}" ) )
Pattern      ::= PatAtom ( "|" PatAtom )*
PatAtom      ::= "_" | IDENT | "-"? NUMBER | STRING | BOOL | PROOF_STATUS
               | IDENT "(" PatList? ")"
               | IDENT "{" FieldPats? "}"
               | "[" PatList? ( ".." IDENT? )? "]"
               | "(" PatList? ")"
PatList      ::= Pattern ( "," Pattern )* ","?
FieldPats    ::= FieldName ( ":" Pattern )? ( "," FieldName ( ":" Pattern )? )* ","?

LambdaExpr   ::= "||" ( "->" Type )? ( Block | Expr )
               | "|" Params? "|" ( "->" Type )? ( Block | Expr )
QuantExpr    ::= ( "forall" | "exists" ) IDENT "in" ExprNoFatArrow ( ":" | "=>" ) Expr

MechExpr     ::= ( "lagrangian" | "hamiltonian" ) "(" Expr ( "," Expr )? ")" Block
               | "hamiltonian" "(" Expr ")"              (* Legendre transform *)
ReasonExpr   ::= ( "prove" | "certify" ) Expr ( "by" Strategy )?
               | "check" Expr ( "for" IDENT "in" Expr )?
SolveExpr    ::= "solve" ( "sat" | "csp" ) "{" SolveStmt* Expr "}"
SolveStmt    ::= ( "vars" IdentList | "var" IDENT "in" Expr ) ";"
SimulateExpr ::= "simulate" ExprNoStruct "{" FieldInits? "}"
```

Notes on parser rules:
- Inside `#{ ... }`, bare keys (`FieldName : expr`) evaluate as `String` keys even when a `sym` variable with that name is in scope.
- `UnitAtom` inside `NUMBER [UnitExpr]` and `to [UnitExpr]` passes `allowNum = false` (only identifiers or literal `1`). `UnitDefExpr` inside `unit name = ...` passes `allowNum = true` (arbitrary numeric scale factors allowed).
- `FieldName` accepts `IDENT` or any reserved keyword, allowing record fields like `{ type: ..., to: ... }`.
- Block-terminated expressions (`Block`, `IfExpr`, `MatchExpr`, `SolveExpr`, `SimulateExpr`, and `MechExpr` with a block body) may omit a trailing `;` when used as statements.

### 2.2 Pratt Expression Precedence (lowest → highest)

From [internal/parser/parser.go:L1158-L1311](file:///home/antigravity/noether/internal/parser/parser.go#L1158-L1311):

| Level | Operators / Forms | Fixity | `(lbp, rbp)` | Notes |
|---:|---|---|---|---|
| 1 | `prove`, `certify`, `check` | prefix | `rbp = 1` | Stops at `by`, `for`, `;`, `,`, `)`, `}` |
| 2 | `=>`, `<=>` | infix-R | `(2, 1)` | `=>` suppressed inside match guards & quantifier domains |
| 3 | `||` | infix-L | `(4, 5)` | Logical OR |
| 4 | `&&` | infix-L | `(6, 7)` | Logical AND |
| 5 | `==`, `!=`, `<`, `<=`, `>`, `>=`, `in` | non-assoc | `(8, 9)` | Chaining emits `E_PARSE_SYNTAX` |
| 6 | `..`, `..=` | non-assoc | `(10, 11)` | Half-open / closed range; chaining forbidden |
| 7 | `to [UnitExpr]` | postfix | `lbp = 12` | Unit conversion |
| 8 | `+`, `-` | infix-L | `(14, 15)` | Numeric / qty / dual / interval / sym / string |
| 9 | `*`, `/`, `%` | infix-L | `(16, 17)` | `Int / Int` yields exact `Rat` |
| 10 | unary `-`, `!` | prefix | `rbp = 18` | `-x^2` parses as `-(x^2)` |
| 11 | `^` | infix-R | `(20, 18)` | `2^3^2` parses as `2^(3^2)`; `2^-3` parses as `2^(-3)` |
| 12 | `.f`, `(args)`, `[idx]`, `::[TypeArgs](args)` | postfix | `lbp = 22` | Turbofish requires trailing `(args)` |
| 13 | primary atoms | atom | — | Tightest (`NUMBER [UnitExpr]`, literals, etc.) |

---

## 3. Types, Numeric Tower & Conversion Rules

Implemented in [internal/types/types.go](file:///home/antigravity/noether/internal/types/types.go), [internal/num/](file:///home/antigravity/noether/internal/num/contract.go), and [internal/value/value.go](file:///home/antigravity/noether/internal/value/value.go).

### 3.1 Core Type Lattice

- **Control & Logic:** `Never` (bottom), `()` (`Unit`), `Bool`, `TriBool` (`FALSE | TRUE | UNKNOWN` — Kleene 3-valued logic from interval comparisons; **never** silently coerces to `Bool`, emitting `E_INTERVAL_COERCE`).
- **Numeric Tower:**
  - `Int` — immutable arbitrary-precision integer (`*big.Int`). No silent 64-bit overflow.
  - `Rat` — immutable canonical reduced rational (`*big.Rat`, denominator `> 0`). Exact decimal literals (`0.1 + 0.2 == 0.3` is exact `true`).
  - `Float` — explicit IEEE-754 `float64` (`f` suffix or explicit `to_float`).
  - `Interval` — outward-rounded closed real enclosure `[lo, hi]` backed by `*big.Float` with explicit precision `prec >= 53` (default `128`; `lo` rounded `ToNegativeInf`, `hi` rounded `ToPositiveInf`).
  - `Complex` / `Complex[T]` (v2.0, [internal/num/complex.go](file:///home/antigravity/noether/internal/num/complex.go)) — `ComplexRat` (`Rat`), `ComplexIV` (`Interval`), or `ComplexFloat` (`Float`); no silent `Float ↔ Complex[Rat|Interval]` coercion.
  - *(Note: `ZMod` is **not** implemented as a type or runtime value.)*
- **Physics, Symbolic, Tensor & Linear:**
  - `Qty[T, D]` — scalar `T` (including `Complex[T]`) carrying exact rational-exponent dimension `D`. Normalized so `Qty[T, 1] ≡ T`.
  - `Dual[T, D, W]` — forward-mode AD pair (`val: Qty[T, D]`, `deriv: Qty[T, D - W]`).
  - `Sym` — canonical immutable symbolic expression DAG with optional variable dimension environment (`map[string]dim.Vec`).
  - `Vec[T, N]`, `Mat[T, M, N]` — type-level fixed-size homogeneous vector/matrix representations.
  - `Tensor` / `Tensor[T, ...]` (v2.0, [internal/tensor/contract.go](file:///home/antigravity/noether/internal/tensor/contract.go)) — N-D row-major tensor with optional static `Shape` and uniform `Dim` (or per-element `Dims` at runtime).
- **Collections, ADTs, Functions & Proof:**
  - `String` — immutable UTF-8 string.
  - `List[T]` — ordered list (`[a, b, c]`).
  - `Tuple` — `()` or `(T1, T2, ...)`.
  - `Map[K, V]` — map literal (`#{ k: v }`). **Excluded map key types:** `Float`, `Interval`, `Sym`, `Dual`, `Fn` (enforced by `IsValidMapKey`).
  - `Record` — structural `{ f1: T1, ... }` (closed or open for polymorphic result records).
  - Nominal ADT (`type Name = | V1 | V2(...) | V3 { ... }`), `Option[T]`, `Result[T, E]`.
  - `Fn` — `fn(P1, ...) -> R` (first-class closures; VM supports `OpTailCall` in-place frame reuse).
  - `ProofStatus` — epistemic status literal type.
  - `Cert` — `cert/v1` or `cert/v2` proof certificate object.
- **Refinements:** `{ x: T | P(x) } <: T`. Widening forgets `P`; narrowing emits a verification condition (see §5).
- **No `Any` surface type.** Parametric type/dimension variables are used instead.

### 3.2 Numeric Promotion & Assignment Matrix

Source of truth: `PromoteScalarBinary` ([internal/types/types.go](file:///home/antigravity/noether/internal/types/types.go#L943-L1004)) and `CheckAssignable` ([internal/types/types.go](file:///home/antigravity/noether/internal/types/types.go#L1290-L1410)).

#### Binary Operations (`PromoteScalarBinary`)

| Left \ Right | `Int` | `Rat` | `Interval` | `Float` | `Sym` |
|---|---|---|---|---|---|
| **`Int`** | `Int` (`/` yields `Rat`) | `Rat` | `Interval` | `E_PROMO_UNCERTIFIED` | `Sym` |
| **`Rat`** | `Rat` | `Rat` | `Interval` | `E_PROMO_UNCERTIFIED` | `Sym` |
| **`Interval`** | `Interval` | `Interval` | `Interval` | `E_PROMO_UNCERTIFIED` | `E_TYPE_MISMATCH` |
| **`Float`** | `E_PROMO_UNCERTIFIED` | `E_PROMO_UNCERTIFIED` | `E_PROMO_UNCERTIFIED` | `Float` | `E_TYPE_MISMATCH` |
| **`Sym`** | `Sym` | `Sym` | `E_TYPE_MISMATCH` | `E_TYPE_MISMATCH` | `Sym` |

#### Assignment / Explicit Conversion Matrix (`CheckAssignable`)

| From \ To | `Int` | `Rat` | `Interval` | `Float` | `Sym` | `Bool` |
|---|---|---|---|---|---|---|
| **`Int`** | ok | lossless widen | lossless outward widen | `E_TYPE_MISMATCH` → `to_float(x)` | ok | `E_TYPE_MISMATCH` |
| **`Rat`** | `E_TYPE_MISMATCH` → `int`/`floor`/`ceil` | ok | lossless outward widen | `E_TYPE_MISMATCH` → `to_float(x)` | ok | `E_TYPE_MISMATCH` |
| **`Interval`** | `E_TYPE_MISMATCH` | `E_TYPE_MISMATCH` | ok | `E_PROMO_UNCERTIFIED` → `lo`/`hi`/`midpoint` | `E_TYPE_MISMATCH` | `E_TYPE_MISMATCH` |
| **`Float`** | `E_TYPE_MISMATCH` | `E_TYPE_MISMATCH` → `rat_exact_ieee(x)` | `E_PROMO_UNCERTIFIED` → `interval_from_float`/`interval_ulp` | ok | `E_TYPE_MISMATCH` | `E_TYPE_MISMATCH` |
| **`TriBool`** | — | — | — | — | — | `E_INTERVAL_COERCE` |

### 3.3 `Complex` & `Tensor` Promotion Rules (v2.0)

- **`promoteComplexBinary` ([internal/types/types.go](file:///home/antigravity/noether/internal/types/types.go#L1006-L1049)):** preserves exactness strictly — mixing `Complex[Rat]` or `Complex[Interval]` with `Float` emits `E_PROMO_UNCERTIFIED`; unparameterized `Complex` cannot silently narrow to `Complex[T]` on assignment.
- **`promoteTensorBinary` ([internal/types/types.go](file:///home/antigravity/noether/internal/types/types.go#L1051-L1112)):** applies right-aligned NumPy broadcasting (`E_SHAPE_MISMATCH` on incompatible shapes) and preserves tensor `Dim` (`E_DIM_MISMATCH` on incompatible units).

---

## 4. Physical Dimensions & SI Unit System

Implemented in [internal/dim/](file:///home/antigravity/noether/internal/dim/contract.go), [internal/types/dimcheck.go](file:///home/antigravity/noether/internal/types/dimcheck.go), and [internal/value/value.go](file:///home/antigravity/noether/internal/value/value.go).

### 4.1 7-Base Rational-Exponent Vector

Dimensions are exact rational vectors over the 7 SI base dimensions plus sorted sparse custom base dimensions declared via `dimension Name = Name;`:

| Index | Symbol | SI Base Unit | Quantity |
|---:|---|---|---|
| 0 | `L` | `m` | Length |
| 1 | `M` | `kg` | Mass |
| 2 | `T` | `s` | Time |
| 3 | `I` | `A` | Electric current |
| 4 | `Theta` | `K` | Thermodynamic temperature |
| 5 | `N` | `mol` | Amount of substance |
| 6 | `J` | `cd` | Luminous intensity |

Canonical printing order in `dim.Vec.String()` is `M, L, T, I, Theta, N, J` (e.g., `M^1 L^2 T^-2`, or `1` when dimensionless). In `types.DimString()`, order is `L, M, T, I, Theta, N, J` joined with `*` (e.g., `L^2*M*T^-2`). Zero exponents are omitted; all exponents are reduced `*big.Rat` values.

### 4.2 Predeclared Units & Exact Scales

Runtime `dim.NewRegistry()` ([internal/dim/registry.go](file:///home/antigravity/noether/internal/dim/registry.go)) and `types.NewDimEnv()` ([internal/types/dimcheck.go](file:///home/antigravity/noether/internal/types/dimcheck.go)) both preload **42** aligned unit entries:
- **SI base units (scale `1`):** `m`, `kg`, `s`, `A`, `K`, `mol`, `cd` (plus dimensionless `1`).
- **SI derived units (scale `1`):** `N` (`M L T^-2`), `J` (`M L^2 T^-2`), `W` (`M L^2 T^-3`), `Pa` (`M L^-1 T^-2`), `Hz` (`T^-1`), `C` (`I T`), `V` (`M L^2 T^-3 I^-1`), `Ohm`, `F`.
- **Prefixed / non-SI exact rational units:** `km`, `cm`, `mm`, `um`, `nm`, `ft`, `g`, `mg`, `ms`, `us`, `ns`, `min`, `hr`, `h`, `mA`, `kN`, `kJ`, `kW`, `kPa`, `kHz`, `MHz`, `inch` (`254/10000`), `eV` (`1602176634/10^28 J`, exact SI 2019 redefinition).
- **Angle units:** `rad` (`1`), `deg` (dimensionless, scale `1/180` with exact constant tag `ConstPi`, representing `π/180`).

Unit values (`QtyVal`) store their magnitude normalized in SI base units; `Unit`, `DisplayScale`, and `DisplayFactor` control display formatting and conversion (`expr to [UnitExpr]`).

Custom declarations:
```noether
dimension Velocity = L / T
dimension Money = Money          // allocates a fresh custom base dimension ID
unit knot = 1852 / 3600 * m / s  // exact rational scale
```

### 4.3 Dimensional Arithmetic & Checking Rules

- **`+`, `-`, comparisons (`==`, `!=`, `<`, `<=`, `>`, `>=`):** require `D_x == D_y` (`E_DIM_MISMATCH` with `dim_diff` map).
- **`*` / `/`:** add / subtract dimension vectors (`D_x + D_y`, `D_x - D_y`).
- **`pow(x, r)` / `x^r`:** if `D_x != 1`, `r` must be a compile-time constant rational (`E_DIM_NONCONST_EXP`); resulting dimension is `r · D_x`.
- **`sqrt(x)`:** halves all exponents (`(1/2) · D_x`).
- **Transcendentals** (`sin`, `cos`, `tan`, `asin`, `acos`, `atan`, `sinh`, `cosh`, `tanh`, `exp`, `ln`, `log`, `log2`, `log10`): strictly require `D_x == 1` (`E_DIM_NOT_DIMENSIONLESS`).
- **`atan2(y, x)`:** requires `D_y == D_x`.
- **Unit conversion `x to [u]`:** verifies `D_x == D_u` (`E_DIM_MISMATCH`) and converts using exact `*big.Rat` ratio and `ConstTag` (`π` power difference in `{-1, 0, +1}`).
- **`Dual` unit preservation:** a dual number `Dual[T, D, W]` maintains value dimension `D` and derivative dimension `D - W`. Assignment requires both `D` and `W` to match (`E_DIM_MISMATCH`).
- **`poisson(f, g, qs, ps)`:** requires equal non-zero lengths of `qs` and `ps`, uniform canonical action `A = D_{q_i} + D_{p_i}` across all pairs (`E_DIM_MISMATCH`), and returns dimension `D_f + D_g - A`.
- **v2.0 dimensional invariants:**
  - `Qty[Complex[T], D]`: `Re` and `Im` share dimension `D`; `c_arg`/`c_exp` require dimensionless inputs.
  - `Tensor`: uniform `Dim` (or optional per-element `Dims`); `matmul`/`einsum`/broadcasting check both shapes and dimensions (`E_SHAPE_MISMATCH`, `E_DIM_MISMATCH`).
  - `revad`: enforces `Dim(Adj_i) = Dim(L) - Dim(Val_i)` along the backward Wengert tape.
  - `pde` (`NS2DDims`): vorticity `[ω] = T^-1`, streamfunction/viscosity `[ψ] = [ν] = L^2 T^-1`.

### 4.4 Buckingham Π Analysis (`buckingham_pi`)

`dim.BuckinghamPi(names, dims)` ([internal/dim/buckingham.go](file:///home/antigravity/noether/internal/dim/buckingham.go)) constructs the exact rational `m × n` dimension matrix `A` over active SI and custom dimensions, computes its Gauss-Jordan RREF over `ℚ`, extracts primitive integer nullspace basis vectors (positive leading entry), and independently verifies `A · e = 0` exactly. The runtime builtin returns a `PROVED` `BuckinghamPi` obligation record.

---

## 5. Refinements, Contracts & Verification Conditions

Implemented in [internal/types/vc.go](file:///home/antigravity/noether/internal/types/vc.go), [internal/types/simplex.go](file:///home/antigravity/noether/internal/types/simplex.go), [internal/types/discharge.go](file:///home/antigravity/noether/internal/types/discharge.go), and [internal/types/check.go](file:///home/antigravity/noether/internal/types/check.go).

### 5.1 Refinement Types, Contract Clauses & v2.0 Static Checks

- **Refinement types:** `{ x: T | P(x) }`. Narrowing (`T → { x: T | P }`) emits `VCRefinement` substituting the value expression for `x`. Parameters of refined type assume `P(param)` in the body's `PathContext`.
- **Function clauses:** `where`, `requires`, `ensures`, `decreases`.
  - `requires` is type-checked as `Bool` (rejecting `TriBool`) and assumed in the function body `PathContext`.
  - `ensures` is checked and discharged as `VCEnsures` at function exit.
  - `decreases` is type-checked as numeric (`IsNumeric`).
- **While-loop clauses:** `invariant`, `decreases`.
  - Before entering the loop body, the checker collects all variables mutated in the body (`collectMutatedVars`) and **havocs** assumptions mentioning them from `loopCtx`.
  - `invariant` entry is discharged as `VCInvariant` against the outer context, then assumed inside the loop body and after loop exit (along with the negated loop guard).
  - **v2.0 `decreases` & path-sensitive checks ([internal/types/check.go](file:///home/antigravity/noether/internal/types/check.go)):**
    - `VCDecreases` checks variant non-negativity (`variant >= 0`) at loop entry and per-branch decrease (`variant' < old`) + non-negativity on non-returning exit paths.
    - `astToArithLower` lowers `idiv(a, d)` (`d > 0` constant) to a fresh integer variable `q` constrained by `d*q <= a && a < d*(q+1)`.
    - `VCPartialOp` guards division/modulo divisors (`rhs != 0`) and array/list indexing (`0 <= i && i < len(a)`).
- **Match arm checks:** non-exhaustive matches emit `E_MATCH_NONEXHAUSTIVE`; arms after a catch-all pattern emit `E_MATCH_UNREACHABLE`.
- **Parallel immutability guard:** closures passed to `par_*` that capture or mutate an outer `let mut` binding emit `E_PAR_MUTABLE_CAPTURE` statically (and global mutation inside workers is rejected at runtime).
- **Theorems:** `theorem Name(params) requires P { Q } by Strategy;` assumes parameter refinements and `requires`, then discharges `VCTheorem` with `Strict = true`.

### 5.2 Four-Tier VC Discharge Pipeline (`DischargeVC`)

1. **Fast paths:** Boolean constants (`true` → `PROVED`/`Refl`; `false` → vacuous check via Tier A/B else `REFUTED`/`Refl`) and syntactic reflexivity (`a == a` → `PROVED`/`Refl`). Explicit strategy hints (`poly`/`eq`, `farkas`, `sat`/`rup`) run their matching tier first.
2. **Tier A — Exact LRA Simplex + Farkas (`tryTierA`):** Negates the goal into DNF branches of linear constraints over `*big.Rat` (using infinitesimal perturbation `infRat` for strict inequalities `<`/`>`).
   - If **every** branch is infeasible: emits `PROVED` (`RuleLinArith`) with exact non-negative Farkas certificate `y >= 0`, `y^T A = 0`, `y^T b < 0` (or `y^T b == 0` with a strict row having `y_i > 0`).
   - If **any** branch is feasible: emits `REFUTED` (`RuleLinArith`) with exact rational counterexample witness.
3. **Tier B — Propositional CDCL + RUP (`tryTierB`):** Tseitin-encodes purely propositional goals/assumptions and `¬goal` to CNF, runs `sat.Solve(cnf, true)` (PLE disabled).
   - `UNSAT`: independently verified by `rup.VerifyUNSAT` → `PROVED` (`RuleSatUnsatRup`).
   - `SAT`: independently verified by `rup.VerifyModel` → `REFUTED` (`RuleSatModel`) with boolean counterexample.
4. **Tier C — Multivariate Polynomial Equality (`tryTierC`):** For `==` / `!=`, collects variable equality substitutions from `Γ` and normalizes `LHS - RHS` as a sparse multivariate polynomial over `ℚ` (exponents `0..12`).
   - Zero difference for `==` (or nonzero constant for `!=`) → `PROVED` (`RulePolyEq`).
   - Nonzero constant for `==` (or zero difference for `!=`) → `REFUTED` (`RulePolyEq`).
5. **Tier D — Honest `UNKNOWN`:** Never silently passes.
   - If `vc.Strict`, `--strict`, `VCTheorem`, or `VCProve`: emits compile error `E_VC_UNPROVED` (`proof_status: UNKNOWN`).
   - Otherwise (non-strict contracts): emits warning `W_VC_RUNTIME_GUARD` and records an obligation with rule `RuntimeCheck` and status `CHECKED` (never `PROVED`).

*(Note: [internal/types/smt_bridge.go](file:///home/antigravity/noether/internal/types/smt_bridge.go) also provides `ProveSortedArrayQuery` and `addLinearPropToSMT` backed by `internal/smt`, though `tryTierSMT` is not yet wired directly into `DischargeVC`; see §11.3.)*

---

## 6. Epistemic Lattice & Semantics

Implemented in [internal/kernel/status.go](file:///home/antigravity/noether/internal/kernel/status.go).

### 6.1 Canonical Status Ranking

```text
Rank 0: UNKNOWN   (incomplete, unproved, or invalid)
Rank 1: REFUTED   (verified counterexample or verified UNSAT)
Rank 2: CHECKED   (runtime assertion or float64 tolerance monitor)
Rank 3: BOUNDED   (exhaustive finite-range verification only)
Rank 4: CERTIFIED (outward-rounded interval enclosure)
Rank 5: PROVED    (exact kernel-verified deductive proof or verified SAT model)
```

- `IsStrong()` returns `true` for `PROVED`, `REFUTED`, and `CERTIFIED`; `false` for `BOUNDED`, `CHECKED`, and `UNKNOWN`.
- **Combination (`Combine` / meet):** `a.Combine(b)` returns the **lower-ranked (weakest honesty)** status. Any invalid status yields `UNKNOWN`. Thus:
  - `UNKNOWN` dominates every combination.
  - `REFUTED` is never hidden behind `CHECKED`, `BOUNDED`, `CERTIFIED`, or `PROVED`.
  - `BOUNDED` is never promoted to `CERTIFIED` or `PROVED`.
  - `CHECKED` is never promoted to `BOUNDED`, `CERTIFIED`, or `PROVED`.
- **Overall certificate status (`computeOverallStatus`):** fold of `Combine` across all obligations; an empty obligation slice yields `UNKNOWN`.
- **v2.0 rule epistemic ceiling:** exact `ℚ` / `ComplexRat` (`GrobnerIdeal`, `Nullstellensatz`, `MatCert` exact ops, `QuantumCert` `ComplexRat`, verified `SmtUnsat`, `k_induction` `BmcCert`, `smt` `SynthCert`) may emit **`PROVED`**; outward-rounded enclosures (`krawczyk`, `OdeEnclosure`, `QuantumCert` `ComplexIV`) cap at **`CERTIFIED`**; finite unrollings/inputs (`bounded` `BmcCert`/`SynthCert`) cap at **`BOUNDED`**; float64/monitors (`QuantumCert` `float64`/`ComplexFloat`, `PdeMonitor`, `rev_grad`/`rev_jacobian`/`rev_hessian`) cap at **`CHECKED`**; `LoopInvariant` equals the honest `Combine` of its sub-proofs.


---

## 7. Scientific, Reasoning & Solver Constructs

### 7.1 `theorem`, `prove`, `certify`, `check`

- `theorem Name(params) requires P { Q } by Strategy;` — static strict verification (`VCTheorem`, `Strict = true`) plus runtime obligation emission returning a status record.
- `prove expr [by Strategy]` — strict static VC (`Strict = true`) + runtime proof record.
- `certify expr [by Strategy]` — non-strict unless `--strict` is set; returns a status record.
- `check expr` — evaluates `expr` as a strict boolean at runtime (`CHECKED` or `REFUTED` via `RuntimeCheck`), falling back to `proveGoal` if `expr` is symbolic/interval.
- `check expr for x in range` — exhaustively evaluates `expr` over the iterable `range`, emitting `RuleBoundedForall` with status **`BOUNDED`** (never `PROVED`) or `REFUTED` with counterexample.

All reasoning expressions evaluate to an open record:
```noether
{ status: ProofStatus, rule: String, goal: String, cert: Cert, witness: String }
```

### 7.2 `solve sat` and `solve csp`

```noether
solve sat {
    vars a, b, c;
    (a || b) && (!a || c)
}

solve csp {
    var x in 1..10;
    var y in 1..10;
    x + y == 12 && x < y
}
```

- `solve sat` returns `{ status, sat, model: Map[String, Bool], cert, decisions, conflicts, rup_clauses }`:
  - `SAT` (model-checked by `rup.VerifyModel`) → `status: PROVED`, `sat: true`, `cert: SatModel`.
  - `UNSAT` (RUP trace verified by `rup.VerifyUNSAT`) → `status: REFUTED`, `sat: false`, `cert: SatUnsatRup`.
  - Budget/timeout → `status: UNKNOWN`.
- `solve csp` returns the same shape with `model: Map[String, Int]`.

### 7.3 Mechanics: `lagrangian` & `hamiltonian`

```noether
let L = lagrangian(q, qd) { ... }
let H = hamiltonian(q, p) { ... }
let H2 = hamiltonian(L)          // Legendre transform form
```

Statically typed as `Sym`. Symbolic helpers `diff`, `grad`, `jacobian`, `hessian`, `taylor`, `simplify`, `poly_eq`, `subst`, `eval_sym`, `euler_lagrange`, `legendre`, `hamilton_eqs`, `poisson`, and `buckingham_pi` operate on `Sym`/`Qty` values (see [docs/BUILTINS.md](file:///home/antigravity/noether/docs/BUILTINS.md) and [docs/BUILTINS_V2.md](file:///home/antigravity/noether/docs/BUILTINS_V2.md)).

### 7.4 `simulate`

```noether
simulate H {
    method: "yoshida4",
    state: #{ q: ..., p: ... },
    params: #{ ... },
    dt: 0.01,
    steps: 1000,
    invariants: [H],
    tol: 1e-3,
}
```

Supported methods ([internal/sim/contract.go](file:///home/antigravity/noether/internal/sim/contract.go)): `euler`, `rk4`, `verlet`, `yoshida4`. Returns `{ status, method, steps, h0, h_end, max_dh, end_dh, rel_drift, drift_slope, max_dp, max_dl, liouville_err, symplectic_err, drift_violation, final_state, cert }`. Honest status is **`CHECKED`** (within `tol`) or **`UNKNOWN`** (drift violation) — never `CERTIFIED` or `PROVED`.

### 7.5 `dimension`, `unit`, `test`, `bench`

- `dimension Name = DimExpr;` — defines a derived dimension alias or (when RHS is `Name` itself) a new custom base dimension.
- `unit name = UnitDefExpr;` — defines a named physical unit with exact rational scale (and optional `pi` constant tag power in `{-1, 0, +1}`).
- `test "name" { ... }` / `bench "name" { ... }` — top-level test and benchmark blocks run by `noether test` and `noether bench`.

### 7.6 v2.0 Execution Engines, Deterministic Parallelism & Domain Engines

- **Execution engines (`--engine=vm|tree`):**
  - Default engine is **`vm`** (`defaultEngine = "vm"` in [cmd/noether/main.go](file:///home/antigravity/noether/cmd/noether/main.go#L30)); **`tree`** remains permanently available as the differential reference oracle.
  - Stack bytecode VM ([internal/vm/](file:///home/antigravity/noether/internal/vm/opcode.go)): **74** 1-byte opcodes (`opCount = 74`), heap-allocated closed upvalues, `OpTailCall` in-place frame reuse, lazy range iterators (`OpIterInit`/`OpIterNext`), unboxed `i64`/`f64` fast paths (`OpAddI64`..`OpLoopIncI64`) with transparent overflow fallback to `*num.Int`, fixed `[opCount]int64` op-metering array flushed on exit, `MaxDepth = 1024`, optional `MaxAllocBytes` → `E_OOM`, and decoupled `Options.{DomainCall, DomainNode, DomainArith}` hooks (does **not** import `internal/eval`).
- **Deterministic parallelism (`internal/par`):**
  - Builtins: `par_map`, `par_filter`, `par_reduce` (balanced binary tree reduction over chunks, then left-fold with `init`), and `par_range` (half-open `[lo, hi)`).
  - `ResolveWorkers(requested)` clamps workers to `[1, min(GOMAXPROCS(0), 64)]` (`0` selects default max; `< 0` raises `E_RUNTIME_DOMAIN`). Sequential fast path when `workers == 1 || len < 2*workers`.
  - Each worker executes in an isolated VM/evaluator clone with its own `*value.Meter`, obligations slice, and per-chunk stdout buffer (global mutation inside workers raises `E_PAR_MUTABLE_CAPTURE`). Results, meter counts, obligation IDs, and stdout merge in ascending chunk order; lowest failing index error wins.
- **v2.0 scientific, algebra & verification packages:**

| Package | Key Capabilities |
|---|---|
| [internal/smt](file:///home/antigravity/noether/internal/smt/solver.go) | Lazy DPLL(T) via minimal `sat.Theory` hook in [internal/sat/cdcl.go](file:///home/antigravity/noether/internal/sat/cdcl.go#L117-L122) (`rup.go` untouched): `EUF` (hash-cons + LCA proof forest), `LRA` Dual Simplex + Farkas, `LIA` B&B + CG cuts, `BV`, `sorted(a)` array axioms |
| [internal/sym/grobner.go](file:///home/antigravity/noether/internal/sym/grobner.go) | Multivariate Buchberger Gröbner basis over `ℚ` (`OrderGrevlex` default, `OrderGrlex`, `OrderLex`), ideal membership cofactors, Hilbert Nullstellensatz |
| [internal/linalg](file:///home/antigravity/noether/internal/linalg/matrix.go) | Exact `ℚ` `Det`, `RREF`, `Inv`, `Nullspace`, `Solve`, `LU`, Faddeev-LeVerrier `CharPoly`; outward-rounded `KrawczykSolve` (`DefaultKrawczykPrec = 256`) |
| [internal/num](file:///home/antigravity/noether/internal/num/complex.go) | `ComplexRat`, `ComplexIV`, `ComplexFloat` (no silent coercions) + outward-rounded `IVAtan`, `IVAtan2`, `IVTanh` |
| [internal/tensor](file:///home/antigravity/noether/internal/tensor/contract.go) | Dimension-aware N-D row-major `Tensor`, broadcasting, `MatMul`, `Dot`, `Einsum`, radix-2 Cooley-Tukey `FFT1D`/`IFFT1D`/`FFT2D`/`IFFT2D` (`E_FFT_SIZE`) |
| [internal/revad](file:///home/antigravity/noether/internal/revad/tape.go) | Arena Wengert tape, scalar & tensor VJPs (`RevGrad`, `RevJacobian`, `RevHessian`), SI adjoint dim propagation (`E_DIV_BY_ZERO`, `E_REVAD_INVALID_VAR`, `E_REVAD_INVALID_OP`) |
| [internal/ode](file:///home/antigravity/noether/internal/ode/enclose.go) | Certified Picard-Lindelöf + interval Taylor ODE enclosure (`Order <= 32`, `OdeEnclosure`) |
| [internal/quantum](file:///home/antigravity/noether/internal/quantum/ops.go) | Pauli `X/Y/Z`, `Kron`, `is_hermitian`, `is_unitary`, `commutator`, `expect`, `heisenberg_check`; 1D Schrödinger Split-Step Fourier & Crank-Nicolson |
| [internal/pde](file:///home/antigravity/noether/internal/pde/navier_stokes_2d.go) | 1D Heat (FTCS/CN), Wave (leapfrog), Burgers (Rusanov/upwind), 2D incompressible Navier-Stokes `ω-ψ` (`taylor_green`/`double_shear`, `rk4`/`ab2_cn`, 2/3 dealiasing, CFL guard `E_CFL_VIOLATION`) |
| [internal/bmc](file:///home/antigravity/noether/internal/bmc/bmc.go) | Bounded model checking, k-induction (`CheckKInduction`), and CEGIS-lite `Synthesize` |
| [internal/fmt](file:///home/antigravity/noether/internal/fmt/fmt.go) | Idempotent canonical AST formatter preserving comments via lexer trivia (`noether fmt [--check\|--write]`) |
| [internal/plot](file:///home/antigravity/noether/internal/plot/plot.go) | Zero-dep XML-escaped SVG/JSON exporter (`curve`, `multi-curve`, `heatmap` with `viridis`/`rdbu`; rejects empty/`NaN`/`Inf` with `E_RUNTIME_DOMAIN`) |

- **CLI v2.0 subcommands & flags (`cmd/noether`):**
  - `--engine=vm|tree` on `run`, `prove`, `test`, and `repl` (REPL adds `:fmt` and `:engine`).
  - `fmt [--check|--write] <paths...>` — canonical formatting check/rewrite.
  - `doc [--json] <file|dir|builtin>` — builtin reference and AST `///` doc-comment extractor.
  - `bench [--engine=vm|tree|all] [--workers=1,4] [--runs=N] [--json] <file.noe>` — tree/VM/parallel timing comparison.


---

## 8. Diagnostics & Error Codes

Structured JSON format ([internal/diag/contract.go](file:///home/antigravity/noether/internal/diag/contract.go)):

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

### All Emitted Diagnostic Codes (38 distinct non-test codes)

| Code | Severity | Emitter(s) | Meaning |
|---|---|---|---|
| `E_LEX_INVALID` | error | `lexer` | Invalid UTF-8, unexpected char, bad literal/escape, unterminated string/comment |
| `E_PARSE_SYNTAX` | error | `parser`, `fmt`, `eval`, `vm`, `repl` | Syntax error, invalid lvalue, chained non-assoc operator |
| `E_IMPORT_NOT_FOUND` | error | `loader`, `cmd/noether` | Entry file or imported module not found or unreadable |
| `E_IMPORT_CYCLE` | error | `loader` | Import cycle detected by 3-color DFS (full cycle chain in message) |
| `E_TYPE_MISMATCH` | error | `types`, `eval`, `value`, `vm` | Incompatible types or disallowed narrowing/conversion (incl. `Sym` + `Float`) |
| `E_PROMO_UNCERTIFIED` | error | `types`, `eval`, `value`, `vm` | Silent mixing of `Float` with `Interval`/`Int`/`Rat` or `Complex[Rat\|Interval]` |
| `E_INTERVAL_COERCE` | error | `types`, `eval`, `value`, `vm` | Silent coercion of `TriBool` to `Bool` |
| `E_UNDEFINED` | error | `types`, `eval`, `value`, `vm` | Undefined identifier/symbol/field |
| `E_IMMUTABLE` | error | `types`, `value`, `vm` | Assignment to immutable binding (`let`/`const`) |
| `E_PAR_MUTABLE_CAPTURE` | error | `types`, `value`, `vm`, `cmd/noether` | Closure passed to `par_*` captures/mutates an outer `let mut` binding or global inside a worker |
| `E_ARITY` | error | `types`, `eval`, `vm` | Wrong argument count or mismatched canonical `(q, p)` lengths |
| `E_MATCH_NONEXHAUSTIVE` | error | `types`, `eval`, `vm` | Non-exhaustive `match` expression |
| `E_MATCH_UNREACHABLE` | error | `types` | Unreachable `match` arm after a catch-all pattern |
| `E_DIM_MISMATCH` | error | `types`, `eval`, `value`, `vm`, `tensor`, `revad`, `cmd/noether` | Dimension mismatch (carries `dim_diff` map) |
| `E_DIM_NOT_DIMENSIONLESS` | error | `types`, `eval`, `vm`, `revad` | Dimensionful argument passed to transcendental function |
| `E_DIM_NONCONST_EXP` | error | `types`, `eval`, `vm`, `revad` | Non-constant exponent applied to dimensionful quantity |
| `E_DIM_UNKNOWN_UNIT` | error | `types`, `eval`, `vm` | Unknown unit identifier |
| `E_SHAPE_MISMATCH` | error | `types`, `eval`, `tensor`, `revad`, `quantum`, `cmd/noether` | Incompatible tensor or matrix shapes |
| `E_FFT_SIZE` | error | `types`, `tensor`, `quantum`, `pde`, `cmd/noether` | FFT/IFFT size is not a positive power of 2 |
| `E_CFL_VIOLATION` | error | `types`, `pde`, `cmd/noether` | PDE / 2D Navier-Stokes CFL stability condition exceeded |
| `E_REVAD_INVALID_VAR` | error | `revad`, `eval` | Invalid tape variable passed to RevAD |
| `E_REVAD_INVALID_OP` | error | `revad` | Unknown opcode encountered during RevAD backward pass |
| `E_DIV_BY_ZERO` | error | `revad` | Division by zero during RevAD tape recording |
| `E_VC_UNPROVED` | error | `types`, `eval`, `cmd/noether` | Strict VC could not be proved (`proof_status: UNKNOWN`) |
| `E_VC_REFUTED` | error | `types`, `eval` | VC refuted with counterexample witness |
| `W_VC_RUNTIME_GUARD` | warning | `types` | Unproved non-strict contract guarded at runtime (`CHECKED`) |
| `E_CERT_INVALID` | error | `kernel`, `eval`, `cmd/noether` | Malformed `cert/v1`/`cert/v2` JSON, v2 rule in `cert/v1`, or failed rule verification |
| `E_CERT_TAMPERED` | error | `kernel` | Missing or mismatched `kernel_digest_sha256` |
| `E_CERT_UNKNOWN_RULE` | error | `kernel` | Unrecognized proof rule name in obligation |
| `E_CERT_PROMOTION_FORBIDDEN` | error | `kernel` | Illegal status promotion (e.g. `BPSW`, `BoundedForall`, or float64 `QuantumCert` as `PROVED`) |
| `E_RUNTIME_DIV_ZERO` | error | `eval`, `vm` | Division/modulo by zero at runtime |
| `E_RUNTIME_ASSERT` | error | `eval`, `vm`, `cmd/noether` | Failed `assert`, `assert_eq`, or runtime contract guard |
| `E_RUNTIME_DOMAIN` | error | `eval`, `vm`, `par`, `pde`, `plot`, `quantum`, `revad`, `tensor` | Domain error (e.g., `sqrt` of negative, `ln` of `<= 0`, negative `workers`, empty/NaN/Inf plot) |
| `E_RUNTIME_BOUNDS` | error | `eval`, `vm` | Index or slice out of bounds |
| `E_STEP_LIMIT` | error | `value`, `eval`, `vm` | Execution meter exceeded `--max-steps` (default `10_000_000`) |
| `E_STACK_OVERFLOW` | error | `eval`, `vm` | Non-tail call depth exceeded `--max-depth` (default `1024`) |
| `E_OOM` | error | `value`, `vm` | VM/meter allocation budget exceeded `MaxAllocBytes` |
| `E_TIMEOUT` | error | `cmd/noether` | `prove --timeout` deadline exceeded |

*(Note: `E_UNITARY_VIOLATION` is documented in [BUILTINS_V2.md](file:///home/antigravity/noether/docs/BUILTINS_V2.md) §1 but is **not** emitted by Go code; see §11.3.)*

---

## 9. Proof Certificate Schema (`cert/v1` & `cert/v2`)

Implemented in [internal/kernel/contract.go](file:///home/antigravity/noether/internal/kernel/contract.go), [internal/kernel/evidence.go](file:///home/antigravity/noether/internal/kernel/evidence.go), [internal/kernel/evidence_v2.go](file:///home/antigravity/noether/internal/kernel/evidence_v2.go), [internal/kernel/verify.go](file:///home/antigravity/noether/internal/kernel/verify.go), and [internal/kernel/verify_v2.go](file:///home/antigravity/noether/internal/kernel/verify_v2.go).

`FinalizeAutoCert` ([internal/eval/cert_auto.go](file:///home/antigravity/noether/internal/eval/cert_auto.go)) emits `cert/v1` whenever no obligation (top-level or nested inside `sub_proofs`) uses a v2 rule, and automatically upgrades to `cert/v2` when any of the 11 v2 rules appears.

### 9.1 Envelope JSON Schema

```json
{
  "schema": "cert/v1 | cert/v2",
  "lang": "noether",
  "source_sha256": "<hex sha256>",
  "generated_at": "<RFC3339 UTC>",
  "overall_status": "PROVED | REFUTED | CERTIFIED | BOUNDED | CHECKED | UNKNOWN",
  "obligations": [
    {
      "id": "<string>",
      "span": { "file": "<string>", "line": 1, "col": 1, "end_col": 1 },
      "status": "<ProofStatus>",
      "rule": "<Rule>",
      "goal": "<string>",
      "evidence": { ... },
      "sub_proofs": [ ... ]
    }
  ],
  "kernel_digest_sha256": "<hex sha256>"
}
```

### 9.2 Digest & Independent Verification Rules

- **Digest (`ComputeDigest`):** SHA-256 hex digest over JSON encoding (HTML escaping disabled) of `{ schema, lang, source_sha256, overall_status, obligations }` with every `evidence` object canonicalized (sorted keys, compact whitespace, duplicate keys rejected). `generated_at` and `kernel_digest_sha256` are intentionally excluded.
- **`kernel.Verify(c)` checks:**
  1. `schema` is `"cert/v1"` or `"cert/v2"`, and `lang == "noether"`.
  2. `overall_status` is valid.
  3. `kernel_digest_sha256` matches `ComputeDigest(c)` in constant time (`subtle.ConstantTimeCompare`).
  4. **Strict backward compatibility:** If `schema == "cert/v1"`, `rejectV2RulesRecursive` rejects any of the 11 v2 rules appearing at top level **or nested inside `sub_proofs`** with `E_CERT_INVALID`.
  5. Every obligation passes `VerifyObligation` with strict JSON decoding (`DisallowUnknownFields`, duplicate-key check, `maxProofDepth = 128`).
  6. `overall_status == computeOverallStatus(obligations)` (prevents status inflation with `E_CERT_PROMOTION_FORBIDDEN`).

### 9.3 `cert/v1` Kernel Proof Rules (18)

| Rule | Allowed Statuses | Evidence JSON Fields | Independent Verification Check |
|---|---|---|---|
| `Refl` | `PROVED` | `{ expr }` | Non-empty `expr`; matches both sides if `goal` is `a == b` |
| `Sym` | `PROVED` | `{}` (optional) | 1 `PROVED` sub-proof; reversed equality |
| `Trans` | `PROVED` | `{}` (optional) | 2 `PROVED` sub-proofs; chained `r1 == l2` |
| `Cong` | `PROVED` | `{ op }` | Non-empty `op`; ≥1 `PROVED` sub-proof |
| `PolyEq` | `PROVED`, `REFUTED` | `{ lhs, rhs, witness? }` | Rational cross-multiplication `l.num·r.den - r.num·l.den == 0` (or concrete witness / nonzero const) |
| `LinArith` | `PROVED`, `REFUTED` | `{ a, b, strict?, farkas_y?, witness? }` | Exact `*big.Rat` Farkas check `y>=0, y^T A=0, y^T b<0` (or `==0` with strict `y_i>0`); or feasible witness `Ax <= b` |
| `IntervalBound` | `CERTIFIED`, `REFUTED` | `{ expr, vars, boxes, op, witness?, prec? }` | `prec >= 53` (default `128`); gap-free box cover + outward-rounded eval on every box (or refuting witness) |
| `SatUnsatRup` | `REFUTED`, `PROVED` | `{ num_vars, clauses, trace }` | `rup.VerifyUNSAT(num_vars, clauses, trace)` ([internal/sat/rup/rup.go](file:///home/antigravity/noether/internal/sat/rup/rup.go), 148 LOC, stdlib-only: `fmt`, `slices`) |
| `SatModel` | `PROVED`, `REFUTED` | `{ num_vars, clauses, model }` | `rup.VerifyModel(num_vars, clauses, model)` |
| `BoundedForall` | `BOUNDED`, `REFUTED` | `{ var, lo, hi, expr, limit, counterexample? }` | Exhaustive integer check over `[lo, hi]` with width `<= limit` (or refuting integer) |
| `Induction1D` | `PROVED` | `{ base_goal, step_goal }` | Exactly 2 `PROVED` sub-proofs matching `base_goal` and `step_goal` |
| `PrimeCert` | `PROVED`, `REFUTED`, `CHECKED`, `UNKNOWN` | `{ n, kind, status, cert? }` | `det_mr` (`n < 3,317,044,064,679,887,385,961,981`, 12 bases), recursive `pratt`, `pocklington`, `composite` factor; **`bpsw`/`PROBABILISTIC_PRIME` forbidden from `PROVED`/`CERTIFIED`** |
| `SOS` | `PROVED` | `{ poly, lower_bound, terms:[{coeff,poly}], vars? }` | All `coeff >= 0` in `ℚ`; exact `poly - lower_bound - Σ c_i q_i^2 == 0` |
| `BuckinghamPi` | `PROVED` | `{ names, dims, vectors }` | Each vector nonzero; exact `A · e == 0` on every dimension |
| `CheckedSim` | `CHECKED`, `UNKNOWN` | `{ method, steps, max_dh, tol }` | `steps > 0`, finite `max_dh >= 0`, `tol > 0`; if `CHECKED`, `max_dh <= tol` |
| `RuntimeCheck` | `CHECKED`, `REFUTED` | `{ contract, passed }` | `passed == true` iff `CHECKED`, `false` iff `REFUTED` |
| `CollatzSieve` | `BOUNDED` | `{ k, total, rules:[{residue,steps,a,b}] }` | `1 <= k <= 20`, `total == 2^k`, distinct residues, each rule verified via `num.VerifyCollatzRule` |
| `CollatzRange` | `BOUNDED` | `{ lo, hi, limit, max_steps, max_step_n, max_peak, max_peak_n }` | `1 <= lo <= hi`, count `<= limit`, re-executed via `num.CollatzRange` |

### 9.4 `cert/v2` Kernel Proof Rules (11) — Total: 29 Rules

Strictly forbidden inside `cert/v1` envelopes (top-level or nested). Defined in [internal/kernel/evidence_v2.go](file:///home/antigravity/noether/internal/kernel/evidence_v2.go) and verified in [internal/kernel/verify_v2.go](file:///home/antigravity/noether/internal/kernel/verify_v2.go):

| Rule | Allowed Statuses | Evidence JSON Fields | Independent Verification Check |
|---|---|---|---|
| `GrobnerIdeal` | `PROVED` | `{ target, gens[], cofactors[], vars? }` | Exact `ℚ` `kPoly` expansion: `target - Σ cofactors[j]*gens[j] ≡ 0` (undeclared vars rejected if `vars` non-empty) |
| `Nullstellensatz` | `PROVED` | `{ gens[], cofactors[], vars? }` | Exact `ℚ` `kPoly` expansion: `1 - Σ cofactors[j]*gens[j] ≡ 0` |
| `SmtUnsat` | `PROVED`, `REFUTED` | `{ num_vars, clauses, atoms?, int_vars?, lemmas[], trace }` | Independently checks every `TLemma` (`farkas`, `euf` [`refl`/`sym`/`trans`/`cong`/`axiom`], `bb_split` depth `<= 64` Farkas-leaf tree, `cg_cut`, `bv_blast` RUP), then `rup.VerifyUNSAT(clauses ∪ lemmas, trace)` |
| `SmtModel` | `PROVED`, `REFUTED` | `{ num_vars, clauses, atoms?, model, rat_env?, int_vars?, euf_classes? }` | `rup.VerifyModel` + re-eval every theory atom in exact `*big.Rat` (`IsInt()` for `int_vars`) + EUF congruence |
| `MatCert` | `PROVED` (`ℚ`), `CERTIFIED` (`krawczyk`) | `{ op, a?, b?, rhs?, x?, n?, pivots?, det?, lu?, e?, e_inv?, r?, coeffs?, char_evals?, a_iv?, b_iv?, x_box?, r_approx?, prec? }` | Exact `ℚ` (`maxMatrixDim = 256`): `inv` (`A·B=I`), `solve` (`A·x=b`), `nullspace` (`A·N=0` + pivot indep), `det` (`P·A=L·U`), `rref` (`E·A=R`, `E_inv·E=I`, RREF axioms), `charpoly` (monic + `n+1` distinct `λ_i` LU witnesses); `krawczyk` (`prec >= 256` default): outward-rounded `K(X) ⊆_strict X` |
| `OdeEnclosure` | `CERTIFIED` | `{ t_var?, vars, rhs, steps:[{t0,t1,y_in,y_hull,y_out,order}], prec? }` | Step contiguity, `order <= 32`, Picard-Lindelöf `[y_in] + [0,h]F([t0,t1], y_hull) ⊆ y_hull`, and recomputed interval Taylor jet + remainder `⊆ y_out` |
| `QuantumCert` | `ComplexRat`: `PROVED`/`REFUTED`; `ComplexIV`: `CERTIFIED`/`REFUTED`; `float64`/`ComplexFloat`: `CHECKED`/`REFUTED` | `{ kind, mode, a?, b?, c?, psi?, a_iv?, b_iv?, c_iv?, psi_iv?, tol?, prec? }` | `kind ∈ {hermitian, unitary, commutator, heisenberg}`; float modes explicitly reject `PROVED`/`CERTIFIED` |
| `PdeMonitor` | `CHECKED` | `{ scheme, cfl, cfl_limit, max_div, energy_ratio, norm_err, tol }` | Validates finite metrics, `cfl <= cfl_limit`, and recorded conservation bounds `<= tol` |
| `BmcCert` | `REFUTED` (`refuted`), `BOUNDED` (`bounded`), `PROVED` (`k_induction`) | `{ mode, k, init, trans, safe, trace? }` + `sub_proofs` | `refuted` replays `k`-step concrete trace; `bounded` checks `SmtUnsat`/`SatUnsatRup` sub-proof; `k_induction` requires `PROVED` sub-proofs |
| `SynthCert` | `PROVED` (`smt`), `BOUNDED` (`bounded`) | `{ spec, candidate, mode, result_var?, inputs? }` + `sub_proofs` | `smt` requires a `PROVED` `SmtUnsat` sub-proof; `bounded` verifies finite `inputs` |
| `LoopInvariant` | `Combine(sub_proofs)` | `{ pre, cond, trans, inv, post, variant?, base_id?, step_id?, post_id?, term_id? }` + `sub_proofs` | Requires ≥3 verified sub-proofs (`base`, `step`, `post`, optional `termination`; max 4 when IDs omitted); status MUST equal honest `Combine` of all sub-proofs |


---

## 10. Modules & Imports

Implemented in [internal/loader/loader.go](file:///home/antigravity/noether/internal/loader/loader.go).

- **Forms:**
  - Dotted module import: `import math.foo` (or `as alias`, or `{ a, b }`). Maps `.` to path separators.
  - Relative/quoted path import: `import "rel/path"` (or `as alias`, or `{ a, b }`).
- **Resolution:** Canonicalized via `filepath.Abs` + `filepath.Clean`. Appends `.noe` when omitted. Searches `baseDir` first; for dotted non-absolute imports, falls back to `entryDir`. Missing files emit `E_IMPORT_NOT_FOUND`.
- **Cycle Detection:** 3-color DFS (`white`, `gray`, `black`). Encountering a `gray` node emits `E_IMPORT_CYCLE` with the formatted cycle chain (e.g., `a.noe -> b.noe -> a.noe`).
- **Evaluation Order:** `Graph.Order` is post-order topological (dependencies before dependents).

---

## 11. Builtin Summary & Implementation Reconciliation Notes

### 11.1 Builtin Count Summary (v2.0)

- [internal/types/builtins.go](file:///home/antigravity/noether/internal/types/builtins.go) declares **168** builtin signatures.
- [internal/eval/](file:///home/antigravity/noether/internal/eval/builtins.go) registers all **168** builtins at runtime (**0** diff vs `types`):
  - [builtins.go](file:///home/antigravity/noether/internal/eval/builtins.go): `81` explicit `reg(...)` calls + `14` transcendentals in a loop (`sin`, `cos`, `tan`, `asin`, `acos`, `atan`, `sinh`, `cosh`, `tanh`, `exp`, `ln`, `log`, `log2`, `log10`) = **95** v1 builtins.
  - [builtins_v2.go](file:///home/antigravity/noether/internal/eval/builtins_v2.go): **36** v2 builtins (complex, tensor/FFT, RevAD, etc.).
  - [builtins_v2_phys.go](file:///home/antigravity/noether/internal/eval/builtins_v2_phys.go): **15** v2 physics/quantum/PDE/plot builtins.
  - [builtins_v2_proof.go](file:///home/antigravity/noether/internal/eval/builtins_v2_proof.go): **15** v2 proof/algebra/linalg/SMT/ODE/BMC builtins.
  - [par_v2.go](file:///home/antigravity/noether/internal/eval/par_v2.go): **4** parallel builtins (`par_map`, `par_filter`, `par_reduce`, `par_range`).
  - [builtins_v2_models.go](file:///home/antigravity/noether/internal/eval/builtins_v2_models.go): **3** model builtins (`qubit_model`, `qubit_apply`, `bioelectric_model`). These can represent qubit states and bioelectric voltages. They are not physical hardware or living cells.
- [internal/vm/builtins.go](file:///home/antigravity/noether/internal/vm/builtins.go) executes core arithmetic/comparison/logic operators directly and delegates named domain builtins via `Options.DomainCall` so `vm` stays decoupled from `internal/eval`.
- For full per-builtin argument docs, see [docs/BUILTINS.md](file:///home/antigravity/noether/docs/BUILTINS.md) and [docs/BUILTINS_V2.md](file:///home/antigravity/noether/docs/BUILTINS_V2.md) (or `noether doc <builtin>`).

### 11.2 Verified v2.0 Repository Invariants

- **Dependencies:** `go.mod` specifies `module noether` and `go 1.24.3` with **zero** external `require` entries.
- **Packages:** **29** packages under `internal/` (**31** total in `go list ./...`, including `cmd/noether` and `tests`).
- **SAT RUP TCB:** [internal/sat/rup/rup.go](file:///home/antigravity/noether/internal/sat/rup/rup.go) is **148 LOC**, importing only `fmt` and `slices`.
- **Kernel TCB:** [internal/kernel/](file:///home/antigravity/noether/internal/kernel/contract.go) defines **29** rules (`18` `cert/v1` + `11` `cert/v2`) and imports strictly Go stdlib + `noether/internal/{diag,num,sat/rup}`.
- **VM Opcodes:** [internal/vm/opcode.go](file:///home/antigravity/noether/internal/vm/opcode.go) defines **74** opcodes (`opCount = 74`); `defaultEngine = "vm"` in [cmd/noether/main.go](file:///home/antigravity/noether/cmd/noether/main.go#L30).
- **Diagnostics:** **38** distinct non-test `E_*`/`W_*` codes exist in `internal/` and `cmd/`.
- **Predeclared Units:** **42** entries in `types.NewDimEnv()` ([internal/types/dimcheck.go](file:///home/antigravity/noether/internal/types/dimcheck.go)) aligned with runtime `dim.NewRegistry()` ([internal/dim/registry.go](file:///home/antigravity/noether/internal/dim/registry.go)).

### 11.3 Concrete Drift Found vs. `docs/ARCHITECTURE_V2.md`, `docs/BUILTINS_V2.md` & v1 Spec

| Area | Doc Claim | Actual v2.0 Source Implementation |
|---|---|---|
| **`E_UNITARY_VIOLATION`** | Listed as a v2 diagnostic code in [ARCHITECTURE_V2.md](file:///home/antigravity/noether/docs/ARCHITECTURE_V2.md) §9 & [BUILTINS_V2.md](file:///home/antigravity/noether/docs/BUILTINS_V2.md) §1/§8 | **Not emitted** directly by `internal/quantum`, `internal/eval`, or `internal/types`. Non-unitary `is_unitary` returns `{ ok: false, status: REFUTED, ... }`; the string only appears in user assertion text in `testdata/fail/09_non_unitary_quantum.noe`. |
| **Additional emitted diagnostic codes** | Omitted from [BUILTINS_V2.md](file:///home/antigravity/noether/docs/BUILTINS_V2.md) §1 and v1 spec §8 | Actually emitted in source: `E_DIV_BY_ZERO` ([internal/revad/tape.go](file:///home/antigravity/noether/internal/revad/tape.go#L242)), `E_REVAD_INVALID_OP` ([internal/revad/tape.go](file:///home/antigravity/noether/internal/revad/tape.go#L675)), `E_MATCH_UNREACHABLE` ([internal/types/check.go](file:///home/antigravity/noether/internal/types/check.go#L3065)), and `E_TIMEOUT` ([cmd/noether/main.go](file:///home/antigravity/noether/cmd/noether/main.go#L288)). |
| **`par_*` `workers == 0`** | [ARCHITECTURE_V2.md](file:///home/antigravity/noether/docs/ARCHITECTURE_V2.md) §3.2 states `<=0` → `E_RUNTIME_DOMAIN` | [internal/par/par.go](file:///home/antigravity/noether/internal/par/par.go#L38-L55) (matching [BUILTINS_V2.md](file:///home/antigravity/noether/docs/BUILTINS_V2.md) §2) treats `workers == 0` as the default max `min(GOMAXPROCS(0), 64)` and rejects only negative values (`< 0`) with `E_RUNTIME_DOMAIN`. |
| **`DischargeVC` vs `smt_bridge.go`** | [ARCHITECTURE_V2.md](file:///home/antigravity/noether/docs/ARCHITECTURE_V2.md) §4.4 implies `sorted(a)` is automatically wired into VC discharge | [internal/types/smt_bridge.go](file:///home/antigravity/noether/internal/types/smt_bridge.go) defines `ProveSortedArrayQuery` and `addLinearPropToSMT` (and `DischargeVC` comment mentions 4 tiers), but `tryTierSMT` is not yet wired into [DischargeVC](file:///home/antigravity/noether/internal/types/discharge.go#L29-L122). `ProveSortedArrayQuery` is currently exercised directly via tests; static `DischargeVC` runs LRA Simplex/Farkas, CDCL+RUP, PolyEq, and honest `UNKNOWN`. |
| **`Sym + Float` mixing (resolved)** | v1 spec §3.2 & §11 noted `PromoteScalarBinary` permitted `Sym` with `Float` | Resolved in v2.0: [internal/types/types.go](file:///home/antigravity/noether/internal/types/types.go#L985-L999) allows `Sym` to absorb only `Int` and `Rat`; mixing `Sym` with `Float` now returns `E_TYPE_MISMATCH`. |
| **`EufStep.Kind` `"axiom"`** | [evidence_v2.go](file:///home/antigravity/noether/internal/kernel/evidence_v2.go#L31) comment lists `"refl" \| "sym" \| "trans" \| "cong"` | [internal/kernel/verify_v2.go](file:///home/antigravity/noether/internal/kernel/verify_v2.go#L660-L663) also accepts `"axiom"` strictly when `LHS` and `RHS` normalize identically. |
| **`QuantumCert.Mode` & `SmtUnsat` status** | [ARCHITECTURE_V2.md](file:///home/antigravity/noether/docs/ARCHITECTURE_V2.md) §6 lists `SmtUnsat` as `PROVED` only | [internal/kernel/verify_v2.go](file:///home/antigravity/noether/internal/kernel/verify_v2.go#L980) permits `PROVED` or `REFUTED` on `SmtUnsat`, and [verifyQuantumCert](file:///home/antigravity/noether/internal/kernel/verify_v2.go#L3201-L3218) accepts `"float64"` and `"ComplexFloat"` (both strictly capped at `CHECKED`/`REFUTED`, rejecting `PROVED`/`CERTIFIED`). |
| **`ZMod` type** | Not implemented | Still absent from `internal/types`, `internal/num`, `internal/value`, and `internal/eval`. |
| **`internal/kernel` unused import (resolved)** | v1 `ARCHITECTURE.md` §6 listed `internal/sym` under `internal/kernel` | Removed; `internal/kernel` imports strictly stdlib + `noether/internal/{diag,num,sat/rup}`. |
| **Grammar vs v1 `ARCHITECTURE.md`** | v1 doc omitted `DimDecl`/`UnitDecl` in `TopItem`/`Stmt` and outer parens in `SignedRat` | [internal/parser/parser.go](file:///home/antigravity/noether/internal/parser/parser.go) allows `dimension`/`unit` at top level and in blocks, parenthesized `SignedRat` exponents like `^(1/2)`, and `FieldName` (keywords allowed) for record/map keys. |

