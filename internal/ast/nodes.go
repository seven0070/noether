package ast

import "noether/internal/diag"

// TypeArg is a sealed marker interface for generic type/dimension arguments
// inside `IDENT[TypeArgList]` and turbofish `::[TypeArgList]`.
// Implemented by all TypeExpr and DimExpr nodes.
type TypeArg interface {
	Node
	isTypeArg()
}

// DimExpr is a sealed marker interface for dimension expressions.
type DimExpr interface {
	Node
	isDimExpr()
	isTypeArg()
}

// UnitExpr is a sealed marker interface for unit expressions and definitions.
type UnitExpr interface {
	Node
	isUnitExpr()
}

// ---------- Helper structs ----------

// TypeParam represents a generic type or dimension parameter (e.g. T, D: Dim).
type TypeParam struct {
	Name  string
	Bound string // optional, e.g. "Dim"
	Span  diag.Span
}

// Param represents a function, theorem, or lambda parameter.
type Param struct {
	Name string
	Type TypeExpr // optional
	Span diag.Span
}

// Clause represents a specification clause: where, requires, ensures, decreases, or invariant.
type Clause struct {
	Kind string // "where" | "requires" | "ensures" | "decreases" | "invariant"
	Expr Expr
	Span diag.Span
}

// Variant represents a sum type ADT variant.
type Variant struct {
	Name       string
	TupleTypes []TypeExpr  // for Variant(T1, T2)
	Fields     []FieldType // for Variant { a: T1, b: T2 }
	IsRecord   bool
	IsTuple    bool
	Span       diag.Span
}

// FieldType represents a named field and its type in a record type or variant.
type FieldType struct {
	Name string
	Type TypeExpr
	Span diag.Span
}

// FieldInit represents a field initializer inside a struct/record literal or simulate block.
type FieldInit struct {
	Name  string
	Value Expr // nil for shorthand field init (e.g. Foo { x })
	Span  diag.Span
}

// MapEntry represents a key: value entry inside a map literal #{ ... }.
type MapEntry struct {
	Key     Expr // for BareKey, a *StringLit holding the identifier text
	BareKey bool
	Value   Expr
	Span    diag.Span
}

// MatchArm represents a single arm of a match expression.
type MatchArm struct {
	Pattern Pattern
	Guard   Expr // optional `if expr`
	Body    Expr // *Block or general Expr
	Span    diag.Span
}

// FieldPat represents a field inside a record pattern (e.g. Point { x, y: p }).
type FieldPat struct {
	Name    string
	Pattern Pattern // nil for shorthand binding
	Span    diag.Span
}

// SolveStmt represents a declaration inside `solve sat/csp { ... }`.
type SolveStmt struct {
	Kind    string   // "vars" | "var"
	Names   []string // for `vars a, b, c;`
	VarName string   // for `var x in lo..hi;`
	Domain  Expr     // for `var x in lo..hi;`
	Span    diag.Span
}

// SignedRat represents a rational exponent `(-)? INT (/ INT)?` in dim/unit expressions.
type SignedRat struct {
	Neg  bool
	Num  string
	Den  string // empty when integer
	Span diag.Span
}

// ---------- Dimension & Unit expressions ----------

// DimAtom represents a dimension identifier or "1", with optional rational exponent.
type DimAtom struct {
	Name string
	Exp  *SignedRat
	Span diag.Span
}

func (d *DimAtom) GetSpan() diag.Span { return d.Span }
func (d *DimAtom) isDimExpr()         {}
func (d *DimAtom) isTypeArg()         {}

// DimBinary represents a product or quotient of dimensions.
type DimBinary struct {
	Op    string // "*" | "/"
	Left  DimExpr
	Right DimExpr
	Span  diag.Span
}

func (d *DimBinary) GetSpan() diag.Span { return d.Span }
func (d *DimBinary) isDimExpr()         {}
func (d *DimBinary) isTypeArg()         {}

// UnitAtom represents a unit identifier, "1", or numeric factor (in unit definitions),
// with optional rational exponent.
type UnitAtom struct {
	Name  string
	IsNum bool
	Exp   *SignedRat
	Span  diag.Span
}

func (u *UnitAtom) GetSpan() diag.Span { return u.Span }
func (u *UnitAtom) isUnitExpr()        {}

// UnitBinary represents a product or quotient of units.
type UnitBinary struct {
	Op    string // "*" | "/"
	Left  UnitExpr
	Right UnitExpr
	Span  diag.Span
}

func (u *UnitBinary) GetSpan() diag.Span { return u.Span }
func (u *UnitBinary) isUnitExpr()        {}

// ---------- Declarations ----------

// ModuleDecl represents `module a.b.c;`.
type ModuleDecl struct {
	Path string
	Span diag.Span
}

func (d *ModuleDecl) GetSpan() diag.Span { return d.Span }
func (d *ModuleDecl) isDecl()            {}

// ConstDecl represents `(pub)? const IDENT (: Type)? = Expr;`.
type ConstDecl struct {
	Pub   bool
	Name  string
	Type  TypeExpr // optional
	Value Expr
	Span  diag.Span
}

func (d *ConstDecl) GetSpan() diag.Span { return d.Span }
func (d *ConstDecl) isDecl()            {}
func (d *ConstDecl) isStmt()            {}

// LetDecl represents `(pub)? let (mut)? IDENT (: Type)? = Expr;`.
type LetDecl struct {
	Pub     bool
	Mutable bool
	Name    string
	Type    TypeExpr // optional
	Value   Expr
	Span    diag.Span
}

func (d *LetDecl) GetSpan() diag.Span { return d.Span }
func (d *LetDecl) isDecl()            {}
func (d *LetDecl) isStmt()            {}

// SymDecl represents `(pub)? sym IdentList (: Type)?;`.
type SymDecl struct {
	Pub   bool
	Names []string
	Type  TypeExpr // optional
	Span  diag.Span
}

func (d *SymDecl) GetSpan() diag.Span { return d.Span }
func (d *SymDecl) isDecl()            {}
func (d *SymDecl) isStmt()            {}

// FnDecl represents `(pub)? fn IDENT TypeParams? (Params?) (-> Type)? FnClause* Block`.
type FnDecl struct {
	Pub        bool
	Name       string
	TypeParams []TypeParam
	Params     []Param
	ReturnType TypeExpr // optional
	Clauses    []Clause
	Body       *Block
	Doc        string // optional attached doc comment
	Span       diag.Span
}

func (d *FnDecl) GetSpan() diag.Span { return d.Span }
func (d *FnDecl) isDecl()            {}
func (d *FnDecl) isStmt()            {}

// TypeDecl represents `(pub)? type IDENT TypeParams? = TypeDef;`.
// Either Variants is non-empty (ADT sum type) or Alias is non-nil (alias/record/refinement).
type TypeDecl struct {
	Pub        bool
	Name       string
	TypeParams []TypeParam
	Variants   []Variant
	Alias      TypeExpr
	Doc        string // optional attached doc comment
	Span       diag.Span
}

func (d *TypeDecl) GetSpan() diag.Span { return d.Span }
func (d *TypeDecl) isDecl()            {}
func (d *TypeDecl) isStmt()            {}

// DimDecl represents `(pub)? dimension IDENT = DimExpr;`.
type DimDecl struct {
	Pub  bool
	Name string
	Dim  DimExpr
	Doc  string // optional attached doc comment
	Span diag.Span
}

func (d *DimDecl) GetSpan() diag.Span { return d.Span }
func (d *DimDecl) isDecl()            {}
func (d *DimDecl) isStmt()            {}

// UnitDecl represents `(pub)? unit IDENT = UnitDefExpr;`.
type UnitDecl struct {
	Pub  bool
	Name string
	Def  UnitExpr
	Doc  string // optional attached doc comment
	Span diag.Span
}

func (d *UnitDecl) GetSpan() diag.Span { return d.Span }
func (d *UnitDecl) isDecl()            {}
func (d *UnitDecl) isStmt()            {}

// TheoremDecl represents `(pub)? theorem IDENT (Params?)? (requires ExprNoStruct)? { Expr } (by Strategy)?;`.
type TheoremDecl struct {
	Pub      bool
	Name     string
	Params   []Param
	Requires Expr // optional
	Body     Expr
	Strategy string // optional
	Doc      string // optional attached doc comment
	Span     diag.Span
}

func (d *TheoremDecl) GetSpan() diag.Span { return d.Span }
func (d *TheoremDecl) isDecl()            {}

// TestDecl represents `(pub)? test "name" Block`.
type TestDecl struct {
	Pub  bool
	Name string
	Body *Block
	Span diag.Span
}

func (d *TestDecl) GetSpan() diag.Span { return d.Span }
func (d *TestDecl) isDecl()            {}

// BenchDecl represents `(pub)? bench "name" Block`.
type BenchDecl struct {
	Pub  bool
	Name string
	Body *Block
	Span diag.Span
}

func (d *BenchDecl) GetSpan() diag.Span { return d.Span }
func (d *BenchDecl) isDecl()            {}

// ---------- Statements ----------

// ReturnStmt represents `return Expr?;`.
type ReturnStmt struct {
	Value Expr // optional
	Span  diag.Span
}

func (s *ReturnStmt) GetSpan() diag.Span { return s.Span }
func (s *ReturnStmt) isStmt()            {}

// BreakStmt represents `break;`.
type BreakStmt struct {
	Span diag.Span
}

func (s *BreakStmt) GetSpan() diag.Span { return s.Span }
func (s *BreakStmt) isStmt()            {}

// ContinueStmt represents `continue;`.
type ContinueStmt struct {
	Span diag.Span
}

func (s *ContinueStmt) GetSpan() diag.Span { return s.Span }
func (s *ContinueStmt) isStmt()            {}

// WhileStmt represents `while ExprNoStruct LoopClause* Block`.
type WhileStmt struct {
	Cond    Expr
	Clauses []Clause
	Body    *Block
	Span    diag.Span
}

func (s *WhileStmt) GetSpan() diag.Span { return s.Span }
func (s *WhileStmt) isStmt()            {}

// ForStmt represents `for IDENT in ExprNoStruct Block`.
type ForStmt struct {
	Var  string
	Iter Expr
	Body *Block
	Span diag.Span
}

func (s *ForStmt) GetSpan() diag.Span { return s.Span }
func (s *ForStmt) isStmt()            {}

// AssignStmt represents `LValue = Expr;`.
type AssignStmt struct {
	Target Expr
	Value  Expr
	Span   diag.Span
}

func (s *AssignStmt) GetSpan() diag.Span { return s.Span }
func (s *AssignStmt) isStmt()            {}

// ExprStmt represents an expression evaluated as a statement.
type ExprStmt struct {
	Expr Expr
	Span diag.Span
}

func (s *ExprStmt) GetSpan() diag.Span { return s.Span }
func (s *ExprStmt) isStmt()            {}

// ---------- Expressions ----------

// IntLit represents an exact arbitrary-precision integer literal.
type IntLit struct {
	Raw  string
	Span diag.Span
}

func (e *IntLit) GetSpan() diag.Span { return e.Span }
func (e *IntLit) isExpr()            {}

// DecLit represents an exact decimal (Rat) literal.
type DecLit struct {
	Raw  string
	Span diag.Span
}

func (e *DecLit) GetSpan() diag.Span { return e.Span }
func (e *DecLit) isExpr()            {}

// FloatLit represents an explicit IEEE-754 float64 literal (with `f` suffix).
type FloatLit struct {
	Raw  string
	Span diag.Span
}

func (e *FloatLit) GetSpan() diag.Span { return e.Span }
func (e *FloatLit) isExpr()            {}

// QtyLit represents a numeric literal with a same-line unit annotation: `NUMBER [UnitExpr]`.
type QtyLit struct {
	Value Expr // *IntLit, *DecLit, or *FloatLit
	Unit  UnitExpr
	Span  diag.Span
}

func (e *QtyLit) GetSpan() diag.Span { return e.Span }
func (e *QtyLit) isExpr()            {}

// StringLit represents a decoded string literal.
type StringLit struct {
	Value string
	Raw   string
	Span  diag.Span
}

func (e *StringLit) GetSpan() diag.Span { return e.Span }
func (e *StringLit) isExpr()            {}

// BoolLit represents `true` or `false`.
type BoolLit struct {
	Value bool
	Span  diag.Span
}

func (e *BoolLit) GetSpan() diag.Span { return e.Span }
func (e *BoolLit) isExpr()            {}

// StatusLit represents a ProofStatus literal: PROVED | REFUTED | CERTIFIED | BOUNDED | CHECKED | UNKNOWN.
type StatusLit struct {
	Value string
	Span  diag.Span
}

func (e *StatusLit) GetSpan() diag.Span { return e.Span }
func (e *StatusLit) isExpr()            {}

// IdentExpr represents an identifier reference.
type IdentExpr struct {
	Name string
	Span diag.Span
}

func (e *IdentExpr) GetSpan() diag.Span { return e.Span }
func (e *IdentExpr) isExpr()            {}

// UnaryExpr represents a prefix unary operation (`-`, `!`).
type UnaryExpr struct {
	Op      string
	Operand Expr
	Span    diag.Span
}

func (e *UnaryExpr) GetSpan() diag.Span { return e.Span }
func (e *UnaryExpr) isExpr()            {}

// BinaryExpr represents a binary infix operation.
type BinaryExpr struct {
	Op    string
	Left  Expr
	Right Expr
	Span  diag.Span
}

func (e *BinaryExpr) GetSpan() diag.Span { return e.Span }
func (e *BinaryExpr) isExpr()            {}

// UnitConvExpr represents a postfix unit conversion: `Expr to [UnitExpr]`.
type UnitConvExpr struct {
	Expr Expr
	Unit UnitExpr
	Span diag.Span
}

func (e *UnitConvExpr) GetSpan() diag.Span { return e.Span }
func (e *UnitConvExpr) isExpr()            {}

// CallExpr represents a function call with optional turbofish type arguments `f::[T](args)`.
type CallExpr struct {
	Callee   Expr
	TypeArgs []TypeArg
	Args     []Expr
	Span     diag.Span
}

func (e *CallExpr) GetSpan() diag.Span { return e.Span }
func (e *CallExpr) isExpr()            {}

// IndexExpr represents indexing: `target[index]`.
type IndexExpr struct {
	Target Expr
	Index  Expr
	Span   diag.Span
}

func (e *IndexExpr) GetSpan() diag.Span { return e.Span }
func (e *IndexExpr) isExpr()            {}

// FieldExpr represents member access: `target.field`.
type FieldExpr struct {
	Target Expr
	Field  string
	Span   diag.Span
}

func (e *FieldExpr) GetSpan() diag.Span { return e.Span }
func (e *FieldExpr) isExpr()            {}

// ListExpr represents a list literal: `[a, b, c]`.
type ListExpr struct {
	Elems []Expr
	Span  diag.Span
}

func (e *ListExpr) GetSpan() diag.Span { return e.Span }
func (e *ListExpr) isExpr()            {}

// MapExpr represents a map literal: `#{ k: v, ... }`.
type MapExpr struct {
	Entries []MapEntry
	Span    diag.Span
}

func (e *MapExpr) GetSpan() diag.Span { return e.Span }
func (e *MapExpr) isExpr()            {}

// TupleExpr represents a unit `()` or tuple `(a,)` / `(a, b)` expression.
type TupleExpr struct {
	Elems []Expr
	Span  diag.Span
}

func (e *TupleExpr) GetSpan() diag.Span { return e.Span }
func (e *TupleExpr) isExpr()            {}

// RecordExpr represents a named struct literal `IDENT { f: v }` or anonymous record literal `{ f: v }`.
type RecordExpr struct {
	TypeName string // empty for anonymous record literal
	Fields   []FieldInit
	Span     diag.Span
}

func (e *RecordExpr) GetSpan() diag.Span { return e.Span }
func (e *RecordExpr) isExpr()            {}

// IfExpr represents `if cond { ... } (else (if ... | { ... }))?`.
type IfExpr struct {
	Cond Expr
	Then *Block
	Else Expr // *Block, *IfExpr, or nil
	Span diag.Span
}

func (e *IfExpr) GetSpan() diag.Span { return e.Span }
func (e *IfExpr) isExpr()            {}

// MatchExpr represents `match target { arm* }`.
type MatchExpr struct {
	Target Expr
	Arms   []MatchArm
	Span   diag.Span
}

func (e *MatchExpr) GetSpan() diag.Span { return e.Span }
func (e *MatchExpr) isExpr()            {}

// LambdaExpr represents `|params| (-> Type)? (Block | Expr)` or `|| ...`.
type LambdaExpr struct {
	Params     []Param
	ReturnType TypeExpr // optional
	Body       Expr
	Span       diag.Span
}

func (e *LambdaExpr) GetSpan() diag.Span { return e.Span }
func (e *LambdaExpr) isExpr()            {}

// QuantExpr represents `(forall | exists) IDENT in Expr (: Expr | => Expr)`.
type QuantExpr struct {
	Kind   string // "forall" | "exists"
	Var    string
	Domain Expr
	Sep    string // ":" or "=>"
	Body   Expr
	Span   diag.Span
}

func (e *QuantExpr) GetSpan() diag.Span { return e.Span }
func (e *QuantExpr) isExpr()            {}

// MechExpr represents `lagrangian(q, qd) { ... }`, `hamiltonian(q, p) { ... }`,
// or Legendre transform `hamiltonian(L)`.
type MechExpr struct {
	Kind    string // "lagrangian" | "hamiltonian"
	Coords  Expr
	Momenta Expr   // optional (nil for 1-arg form / Legendre transform)
	Body    *Block // nil for Legendre transform `hamiltonian(L)`
	Span    diag.Span
}

func (e *MechExpr) GetSpan() diag.Span { return e.Span }
func (e *MechExpr) isExpr()            {}

// ReasonExpr represents `prove Expr (by Strategy)?`, `certify Expr (by Strategy)?`,
// or `check Expr (for IDENT in Expr)?`.
type ReasonExpr struct {
	Kind     string // "prove" | "certify" | "check"
	Goal     Expr
	Strategy string // for prove/certify
	ForVar   string // for check ... for x in range
	ForRange Expr   // for check ... for x in range
	Span     diag.Span
}

func (e *ReasonExpr) GetSpan() diag.Span { return e.Span }
func (e *ReasonExpr) isExpr()            {}

// SolveExpr represents `solve (sat | csp) { SolveStmt* Expr }`.
type SolveExpr struct {
	Kind    string // "sat" | "csp"
	Stmts   []SolveStmt
	Formula Expr
	Span    diag.Span
}

func (e *SolveExpr) GetSpan() diag.Span { return e.Span }
func (e *SolveExpr) isExpr()            {}

// SimulateExpr represents `simulate ExprNoStruct { FieldInits? }`.
type SimulateExpr struct {
	System Expr
	Fields []FieldInit
	Span   diag.Span
}

func (e *SimulateExpr) GetSpan() diag.Span { return e.Span }
func (e *SimulateExpr) isExpr()            {}

// ---------- Type expressions ----------

// NamedType represents a type name with optional generic type/dimension arguments.
type NamedType struct {
	Name string
	Args []TypeArg
	Span diag.Span
}

func (t *NamedType) GetSpan() diag.Span { return t.Span }
func (t *NamedType) isTypeExpr()        {}
func (t *NamedType) isTypeArg()         {}

// TupleType represents Unit `()` or tuple `(T1, T2, ...)`.
type TupleType struct {
	Elems []TypeExpr
	Span  diag.Span
}

func (t *TupleType) GetSpan() diag.Span { return t.Span }
func (t *TupleType) isTypeExpr()        {}
func (t *TupleType) isTypeArg()         {}

// ListType represents `[T]`.
type ListType struct {
	Elem TypeExpr
	Span diag.Span
}

func (t *ListType) GetSpan() diag.Span { return t.Span }
func (t *ListType) isTypeExpr()        {}
func (t *ListType) isTypeArg()         {}

// FnType represents `fn(T1, T2) -> R`.
type FnType struct {
	Params []TypeExpr
	Return TypeExpr
	Span   diag.Span
}

func (t *FnType) GetSpan() diag.Span { return t.Span }
func (t *FnType) isTypeExpr()        {}
func (t *FnType) isTypeArg()         {}

// RecordType represents `{ f1: T1, f2: T2 }`.
type RecordType struct {
	Fields []FieldType
	Span   diag.Span
}

func (t *RecordType) GetSpan() diag.Span { return t.Span }
func (t *RecordType) isTypeExpr()        {}
func (t *RecordType) isTypeArg()         {}

// RefineType represents `{ x: T | P(x) }`.
type RefineType struct {
	Var  string
	Base TypeExpr
	Pred Expr
	Span diag.Span
}

func (t *RefineType) GetSpan() diag.Span { return t.Span }
func (t *RefineType) isTypeExpr()        {}
func (t *RefineType) isTypeArg()         {}

// ---------- Patterns ----------

// WildcardPat represents `_`.
type WildcardPat struct {
	Span diag.Span
}

func (p *WildcardPat) GetSpan() diag.Span { return p.Span }
func (p *WildcardPat) isPattern()         {}

// IdentPat represents a variable binding or zero-arg variant pattern.
type IdentPat struct {
	Name string
	Span diag.Span
}

func (p *IdentPat) GetSpan() diag.Span { return p.Span }
func (p *IdentPat) isPattern()         {}

// LitPat represents a literal pattern (int, dec, float, string, bool, status).
type LitPat struct {
	Value Expr
	Span  diag.Span
}

func (p *LitPat) GetSpan() diag.Span { return p.Span }
func (p *LitPat) isPattern()         {}

// VariantPat represents `IDENT(PatList?)`.
type VariantPat struct {
	Name string
	Args []Pattern
	Span diag.Span
}

func (p *VariantPat) GetSpan() diag.Span { return p.Span }
func (p *VariantPat) isPattern()         {}

// RecordPat represents `IDENT { FieldPats? }`.
type RecordPat struct {
	Name   string
	Fields []FieldPat
	Span   diag.Span
}

func (p *RecordPat) GetSpan() diag.Span { return p.Span }
func (p *RecordPat) isPattern()         {}

// ListPat represents `[PatList? (.. IDENT?)?]`.
type ListPat struct {
	Elems   []Pattern
	HasRest bool
	Rest    string // empty for anonymous `..`
	Span    diag.Span
}

func (p *ListPat) GetSpan() diag.Span { return p.Span }
func (p *ListPat) isPattern()         {}

// TuplePat represents `(PatList?)`.
type TuplePat struct {
	Elems []Pattern
	Span  diag.Span
}

func (p *TuplePat) GetSpan() diag.Span { return p.Span }
func (p *TuplePat) isPattern()         {}

// OrPat represents `PatAtom (| PatAtom)+`.
type OrPat struct {
	Alts []Pattern
	Span diag.Span
}

func (p *OrPat) GetSpan() diag.Span { return p.Span }
func (p *OrPat) isPattern()         {}
