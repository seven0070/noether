package types

import (
	"fmt"
	"math/big"
	"sort"
	"strings"

	"noether/internal/dim"
)

// Type is the sealed static type interface for Noether.
type Type interface {
	String() string
	Equal(other Type) bool
	isType()
}

// TypeKind names primitive/singleton types in the core lattice.
type TypeKind uint8

const (
	KindNever TypeKind = iota
	KindUnit
	KindBool
	KindTriBool
	KindInt
	KindRat
	KindFloat
	KindInterval
	KindSym
	KindString
	KindProofStatus
	KindCert
	KindComplex
	KindTensor
	KindTapeVar
)

func (k TypeKind) String() string {
	switch k {
	case KindNever:
		return "Never"
	case KindUnit:
		return "()"
	case KindBool:
		return "Bool"
	case KindTriBool:
		return "TriBool"
	case KindInt:
		return "Int"
	case KindRat:
		return "Rat"
	case KindFloat:
		return "Float"
	case KindInterval:
		return "Interval"
	case KindSym:
		return "Sym"
	case KindString:
		return "String"
	case KindProofStatus:
		return "ProofStatus"
	case KindCert:
		return "Cert"
	case KindComplex:
		return "Complex"
	case KindTensor:
		return "Tensor"
	case KindTapeVar:
		return "Var"
	default:
		return fmt.Sprintf("TypeKind(%d)", k)
	}
}

// PrimType represents a non-parameterized built-in type.
type PrimType struct {
	Kind TypeKind
}

func (p *PrimType) String() string { return p.Kind.String() }
func (p *PrimType) Equal(other Type) bool {
	if o, ok := other.(*PrimType); ok {
		return p.Kind == o.Kind
	}
	if q, ok := other.(*QtyType); ok && DimIsDimensionless(q.Dim) {
		return p.Equal(q.Elem)
	}
	return false
}
func (p *PrimType) isType() {}

// Canonical primitive type singletons.
var (
	TyNever       = &PrimType{Kind: KindNever}
	TyUnit        = &PrimType{Kind: KindUnit}
	TyBool        = &PrimType{Kind: KindBool}
	TyTriBool     = &PrimType{Kind: KindTriBool}
	TyInt         = &PrimType{Kind: KindInt}
	TyRat         = &PrimType{Kind: KindRat}
	TyFloat       = &PrimType{Kind: KindFloat}
	TyInterval    = &PrimType{Kind: KindInterval}
	TySym         = &PrimType{Kind: KindSym}
	TyString      = &PrimType{Kind: KindString}
	TyProofStatus = &PrimType{Kind: KindProofStatus}
	TyCert        = &PrimType{Kind: KindCert}
	TyComplex     = &PrimType{Kind: KindComplex}
	TyTensor      = &PrimType{Kind: KindTensor}
	TyTapeVar     = &PrimType{Kind: KindTapeVar}
)

// QtyType represents Qty[T, D] — a numeric value carrying exact dimension D.
// Invariant: Qty[T, 1] is normalized to T via MakeQty.
type QtyType struct {
	Elem Type
	Dim  dim.Vec
}

// MakeQty constructs a QtyType, normalizing dimensionless Qty[T, 1] to T.
func MakeQty(elem Type, d dim.Vec) Type {
	if DimIsDimensionless(d) {
		return elem
	}
	return &QtyType{Elem: elem, Dim: DimClone(d)}
}

func (q *QtyType) String() string {
	if DimIsDimensionless(q.Dim) {
		return q.Elem.String()
	}
	return fmt.Sprintf("Qty[%s, %s]", q.Elem.String(), DimString(q.Dim, nil))
}

func (q *QtyType) Equal(other Type) bool {
	if o, ok := other.(*QtyType); ok {
		return q.Elem.Equal(o.Elem) && DimEqual(q.Dim, o.Dim)
	}
	if DimIsDimensionless(q.Dim) {
		return q.Elem.Equal(other)
	}
	return false
}
func (q *QtyType) isType() {}

// DualType represents forward-mode automatic differentiation Dual[T, D, W].
// Value has dimension D; derivative has dimension D - W.
type DualType struct {
	Elem Type
	Dim  dim.Vec
	Seed dim.Vec
}

func (d *DualType) String() string {
	if DimIsDimensionless(d.Seed) {
		if DimIsDimensionless(d.Dim) {
			return fmt.Sprintf("Dual[%s]", d.Elem.String())
		}
		return fmt.Sprintf("Dual[%s, %s]", d.Elem.String(), DimString(d.Dim, nil))
	}
	return fmt.Sprintf("Dual[%s, %s, %s]", d.Elem.String(), DimString(d.Dim, nil), DimString(d.Seed, nil))
}

func (d *DualType) Equal(other Type) bool {
	o, ok := other.(*DualType)
	if !ok {
		return false
	}
	return d.Elem.Equal(o.Elem) && DimEqual(d.Dim, o.Dim) && DimEqual(d.Seed, o.Seed)
}
func (d *DualType) isType() {}

// VecType represents a fixed-size homogeneous vector Vec[T, N].
type VecType struct {
	Elem Type
	Len  int // -1 for unknown/parametric length
}

func (v *VecType) String() string {
	if v.Len < 0 {
		return fmt.Sprintf("Vec[%s, _]", v.Elem.String())
	}
	return fmt.Sprintf("Vec[%s, %d]", v.Elem.String(), v.Len)
}
func (v *VecType) Equal(other Type) bool {
	o, ok := other.(*VecType)
	return ok && v.Len == o.Len && v.Elem.Equal(o.Elem)
}
func (v *VecType) isType() {}

// MatType represents a fixed-size homogeneous matrix Mat[T, M, N].
type MatType struct {
	Elem Type
	Rows int
	Cols int
}

func (m *MatType) String() string {
	return fmt.Sprintf("Mat[%s, %d, %d]", m.Elem.String(), m.Rows, m.Cols)
}
func (m *MatType) Equal(other Type) bool {
	o, ok := other.(*MatType)
	return ok && m.Rows == o.Rows && m.Cols == o.Cols && m.Elem.Equal(o.Elem)
}
func (m *MatType) isType() {}

// ComplexType represents Complex[T] (T in Rat, Interval, Float).
// Strict exactness is preserved: no silent Float <-> Complex[Rat|Interval] coercions.
type ComplexType struct {
	Elem Type
}

func (c *ComplexType) String() string {
	if c.Elem == nil {
		return "Complex"
	}
	return fmt.Sprintf("Complex[%s]", c.Elem.String())
}

func (c *ComplexType) Equal(other Type) bool {
	if o, ok := other.(*ComplexType); ok {
		if c.Elem == nil && o.Elem == nil {
			return true
		}
		if c.Elem == nil || o.Elem == nil {
			return false
		}
		return c.Elem.Equal(o.Elem)
	}
	if p, ok := other.(*PrimType); ok && p.Kind == KindComplex && c.Elem == nil {
		return true
	}
	if q, ok := other.(*QtyType); ok && DimIsDimensionless(q.Dim) {
		return c.Equal(q.Elem)
	}
	return false
}
func (c *ComplexType) isType() {}

// TensorType represents an N-dimensional row-major tensor with optional static Shape and Dim.
// Shape == nil indicates unknown rank; a negative entry in Shape indicates an unknown axis size.
type TensorType struct {
	Elem  Type
	Shape []int
	Dim   dim.Vec
}

func (t *TensorType) String() string {
	elemStr := "Float"
	if t.Elem != nil {
		elemStr = t.Elem.String()
	}
	if t.Shape == nil && DimIsDimensionless(t.Dim) {
		if t.Elem == nil {
			return "Tensor"
		}
		return fmt.Sprintf("Tensor[%s]", elemStr)
	}
	parts := []string{elemStr}
	for _, s := range t.Shape {
		if s < 0 {
			parts = append(parts, "_")
		} else {
			parts = append(parts, fmt.Sprintf("%d", s))
		}
	}
	if !DimIsDimensionless(t.Dim) {
		parts = append(parts, DimString(t.Dim, nil))
	}
	return fmt.Sprintf("Tensor[%s]", strings.Join(parts, ", "))
}

func (t *TensorType) Equal(other Type) bool {
	o, ok := other.(*TensorType)
	if !ok {
		return false
	}
	if (t.Elem == nil) != (o.Elem == nil) {
		return false
	}
	if t.Elem != nil && !t.Elem.Equal(o.Elem) {
		return false
	}
	if !DimEqual(t.Dim, o.Dim) {
		return false
	}
	if (t.Shape == nil) != (o.Shape == nil) {
		return false
	}
	if len(t.Shape) != len(o.Shape) {
		return false
	}
	for i := range t.Shape {
		if t.Shape[i] != o.Shape[i] {
			return false
		}
	}
	return true
}
func (t *TensorType) isType() {}

// CloneShape copies a tensor shape slice (preserving nil).
func CloneShape(s []int) []int {
	if s == nil {
		return nil
	}
	out := make([]int, len(s))
	copy(out, s)
	return out
}

// BroadcastShapes computes the right-aligned NumPy broadcast shape of a and b.
// Returns (nil, true) if either shape is unknown (nil).
func BroadcastShapes(a, b []int) ([]int, bool) {
	if a == nil || b == nil {
		return nil, true
	}
	n := len(a)
	if len(b) > n {
		n = len(b)
	}
	out := make([]int, n)
	for i := 0; i < n; i++ {
		da, db := 1, 1
		if idx := i - (n - len(a)); idx >= 0 {
			da = a[idx]
		}
		if idx := i - (n - len(b)); idx >= 0 {
			db = b[idx]
		}
		switch {
		case da < 0 || db < 0:
			out[i] = -1
		case da == db:
			out[i] = da
		case da == 1:
			out[i] = db
		case db == 1:
			out[i] = da
		default:
			return nil, false
		}
	}
	return out, true
}

// ShapeElemCount returns the product of dimensions if all entries are known (>= 0).
func ShapeElemCount(s []int) (int, bool) {
	if s == nil {
		return 0, false
	}
	prod := 1
	for _, d := range s {
		if d < 0 {
			return 0, false
		}
		prod *= d
	}
	return prod, true
}

// ShapesCompatible reports whether two known tensor shapes match on all statically known axes.
func ShapesCompatible(a, b []int) bool {
	if a == nil || b == nil {
		return true
	}
	if len(a) != len(b) {
		return false
	}
	for i := range a {
		if a[i] >= 0 && b[i] >= 0 && a[i] != b[i] {
			return false
		}
	}
	return true
}

// IsComplex reports whether t (ignoring Qty/refinement) is Complex or Complex[T].
func IsComplex(t Type) bool {
	elem, _ := UnwrapQty(t)
	if _, ok := elem.(*ComplexType); ok {
		return true
	}
	p, ok := elem.(*PrimType)
	return ok && p.Kind == KindComplex
}

// IsTensor reports whether t (ignoring Qty/refinement) is Tensor or Tensor[...].
func IsTensor(t Type) bool {
	elem, _ := UnwrapQty(t)
	if _, ok := elem.(*TensorType); ok {
		return true
	}
	p, ok := elem.(*PrimType)
	return ok && p.Kind == KindTensor
}

// IsTapeVar reports whether t (ignoring Qty/refinement) is RevAD tape Var.
func IsTapeVar(t Type) bool {
	elem, _ := UnwrapQty(t)
	p, ok := elem.(*PrimType)
	return ok && p.Kind == KindTapeVar
}

// ComplexElem returns the element type of a Complex/Complex[T] type (nil for unparameterized Complex).
func ComplexElem(t Type) (Type, bool) {
	elem, _ := UnwrapQty(t)
	if ct, ok := elem.(*ComplexType); ok {
		return ct.Elem, true
	}
	if p, ok := elem.(*PrimType); ok && p.Kind == KindComplex {
		return nil, true
	}
	return nil, false
}

// ListType represents List[T].
type ListType struct {
	Elem Type
}

func (l *ListType) String() string { return fmt.Sprintf("List[%s]", l.Elem.String()) }
func (l *ListType) Equal(other Type) bool {
	o, ok := other.(*ListType)
	return ok && l.Elem.Equal(o.Elem)
}
func (l *ListType) isType() {}

// TupleType represents (T1, T2, ...).
type TupleType struct {
	Elems []Type
}

func (t *TupleType) String() string {
	if len(t.Elems) == 0 {
		return "()"
	}
	parts := make([]string, len(t.Elems))
	for i, e := range t.Elems {
		parts[i] = e.String()
	}
	if len(t.Elems) == 1 {
		return "(" + parts[0] + ",)"
	}
	return "(" + strings.Join(parts, ", ") + ")"
}

func (t *TupleType) Equal(other Type) bool {
	o, ok := other.(*TupleType)
	if !ok || len(t.Elems) != len(o.Elems) {
		return false
	}
	for i := range t.Elems {
		if !t.Elems[i].Equal(o.Elems[i]) {
			return false
		}
	}
	return true
}
func (t *TupleType) isType() {}

// MapType represents Map[K, V]. Float, Interval, Sym, Fn are excluded from K.
type MapType struct {
	Key Type
	Val Type
}

func (m *MapType) String() string {
	return fmt.Sprintf("Map[%s, %s]", m.Key.String(), m.Val.String())
}
func (m *MapType) Equal(other Type) bool {
	o, ok := other.(*MapType)
	return ok && m.Key.Equal(o.Key) && m.Val.Equal(o.Val)
}
func (m *MapType) isType() {}

// IsValidMapKey reports whether t may be used as a Map key.
// Mirrors runtime value.MapKey: only String, Bool, Int, Rat, ProofStatus, and Unit
// (plus unresolved type variables during inference) are valid map keys.
func IsValidMapKey(t Type) bool {
	t = UnwrapRefined(t)
	switch tt := t.(type) {
	case *TypeVar:
		return true
	case *PrimType:
		switch tt.Kind {
		case KindString, KindBool, KindInt, KindRat, KindProofStatus, KindUnit:
			return true
		default:
			return false
		}
	case *QtyType:
		if DimIsDimensionless(tt.Dim) {
			return IsValidMapKey(tt.Elem)
		}
		return false
	default:
		return false
	}
}

// RecordField describes a single named field in a structural record type.
type RecordField struct {
	Name string
	Type Type
}

// RecordType represents { f1: T1, f2: T2, ... }.
// If Open is true, extra fields are allowed when matching against another record
// (useful for polymorphic record access like res.status).
type RecordType struct {
	Fields []RecordField
	Open   bool
}

func (r *RecordType) Field(name string) (Type, bool) {
	for _, f := range r.Fields {
		if f.Name == name {
			return f.Type, true
		}
	}
	return nil, false
}

func (r *RecordType) String() string {
	parts := make([]string, len(r.Fields))
	for i, f := range r.Fields {
		parts[i] = f.Name + ": " + f.Type.String()
	}
	if r.Open {
		parts = append(parts, "..")
	}
	return "{ " + strings.Join(parts, ", ") + " }"
}

func (r *RecordType) Equal(other Type) bool {
	o, ok := other.(*RecordType)
	if !ok || len(r.Fields) != len(o.Fields) {
		return false
	}
	for _, f := range r.Fields {
		ot, found := o.Field(f.Name)
		if !found || !f.Type.Equal(ot) {
			return false
		}
	}
	return true
}
func (r *RecordType) isType() {}

// VariantDef describes a single constructor of an ADT.
type VariantDef struct {
	Name   string
	Tuple  []Type        // positional payload types, e.g. Some(T)
	Fields []RecordField // named payload fields, e.g. Point { x: Int, y: Int }
}

// ADTType represents a nominal algebraic data type.
type ADTType struct {
	Name     string
	TypeArgs []Type
	Variants []VariantDef
}

func (a *ADTType) String() string {
	if len(a.TypeArgs) == 0 {
		return a.Name
	}
	args := make([]string, len(a.TypeArgs))
	for i, t := range a.TypeArgs {
		args[i] = t.String()
	}
	return fmt.Sprintf("%s[%s]", a.Name, strings.Join(args, ", "))
}

func (a *ADTType) Equal(other Type) bool {
	o, ok := other.(*ADTType)
	if !ok || a.Name != o.Name || len(a.TypeArgs) != len(o.TypeArgs) {
		return false
	}
	for i := range a.TypeArgs {
		if !a.TypeArgs[i].Equal(o.TypeArgs[i]) {
			return false
		}
	}
	return true
}
func (a *ADTType) isType() {}

// FnType represents fn(P1, P2, ...) -> R.
type FnType struct {
	TypeParams []string
	Params     []Type
	Variadic   bool // true for builtins like print(...), fmt(...)
	MinArity   int  // if > 0 or Variadic/optional args, min allowed args
	HasMin     bool
	Ret        Type
}

func (f *FnType) String() string {
	ps := make([]string, len(f.Params))
	for i, p := range f.Params {
		ps[i] = p.String()
	}
	if f.Variadic {
		ps = append(ps, "...")
	}
	return fmt.Sprintf("fn(%s) -> %s", strings.Join(ps, ", "), f.Ret.String())
}

func (f *FnType) Equal(other Type) bool {
	o, ok := other.(*FnType)
	if !ok || len(f.Params) != len(o.Params) || f.Variadic != o.Variadic {
		return false
	}
	for i := range f.Params {
		if !f.Params[i].Equal(o.Params[i]) {
			return false
		}
	}
	return f.Ret.Equal(o.Ret)
}
func (f *FnType) isType() {}

// OptionType represents Option[T].
type OptionType struct {
	Elem Type
}

func (o *OptionType) String() string { return fmt.Sprintf("Option[%s]", o.Elem.String()) }
func (o *OptionType) Equal(other Type) bool {
	ot, ok := other.(*OptionType)
	return ok && o.Elem.Equal(ot.Elem)
}
func (o *OptionType) isType() {}

// ResultType represents Result[T, E].
type ResultType struct {
	Ok  Type
	Err Type
}

func (r *ResultType) String() string {
	return fmt.Sprintf("Result[%s, %s]", r.Ok.String(), r.Err.String())
}
func (r *ResultType) Equal(other Type) bool {
	o, ok := other.(*ResultType)
	return ok && r.Ok.Equal(o.Ok) && r.Err.Equal(o.Err)
}
func (r *ResultType) isType() {}

// RefinedType represents { x: T | P(x) } <: T.
type RefinedType struct {
	Binder  string
	Base    Type
	Pred    interface{} // typically ast.Expr (kept interface{} to avoid unnecessary cycles)
	PredStr string
}

func (r *RefinedType) String() string {
	ps := r.PredStr
	if ps == "" {
		ps = "..."
	}
	return fmt.Sprintf("{ %s: %s | %s }", r.Binder, r.Base.String(), ps)
}

func (r *RefinedType) Equal(other Type) bool {
	o, ok := other.(*RefinedType)
	if !ok {
		return false
	}
	return r.Base.Equal(o.Base) && r.PredStr == o.PredStr
}
func (r *RefinedType) isType() {}

// TypeVar represents a type inference / generic parameter variable.
type TypeVar struct {
	ID   int
	Name string
}

func (v *TypeVar) String() string {
	if v.Name != "" {
		return v.Name
	}
	return fmt.Sprintf("?T%d", v.ID)
}
func (v *TypeVar) Equal(other Type) bool {
	o, ok := other.(*TypeVar)
	return ok && v.ID == o.ID && v.Name == o.Name
}
func (v *TypeVar) isType() {}

// DimVar represents a dimension parameter variable (e.g., D: Dim).
type DimVar struct {
	ID   int
	Name string
}

// Subst maps type variable IDs to resolved Types.
type Subst map[int]Type

// Apply resolves type variables recursively using subst.
func (s Subst) Apply(t Type) Type {
	if t == nil || len(s) == 0 {
		return t
	}
	switch tt := t.(type) {
	case *TypeVar:
		if bound, ok := s[tt.ID]; ok {
			if bound == t {
				return t
			}
			return s.Apply(bound)
		}
		return t
	case *QtyType:
		return MakeQty(s.Apply(tt.Elem), tt.Dim)
	case *DualType:
		return &DualType{Elem: s.Apply(tt.Elem), Dim: tt.Dim, Seed: tt.Seed}
	case *VecType:
		return &VecType{Elem: s.Apply(tt.Elem), Len: tt.Len}
	case *MatType:
		return &MatType{Elem: s.Apply(tt.Elem), Rows: tt.Rows, Cols: tt.Cols}
	case *ComplexType:
		return &ComplexType{Elem: s.Apply(tt.Elem)}
	case *TensorType:
		return &TensorType{Elem: s.Apply(tt.Elem), Shape: CloneShape(tt.Shape), Dim: DimClone(tt.Dim)}
	case *ListType:
		return &ListType{Elem: s.Apply(tt.Elem)}
	case *TupleType:
		elems := make([]Type, len(tt.Elems))
		for i, e := range tt.Elems {
			elems[i] = s.Apply(e)
		}
		return &TupleType{Elems: elems}
	case *MapType:
		return &MapType{Key: s.Apply(tt.Key), Val: s.Apply(tt.Val)}
	case *RecordType:
		fields := make([]RecordField, len(tt.Fields))
		for i, f := range tt.Fields {
			fields[i] = RecordField{Name: f.Name, Type: s.Apply(f.Type)}
		}
		return &RecordType{Fields: fields, Open: tt.Open}
	case *ADTType:
		args := make([]Type, len(tt.TypeArgs))
		for i, a := range tt.TypeArgs {
			args[i] = s.Apply(a)
		}
		return &ADTType{Name: tt.Name, TypeArgs: args, Variants: tt.Variants}
	case *FnType:
		params := make([]Type, len(tt.Params))
		for i, p := range tt.Params {
			params[i] = s.Apply(p)
		}
		return &FnType{
			TypeParams: tt.TypeParams,
			Params:     params,
			Variadic:   tt.Variadic,
			MinArity:   tt.MinArity,
			HasMin:     tt.HasMin,
			Ret:        s.Apply(tt.Ret),
		}
	case *OptionType:
		return &OptionType{Elem: s.Apply(tt.Elem)}
	case *ResultType:
		return &ResultType{Ok: s.Apply(tt.Ok), Err: s.Apply(tt.Err)}
	case *RefinedType:
		return &RefinedType{Binder: tt.Binder, Base: s.Apply(tt.Base), Pred: tt.Pred, PredStr: tt.PredStr}
	default:
		return t
	}
}

func occurs(id int, t Type, s Subst) bool {
	t = s.Apply(t)
	switch tt := t.(type) {
	case *TypeVar:
		return tt.ID == id
	case *QtyType:
		return occurs(id, tt.Elem, s)
	case *DualType:
		return occurs(id, tt.Elem, s)
	case *VecType:
		return occurs(id, tt.Elem, s)
	case *MatType:
		return occurs(id, tt.Elem, s)
	case *ComplexType:
		return occurs(id, tt.Elem, s)
	case *TensorType:
		return occurs(id, tt.Elem, s)
	case *ListType:
		return occurs(id, tt.Elem, s)
	case *TupleType:
		for _, e := range tt.Elems {
			if occurs(id, e, s) {
				return true
			}
		}
	case *MapType:
		return occurs(id, tt.Key, s) || occurs(id, tt.Val, s)
	case *RecordType:
		for _, f := range tt.Fields {
			if occurs(id, f.Type, s) {
				return true
			}
		}
	case *ADTType:
		for _, a := range tt.TypeArgs {
			if occurs(id, a, s) {
				return true
			}
		}
	case *FnType:
		for _, p := range tt.Params {
			if occurs(id, p, s) {
				return true
			}
		}
		return occurs(id, tt.Ret, s)
	case *OptionType:
		return occurs(id, tt.Elem, s)
	case *ResultType:
		return occurs(id, tt.Ok, s) || occurs(id, tt.Err, s)
	case *RefinedType:
		return occurs(id, tt.Base, s)
	}
	return false
}

// UnwrapRefined strips any outer RefinedType wrappers to expose the base type.
func UnwrapRefined(t Type) Type {
	for {
		if r, ok := t.(*RefinedType); ok {
			t = r.Base
			continue
		}
		return t
	}
}

// UnwrapQty separates a type into its scalar element type and its dimension vector.
func UnwrapQty(t Type) (Type, dim.Vec) {
	t = UnwrapRefined(t)
	if q, ok := t.(*QtyType); ok {
		return UnwrapRefined(q.Elem), q.Dim
	}
	return t, dim.Dimensionless()
}

// IsNumeric reports whether t (ignoring Qty wrapper & refinement) is Int, Rat, Float, or Interval.
func IsNumeric(t Type) bool {
	elem, _ := UnwrapQty(t)
	if p, ok := elem.(*PrimType); ok {
		switch p.Kind {
		case KindInt, KindRat, KindFloat, KindInterval:
			return true
		}
	}
	return false
}

// IsExactNumeric reports whether t is Int or Rat (ignoring Qty/refinement).
func IsExactNumeric(t Type) bool {
	elem, _ := UnwrapQty(t)
	if p, ok := elem.(*PrimType); ok {
		return p.Kind == KindInt || p.Kind == KindRat
	}
	return false
}

// IsSym reports whether t is Sym (ignoring Qty/refinement).
func IsSym(t Type) bool {
	elem, _ := UnwrapQty(t)
	p, ok := elem.(*PrimType)
	return ok && p.Kind == KindSym
}

// IsTriBool reports whether t is TriBool.
func IsTriBool(t Type) bool {
	t = UnwrapRefined(t)
	p, ok := t.(*PrimType)
	return ok && p.Kind == KindTriBool
}

// IsBool reports whether t is Bool.
func IsBool(t Type) bool {
	t = UnwrapRefined(t)
	p, ok := t.(*PrimType)
	return ok && p.Kind == KindBool
}

// IsNever reports whether t is Never.
func IsNever(t Type) bool {
	p, ok := t.(*PrimType)
	return ok && p.Kind == KindNever
}

// PromoError describes a rejected implicit conversion or type mismatch.
type PromoError struct {
	Code    string
	Message string
	Hint    string
	DimDiff map[string]string
}

// PromoteScalarBinary enforces Noether's strict numeric promotion rules (ARCHITECTURE.md §3.2):
//   - Int + Int -> Int
//   - Int + Rat / Rat + Int / Rat + Rat -> Rat
//   - Int|Rat + Interval / Interval + Interval -> Interval
//   - Float + Float -> Float
//   - (Interval, Float) -> E_PROMO_UNCERTIFIED
//   - (Int|Rat, Float) -> E_PROMO_UNCERTIFIED (or E_TYPE_MISMATCH requiring explicit to_float)
func PromoteScalarBinary(a, b Type) (Type, *PromoError) {
	a = UnwrapRefined(a)
	b = UnwrapRefined(b)
	if IsNever(a) {
		return b, nil
	}
	if IsNever(b) {
		return a, nil
	}
	if a.Equal(b) {
		return a, nil
	}

	// RevAD tape variable absorbs exact Int/Rat/Float scalars transparently inside tape callbacks.
	if IsTapeVar(a) || IsTapeVar(b) {
		other := a
		if IsTapeVar(a) {
			other = b
		}
		if IsTapeVar(other) || other.Equal(TyInt) || other.Equal(TyRat) || other.Equal(TyFloat) {
			return TyTapeVar, nil
		}
		return nil, &PromoError{
			Code:    "E_TYPE_MISMATCH",
			Message: fmt.Sprintf("incompatible operand types %s and %s", a, b),
		}
	}

	// Complex promotion rules: NO silent Float <-> Complex[Rat|Interval] coercions!
	if IsComplex(a) || IsComplex(b) {
		return promoteComplexBinary(a, b)
	}

	// Tensor elementwise promotion rules.
	if IsTensor(a) || IsTensor(b) {
		return promoteTensorBinary(a, b)
	}

	pa, aok := a.(*PrimType)
	pb, bok := b.(*PrimType)
	if !aok || !bok {
		return nil, &PromoError{
			Code:    "E_TYPE_MISMATCH",
			Message: fmt.Sprintf("incompatible operand types %s and %s", a, b),
		}
	}

	// Symmetric normalization by ordering kind.
	ka, kb := pa.Kind, pb.Kind
	if ka > kb {
		ka, kb = kb, ka
	}

	switch {
	case ka == KindInt && kb == KindRat:
		return TyRat, nil
	case (ka == KindInt || ka == KindRat) && kb == KindInterval:
		return TyInterval, nil
	case ka == KindFloat && kb == KindInterval:
		return nil, &PromoError{
			Code:    "E_PROMO_UNCERTIFIED",
			Message: "cannot mix Interval and Float without explicit conversion",
			Hint:    "use interval_from_float(x) or interval_ulp(x) to lift Float to Interval, or lo(x)/hi(x)/midpoint(x) to extract Float",
		}
	case (ka == KindInt || ka == KindRat) && kb == KindFloat:
		return nil, &PromoError{
			Code:    "E_PROMO_UNCERTIFIED",
			Message: fmt.Sprintf("cannot silently coerce %s to Float", TypeKind(ka)),
			Hint:    "use explicit to_float(x) for lossy conversion to Float",
		}
	case ka == KindSym || kb == KindSym:
		// Sym absorbs exact numeric types and Qty[Int|Rat] in symbolic algebra (never Float).
		other := ka
		if other == KindSym {
			other = kb
		}
		if other == KindInt || other == KindRat {
			return TySym, nil
		}
		return nil, &PromoError{
			Code:    "E_TYPE_MISMATCH",
			Message: fmt.Sprintf("cannot mix Sym and %s", TypeKind(other)),
		}
	default:
		return nil, &PromoError{
			Code:    "E_TYPE_MISMATCH",
			Message: fmt.Sprintf("incompatible types %s and %s", a, b),
		}
	}
}

func promoteComplexBinary(a, b Type) (Type, *PromoError) {
	ae, aIsC := ComplexElem(a)
	be, bIsC := ComplexElem(b)
	if aIsC && bIsC {
		if ae == nil || be == nil {
			return TyComplex, nil
		}
		res, perr := PromoteScalarBinary(ae, be)
		if perr != nil {
			return nil, &PromoError{
				Code:    perr.Code,
				Message: fmt.Sprintf("cannot mix %s and %s without explicit conversion", a, b),
				Hint:    "use explicit complex_f64/complex_iv conversion",
			}
		}
		return &ComplexType{Elem: res}, nil
	}
	// Complex op Scalar
	cElem, scalar := ae, b
	if !aIsC {
		cElem, scalar = be, a
	}
	if cElem == nil {
		if IsNumeric(scalar) {
			return TyComplex, nil
		}
		return nil, &PromoError{
			Code:    "E_TYPE_MISMATCH",
			Message: fmt.Sprintf("incompatible operand types %s and %s", a, b),
		}
	}
	if scalar.Equal(TyFloat) && (cElem.Equal(TyRat) || cElem.Equal(TyInterval)) {
		return nil, &PromoError{
			Code:    "E_PROMO_UNCERTIFIED",
			Message: fmt.Sprintf("cannot mix Complex[%s] and Float without explicit conversion", cElem),
			Hint:    "use complex_f64(...) or explicit interval_from_float/rat_exact_ieee conversion",
		}
	}
	res, perr := PromoteScalarBinary(cElem, scalar)
	if perr != nil {
		return nil, perr
	}
	return &ComplexType{Elem: res}, nil
}

func promoteTensorBinary(a, b Type) (Type, *PromoError) {
	ta, aIsT := a.(*TensorType)
	tb, bIsT := b.(*TensorType)
	aPrimT := a.Equal(TyTensor)
	bPrimT := b.Equal(TyTensor)
	if (aIsT || aPrimT) && (bIsT || bPrimT) {
		if aPrimT || bPrimT {
			return TyTensor, nil
		}
		shape, ok := BroadcastShapes(ta.Shape, tb.Shape)
		if !ok {
			return nil, &PromoError{
				Code:    "E_SHAPE_MISMATCH",
				Message: fmt.Sprintf("cannot broadcast tensor shapes %v and %v", ta.Shape, tb.Shape),
			}
		}
		elem := ta.Elem
		if elem == nil {
			elem = tb.Elem
		} else if tb.Elem != nil && !elem.Equal(tb.Elem) {
			res, perr := PromoteScalarBinary(elem, tb.Elem)
			if perr != nil {
				return nil, perr
			}
			elem = res
		}
		return &TensorType{Elem: elem, Shape: shape, Dim: DimClone(ta.Dim)}, nil
	}
	// Tensor op Scalar
	var t *TensorType
	var sc Type
	if aIsT {
		t, sc = ta, b
	} else if bIsT {
		t, sc = tb, a
	} else {
		if IsNumeric(a) || IsNumeric(b) || IsComplex(a) || IsComplex(b) {
			return TyTensor, nil
		}
		return nil, &PromoError{
			Code:    "E_TYPE_MISMATCH",
			Message: fmt.Sprintf("incompatible operand types %s and %s", a, b),
		}
	}
	if !IsNumeric(sc) && !IsComplex(sc) && !IsTapeVar(sc) {
		return nil, &PromoError{
			Code:    "E_TYPE_MISMATCH",
			Message: fmt.Sprintf("incompatible operand types %s and %s", a, b),
		}
	}
	elem := t.Elem
	if elem == nil {
		elem = sc
	} else if elem.Equal(TyFloat) && (sc.Equal(TyInt) || sc.Equal(TyRat)) {
		// Allow explicit scalar multiplier on Float tensor (e.g., 2 * zeros([2,2])).
		elem = TyFloat
	} else if res, perr := PromoteScalarBinary(elem, sc); perr == nil {
		elem = res
	}
	return &TensorType{Elem: elem, Shape: CloneShape(t.Shape), Dim: DimClone(t.Dim)}, nil
}

// RefPathStep describes a structural navigation step from a compound RHS expression
// to the sub-expression that must satisfy a nested refinement obligation.
type RefPathStep struct {
	Kind  string // "tuple", "field", "list", "mapval", "some", "ok", "err"
	Index int
	Field string
}

// RefinedObligation pairs a required RefinedType with its structural path inside a compound value.
type RefinedObligation struct {
	Ref  *RefinedType
	Path []RefPathStep
}

// CheckAssignable verifies whether a value of type actual can be assigned/passed where expected is required.
// Returns (needsRefinementCheck, err).
// Strict rules:
//   - Never <: T
//   - Int <: Rat (lossless widening)
//   - Int | Rat <: Interval (lossless outward-rounded widening)
//   - Float -> Rat: REJECTED (E_TYPE_MISMATCH, explicit rat_exact_ieee)
//   - Float -> Interval: REJECTED (E_PROMO_UNCERTIFIED, explicit interval_from_float/interval_ulp)
//   - Interval -> Float: REJECTED (E_PROMO_UNCERTIFIED, explicit lo/hi/midpoint)
//   - Int | Rat -> Float: REJECTED (E_TYPE_MISMATCH, explicit to_float)
//   - TriBool -> Bool: REJECTED (E_INTERVAL_COERCE)
//   - {x: T | P} <: T (widening forgets P)
//   - T -> {x: T | P} (narrowing emits VC for P)
func CheckAssignable(expected, actual Type, s Subst) (needsVC *RefinedType, perr *PromoError) {
	obs, err := CheckAssignableAll(expected, actual, s)
	if err != nil {
		return nil, err
	}
	if len(obs) > 0 {
		return obs[0].Ref, nil
	}
	return nil, nil
}

// CheckAssignableAll verifies assignability and collects every refinement VC,
// including refinements nested inside Tuple, Record, List, Map, Option, Result,
// ADT, and Fn types.
func CheckAssignableAll(expected, actual Type, s Subst) ([]RefinedObligation, *PromoError) {
	return checkAssignableRec(expected, actual, s, nil)
}

func appendStep(path []RefPathStep, step RefPathStep) []RefPathStep {
	out := make([]RefPathStep, len(path)+1)
	copy(out, path)
	out[len(path)] = step
	return out
}

func checkAssignableRec(expected, actual Type, s Subst, path []RefPathStep) ([]RefinedObligation, *PromoError) {
	if expected == nil || actual == nil {
		return nil, nil
	}
	expected = s.Apply(expected)
	actual = s.Apply(actual)

	// Never is bottom.
	if IsNever(actual) {
		return nil, nil
	}

	// Type variable unification.
	if tv, ok := expected.(*TypeVar); ok {
		if tv.Equal(actual) {
			return nil, nil
		}
		if occurs(tv.ID, actual, s) {
			return nil, &PromoError{
				Code:    "E_TYPE_MISMATCH",
				Message: fmt.Sprintf("infinite recursive type involving %s", tv),
			}
		}
		if s != nil {
			s[tv.ID] = actual
		}
		return nil, nil
	}
	if tv, ok := actual.(*TypeVar); ok {
		if occurs(tv.ID, expected, s) {
			return nil, &PromoError{
				Code:    "E_TYPE_MISMATCH",
				Message: fmt.Sprintf("infinite recursive type involving %s", tv),
			}
		}
		if s != nil {
			s[tv.ID] = expected
		}
		return nil, nil
	}

	// Refinement widening: {x: T | P} <: T.
	actualBase := UnwrapRefined(actual)
	if refExp, ok := expected.(*RefinedType); ok {
		obs, err := checkAssignableRec(refExp.Base, actualBase, s, path)
		if err != nil {
			return nil, err
		}
		// If actual already carries the exact same refinement predicate and binder, no new VC needed.
		if refAct, ok := actual.(*RefinedType); ok && refAct.PredStr != "" && refAct.PredStr == refExp.PredStr && refAct.Binder == refExp.Binder {
			return obs, nil
		}
		return append(obs, RefinedObligation{Ref: refExp, Path: path}), nil
	}

	// TriBool never silently coerces to Bool.
	if IsBool(expected) && IsTriBool(actualBase) {
		return nil, &PromoError{
			Code:    "E_INTERVAL_COERCE",
			Message: "cannot silently coerce TriBool (interval comparison) to Bool",
			Hint:    "interval comparisons may overlap (UNKNOWN); match on TriBool or use lo(a)/hi(b) explicitly",
		}
	}

	// Exact equality.
	if expected.Equal(actualBase) {
		return nil, nil
	}

	// Quantity dimension checking.
	_, expIsQty := expected.(*QtyType)
	_, actIsQty := actualBase.(*QtyType)
	if expIsQty || actIsQty {
		expElem, expDim := UnwrapQty(expected)
		actElem, actDim := UnwrapQty(actualBase)
		if !DimEqual(expDim, actDim) {
			diff := DimDiff(expDim, actDim)
			return nil, &PromoError{
				Code:    "E_DIM_MISMATCH",
				Message: fmt.Sprintf("dimension mismatch: expected %s, got %s", DimString(expDim, nil), DimString(actDim, nil)),
				DimDiff: diff,
				Hint:    dimMismatchHint(diff),
			}
		}
		return checkAssignableRec(expElem, actElem, s, path)
	}

	// Strict primitive numeric conversions.
	if pe, ok := expected.(*PrimType); ok {
		if pa, ok := actualBase.(*PrimType); ok {
			switch {
			case pe.Kind == KindRat && pa.Kind == KindInt:
				return nil, nil
			case pe.Kind == KindInterval && (pa.Kind == KindInt || pa.Kind == KindRat):
				return nil, nil
			case pe.Kind == KindRat && pa.Kind == KindFloat:
				return nil, &PromoError{
					Code:    "E_TYPE_MISMATCH",
					Message: "cannot silently assign Float to Rat",
					Hint:    "use explicit rat_exact_ieee(x) to convert IEEE-754 Float to exact Rat",
				}
			case pe.Kind == KindInterval && pa.Kind == KindFloat:
				return nil, &PromoError{
					Code:    "E_PROMO_UNCERTIFIED",
					Message: "cannot silently assign Float to Interval",
					Hint:    "use explicit interval_from_float(x) or interval_ulp(x)",
				}
			case pe.Kind == KindFloat && pa.Kind == KindInterval:
				return nil, &PromoError{
					Code:    "E_PROMO_UNCERTIFIED",
					Message: "cannot silently assign Interval to Float",
					Hint:    "use explicit lo(x), hi(x), or midpoint(x)",
				}
			case pe.Kind == KindFloat && (pa.Kind == KindInt || pa.Kind == KindRat):
				return nil, &PromoError{
					Code:    "E_TYPE_MISMATCH",
					Message: fmt.Sprintf("cannot silently assign %s to Float", pa.Kind),
					Hint:    "use explicit to_float(x)",
				}
			case pe.Kind == KindSym && (pa.Kind == KindInt || pa.Kind == KindRat):
				return nil, nil
			case pe.Kind == KindInt && pa.Kind == KindRat:
				return nil, &PromoError{
					Code:    "E_TYPE_MISMATCH",
					Message: "cannot silently narrow Rat to Int",
					Hint:    "use explicit int(x), floor(x), or ceil(x)",
				}
			case pe.Kind == KindComplex && pa.Kind == KindFloat:
				return nil, &PromoError{
					Code:    "E_PROMO_UNCERTIFIED",
					Message: "cannot silently assign Float to Complex",
					Hint:    "use explicit complex_f64(x, 0.0)",
				}
			}
		}
		if pe.Kind == KindComplex {
			if _, ok := actualBase.(*ComplexType); ok {
				return nil, nil
			}
		}
		if pe.Kind == KindTensor {
			if _, ok := actualBase.(*TensorType); ok {
				return nil, nil
			}
		}
	}

	// Structural containers.
	switch et := expected.(type) {
	case *ListType:
		if at, ok := actualBase.(*ListType); ok {
			return checkAssignableRec(et.Elem, at.Elem, s, appendStep(path, RefPathStep{Kind: "list"}))
		}
	case *VecType:
		if at, ok := actualBase.(*VecType); ok && (et.Len < 0 || at.Len < 0 || et.Len == at.Len) {
			return checkAssignableRec(et.Elem, at.Elem, s, appendStep(path, RefPathStep{Kind: "list"}))
		}
	case *MatType:
		if at, ok := actualBase.(*MatType); ok && et.Rows == at.Rows && et.Cols == at.Cols {
			return checkAssignableRec(et.Elem, at.Elem, s, path)
		}
	case *ComplexType:
		if at, ok := actualBase.(*ComplexType); ok {
			if et.Elem == nil {
				return nil, nil
			}
			if at.Elem == nil {
				return nil, &PromoError{
					Code:    "E_PROMO_UNCERTIFIED",
					Message: fmt.Sprintf("cannot silently narrow unparameterized Complex to %s", et),
				}
			}
			// Strict exactness: NO silent Float <-> Complex[Rat|Interval] coercions.
			if et.Elem.Equal(at.Elem) {
				return nil, nil
			}
			if et.Elem.Equal(TyInterval) && at.Elem.Equal(TyRat) {
				return nil, nil
			}
			if et.Elem.Equal(TyRat) && at.Elem.Equal(TyInt) {
				return nil, nil
			}
			if (et.Elem.Equal(TyRat) || et.Elem.Equal(TyInterval)) && at.Elem.Equal(TyFloat) {
				return nil, &PromoError{
					Code:    "E_PROMO_UNCERTIFIED",
					Message: fmt.Sprintf("cannot silently coerce %s to %s", at, et),
					Hint:    "use explicit complex(...) or complex_iv(...) with exact/interval components",
				}
			}
			if et.Elem.Equal(TyFloat) && (at.Elem.Equal(TyRat) || at.Elem.Equal(TyInterval)) {
				return nil, &PromoError{
					Code:    "E_PROMO_UNCERTIFIED",
					Message: fmt.Sprintf("cannot silently coerce %s to %s", at, et),
					Hint:    "use explicit complex_f64(to_float(c_re(z)), to_float(c_im(z)))",
				}
			}
			return checkAssignableRec(et.Elem, at.Elem, s, path)
		}
		if p, ok := actualBase.(*PrimType); ok && p.Kind == KindComplex {
			if et.Elem == nil {
				return nil, nil
			}
			return nil, &PromoError{
				Code:    "E_PROMO_UNCERTIFIED",
				Message: fmt.Sprintf("cannot silently assign unparameterized Complex to %s", et),
			}
		}
		if p, ok := actualBase.(*PrimType); ok && p.Kind == KindFloat && (et.Elem != nil && (et.Elem.Equal(TyRat) || et.Elem.Equal(TyInterval))) {
			return nil, &PromoError{
				Code:    "E_PROMO_UNCERTIFIED",
				Message: fmt.Sprintf("cannot silently coerce Float to %s", et),
				Hint:    "use explicit complex_f64(...) or rat_exact_ieee/interval_from_float",
			}
		}
	case *TensorType:
		if at, ok := actualBase.(*TensorType); ok {
			if !ShapesCompatible(et.Shape, at.Shape) {
				return nil, &PromoError{
					Code:    "E_SHAPE_MISMATCH",
					Message: fmt.Sprintf("tensor shape mismatch: expected %v, got %v", et.Shape, at.Shape),
				}
			}
			if !DimEqual(et.Dim, at.Dim) {
				diff := DimDiff(et.Dim, at.Dim)
				return nil, &PromoError{
					Code:    "E_DIM_MISMATCH",
					Message: fmt.Sprintf("tensor dimension mismatch: expected %s, got %s", DimString(et.Dim, nil), DimString(at.Dim, nil)),
					DimDiff: diff,
					Hint:    dimMismatchHint(diff),
				}
			}
			if et.Elem != nil && at.Elem != nil {
				return checkAssignableRec(et.Elem, at.Elem, s, path)
			}
			return nil, nil
		}
		if p, ok := actualBase.(*PrimType); ok && p.Kind == KindTensor {
			return nil, nil
		}
	case *TupleType:
		if at, ok := actualBase.(*TupleType); ok && len(et.Elems) == len(at.Elems) {
			var all []RefinedObligation
			for i := range et.Elems {
				obs, err := checkAssignableRec(et.Elems[i], at.Elems[i], s, appendStep(path, RefPathStep{Kind: "tuple", Index: i}))
				if err != nil {
					return nil, err
				}
				all = append(all, obs...)
			}
			return all, nil
		}
	case *MapType:
		if at, ok := actualBase.(*MapType); ok {
			var all []RefinedObligation
			kobs, err := checkAssignableRec(et.Key, at.Key, s, appendStep(path, RefPathStep{Kind: "mapkey"}))
			if err != nil {
				return nil, err
			}
			all = append(all, kobs...)
			vobs, err := checkAssignableRec(et.Val, at.Val, s, appendStep(path, RefPathStep{Kind: "mapval"}))
			if err != nil {
				return nil, err
			}
			all = append(all, vobs...)
			return all, nil
		}
	case *OptionType:
		if at, ok := actualBase.(*OptionType); ok {
			return checkAssignableRec(et.Elem, at.Elem, s, appendStep(path, RefPathStep{Kind: "some"}))
		}
		if at, ok := actualBase.(*ADTType); ok && at.Name == "Option" && len(at.TypeArgs) == 1 {
			return checkAssignableRec(et.Elem, at.TypeArgs[0], s, appendStep(path, RefPathStep{Kind: "some"}))
		}
	case *ResultType:
		if at, ok := actualBase.(*ResultType); ok {
			var all []RefinedObligation
			okObs, err := checkAssignableRec(et.Ok, at.Ok, s, appendStep(path, RefPathStep{Kind: "ok"}))
			if err != nil {
				return nil, err
			}
			all = append(all, okObs...)
			errObs, err := checkAssignableRec(et.Err, at.Err, s, appendStep(path, RefPathStep{Kind: "err"}))
			if err != nil {
				return nil, err
			}
			all = append(all, errObs...)
			return all, nil
		}
		if at, ok := actualBase.(*ADTType); ok && at.Name == "Result" && len(at.TypeArgs) == 2 {
			var all []RefinedObligation
			okObs, err := checkAssignableRec(et.Ok, at.TypeArgs[0], s, appendStep(path, RefPathStep{Kind: "ok"}))
			if err != nil {
				return nil, err
			}
			all = append(all, okObs...)
			errObs, err := checkAssignableRec(et.Err, at.TypeArgs[1], s, appendStep(path, RefPathStep{Kind: "err"}))
			if err != nil {
				return nil, err
			}
			all = append(all, errObs...)
			return all, nil
		}
	case *RecordType:
		if at, ok := actualBase.(*RecordType); ok {
			var all []RefinedObligation
			for _, ef := range et.Fields {
				af, found := at.Field(ef.Name)
				if !found {
					if at.Open {
						continue
					}
					return nil, &PromoError{
						Code:    "E_TYPE_MISMATCH",
						Message: fmt.Sprintf("missing record field %q (expected %s, got %s)", ef.Name, expected, actualBase),
					}
				}
				obs, err := checkAssignableRec(ef.Type, af, s, appendStep(path, RefPathStep{Kind: "field", Field: ef.Name}))
				if err != nil {
					return nil, err
				}
				all = append(all, obs...)
			}
			if !et.Open && !at.Open && len(et.Fields) != len(at.Fields) {
				return nil, &PromoError{
					Code:    "E_TYPE_MISMATCH",
					Message: fmt.Sprintf("record field mismatch: expected %s, got %s", expected, actualBase),
				}
			}
			return all, nil
		}
	case *FnType:
		if at, ok := actualBase.(*FnType); ok {
			if len(et.Params) != len(at.Params) {
				return nil, &PromoError{
					Code:    "E_ARITY",
					Message: fmt.Sprintf("function arity mismatch: expected %d params, got %d", len(et.Params), len(at.Params)),
				}
			}
			var all []RefinedObligation
			for i := range et.Params {
				obs, err := checkAssignableRec(at.Params[i], et.Params[i], s, appendStep(path, RefPathStep{Kind: "fnparam", Index: i}))
				if err != nil {
					return nil, err
				}
				all = append(all, obs...)
			}
			robs, err := checkAssignableRec(et.Ret, at.Ret, s, appendStep(path, RefPathStep{Kind: "fnret"}))
			if err != nil {
				return nil, err
			}
			all = append(all, robs...)
			return all, nil
		}
	case *ADTType:
		if at, ok := actualBase.(*ADTType); ok && et.Name == at.Name && len(et.TypeArgs) == len(at.TypeArgs) {
			var all []RefinedObligation
			for i := range et.TypeArgs {
				obs, err := checkAssignableRec(et.TypeArgs[i], at.TypeArgs[i], s, appendStep(path, RefPathStep{Kind: "adtarg", Index: i}))
				if err != nil {
					return nil, err
				}
				all = append(all, obs...)
			}
			return all, nil
		}
		if et.Name == "Option" && len(et.TypeArgs) == 1 {
			if at, ok := actualBase.(*OptionType); ok {
				return checkAssignableRec(et.TypeArgs[0], at.Elem, s, appendStep(path, RefPathStep{Kind: "some"}))
			}
		}
		if et.Name == "Result" && len(et.TypeArgs) == 2 {
			if at, ok := actualBase.(*ResultType); ok {
				var all []RefinedObligation
				okObs, err := checkAssignableRec(et.TypeArgs[0], at.Ok, s, appendStep(path, RefPathStep{Kind: "ok"}))
				if err != nil {
					return nil, err
				}
				all = append(all, okObs...)
				errObs, err := checkAssignableRec(et.TypeArgs[1], at.Err, s, appendStep(path, RefPathStep{Kind: "err"}))
				if err != nil {
					return nil, err
				}
				all = append(all, errObs...)
				return all, nil
			}
		}
	case *DualType:
		if at, ok := actualBase.(*DualType); ok {
			if !DimEqual(et.Dim, at.Dim) {
				return nil, &PromoError{
					Code:    "E_DIM_MISMATCH",
					Message: fmt.Sprintf("dual value dimension mismatch: expected %s, got %s", DimString(et.Dim, nil), DimString(at.Dim, nil)),
					DimDiff: DimDiff(et.Dim, at.Dim),
				}
			}
			if !DimEqual(et.Seed, at.Seed) {
				return nil, &PromoError{
					Code:    "E_DIM_MISMATCH",
					Message: fmt.Sprintf("dual seed dimension mismatch: expected %s, got %s", DimString(et.Seed, nil), DimString(at.Seed, nil)),
					DimDiff: DimDiff(et.Seed, at.Seed),
				}
			}
			return checkAssignableRec(et.Elem, at.Elem, s, path)
		}
	}

	return nil, &PromoError{
		Code:    "E_TYPE_MISMATCH",
		Message: fmt.Sprintf("expected %s, got %s", expected, actualBase),
	}
}

// TypeInfo captures static type, dimension, and symbol info recorded for eval/REPL.
type TypeInfo struct {
	Type Type
	Dim  dim.Vec
}

// Helpers for sorting map keys deterministically.
func sortedMapKeys[V any](m map[string]V) []string {
	keys := make([]string, 0, len(m))
	for k := range m {
		keys = append(keys, k)
	}
	sort.Strings(keys)
	return keys
}

func ratFromInt64(n int64) *big.Rat { return big.NewRat(n, 1) }
func ratClone(r *big.Rat) *big.Rat {
	if r == nil {
		return nil
	}
	return new(big.Rat).Set(r)
}
func ratIsZero(r *big.Rat) bool { return r == nil || r.Sign() == 0 }
