package value

import (
	"fmt"
	"math"
	"math/big"
	"sort"
	"strconv"
	"strings"

	"noether/internal/ast"
	"noether/internal/diag"
	"noether/internal/dim"
	"noether/internal/kernel"
	"noether/internal/num"
	"noether/internal/sym"
	"noether/internal/tensor"
)

func (k Kind) String() string {
	switch k {
	case KindUnit:
		return "Unit"
	case KindBool:
		return "Bool"
	case KindInt:
		return "Int"
	case KindRat:
		return "Rat"
	case KindFloat:
		return "Float"
	case KindInterval:
		return "Interval"
	case KindQty:
		return "Qty"
	case KindDual:
		return "Dual"
	case KindSym:
		return "Sym"
	case KindString:
		return "String"
	case KindList:
		return "List"
	case KindTuple:
		return "Tuple"
	case KindMap:
		return "Map"
	case KindRecord:
		return "Record"
	case KindADT:
		return "ADT"
	case KindFn:
		return "Fn"
	case KindBuiltin:
		return "Builtin"
	case KindCert:
		return "Cert"
	case KindStatus:
		return "ProofStatus"
	case KindComplex:
		return "Complex"
	case KindTensor:
		return "Tensor"
	case KindTapeVar:
		return "TapeVar"
	default:
		return fmt.Sprintf("Kind(%d)", int(k))
	}
}

// Exhaustive panics on unhandled sealed sum-type variants.
func Exhaustive(v any) {
	panic(fmt.Sprintf("internal error: unhandled value variant %T", v))
}

// UnitVal represents the unit value `()`.
type UnitVal struct{}

func (UnitVal) Kind() Kind     { return KindUnit }
func (UnitVal) String() string { return "()" }
func (UnitVal) isValue()       {}

// BoolVal represents a boolean value.
type BoolVal struct{ V bool }

func (BoolVal) Kind() Kind { return KindBool }
func (b BoolVal) String() string {
	if b.V {
		return "true"
	}
	return "false"
}
func (BoolVal) isValue() {}

// IntVal represents an arbitrary-precision exact integer.
type IntVal struct{ V *num.Int }

func (IntVal) Kind() Kind { return KindInt }
func (i IntVal) String() string {
	if i.V == nil || i.V.V == nil {
		return "0"
	}
	return i.V.String()
}
func (IntVal) isValue() {}

// RatVal represents an exact canonical rational number.
type RatVal struct{ V *num.Rat }

func (RatVal) Kind() Kind { return KindRat }
func (r RatVal) String() string {
	if r.V == nil || r.V.V == nil {
		return "0"
	}
	return r.V.String()
}
func (RatVal) isValue() {}

// FloatVal represents an explicit IEEE-754 float64 value.
type FloatVal struct{ V float64 }

func (FloatVal) Kind() Kind { return KindFloat }
func (f FloatVal) String() string {
	if math.IsNaN(f.V) {
		return "NaN"
	}
	if math.IsInf(f.V, 1) {
		return "Inf"
	}
	if math.IsInf(f.V, -1) {
		return "-Inf"
	}
	s := strconv.FormatFloat(f.V, 'g', -1, 64)
	return s
}
func (FloatVal) isValue() {}

// IntervalVal represents a sound outward-rounded real enclosure.
type IntervalVal struct{ V *num.Interval }

func (IntervalVal) Kind() Kind { return KindInterval }
func (iv IntervalVal) String() string {
	if iv.V == nil || iv.V.Lo == nil || iv.V.Hi == nil {
		return "[0, 0]"
	}
	return fmt.Sprintf("[%s, %s]", iv.V.Lo.Text('g', 17), iv.V.Hi.Text('g', 17))
}
func (IntervalVal) isValue() {}

// QtyVal represents a scalar quantity carrying an exact rational-exponent dimension vector.
// Mag is stored in SI base units; Unit/DisplayScale/DisplayFactor control display formatting only.
type QtyVal struct {
	Mag           Value
	Dim           dim.Vec
	Unit          string
	DisplayScale  *big.Rat
	DisplayFactor dim.ConstTag
}

func (QtyVal) Kind() Kind { return KindQty }
func (q QtyVal) String() string {
	mag := "0"
	if q.Mag != nil {
		shown := q.Mag
		if q.DisplayFactor == dim.ConstPi && q.DisplayScale != nil {
			sf, _ := q.DisplayScale.Float64()
			switch m := q.Mag.(type) {
			case FloatVal:
				shown = FloatVal{V: m.V / (sf * math.Pi)}
			case IntervalVal:
				div := num.NewIntervalFromBigRat(q.DisplayScale, 128).Mul(num.IVConstPi(128))
				if r, err := m.V.Div(div); err == nil {
					shown = IntervalVal{V: r}
				}
			}
		} else if q.DisplayScale != nil && q.DisplayScale.Sign() != 0 && q.DisplayScale.Cmp(big.NewRat(1, 1)) != 0 {
			inv := new(big.Rat).Inv(q.DisplayScale)
			switch m := q.Mag.(type) {
			case IntVal:
				shown = RatVal{V: m.V.Rat().Mul(num.NewRatFromBig(inv))}
			case RatVal:
				shown = RatVal{V: m.V.Mul(num.NewRatFromBig(inv))}
			case FloatVal:
				sf, _ := inv.Float64()
				shown = FloatVal{V: m.V * sf}
			case IntervalVal:
				sc := num.NewIntervalFromBigRat(inv, m.V.Prec)
				shown = IntervalVal{V: m.V.Mul(sc)}
			}
		}
		mag = shown.String()
	}
	if q.Unit != "" {
		return fmt.Sprintf("%s [%s]", mag, q.Unit)
	}
	ds := q.Dim.String()
	if ds == "1" || ds == "" {
		return mag
	}
	return fmt.Sprintf("%s [%s]", mag, ds)
}
func (QtyVal) isValue() {}

// DualVal represents a forward-mode unit-preserving dual number.
type DualVal struct {
	Val     Value
	Deriv   Value
	DimVal  dim.Vec
	DimSeed dim.Vec
}

func (DualVal) Kind() Kind { return KindDual }
func (d DualVal) String() string {
	vs, ds := "0", "0"
	if d.Val != nil {
		vs = d.Val.String()
	}
	if d.Deriv != nil {
		ds = d.Deriv.String()
	}
	return fmt.Sprintf("Dual(%s, %s)", vs, ds)
}
func (DualVal) isValue() {}

// SymVal represents a canonical symbolic expression with optional variable dimensions.
type SymVal struct {
	Expr   sym.Expr
	DimEnv map[string]dim.Vec
}

func (SymVal) Kind() Kind { return KindSym }
func (s SymVal) String() string {
	if s.Expr == nil {
		return "0"
	}
	return s.Expr.String()
}
func (SymVal) isValue() {}

// StringVal represents an immutable UTF-8 string.
type StringVal struct{ V string }

func (StringVal) Kind() Kind       { return KindString }
func (s StringVal) String() string { return strconv.Quote(s.V) }
func (StringVal) isValue()         {}

// ListVal represents an ordered homogeneous/runtime list of values.
type ListVal struct{ Items []Value }

func (ListVal) Kind() Kind { return KindList }
func (l ListVal) String() string {
	parts := make([]string, len(l.Items))
	for i, it := range l.Items {
		parts[i] = FormatRepr(it)
	}
	return "[" + strings.Join(parts, ", ") + "]"
}
func (ListVal) isValue() {}

// TupleVal represents a fixed-arity tuple of values.
type TupleVal struct{ Items []Value }

func (TupleVal) Kind() Kind { return KindTuple }
func (t TupleVal) String() string {
	parts := make([]string, len(t.Items))
	for i, it := range t.Items {
		parts[i] = FormatRepr(it)
	}
	if len(parts) == 1 {
		return "(" + parts[0] + ",)"
	}
	return "(" + strings.Join(parts, ", ") + ")"
}
func (TupleVal) isValue() {}

// MapVal represents a persistent-style map with deterministic key ordering.
// Keys can be String, Int, Rat, Bool, Unit, or ProofStatus (never Float, Interval, Sym, Fn).
type MapVal struct {
	Entries map[string]Value
	Keys    map[string]Value
	Order   []string
}

func NewMapVal() *MapVal {
	return &MapVal{
		Entries: make(map[string]Value),
		Keys:    make(map[string]Value),
	}
}

func (m *MapVal) SetEntry(k, v Value) error {
	ck, err := MapKey(k)
	if err != nil {
		return err
	}
	if _, exists := m.Entries[ck]; !exists {
		m.Order = append(m.Order, ck)
	}
	m.Keys[ck] = k
	m.Entries[ck] = v
	return nil
}

func (m *MapVal) SetString(k string, v Value) {
	ck := "s:" + k
	if _, exists := m.Entries[ck]; !exists {
		m.Order = append(m.Order, ck)
	}
	m.Keys[ck] = StringVal{V: k}
	m.Entries[ck] = v
}

func (m *MapVal) GetEntry(k Value) (Value, bool, error) {
	ck, err := MapKey(k)
	if err != nil {
		return nil, false, err
	}
	v, ok := m.Entries[ck]
	return v, ok, nil
}

func (m *MapVal) GetString(k string) (Value, bool) {
	v, ok := m.Entries["s:"+k]
	return v, ok
}

func (m *MapVal) Clone() *MapVal {
	out := &MapVal{
		Entries: make(map[string]Value, len(m.Entries)),
		Keys:    make(map[string]Value, len(m.Keys)),
		Order:   make([]string, len(m.Order)),
	}
	copy(out.Order, m.Order)
	for k, v := range m.Entries {
		out.Entries[k] = v
	}
	for k, v := range m.Keys {
		out.Keys[k] = v
	}
	return out
}

func (m *MapVal) Len() int {
	if m == nil {
		return 0
	}
	return len(m.Order)
}

func (*MapVal) Kind() Kind { return KindMap }
func (m *MapVal) String() string {
	if m == nil || len(m.Order) == 0 {
		return "#{}"
	}
	parts := make([]string, 0, len(m.Order))
	for _, ck := range m.Order {
		k := m.Keys[ck]
		v := m.Entries[ck]
		parts = append(parts, fmt.Sprintf("%s: %s", FormatRepr(k), FormatRepr(v)))
	}
	return "#{ " + strings.Join(parts, ", ") + " }"
}
func (*MapVal) isValue() {}

// RecordVal represents a named or anonymous record value.
type RecordVal struct {
	TypeName string
	Fields   map[string]Value
	Order    []string
}

func NewRecordVal(typeName string, fields map[string]Value, order []string) *RecordVal {
	if fields == nil {
		fields = make(map[string]Value)
	}
	ord := make([]string, 0, len(fields))
	if len(order) > 0 {
		seen := make(map[string]bool, len(order))
		for _, k := range order {
			if _, ok := fields[k]; ok && !seen[k] {
				ord = append(ord, k)
				seen[k] = true
			}
		}
		for k := range fields {
			if !seen[k] {
				ord = append(ord, k)
			}
		}
	} else {
		for k := range fields {
			ord = append(ord, k)
		}
		sort.Strings(ord)
	}
	return &RecordVal{TypeName: typeName, Fields: fields, Order: ord}
}

func (r *RecordVal) Get(name string) (Value, bool) {
	if r == nil {
		return nil, false
	}
	v, ok := r.Fields[name]
	return v, ok
}

func (*RecordVal) Kind() Kind { return KindRecord }
func (r *RecordVal) String() string {
	if r == nil {
		return "{}"
	}
	parts := make([]string, 0, len(r.Order))
	for _, k := range r.Order {
		parts = append(parts, fmt.Sprintf("%s: %s", k, FormatRepr(r.Fields[k])))
	}
	if r.TypeName != "" {
		return fmt.Sprintf("%s { %s }", r.TypeName, strings.Join(parts, ", "))
	}
	return "{ " + strings.Join(parts, ", ") + " }"
}
func (*RecordVal) isValue() {}

// ADTVal represents an algebraic data type variant instance.
type ADTVal struct {
	TypeName   string
	Variant    string
	Fields     []Value
	FieldNames []string
	Named      map[string]Value
}

func (*ADTVal) Kind() Kind { return KindADT }
func (a *ADTVal) String() string {
	if a == nil {
		return ""
	}
	if len(a.Named) > 0 {
		keys := a.FieldNames
		if len(keys) == 0 {
			keys = make([]string, 0, len(a.Named))
			for k := range a.Named {
				keys = append(keys, k)
			}
			sort.Strings(keys)
		}
		parts := make([]string, len(keys))
		for i, k := range keys {
			parts[i] = fmt.Sprintf("%s: %s", k, FormatRepr(a.Named[k]))
		}
		return fmt.Sprintf("%s { %s }", a.Variant, strings.Join(parts, ", "))
	}
	if len(a.Fields) == 0 {
		return a.Variant
	}
	parts := make([]string, len(a.Fields))
	for i, f := range a.Fields {
		parts[i] = FormatRepr(f)
	}
	return fmt.Sprintf("%s(%s)", a.Variant, strings.Join(parts, ", "))
}
func (*ADTVal) isValue() {}

// FnVal represents a user-defined function or closure.
type FnVal struct {
	Name      string
	Params    []string
	BlockBody *ast.Block
	ExprBody  ast.Expr
	Decl      ast.Node
	Closure   *Env
	IsLambda  bool
	Span      diag.Span
}

func (*FnVal) Kind() Kind { return KindFn }
func (f *FnVal) String() string {
	if f == nil || f.Name == "" {
		return "<fn>"
	}
	return fmt.Sprintf("<fn %s>", f.Name)
}
func (*FnVal) isValue() {}

// BuiltinFunc is the signature for built-in Go-implemented functions.
type BuiltinFunc func(ctx *CallContext, args []Value) (Value, error)

// BuiltinVal wraps a native builtin function.
type BuiltinVal struct {
	Name string
	Fn   BuiltinFunc
}

func (*BuiltinVal) Kind() Kind { return KindBuiltin }
func (b *BuiltinVal) String() string {
	if b == nil {
		return "<builtin>"
	}
	return fmt.Sprintf("<builtin %s>", b.Name)
}
func (*BuiltinVal) isValue() {}

// CertVal wraps a kernel-verifiable proof obligation and/or full certificate.
type CertVal struct {
	Obl  *kernel.Obligation
	Cert *kernel.Cert
}

func (*CertVal) Kind() Kind { return KindCert }
func (c *CertVal) String() string {
	if c == nil {
		return "<cert>"
	}
	if c.Obl != nil {
		return fmt.Sprintf("<cert %s:%s:%s>", c.Obl.Rule, c.Obl.Status, c.Obl.ID)
	}
	if c.Cert != nil {
		return fmt.Sprintf("<cert %s:%s (%d obligations)>", c.Cert.Schema, c.Cert.OverallStatus, len(c.Cert.Obligations))
	}
	return "<cert>"
}
func (*CertVal) isValue() {}

// StatusVal wraps an epistemic ProofStatus literal.
type StatusVal struct{ V kernel.Status }

func (StatusVal) Kind() Kind       { return KindStatus }
func (s StatusVal) String() string { return string(s.V) }
func (StatusVal) isValue()         {}

// ComplexMode tags which representation a ComplexVal holds.
// Modes never silently coerce into one another.
type ComplexMode uint8

const (
	ComplexModeRat ComplexMode = iota
	ComplexModeIV
	ComplexModeFloat
)

func (m ComplexMode) String() string {
	switch m {
	case ComplexModeRat:
		return "rat"
	case ComplexModeIV:
		return "iv"
	case ComplexModeFloat:
		return "float"
	default:
		return fmt.Sprintf("ComplexMode(%d)", int(m))
	}
}

// ComplexVal represents a tagged complex number wrapping exact *num.ComplexRat,
// certified *num.ComplexIV, or IEEE-754 num.ComplexFloat with zero silent coercions.
type ComplexVal struct {
	Mode ComplexMode
	Rat  *num.ComplexRat
	IV   *num.ComplexIV
	Flt  num.ComplexFloat
}

func (ComplexVal) Kind() Kind { return KindComplex }
func (c ComplexVal) String() string {
	switch c.Mode {
	case ComplexModeRat:
		if c.Rat == nil {
			return "0"
		}
		return c.Rat.String()
	case ComplexModeIV:
		if c.IV == nil {
			return "[0, 0]+[0, 0]i"
		}
		return c.IV.String()
	case ComplexModeFloat:
		return c.Flt.String()
	default:
		return "<invalid complex>"
	}
}
func (ComplexVal) isValue() {}

// Equal compares two ComplexVals without silent coercions, returning num.TriBool.
// For ComplexModeIV it returns TriTrue/TriFalse/TriUnknown with nil error.
// Mixing modes returns an explicit diagnostic error (E_PROMO_UNCERTIFIED or E_INTERVAL_COERCE).
func (c ComplexVal) Equal(other ComplexVal) (num.TriBool, error) {
	if c.Mode != other.Mode {
		if c.Mode == ComplexModeFloat || other.Mode == ComplexModeFloat {
			return num.TriUnknown, promoError(fmt.Sprintf("cannot compare Complex(%s) and Complex(%s); convert explicitly", c.Mode, other.Mode))
		}
		if c.Mode == ComplexModeIV || other.Mode == ComplexModeIV {
			return num.TriUnknown, intervalCoerceError()
		}
		return num.TriUnknown, promoError(fmt.Sprintf("cannot compare Complex(%s) and Complex(%s)", c.Mode, other.Mode))
	}
	switch c.Mode {
	case ComplexModeRat:
		if normComplexRat(c.Rat).Equal(normComplexRat(other.Rat)) {
			return num.TriTrue, nil
		}
		return num.TriFalse, nil
	case ComplexModeIV:
		return normComplexIV(c.IV).CmpEq(normComplexIV(other.IV)), nil
	case ComplexModeFloat:
		if c.Flt.Equal(other.Flt) {
			return num.TriTrue, nil
		}
		return num.TriFalse, nil
	default:
		return num.TriUnknown, promoError(fmt.Sprintf("invalid complex mode %d", int(c.Mode)))
	}
}

// TensorVal wraps a dimension-aware flat row-major N-D tensor.
type TensorVal struct {
	T *tensor.Tensor
}

func (TensorVal) Kind() Kind { return KindTensor }
func (t TensorVal) String() string {
	if t.T == nil {
		return "Tensor(nil)"
	}
	const maxShown = 16
	shapeParts := make([]string, len(t.T.Shape))
	for i, s := range t.T.Shape {
		shapeParts[i] = strconv.Itoa(s)
	}
	shapeStr := "[" + strings.Join(shapeParts, ", ") + "]"
	numel := t.T.Numel()
	n := numel
	if n > maxShown {
		n = maxShown
	}
	elems := make([]string, 0, n+1)
	if len(t.T.Shape) == 0 {
		if v, err := t.T.At(); err == nil {
			elems = append(elems, FloatVal{V: v}.String())
		}
	} else if n > 0 {
		coords := make([]int, len(t.T.Shape))
		for i := 0; i < n; i++ {
			if v, err := t.T.At(coords...); err == nil {
				elems = append(elems, FloatVal{V: v}.String())
			}
			for ax := len(coords) - 1; ax >= 0; ax-- {
				coords[ax]++
				if coords[ax] < t.T.Shape[ax] {
					break
				}
				coords[ax] = 0
			}
		}
	}
	if numel > maxShown {
		elems = append(elems, fmt.Sprintf("... (+%d)", numel-maxShown))
	}
	ds := t.T.Dim.String()
	if len(t.T.Dims) == 0 && ds != "" && ds != "1" {
		return fmt.Sprintf("Tensor(shape=%s, dim=%s, data=[%s])", shapeStr, ds, strings.Join(elems, ", "))
	}
	return fmt.Sprintf("Tensor(shape=%s, data=[%s])", shapeStr, strings.Join(elems, ", "))
}
func (TensorVal) isValue() {}

// TapeVarVal represents an active reverse-mode AD tape variable.
// Tape holds an opaque *revad.Tape pointer typed as any so value does not import revad.
type TapeVarVal struct {
	TapeID int64
	VarID  int
	Val    float64
	Dim    dim.Vec
	Tape   any
}

func (TapeVarVal) Kind() Kind { return KindTapeVar }
func (v TapeVarVal) String() string {
	s := strconv.FormatFloat(v.Val, 'g', -1, 64)
	ds := v.Dim.String()
	if ds != "" && ds != "1" {
		return fmt.Sprintf("TapeVar(#%d=%s [%s])", v.VarID, s, ds)
	}
	return fmt.Sprintf("TapeVar(#%d=%s)", v.VarID, s)
}
func (TapeVarVal) isValue() {}

// --- Convenience constructors ---

func Unit() Value                                 { return UnitVal{} }
func Bool(b bool) Value                           { return BoolVal{V: b} }
func Int(n *num.Int) Value                        { return IntVal{V: n} }
func Int64(n int64) Value                         { return IntVal{V: num.NewInt(n)} }
func IntBig(n *big.Int) Value                     { return IntVal{V: &num.Int{V: new(big.Int).Set(n)}} }
func Rat(r *num.Rat) Value                        { return RatVal{V: r} }
func RatBig(r *big.Rat) Value                     { return RatVal{V: &num.Rat{V: new(big.Rat).Set(r)}} }
func Rat64(p, q int64) Value                      { return RatVal{V: num.NewRat(p, q)} }
func Float(f float64) Value                       { return FloatVal{V: f} }
func Interval(iv *num.Interval) Value             { return IntervalVal{V: iv} }
func ComplexRat(z *num.ComplexRat) Value          { return ComplexVal{Mode: ComplexModeRat, Rat: normComplexRat(z)} }
func ComplexIV(z *num.ComplexIV) Value            { return ComplexVal{Mode: ComplexModeIV, IV: normComplexIV(z)} }
func ComplexFloat(z num.ComplexFloat) Value       { return ComplexVal{Mode: ComplexModeFloat, Flt: z} }
func ComplexFloat64(re, im float64) Value         { return ComplexVal{Mode: ComplexModeFloat, Flt: num.NewComplexFloat(re, im)} }
func Tensor(t *tensor.Tensor) Value               { return TensorVal{T: t} }
func TapeVar(tapeID int64, varID int, val float64, d dim.Vec, tape any) Value {
	return TapeVarVal{TapeID: tapeID, VarID: varID, Val: val, Dim: d, Tape: tape}
}
func Qty(mag Value, d dim.Vec, unit string) Value { return QtyVal{Mag: mag, Dim: d, Unit: unit} }
func String(s string) Value                       { return StringVal{V: s} }
func List(items []Value) Value                    { return ListVal{Items: items} }
func Tuple(items []Value) Value                   { return TupleVal{Items: items} }
func Status(s kernel.Status) Value                { return StatusVal{V: s} }
func CertObl(o *kernel.Obligation) Value          { return &CertVal{Obl: o} }
func CertDoc(c *kernel.Cert) Value                { return &CertVal{Cert: c} }

// FormatDisplay formats a value for print/println/str (unquoting top-level strings).
func FormatDisplay(v Value) string {
	if v == nil {
		return "()"
	}
	if s, ok := v.(StringVal); ok {
		return s.V
	}
	return v.String()
}

// FormatRepr formats a value with quotes around strings (for containers/REPL).
func FormatRepr(v Value) string {
	if v == nil {
		return "()"
	}
	return v.String()
}

// MapKey returns the canonical hash key for allowed Map key types.
// Disallows Float, Interval, Sym, Fn, Builtin, Cert, Dual, and mutable/compound types.
func MapKey(k Value) (string, error) {
	switch kv := k.(type) {
	case StringVal:
		return "s:" + kv.V, nil
	case BoolVal:
		if kv.V {
			return "b:1", nil
		}
		return "b:0", nil
	case IntVal:
		return "i:" + kv.String(), nil
	case RatVal:
		if kv.V != nil && kv.V.V != nil {
			if kv.V.V.IsInt() {
				return "i:" + kv.V.V.Num().String(), nil
			}
			return "r:" + kv.V.V.RatString(), nil
		}
		return "i:0", nil
	case StatusVal:
		return "p:" + string(kv.V), nil
	case UnitVal:
		return "u:", nil
	default:
		return "", &diag.RuntimeError{
			Diag: diag.Diagnostic{
				Code:     "E_TYPE_MISMATCH",
				Severity: "error",
				Message:  fmt.Sprintf("type %s cannot be used as a Map key", k.Kind()),
			},
		}
	}
}

// Equal performs exact value equality with zero silent Float/Interval coercions.
// Mixed Int/Rat compares exactly; mixing Float with Int/Rat/Interval returns an error.
func Equal(a, b Value) (bool, error) {
	if a == nil && b == nil {
		return true, nil
	}
	if a == nil || b == nil {
		return false, nil
	}
	switch x := a.(type) {
	case UnitVal:
		_, ok := b.(UnitVal)
		return ok, nil
	case BoolVal:
		y, ok := b.(BoolVal)
		return ok && x.V == y.V, nil
	case StringVal:
		y, ok := b.(StringVal)
		return ok && x.V == y.V, nil
	case StatusVal:
		y, ok := b.(StatusVal)
		return ok && x.V == y.V, nil
	case IntVal:
		switch y := b.(type) {
		case IntVal:
			return bigIntOf(x.V).Cmp(bigIntOf(y.V)) == 0, nil
		case RatVal:
			return bigRatFromInt(x.V).Cmp(bigRatOf(y.V)) == 0, nil
		case FloatVal:
			return false, promoError("cannot compare Int and Float with ==; use to_float(x)")
		case IntervalVal:
			return false, intervalCoerceError()
		default:
			return false, nil
		}
	case RatVal:
		switch y := b.(type) {
		case IntVal:
			return bigRatOf(x.V).Cmp(bigRatFromInt(y.V)) == 0, nil
		case RatVal:
			return bigRatOf(x.V).Cmp(bigRatOf(y.V)) == 0, nil
		case FloatVal:
			return false, promoError("cannot compare Rat and Float with ==; use to_float(x)")
		case IntervalVal:
			return false, intervalCoerceError()
		default:
			return false, nil
		}
	case FloatVal:
		switch y := b.(type) {
		case FloatVal:
			return x.V == y.V, nil
		case IntVal, RatVal, IntervalVal:
			return false, promoError("cannot compare Float with exact/interval value; convert explicitly")
		default:
			return false, nil
		}
	case IntervalVal:
		return false, intervalCoerceError()
	case QtyVal:
		y, ok := b.(QtyVal)
		if !ok {
			return false, nil
		}
		if !x.Dim.Equal(y.Dim) {
			return false, &diag.RuntimeError{
				Diag: diag.Diagnostic{
					Code:     "E_DIM_MISMATCH",
					Severity: "error",
					Message:  fmt.Sprintf("cannot compare quantities of dimension %s and %s", x.Dim, y.Dim),
					DimDiff:  x.Dim.Diff(y.Dim),
				},
			}
		}
		return Equal(x.Mag, y.Mag)
	case SymVal:
		y, ok := b.(SymVal)
		if !ok {
			return false, nil
		}
		if x.Expr == nil || y.Expr == nil {
			return x.Expr == y.Expr, nil
		}
		return x.Expr.String() == y.Expr.String(), nil
	case ListVal:
		y, ok := b.(ListVal)
		if !ok || len(x.Items) != len(y.Items) {
			return false, nil
		}
		for i := range x.Items {
			eq, err := Equal(x.Items[i], y.Items[i])
			if err != nil || !eq {
				return false, err
			}
		}
		return true, nil
	case TupleVal:
		y, ok := b.(TupleVal)
		if !ok || len(x.Items) != len(y.Items) {
			return false, nil
		}
		for i := range x.Items {
			eq, err := Equal(x.Items[i], y.Items[i])
			if err != nil || !eq {
				return false, err
			}
		}
		return true, nil
	case *MapVal:
		y, ok := b.(*MapVal)
		if !ok || x.Len() != y.Len() {
			return false, nil
		}
		for ck, xv := range x.Entries {
			yv, exists := y.Entries[ck]
			if !exists {
				return false, nil
			}
			eq, err := Equal(xv, yv)
			if err != nil || !eq {
				return false, err
			}
		}
		return true, nil
	case *RecordVal:
		y, ok := b.(*RecordVal)
		if !ok || len(x.Fields) != len(y.Fields) {
			return false, nil
		}
		for k, xv := range x.Fields {
			yv, exists := y.Fields[k]
			if !exists {
				return false, nil
			}
			eq, err := Equal(xv, yv)
			if err != nil || !eq {
				return false, err
			}
		}
		return true, nil
	case *ADTVal:
		y, ok := b.(*ADTVal)
		if !ok || x.Variant != y.Variant || len(x.Fields) != len(y.Fields) || len(x.Named) != len(y.Named) {
			return false, nil
		}
		if x.TypeName != "" && y.TypeName != "" && x.TypeName != y.TypeName {
			return false, nil
		}
		for i := range x.Fields {
			eq, err := Equal(x.Fields[i], y.Fields[i])
			if err != nil || !eq {
				return false, err
			}
		}
		for k, xv := range x.Named {
			yv, exists := y.Named[k]
			if !exists {
				return false, nil
			}
			eq, err := Equal(xv, yv)
			if err != nil || !eq {
				return false, err
			}
		}
		return true, nil
	case *CertVal:
		y, ok := b.(*CertVal)
		if !ok {
			return false, nil
		}
		return x.String() == y.String(), nil
	case *FnVal:
		y, ok := b.(*FnVal)
		return ok && x == y, nil
	case *BuiltinVal:
		y, ok := b.(*BuiltinVal)
		return ok && x.Name == y.Name, nil
	case DualVal:
		y, ok := b.(DualVal)
		if !ok {
			return false, nil
		}
		e1, err := Equal(x.Val, y.Val)
		if err != nil || !e1 {
			return false, err
		}
		return Equal(x.Deriv, y.Deriv)
	case ComplexVal:
		if _, isIV := b.(IntervalVal); isIV {
			return false, intervalCoerceError()
		}
		y, ok := b.(ComplexVal)
		if !ok {
			return false, nil
		}
		if x.Mode != y.Mode {
			_, err := x.Equal(y)
			return false, err
		}
		if x.Mode == ComplexModeIV {
			return false, intervalCoerceError()
		}
		tb, err := x.Equal(y)
		if err != nil {
			return false, err
		}
		return tb == num.TriTrue, nil
	case TensorVal:
		y, ok := b.(TensorVal)
		if !ok {
			return false, nil
		}
		return equalTensors(x.T, y.T)
	case TapeVarVal:
		y, ok := b.(TapeVarVal)
		if !ok {
			return false, nil
		}
		if !x.Dim.Equal(y.Dim) {
			return false, &diag.RuntimeError{
				Diag: diag.Diagnostic{
					Code:     "E_DIM_MISMATCH",
					Severity: "error",
					Message:  fmt.Sprintf("cannot compare tape variables of dimension %s and %s", x.Dim, y.Dim),
					DimDiff:  x.Dim.Diff(y.Dim),
				},
			}
		}
		return x.TapeID == y.TapeID && x.VarID == y.VarID && x.Val == y.Val, nil
	default:
		Exhaustive(a)
		return false, nil
	}
}

// EqualTri performs value equality returning Kleene 3-valued logic (num.TriBool).
// Unlike Equal, IntervalVal vs IntervalVal and ComplexIV vs ComplexIV return
// TriTrue/TriFalse/TriUnknown without raising E_INTERVAL_COERCE.
// Silent coercions across incompatible numeric modes still return an explicit error.
func EqualTri(a, b Value) (num.TriBool, error) {
	if x, ok := a.(ComplexVal); ok {
		if y, ok2 := b.(ComplexVal); ok2 {
			return x.Equal(y)
		}
	}
	if x, ok := a.(IntervalVal); ok {
		if y, ok2 := b.(IntervalVal); ok2 {
			return normInterval(x.V).CmpEq(normInterval(y.V)), nil
		}
	}
	eq, err := Equal(a, b)
	if err != nil {
		return num.TriUnknown, err
	}
	if eq {
		return num.TriTrue, nil
	}
	return num.TriFalse, nil
}

func normComplexRat(z *num.ComplexRat) *num.ComplexRat {
	if z == nil {
		return num.NewComplexRat(nil, nil)
	}
	return num.NewComplexRat(z.Re, z.Im)
}

func normComplexIV(z *num.ComplexIV) *num.ComplexIV {
	if z == nil {
		return num.NewComplexIV(nil, nil)
	}
	return num.NewComplexIV(z.Re, z.Im)
}

func normInterval(iv *num.Interval) *num.Interval {
	if iv == nil || iv.Lo == nil || iv.Hi == nil {
		return num.NewIntervalFromInt(num.NewInt(0), num.DefaultPrec)
	}
	return iv
}

func equalTensors(a, b *tensor.Tensor) (bool, error) {
	if a == nil && b == nil {
		return true, nil
	}
	if a == nil || b == nil {
		return false, nil
	}
	if len(a.Shape) != len(b.Shape) {
		return false, nil
	}
	for i := range a.Shape {
		if a.Shape[i] != b.Shape[i] {
			return false, nil
		}
	}
	// Both uniform dims: fast check up front.
	if len(a.Dims) == 0 && len(b.Dims) == 0 {
		if !a.Dim.Equal(b.Dim) {
			return false, &diag.RuntimeError{
				Diag: diag.Diagnostic{
					Code:     "E_DIM_MISMATCH",
					Severity: "error",
					Message:  fmt.Sprintf("cannot compare tensors of dimension %s and %s", a.Dim, b.Dim),
					DimDiff:  a.Dim.Diff(b.Dim),
				},
			}
		}
	}
	numel := a.Numel()
	if numel == 0 {
		return true, nil
	}
	if len(a.Shape) == 0 {
		da, err := a.DimAt()
		if err != nil {
			return false, err
		}
		db, err := b.DimAt()
		if err != nil {
			return false, err
		}
		if !da.Equal(db) {
			return false, &diag.RuntimeError{
				Diag: diag.Diagnostic{
					Code:     "E_DIM_MISMATCH",
					Severity: "error",
					Message:  fmt.Sprintf("cannot compare tensors of dimension %s and %s", da, db),
					DimDiff:  da.Diff(db),
				},
			}
		}
		va, err := a.At()
		if err != nil {
			return false, err
		}
		vb, err := b.At()
		if err != nil {
			return false, err
		}
		return va == vb, nil
	}
	coords := make([]int, len(a.Shape))
	checkHetero := len(a.Dims) > 0 || len(b.Dims) > 0
	for i := 0; i < numel; i++ {
		if checkHetero {
			da, err := a.DimAt(coords...)
			if err != nil {
				return false, err
			}
			db, err := b.DimAt(coords...)
			if err != nil {
				return false, err
			}
			if !da.Equal(db) {
				return false, &diag.RuntimeError{
					Diag: diag.Diagnostic{
						Code:     "E_DIM_MISMATCH",
						Severity: "error",
						Message:  fmt.Sprintf("cannot compare tensors with incompatible element dimensions %s and %s", da, db),
						DimDiff:  da.Diff(db),
					},
				}
			}
		}
		va, err := a.At(coords...)
		if err != nil {
			return false, err
		}
		vb, err := b.At(coords...)
		if err != nil {
			return false, err
		}
		if va != vb {
			return false, nil
		}
		for ax := len(coords) - 1; ax >= 0; ax-- {
			coords[ax]++
			if coords[ax] < a.Shape[ax] {
				break
			}
			coords[ax] = 0
		}
	}
	return true, nil
}

func bigIntOf(i *num.Int) *big.Int {
	if i == nil || i.V == nil {
		return big.NewInt(0)
	}
	return i.V
}

func bigRatOf(r *num.Rat) *big.Rat {
	if r == nil || r.V == nil {
		return big.NewRat(0, 1)
	}
	return r.V
}

func bigRatFromInt(i *num.Int) *big.Rat {
	return new(big.Rat).SetInt(bigIntOf(i))
}

func promoError(msg string) error {
	return &diag.RuntimeError{
		Diag: diag.Diagnostic{
			Code:     "E_PROMO_UNCERTIFIED",
			Severity: "error",
			Message:  msg,
		},
	}
}

func intervalCoerceError() error {
	return &diag.RuntimeError{
		Diag: diag.Diagnostic{
			Code:     "E_INTERVAL_COERCE",
			Severity: "error",
			Message:  "interval comparison returns TriBool and cannot silently coerce to Bool; use lo(iv), hi(iv), or certify",
		},
	}
}
