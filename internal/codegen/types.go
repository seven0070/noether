package codegen

import (
	"fmt"
	"strings"
)

type kind int

const (
	kNone kind = iota
	kInt
	kFloat
	kBool
	kString
	kUnit
	kList
	kRec
	kRat // exact rational, Go *big.Rat (immutable by convention)
	kCx  // Complex[Rat]: exact ComplexRat, Go noeCx
	kCf  // Complex[Float]: ComplexFloat (IEEE-754 binary64 pair), Go noeCf
	kQty // physical quantity: runtime value + unit tag, dimension tracked statically
)

// ty is the codegen-level static type of a supported Noether value.
type ty struct {
	k    kind
	elem *ty    // kList
	name string // kRec (Noether type name)
	dim  string // kQty: canonical dimension string (dim.Vec.String()), the static dimension
	qe   kind   // kQty: statically known magnitude kind (kInt/kRat/kFloat) or kNone when only known dynamically
}

var (
	tNone   = ty{}
	tInt    = ty{k: kInt}
	tFloat  = ty{k: kFloat}
	tBool   = ty{k: kBool}
	tString = ty{k: kString}
	tUnit   = ty{k: kUnit}
	tRat    = ty{k: kRat}
	tCx     = ty{k: kCx}
	tCf     = ty{k: kCf}
)

func listOf(e ty) ty { return ty{k: kList, elem: &e} }

func (t ty) eq(o ty) bool {
	if t.k != o.k {
		return false
	}
	switch t.k {
	case kList:
		return t.elem.eq(*o.elem)
	case kRec:
		return t.name == o.name
	case kQty:
		return t.dim == o.dim
	}
	return true
}

// hasNew reports whether values of t contain (directly or inside lists/records) any of the
// kinds that need the extended runtime (Rat, Complex, Qty). Programs that never touch those
// kinds keep byte-identical generated Go.
func (t ty) hasNew(g *gen) bool { return t.hasNewDepth(g, 0) }

func (t ty) hasNewDepth(g *gen, depth int) bool {
	if depth > 16 {
		return false
	}
	switch t.k {
	case kRat, kCx, kCf, kQty:
		return true
	case kList:
		return t.elem.hasNewDepth(g, depth+1)
	case kRec:
		if ri, ok := g.recs[t.name]; ok {
			for _, f := range ri.fields {
				if f.t.hasNewDepth(g, depth+1) {
					return true
				}
			}
		}
	}
	return false
}

// joinQty merges two Qty static types of one dimension: the statically known magnitude kind
// survives only when both sides agree.
func joinQty(a, b ty) ty {
	if a.k == kQty && b.k == kQty && a.qe != b.qe {
		a.qe = kNone
	}
	return a
}

// String renders the Noether-side name of the type (for diagnostics).
func (t ty) String() string {
	switch t.k {
	case kInt:
		return "Int"
	case kFloat:
		return "Float"
	case kBool:
		return "Bool"
	case kString:
		return "String"
	case kUnit:
		return "()"
	case kList:
		return "[" + t.elem.String() + "]"
	case kRec:
		return t.name
	case kRat:
		return "Rat"
	case kCx:
		return "Complex[Rat]"
	case kCf:
		return "Complex[Float]"
	case kQty:
		return "Qty[" + t.dim + "]"
	}
	return "<unknown>"
}

// goType renders the Go type used for values of this Noether type.
func (t ty) goType(g *gen) string {
	switch t.k {
	case kInt:
		return "int64"
	case kFloat:
		return "float64"
	case kBool:
		return "bool"
	case kString:
		return "string"
	case kUnit:
		return "noeUnit"
	case kList:
		return "[]" + t.elem.goType(g)
	case kRec:
		return g.recs[t.name].goName
	case kRat:
		return "*noebig.Rat"
	case kCx:
		return "noeCx"
	case kCf:
		return "noeCf"
	case kQty:
		return "noeQty"
	}
	panic(fmt.Sprintf("codegen: goType of %v", t))
}

var goReserved = func() map[string]bool {
	m := map[string]bool{}
	for _, w := range strings.Fields(`break default func interface select case defer go map struct chan else goto package switch
const fallthrough if range type continue for import return var
any bool byte comparable complex64 complex128 error float32 float64 int int8 int16 int32 int64 rune string
uint uint8 uint16 uint32 uint64 uintptr true false iota nil append cap clear close complex copy delete imag len
make max min new panic print println real recover
bufio math os reflect strconv strings utf8 main init _`) {
		m[w] = true
	}
	return m
}()

// mangle makes a Noether identifier safe as a Go identifier. Anything that is a
// Go keyword/predeclared name, an imported package, or starts with the runtime
// prefix "noe" gets a trailing underscore.
func mangle(name string) string {
	if goReserved[name] || strings.HasPrefix(name, "noe") {
		return name + "_"
	}
	return name
}
