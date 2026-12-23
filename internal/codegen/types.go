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
)

// ty is the codegen-level static type of a supported Noether value.
type ty struct {
	k    kind
	elem *ty    // kList
	name string // kRec (Noether type name)
}

var (
	tNone   = ty{}
	tInt    = ty{k: kInt}
	tFloat  = ty{k: kFloat}
	tBool   = ty{k: kBool}
	tString = ty{k: kString}
	tUnit   = ty{k: kUnit}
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
	}
	return true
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
