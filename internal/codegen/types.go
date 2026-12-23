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
	kRat    // exact rational, Go *big.Rat (immutable by convention)
	kCx     // Complex[Rat]: exact ComplexRat, Go noeCx
	kCf     // Complex[Float]: ComplexFloat (IEEE-754 binary64 pair), Go noeCf
	kQty    // physical quantity: runtime value + unit tag, dimension tracked statically
	kADT    // algebraic data type (non-generic sum type)
	kFn     // first-class function / closure
	kTuple  // fixed-arity tuple
	kMap    // ordered map #{k: v}
	kBigInt // arbitrary-precision Int (*big.Int)
	kStatus // epistemic status literal (PROVED, CERTIFIED, BOUNDED, CHECKED, REFUTED, UNKNOWN)
	kCert   // runtime certificate (verified by verify_cert)
	kSym    // symbolic expression (*noeSym)
	kIv     // outward-rounded interval (noeIv)
	kTape   // reverse-mode AD tape variable (noeTape)
	kDual   // forward-mode dual number over Float (noeDual)
	kCiv    // Complex[Interval]: ComplexIV, Go noeCiv
	kUnk    // element type of an empty list literal, resolved by its first push
)

// ty is the codegen-level static type of a supported Noether value.
type ty struct {
	k      kind
	elem   *ty     // kList
	name   string  // kRec, kADT (Noether type name)
	dim    string  // kQty: canonical dimension string (dim.Vec.String()), the static dimension
	qe     kind    // kQty: statically known magnitude kind (kInt/kRat/kFloat) or kNone when only known dynamically
	params []ty    // kFn
	ret    *ty     // kFn
	elems  []ty    // kTuple
	key    *ty     // kMap
	val    *ty     // kMap
	unk    *unkVar // kUnk
}

// unkVar is a type variable shared (by pointer) by every copy of a kUnk type.
type unkVar struct {
	id  int
	res *ty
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
	tBigInt = ty{k: kBigInt}
	tStatus = ty{k: kStatus}
	tCert   = ty{k: kCert}
	tSym    = ty{k: kSym}
	tIv     = ty{k: kIv}
	tTape   = ty{k: kTape}
	tDual   = ty{k: kDual}
	tCiv    = ty{k: kCiv}
)

func listOf(e ty) ty { return ty{k: kList, elem: &e} }

func fnOf(params []ty, ret ty) ty {
	ps := make([]ty, len(params))
	copy(ps, params)
	r := ret
	return ty{k: kFn, params: ps, ret: &r}
}

func tupleOf(elems []ty) ty {
	es := make([]ty, len(elems))
	copy(es, elems)
	return ty{k: kTuple, elems: es}
}

func mapOf(k, v ty) ty {
	kk, vv := k, v
	return ty{k: kMap, key: &kk, val: &vv}
}

func (t ty) eq(o ty) bool {
	if t.k == kUnk {
		if t.unk.res != nil {
			return t.unk.res.eq(o)
		}
		return true
	}
	if o.k == kUnk {
		if o.unk.res != nil {
			return t.eq(*o.unk.res)
		}
		return true
	}
	if t.k != o.k {
		return false
	}
	switch t.k {
	case kList:
		return t.elem.eq(*o.elem)
	case kRec, kADT:
		return t.name == o.name
	case kQty:
		return t.dim == o.dim
	case kFn:
		if len(t.params) != len(o.params) || !t.ret.eq(*o.ret) {
			return false
		}
		for i := range t.params {
			if !t.params[i].eq(o.params[i]) {
				return false
			}
		}
		return true
	case kTuple:
		if len(t.elems) != len(o.elems) {
			return false
		}
		for i := range t.elems {
			if !t.elems[i].eq(o.elems[i]) {
				return false
			}
		}
		return true
	case kMap:
		return t.key.eq(*o.key) && t.val.eq(*o.val)
	}
	return true
}

// hasNew reports whether values of t contain (directly or inside lists/records) any of the
// kinds that need the extended runtime (Rat, Complex, Qty, BigInt, ADT, Tuple, Map, Status, Cert).
// Programs that never touch those kinds keep byte-identical generated Go.
func (t ty) hasNew(g *gen) bool { return t.hasNewDepth(g, 0) }

func (t ty) hasNewDepth(g *gen, depth int) bool {
	if depth > 16 {
		return false
	}
	switch t.k {
	case kRat, kCx, kCf, kQty, kBigInt, kStatus, kCert, kSym, kIv, kTape, kDual, kCiv:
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
	case kADT:
		if ai, ok := g.adts[t.name]; ok {
			for _, v := range ai.variants {
				for _, ft := range v.tupleTypes {
					if ft.hasNewDepth(g, depth+1) {
						return true
					}
				}
				for _, f := range v.fields {
					if f.t.hasNewDepth(g, depth+1) {
						return true
					}
				}
			}
		}
	case kTuple:
		for _, e := range t.elems {
			if e.hasNewDepth(g, depth+1) {
				return true
			}
		}
	case kMap:
		return t.key.hasNewDepth(g, depth+1) || t.val.hasNewDepth(g, depth+1)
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
	case kBigInt:
		return "BigInt"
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
	case kRec, kADT:
		return t.name
	case kRat:
		return "Rat"
	case kCx:
		return "Complex[Rat]"
	case kCf:
		return "Complex[Float]"
	case kQty:
		return "Qty[" + t.dim + "]"
	case kStatus:
		return "Status"
	case kCert:
		return "Cert"
	case kSym:
		return "Sym"
	case kIv:
		return "Interval"
	case kTape:
		return "TapeVar"
	case kDual:
		return "Dual"
	case kCiv:
		return "Complex[Interval]"
	case kUnk:
		if t.unk.res != nil {
			return t.unk.res.String()
		}
		return "<unresolved>"
	case kFn:
		ps := make([]string, len(t.params))
		for i, p := range t.params {
			ps[i] = p.String()
		}
		return "fn(" + strings.Join(ps, ", ") + ") -> " + t.ret.String()
	case kTuple:
		es := make([]string, len(t.elems))
		for i, e := range t.elems {
			es[i] = e.String()
		}
		return "(" + strings.Join(es, ", ") + ")"
	case kMap:
		return "Map[" + t.key.String() + ", " + t.val.String() + "]"
	}
	return "<unknown>"
}

// goType renders the Go type used for values of this Noether type.
func (t ty) goType(g *gen) string {
	switch t.k {
	case kInt:
		return "int64"
	case kBigInt:
		return "*noebig.Int"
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
	case kADT:
		return g.adts[t.name].goName
	case kRat:
		return "*noebig.Rat"
	case kCx:
		return "noeCx"
	case kCf:
		return "noeCf"
	case kQty:
		return "noeQty"
	case kStatus:
		return "noeStatus"
	case kCert:
		return "noeCert"
	case kSym:
		return "*noeSym"
	case kIv:
		return "noeIv"
	case kTape:
		return "noeTape"
	case kDual:
		return "noeDual"
	case kCiv:
		return "noeCiv"
	case kUnk:
		if t.unk.res != nil {
			return t.unk.res.goType(g)
		}
		return fmt.Sprintf("noeUNK%d", t.unk.id)
	case kFn:
		ps := make([]string, len(t.params))
		for i, p := range t.params {
			ps[i] = p.goType(g)
		}
		ret := ""
		if t.ret != nil && t.ret.k != kUnit {
			ret = " " + t.ret.goType(g)
		}
		return "func(" + strings.Join(ps, ", ") + ")" + ret
	case kTuple:
		return g.tupleGoName(t)
	case kMap:
		return "*noeMapVal[" + t.key.goType(g) + ", " + t.val.goType(g) + "]"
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

// refine replaces resolved kUnk placeholders by their types (recursively through lists).
func (t ty) refine() ty {
	switch t.k {
	case kUnk:
		if t.unk.res != nil {
			return t.unk.res.refine()
		}
	case kList:
		if t.elem != nil {
			e := t.elem.refine()
			return listOf(e)
		}
	}
	return t
}
