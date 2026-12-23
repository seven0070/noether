package codegen

import (
	"fmt"
	"sort"
	"strconv"
	"strings"

	"noether/internal/ast"
	"noether/internal/dim"
)

// cgError is the internal panic payload for "this construct is outside the supported subset".
type cgError struct{ msg string }

type sym struct {
	goName string
	t      ty
}

type fnSig struct {
	goName string
	params []ty
	ret    ty
}

type recField struct {
	name   string
	goName string
	t      ty
}

type recInfo struct {
	name   string
	goName string
	fields []recField
	decl   *ast.TypeDecl
}

// ev is an emitted Go expression together with its static type. lit means the
// expression is side-effect free and stable under later statements (literal or temp).
type ev struct {
	s   string
	t   ty
	lit bool
}

type tkind int

const (
	tgNone tkind = iota
	tgRet
	tgAssign
)

// target says where the value of a tail expression goes.
type target struct {
	kind tkind
	name string
	hint ty
	rt   ty // result type observed for tgAssign
}

type gen struct {
	buf        *strings.Builder
	recs       map[string]*recInfo
	recList    []string
	adts       map[string]*adtInfo
	adtList    []string
	variants   map[string]*adtVariant
	tuples     map[string]*tupleInfo
	tupleOrder []string
	untypedFns map[string]*ast.FnDecl
	monos      map[string]*monoSpec
	monoOrder  []string
	monoCode   strings.Builder
	alias      map[string]ty
	fns        map[string]*fnSig
	fnOrder    []string

	scopes    []map[string]*sym
	pkg       map[string]bool
	used      map[string]bool
	tmpN      int
	inFn      bool
	fnRet     ty
	steps     *stepPlan // opcode cost model for the steps() meter (nil when unused)
	stepOn    bool      // the function being emitted maintains noeSteps
	stepDebt  int       // opcodes owed by enclosing if-then branches when a tail value returns
	stepNoRet bool      // the value being delivered is a TAIL_CALL result: no RETURN follows
	globals   []string  // Go "var" lines
	unks      []*unkVar // placeholder element types of empty list literals

	reg     *dim.Registry      // unit/dimension registry replaying the program's dimension/unit declarations
	dimVecs map[string]dim.Vec // canonical dimension string -> vector (for Qty static types)
}

func (g *gen) fail(n ast.Node, format string, a ...any) {
	loc := ""
	if n != nil {
		sp := n.GetSpan()
		loc = fmt.Sprintf("%d:%d: ", sp.Line, sp.Col)
	}
	panic(cgError{loc + fmt.Sprintf(format, a...)})
}

func (g *gen) w(format string, a ...any) {
	fmt.Fprintf(g.buf, format, a...)
	g.buf.WriteByte('\n')
}

func (g *gen) capture(f func()) string {
	old := g.buf
	g.buf = &strings.Builder{}
	f()
	s := g.buf.String()
	g.buf = old
	return s
}

func (g *gen) tmp() string {
	g.tmpN++
	return fmt.Sprintf("noeT%d", g.tmpN)
}

// ---- scopes ----

func (g *gen) push() { g.scopes = append(g.scopes, map[string]*sym{}) }
func (g *gen) pop()  { g.scopes = g.scopes[:len(g.scopes)-1] }

func (g *gen) lookup(name string) *sym {
	for i := len(g.scopes) - 1; i >= 0; i-- {
		if s, ok := g.scopes[i][name]; ok {
			if s.t.k == kList || s.t.k == kUnk {
				s.t = s.t.refine()
			}
			return s
		}
	}
	return nil
}

func (g *gen) fresh(name string) string {
	base := mangle(name)
	cand := base
	for i := 1; g.used[cand]; i++ {
		cand = fmt.Sprintf("%s_%d", base, i)
	}
	g.used[cand] = true
	return cand
}

func (g *gen) declare(name string, t ty) *sym {
	s := &sym{goName: g.fresh(name), t: t}
	g.scopes[len(g.scopes)-1][name] = s
	return s
}

func (g *gen) atTop() bool { return !g.inFn && len(g.scopes) == 1 }

// ---- type resolution ----

func (g *gen) tyOf(te ast.TypeExpr) ty {
	switch x := te.(type) {
	case *ast.NamedType:
		if x.Name == "Qty" {
			return g.qtyTyOf(x)
		}
		if x.Name == "Complex" {
			if len(x.Args) == 1 {
				if et, ok := x.Args[0].(*ast.NamedType); ok && len(et.Args) == 0 {
					switch et.Name {
					case "Rat":
						return tCx
					case "Float":
						return tCf
					}
				}
			}
			g.fail(te, "type %s is not supported: use Complex[Rat] (exact) or Complex[Float]; Complex[Interval] and an unparameterised Complex are not supported", ast.PrintNode(te))
		}
		if len(x.Args) > 0 {
			if x.Name == "List" && len(x.Args) == 1 {
				if et, ok := x.Args[0].(ast.TypeExpr); ok {
					return listOf(g.tyOf(et))
				}
			}
			if x.Name == "Map" && len(x.Args) == 2 {
				kt, ok1 := x.Args[0].(ast.TypeExpr)
				vt, ok2 := x.Args[1].(ast.TypeExpr)
				if ok1 && ok2 {
					return mapOf(g.tyOf(kt), g.tyOf(vt))
				}
			}
			g.fail(te, "generic type %s is not supported", x.Name)
		}
		switch x.Name {
		case "Int":
			return tInt
		case "Float":
			return tFloat
		case "Rat":
			return tRat
		case "Bool":
			return tBool
		case "String":
			return tString
		case "Unit":
			return tUnit
		case "Status":
			return tStatus
		case "Cert":
			return tCert
		}
		if a, ok := g.alias[x.Name]; ok {
			return a
		}
		if _, ok := g.recs[x.Name]; ok {
			return ty{k: kRec, name: x.Name}
		}
		if _, ok := g.adts[x.Name]; ok {
			return ty{k: kADT, name: x.Name}
		}
		g.fail(te, "type %s is not supported by Go codegen (supported: Int, Rat, Float, Bool, String, Complex[Rat], Complex[Float], Qty[..], [T], record types)", x.Name)
	case *ast.ListType:
		return listOf(g.tyOf(x.Elem))
	case *ast.TupleType:
		if len(x.Elems) == 0 {
			return tUnit
		}
		elems := make([]ty, len(x.Elems))
		for i, et := range x.Elems {
			elems[i] = g.tyOf(et)
		}
		return tupleOf(elems)
	case *ast.FnType:
		params := make([]ty, len(x.Params))
		for i, pt := range x.Params {
			params[i] = g.tyOf(pt)
		}
		ret := tUnit
		if x.Return != nil {
			ret = g.tyOf(x.Return)
		}
		return fnOf(params, ret)
	case *ast.RefineType:
		// Refinement predicates are discharged by the kernel; codegen keeps the base type.
		return g.tyOf(x.Base)
	}
	g.fail(te, "unsupported type %T", te)
	return tNone
}

// ---- literals ----

func (g *gen) intLit(x *ast.IntLit) ev {
	raw := strings.ReplaceAll(x.Raw, "_", "")
	base := 10
	if len(raw) > 2 && raw[0] == '0' && (raw[1] == 'x' || raw[1] == 'X' || raw[1] == 'b' || raw[1] == 'B' || raw[1] == 'o' || raw[1] == 'O') {
		base = 0
	}
	v, err := strconv.ParseInt(raw, base, 64)
	if err != nil {
		if bi, ok := parseIntLitBig(x); ok {
			return ev{s: "noeBigStr(" + strconv.Quote(bi.String()) + ")", t: tBigInt, lit: true}
		}
		g.fail(x, "invalid integer literal %s", x.Raw)
	}
	return ev{s: fmt.Sprintf("int64(%d)", v), t: tInt, lit: true}
}

// ---- expressions ----

func isLitStr(s string) bool { return false }

// seq evaluates operands left to right, spilling already-evaluated operands to
// temporaries when a later operand needs statements, so evaluation order is preserved.
func (g *gen) seq(es []ast.Expr, hint func(i int, prev []ev) ty) []ev {
	var evs []ev
	for i, e := range es {
		var r ev
		h := tNone
		if hint != nil {
			h = hint(i, evs)
		}
		pre := g.capture(func() { r = g.expr(e, h) })
		if pre != "" {
			for j := range evs {
				if !evs[j].lit {
					t := g.tmp()
					g.w("%s := %s", t, evs[j].s)
					evs[j] = ev{s: t, t: evs[j].t, lit: true}
				}
			}
			g.buf.WriteString(pre)
		}
		evs = append(evs, r)
	}
	return evs
}

func (g *gen) unitEv() ev { return ev{s: "noeUnit{}", t: tUnit, lit: true} }

func (g *gen) expr(e ast.Expr, hint ty) ev {
	switch x := e.(type) {
	case *ast.IntLit:
		return g.intLit(x)
	case *ast.FloatLit:
		raw := strings.TrimRight(strings.ReplaceAll(x.Raw, "_", ""), "fF")
		if _, err := strconv.ParseFloat(raw, 64); err != nil {
			g.fail(e, "bad float literal %q", x.Raw)
		}
		return ev{s: "noeF(" + raw + ")", t: tFloat, lit: true}
	case *ast.DecLit:
		return g.ratLit(x)
	case *ast.QtyLit:
		return g.qtyLit(x)
	case *ast.UnitConvExpr:
		return g.unitConv(x)
	case *ast.StringLit:
		return ev{s: strconv.Quote(x.Value), t: tString, lit: true}
	case *ast.BoolLit:
		return ev{s: strconv.FormatBool(x.Value), t: tBool, lit: true}
	case *ast.StatusLit:
		return ev{s: "noeStatus(" + strconv.Quote(x.Value) + ")", t: tStatus, lit: true}
	case *ast.IdentExpr:
		if s := g.lookup(x.Name); s != nil {
			return ev{s: s.goName, t: s.t}
		}
		if v, ok := g.variants[x.Name]; ok && !v.isTuple && !v.isRecord {
			ai := g.adts[v.adtName]
			return ev{s: fmt.Sprintf("%s{tag: %d}", ai.goName, v.tag), t: ty{k: kADT, name: v.adtName}, lit: true}
		}
		if sig, ok := g.fns[x.Name]; ok {
			return ev{s: sig.goName, t: fnOf(sig.params, sig.ret)}
		}
		g.fail(e, "undefined identifier %s", x.Name)
	case *ast.UnaryExpr:
		o := g.expr(x.Operand, tNone)
		switch {
		case x.Op == "-" && o.t.k == kInt:
			return ev{s: "noeNegI(" + o.s + ")", t: tInt}
		case x.Op == "-" && o.t.k == kBigInt:
			return ev{s: "noeBigNeg(" + o.s + ")", t: tBigInt}
		case x.Op == "-" && o.t.k == kFloat:
			return ev{s: "(-" + o.s + ")", t: tFloat}
		case x.Op == "-" && o.t.k == kIv:
			return ev{s: "noeIvNeg(" + o.s + ")", t: tIv}
		case x.Op == "-" && o.t.k == kTape:
			return ev{s: "noeTpNeg(" + o.s + ")", t: tTape}
		case x.Op == "-" && o.t.k == kSym:
			return ev{s: "noeSymNeg(" + o.s + ")", t: tSym}
		case x.Op == "!" && o.t.k == kBool:
			return ev{s: "(!" + o.s + ")", t: tBool}
		}
		if x.Op == "-" {
			if nv, ok := g.numUnaryNeg(e, o); ok {
				return nv
			}
		}
		g.fail(e, "unsupported unary %s on %s", x.Op, o.t)
	case *ast.BinaryExpr:
		return g.binary(x)
	case *ast.CallExpr:
		return g.call(x, hint)
	case *ast.IndexExpr:
		evs := g.seq([]ast.Expr{x.Target, x.Index}, nil)
		if evs[0].t.k == kMap {
			ck, ok := g.coerce(evs[1], *evs[0].t.key)
			if !ok {
				g.fail(e, "map index key mismatch: expected %s, got %s", evs[0].t.key, evs[1].t)
			}
			return ev{s: fmt.Sprintf("%s.Get(%s)", evs[0].s, ck.s), t: *evs[0].t.val}
		}
		if evs[0].t.k != kList || evs[1].t.k != kInt {
			g.fail(e, "indexing is supported only for [T] with Int index or Map[K, V] (got %s[%s])", evs[0].t, evs[1].t)
		}
		return ev{s: fmt.Sprintf("noeIdx(%s, %s)", evs[0].s, evs[1].s), t: *evs[0].t.elem}
	case *ast.FieldExpr:
		o := g.expr(x.Target, tNone)
		if o.t.k == kMap && o.t.key.k == kString {
			return ev{s: fmt.Sprintf("%s.Get(%s)", o.s, strconv.Quote(x.Field)), t: *o.t.val}
		}
		if o.t.k == kTuple {
			if idx, err := strconv.Atoi(x.Field); err == nil && idx >= 0 && idx < len(o.t.elems) {
				return ev{s: fmt.Sprintf("%s.F%d", o.s, idx), t: o.t.elems[idx]}
			}
		}
		if o.t.k != kRec {
			g.fail(e, "field access .%s on non-record type %s", x.Field, o.t)
		}
		for _, f := range g.recs[o.t.name].fields {
			if f.name == x.Field {
				return ev{s: o.s + "." + f.goName, t: f.t}
			}
		}
		g.fail(e, "record %s has no field %s", o.t.name, x.Field)
	case *ast.ListExpr:
		return g.listLit(x, hint)
	case *ast.RecordExpr:
		if v, ok := g.variants[x.TypeName]; ok {
			return g.variantRecordLit(x, v)
		}
		return g.recordLit(x)
	case *ast.TupleExpr:
		return g.tupleLit(x, hint)
	case *ast.MapExpr:
		return g.mapLit(x, hint)
	case *ast.LambdaExpr:
		return g.lambdaExpr(x, hint)
	case *ast.SolveExpr:
		return g.solveExpr(x)
	case *ast.SimulateExpr:
		return g.simulateExpr(x)
	case *ast.IfExpr, *ast.MatchExpr, *ast.Block:
		return g.valueOfStmt(e, hint)
	}
	g.fail(e, "unsupported expression %T", e)
	return ev{}
}

func (g *gen) listLit(x *ast.ListExpr, hint ty) ev {
	if len(x.Elems) == 0 {
		if hint.k != kList {
			// element type is fixed by the first push into this list (resolved when the program is assembled)
			u := &unkVar{id: len(g.unks) + 1}
			g.unks = append(g.unks, u)
			lt := listOf(ty{k: kUnk, unk: u})
			return ev{s: lt.goType(g) + "{}", t: lt, lit: false}
		}
		return ev{s: hint.goType(g) + "{}", t: hint, lit: false}
	}
	evs := g.seq(x.Elems, func(i int, prev []ev) ty {
		if len(prev) > 0 {
			return prev[0].t
		}
		if hint.k == kList {
			return *hint.elem
		}
		return tNone
	})
	et := evs[0].t
	hasRat := false
	for _, v := range evs {
		if v.t.k == kRat {
			hasRat = true
		}
	}
	if hasRat || (hint.k == kList && hint.elem.k == kRat) {
		allExact := true
		for _, v := range evs {
			if !isExact(v.t) {
				allExact = false
			}
		}
		if allExact {
			et = tRat
			for i := range evs {
				evs[i] = g.toRat(evs[i])
			}
		}
	}
	parts := make([]string, len(evs))
	for i, v := range evs {
		if !v.t.eq(et) {
			g.fail(x, "list elements must share one type (got %s and %s)", et, v.t)
		}
		et = joinQty(et, v.t)
		parts[i] = v.s
	}
	lt := listOf(et)
	return ev{s: lt.goType(g) + "{" + strings.Join(parts, ", ") + "}", t: lt}
}

func (g *gen) recordLit(x *ast.RecordExpr) ev {
	if x.TypeName == "" {
		g.fail(x, "anonymous record literals are not supported; declare a named record type")
	}
	ri, ok := g.recs[x.TypeName]
	if !ok {
		g.fail(x, "unknown record type %s", x.TypeName)
	}
	var exprs []ast.Expr
	fieldFor := map[int]recField{}
	for i, fi := range x.Fields {
		var rf *recField
		for j := range ri.fields {
			if ri.fields[j].name == fi.Name {
				rf = &ri.fields[j]
			}
		}
		if rf == nil {
			g.fail(x, "record %s has no field %s", x.TypeName, fi.Name)
		}
		fieldFor[i] = *rf
		if fi.Value == nil {
			exprs = append(exprs, &ast.IdentExpr{Name: fi.Name, Span: fi.Span})
		} else {
			exprs = append(exprs, fi.Value)
		}
	}
	if len(x.Fields) != len(ri.fields) {
		g.fail(x, "record %s literal must initialise all %d fields", x.TypeName, len(ri.fields))
	}
	evs := g.seq(exprs, func(i int, _ []ev) ty { return fieldFor[i].t })
	parts := make([]string, len(evs))
	for i, v := range evs {
		cv, ok := g.coerce(v, fieldFor[i].t)
		if !ok {
			g.fail(x, "field %s expects %s, got %s", fieldFor[i].name, fieldFor[i].t, v.t)
		}
		parts[i] = fieldFor[i].goName + ": " + cv.s
	}
	return ev{s: ri.goName + "{" + strings.Join(parts, ", ") + "}", t: ty{k: kRec, name: x.TypeName}}
}

func (g *gen) binary(x *ast.BinaryExpr) ev {
	if x.Op == "&&" || x.Op == "||" {
		l := g.expr(x.Left, tBool)
		var r ev
		pre := g.capture(func() { r = g.expr(x.Right, tBool) })
		if l.t.k != kBool || r.t.k != kBool {
			g.fail(x, "operator %s needs Bool operands", x.Op)
		}
		if pre == "" {
			return ev{s: fmt.Sprintf("(%s %s %s)", l.s, x.Op, r.s), t: tBool}
		}
		t := g.tmp()
		g.w("%s := %s", t, l.s)
		if x.Op == "&&" {
			g.w("if %s {", t)
		} else {
			g.w("if !%s {", t)
		}
		g.buf.WriteString(pre)
		g.w("%s = %s", t, r.s)
		g.w("}")
		return ev{s: t, t: tBool, lit: true}
	}
	if x.Op == ".." || x.Op == "..=" {
		g.fail(x, "range expressions are supported only as 'for x in a..b' iterators (or use range(a, b))")
	}
	if bv, ok := g.constBigIntBin(x); ok {
		return bv
	}
	evs := g.seq([]ast.Expr{x.Left, x.Right}, func(i int, prev []ev) ty {
		if i == 1 {
			return prev[0].t
		}
		return tNone
	})
	l, r := evs[0], evs[1]
	if sv, ok := g.binarySym(x, l, r); ok {
		return sv
	}
	if bv, ok := g.bigIntBinary(x, l, r); ok {
		return bv
	}
	if tv, ok := g.tapeBinary(x, l, r); ok {
		return tv
	}
	if nv, ok := g.numBinary(x, x.Op, l, r, x.Right); ok {
		return nv
	}
	if !l.t.eq(r.t) {
		g.fail(x, "operator %s needs operands of one type (got %s and %s)", x.Op, l.t, r.t)
	}
	t := l.t
	cmp := map[string]bool{"<": true, "<=": true, ">": true, ">=": true}
	switch x.Op {
	case "==", "!=":
		switch t.k {
		case kInt, kFloat, kBool, kString, kStatus:
			return ev{s: fmt.Sprintf("(%s %s %s)", l.s, x.Op, r.s), t: tBool}
		case kList, kRec, kADT, kTuple, kMap, kCert:
			eqFn := "noeEq"
			if t.hasNew(g) {
				eqFn = "noeEqX"
			}
			s := fmt.Sprintf("%s(%s, %s)", eqFn, l.s, r.s)
			if x.Op == "!=" {
				s = "(!" + s + ")"
			}
			return ev{s: s, t: tBool}
		}
	case "<", "<=", ">", ">=":
		if cmp[x.Op] && (t.k == kInt || t.k == kFloat || t.k == kString) {
			return ev{s: fmt.Sprintf("(%s %s %s)", l.s, x.Op, r.s), t: tBool}
		}
	case "+", "-", "*", "/", "%", "^":
		switch t.k {
		case kInt:
			fn := map[string]string{"+": "noeAddI", "-": "noeSubI", "*": "noeMulI", "/": "noeDivI", "%": "noeModI", "^": "noePowI"}[x.Op]
			return ev{s: fmt.Sprintf("%s(%s, %s)", fn, l.s, r.s), t: tInt}
		case kFloat:
			switch x.Op {
			case "+", "-":
				return ev{s: fmt.Sprintf("(%s %s %s)", l.s, x.Op, r.s), t: tFloat}
			case "*":
				// explicit conversion forbids FMA fusion, keeping results bit-identical to the interpreter
				return ev{s: fmt.Sprintf("float64(%s * %s)", l.s, r.s), t: tFloat}
			case "/":
				return ev{s: fmt.Sprintf("noeDivF(%s, %s)", l.s, r.s), t: tFloat}
			case "%":
				return ev{s: fmt.Sprintf("noeModF(%s, %s)", l.s, r.s), t: tFloat}
			case "^":
				return ev{s: fmt.Sprintf("math.Pow(%s, %s)", l.s, r.s), t: tFloat}
			}
		case kString:
			if x.Op == "+" {
				return ev{s: fmt.Sprintf("(%s + %s)", l.s, r.s), t: tString}
			}
		}
	}
	g.fail(x, "operator %s is not supported on %s", x.Op, t)
	return ev{}
}

// disp renders a value as the string println would print (Noether Display).
func (g *gen) disp(v ev) string {
	for t := v.t; ; {
		if t.k == kCiv {
			g.fail(nil, "displaying a Complex[Interval] value is not supported by Go codegen")
		}
		if t.k != kList {
			break
		}
		t = *t.elem
	}
	switch v.t.k {
	case kInt:
		return "strconv.FormatInt(" + v.s + ", 10)"
	case kFloat:
		return "noeFmtF(" + v.s + ")"
	case kBool:
		return "strconv.FormatBool(" + v.s + ")"
	case kString:
		return v.s
	case kUnit:
		return "\"()\""
	case kRat:
		return "noeRStr(" + v.s + ")"
	case kBigInt:
		return "(" + v.s + ").String()"
	case kCx, kCf, kQty, kStatus, kCert, kADT, kTuple, kMap:
		return "(" + v.s + ").noeFmt()"
	}
	if v.t.hasNew(g) {
		return "noeDispX(" + v.s + ")"
	}
	return "noeDisp(" + v.s + ")"
}

func (g *gen) call(x *ast.CallExpr, hint ty) ev {
	if len(x.TypeArgs) > 0 {
		g.fail(x, "explicit type arguments (turbofish) are not supported")
	}
	id, ok := x.Callee.(*ast.IdentExpr)
	if !ok {
		callee := g.expr(x.Callee, tNone)
		return g.callFnValue(callee, x)
	}
	name := id.Name
	if s := g.lookup(name); s != nil && s.t.k == kFn {
		return g.callFnValue(ev{s: s.goName, t: s.t}, x)
	}
	if v, ok := g.variants[name]; ok && g.lookup(name) == nil {
		return g.variantCall(x, v)
	}
	if ufd, ok := g.untypedFns[name]; ok && g.lookup(name) == nil {
		return g.callUntypedFn(name, ufd, x)
	}
	if sig, ok := g.fns[name]; ok {
		if g.lookup(name) == nil {
			if len(x.Args) != len(sig.params) {
				g.fail(x, "function %s expects %d arguments, got %d", name, len(sig.params), len(x.Args))
			}
			evs := g.seq(x.Args, func(i int, _ []ev) ty { return sig.params[i] })
			parts := make([]string, len(evs))
			for i, v := range evs {
				cv, ok := g.coerce(v, sig.params[i])
				if !ok {
					g.fail(x, "argument %d of %s: expected %s, got %s", i+1, name, sig.params[i], v.t)
				}
				parts[i] = cv.s
			}
			call := fmt.Sprintf("%s(%s)", sig.goName, strings.Join(parts, ", "))
			if sig.ret.k == kUnit {
				g.w("%s", call)
				return g.unitEv()
			}
			return ev{s: call, t: sig.ret}
		}
	}
	arity := func(lo, hi int) {
		if len(x.Args) < lo || len(x.Args) > hi {
			g.fail(x, "%s() expects %d..%d arguments, got %d", name, lo, hi, len(x.Args))
		}
	}
	// Arguments are evaluated exactly once (the extended-number lowering and the legacy lowering
	// share the cached result so side effects and temporaries are never duplicated).
	var cachedArgs []ev
	haveArgs := false
	args := func(h func(i int, prev []ev) ty) []ev {
		if !haveArgs {
			cachedArgs = g.seq(x.Args, h)
			haveArgs = true
		}
		return cachedArgs
	}
	if ev, ok := g.callExt(x, name, args, hint); ok {
		return ev
	}
	if nv, ok := g.callNum(x, name, args); ok {
		return nv
	}
	need := func(v ev, k kind, what string) {
		if v.t.k != k {
			g.fail(x, "%s() %s must be %s, got %s", name, what, ty{k: k}, v.t)
		}
	}
	switch name {
	case "println", "print":
		evs := args(nil)
		parts := make([]string, len(evs))
		for i, v := range evs {
			parts[i] = g.disp(v)
		}
		call := "noePrint(" + strconv.FormatBool(name == "println")
		for _, p := range parts {
			call += ", " + p
		}
		g.w("%s)", call)
		return g.unitEv()
	case "assert":
		arity(1, 2)
		evs := args(nil)
		need(evs[0], kBool, "condition")
		msg := "\"assertion failed\""
		if len(evs) == 2 {
			msg = g.disp(evs[1])
		}
		g.w("noeAssert(%s, %s)", evs[0].s, msg)
		return g.unitEv()
	case "assert_eq":
		arity(2, 3)
		evs := args(func(i int, prev []ev) ty {
			if i == 1 {
				return prev[0].t
			}
			return tNone
		})
		if (evs[0].t.k == kBigInt && evs[1].t.k == kInt) || (evs[0].t.k == kInt && evs[1].t.k == kBigInt) {
			evs[0] = g.toBigInt(evs[0])
			evs[1] = g.toBigInt(evs[1])
		}
		if !evs[0].t.eq(evs[1].t) {
			g.fail(x, "assert_eq operands must share a type (got %s and %s)", evs[0].t, evs[1].t)
		}
		msg := `""`
		if len(evs) == 3 {
			msg = "\": \" + " + g.disp(evs[2])
		}
		if evs[0].t.k == kBigInt {
			g.w("noeAssert(noeBigCmp(%s, %s) == 0, \"assert_eq failed: \" + (%s).String() + \" != \" + (%s).String() + %s)", evs[0].s, evs[1].s, evs[0].s, evs[1].s, msg)
			return g.unitEv()
		}
		fn := "noeAssertEq"
		if evs[0].t.hasNew(g) {
			fn = "noeAssertEqX"
		}
		g.w("%s(%s, %s, %s)", fn, evs[0].s, evs[1].s, msg)
		return g.unitEv()
	case "abs":
		arity(1, 1)
		v := args(nil)[0]
		switch v.t.k {
		case kInt:
			return ev{s: "noeAbsI(" + v.s + ")", t: tInt}
		case kFloat:
			return ev{s: "math.Abs(" + v.s + ")", t: tFloat}
		}
		g.fail(x, "abs() supports Int and Float, got %s", v.t)
	case "min", "max":
		arity(2, 2)
		evs := args(func(i int, prev []ev) ty {
			if i == 1 {
				return prev[0].t
			}
			return tNone
		})
		if !evs[0].t.eq(evs[1].t) || (evs[0].t.k != kInt && evs[0].t.k != kFloat && evs[0].t.k != kString) {
			g.fail(x, "%s() needs two Int, Float or String operands of one type", name)
		}
		fn := "noeMin"
		if name == "max" {
			fn = "noeMax"
		}
		return ev{s: fmt.Sprintf("%s(%s, %s)", fn, evs[0].s, evs[1].s), t: evs[0].t}
	case "sqrt":
		arity(1, 1)
		v := args(nil)[0]
		if v.t.k == kSym {
			return ev{s: "noeSymSqrt(" + v.s + ")", t: tSym}
		}
		if v.t.k != kFloat {
			g.fail(x, "sqrt() is supported on Float only (Noether returns an Interval for Int), got %s", v.t)
		}
		return ev{s: "noeSqrtF(" + v.s + ")", t: tFloat}
	case "pow":
		arity(2, 2)
		evs := args(nil)
		switch {
		case evs[0].t.k == kInt && evs[1].t.k == kInt:
			return ev{s: fmt.Sprintf("noePowI(%s, %s)", evs[0].s, evs[1].s), t: tInt}
		case evs[0].t.k == kFloat && evs[1].t.k == kFloat:
			return ev{s: fmt.Sprintf("math.Pow(%s, %s)", evs[0].s, evs[1].s), t: tFloat}
		case evs[0].t.k == kFloat && evs[1].t.k == kInt:
			return ev{s: fmt.Sprintf("math.Pow(%s, float64(%s))", evs[0].s, evs[1].s), t: tFloat}
		}
		g.fail(x, "pow() unsupported for (%s, %s)", evs[0].t, evs[1].t)
	case "len":
		arity(1, 1)
		v := args(nil)[0]
		switch v.t.k {
		case kList:
			return ev{s: "int64(len(" + v.s + "))", t: tInt}
		case kString:
			return ev{s: "noeStrLen(" + v.s + ")", t: tInt}
		case kMap:
			return ev{s: v.s + ".Len()", t: tInt}
		}
		g.fail(x, "len() supports [T], String and Map, got %s", v.t)
	case "str":
		arity(1, 1)
		v := args(nil)[0]
		return ev{s: g.disp(v), t: tString}
	case "to_float":
		arity(1, 1)
		v := args(nil)[0]
		switch v.t.k {
		case kInt:
			return ev{s: "float64(" + v.s + ")", t: tFloat}
		case kFloat:
			return v
		case kRat:
			return ev{s: "noeRToF(" + v.s + ")", t: tFloat}
		}
		g.fail(x, "to_float() supports Int, Rat and Float, got %s", v.t)
	case "floor", "ceil":
		arity(1, 1)
		v := args(nil)[0]
		switch v.t.k {
		case kInt:
			return v
		case kFloat:
			fn := "math.Floor"
			if name == "ceil" {
				fn = "math.Ceil"
			}
			return ev{s: "int64(" + fn + "(" + v.s + "))", t: tInt}
		}
		g.fail(x, "%s() supports Int and Float, got %s", name, v.t)
	case "idiv", "floor_div", "gcd":
		arity(2, 2)
		evs := args(nil)
		need(evs[0], kInt, "first argument")
		need(evs[1], kInt, "second argument")
		fn := map[string]string{"idiv": "noeIdivI", "floor_div": "noeFloorDivI", "gcd": "noeGcd"}[name]
		return ev{s: fmt.Sprintf("%s(%s, %s)", fn, evs[0].s, evs[1].s), t: tInt}
	case "push":
		arity(2, 2)
		evs := args(func(i int, prev []ev) ty {
			if i == 0 {
				return hint
			}
			if prev[0].t.k == kList {
				return *prev[0].t.elem
			}
			return tNone
		})
		need(evs[0], kList, "first argument")
		if evs[0].t.elem.k == kUnk && evs[0].t.elem.unk.res == nil {
			r := evs[1].t.refine()
			evs[0].t.elem.unk.res = &r
		}
		pv, pok := g.coerce(evs[1], *evs[0].t.elem)
		if !pok {
			g.fail(x, "push() element type mismatch: %s vs %s", evs[1].t, evs[0].t.elem)
		}
		lt := listOf(joinQty(evs[0].t.elem.refine(), pv.t))
		return ev{s: fmt.Sprintf("noePush(%s, %s)", evs[0].s, pv.s), t: lt}
	case "range":
		arity(2, 2)
		evs := args(nil)
		need(evs[0], kInt, "start")
		need(evs[1], kInt, "end")
		return ev{s: fmt.Sprintf("noeRange(%s, %s)", evs[0].s, evs[1].s), t: listOf(tInt)}
	}
	g.fail(x, "call to %s: not a user-defined function and not a supported builtin (supported builtins: %s)", name, strings.Join(SupportedBuiltins(), ", "))
	return ev{}
}

// SupportedBuiltins lists the builtin functions the Go backend implements.
func SupportedBuiltins() []string {
	b := []string{"println", "print", "assert", "assert_eq", "abs", "min", "max", "sqrt", "pow", "len", "str",
		"to_float", "floor", "ceil", "idiv", "floor_div", "gcd", "push", "range",
		"int", "rat", "num", "den", "complex", "complex_f64", "c_re", "c_im", "c_conj", "c_abs2", "c_abs", "c_arg", "c_exp", "c_sqrt",
		"map", "filter", "fold", "par_map", "par_range", "par_reduce", "ilog2",
		"xgcd", "mod_inv", "pow_mod", "is_prime", "prime_cert", "prime_gaps",
		"collatz_steps", "collatz_sieve", "collatz_range", "verify_cert", "ramsey_cnf", "schur_cnf", "solve_cnf", "poly_eq", "verify_sos", "bisect_root", "lo", "hi", "interval", "buckingham_pi", "euler_lagrange", "legendre", "hamilton_eqs", "poisson", "grobner", "ideal_mem", "nullstellensatz", "mat_det", "mat_inv", "mat_charpoly", "krawczyk_solve",
		"smt_solve", "bmc_check", "synthesize", "rev_grad", "dual", "dual_val", "dual_deriv", "sin", "cos", "tan", "exp", "ln", "log", "tanh", "sinh", "cosh", "atan",
		"plot_curve_svg", "plot_heatmap_svg", "plot_svg", "ode_enclose", "navier_stokes_2d", "pde_heat_1d", "midpoint", "iv_pi", "iv_e",
		"pauli_x", "pauli_y", "pauli_z", "kron", "commutator", "is_hermitian", "is_unitary", "expect", "heisenberg_check", "complex_iv",
		"schrodinger_split_step", "schrodinger_cn"}
	sort.Strings(b)
	return b
}

// ---- statement-ish expressions (if / match / block) ----

// valueOfStmt lowers an if/match/block used as a value into statements assigning a temporary.
func (g *gen) valueOfStmt(e ast.Expr, hint ty) ev {
	name := g.tmp()
	tg := &target{kind: tgAssign, name: name, hint: hint}
	body := g.capture(func() { g.tail(e, tg) })
	if tg.rt.k == kNone || tg.rt.k == kUnit {
		g.buf.WriteString(body)
		return g.unitEv()
	}
	g.w("var %s %s", name, tg.rt.goType(g))
	g.buf.WriteString(body)
	return ev{s: name, t: tg.rt}
}

func (g *gen) deliver(v ev, tg *target) {
	switch tg.kind {
	case tgNone:
		if !v.lit && v.t.k != kUnit {
			g.w("_ = %s", v.s)
		}
	case tgRet:
		if !g.stepNoRet {
			g.stepAdd(g.stepDebt + 1)
		}
		if g.fnRet.k == kUnit || v.t.k == kUnit {
			g.w("return")
			return
		}
		cv, ok := g.coerce(v, g.fnRet)
		if !ok {
			g.buf.WriteString("")
			panic(cgError{fmt.Sprintf("function result type mismatch: declared %s, body yields %s", g.fnRet, v.t)})
		}
		g.w("return %s", cv.s)
	case tgAssign:
		if v.t.k == kUnit {
			if tg.rt.k == kNone {
				tg.rt = tUnit
			}
			return
		}
		if tg.rt.k == kNone || tg.rt.k == kUnit {
			if tg.hint.k == kRat && v.t.k == kInt {
				v = g.toRat(v)
			}
			tg.rt = v.t
		} else if tg.rt.k == kRat && v.t.k == kInt {
			v = g.toRat(v)
		} else if !v.t.eq(tg.rt) {
			panic(cgError{fmt.Sprintf("the branches of an if/match yield different types (%s and %s); annotate the binding to fix one type", tg.rt, v.t)})
		} else if tg.rt.k == kQty {
			tg.rt = joinQty(tg.rt, v.t)
		}
		g.w("%s = %s", tg.name, v.s)
	}
}

func (g *gen) tail(e ast.Expr, tg *target) {
	switch x := e.(type) {
	case *ast.IfExpr:
		g.ifStmt(x, tg)
	case *ast.MatchExpr:
		g.matchStmt(x, tg)
	case *ast.Block:
		g.w("{")
		g.block(x, tg)
		g.w("}")
	default:
		g.stepAdd(stepExprCost(e))
		if ce, ok := e.(*ast.CallExpr); ok && g.steps != nil && g.steps.tails[ce] {
			g.stepNoRet = true
		}
		v := g.expr(e, tg.hint)
		g.deliver(v, tg)
		g.stepNoRet = false
	}
}

func (g *gen) block(b *ast.Block, tg *target) {
	if b == nil {
		return
	}
	g.push()
	var pops []int
	tailPop, end := 0, 0
	if g.stepOn {
		pops, tailPop, end = stepBlockOverhead(b)
	}
	for i, st := range b.Stmts {
		if g.stepOn {
			g.stepAdd(pops[i])
		}
		g.stmt(st)
	}
	if b.Tail != nil {
		g.stepAdd(tailPop)
		g.tail(b.Tail, tg)
	}
	g.stepAdd(end)
	g.pop()
}

func (g *gen) cond(e ast.Expr) ev {
	c := g.expr(e, tBool)
	if c.t.k != kBool {
		g.fail(e, "condition must be Bool, got %s", c.t)
	}
	return c
}

func (g *gen) ifStmt(ie *ast.IfExpr, tg *target) {
	if g.stepOn {
		g.ifStmtSteps(ie, tg)
		return
	}
	c := g.cond(ie.Cond)
	g.w("if %s {", c.s)
	g.block(ie.Then, tg)
	closes := 1
	for cur := ie.Else; cur != nil; {
		switch el := cur.(type) {
		case *ast.Block:
			g.w("} else {")
			g.block(el, tg)
			cur = nil
		case *ast.IfExpr:
			var c2 ev
			pre := g.capture(func() { c2 = g.cond(el.Cond) })
			if pre == "" {
				g.w("} else if %s {", c2.s)
				g.block(el.Then, tg)
				cur = el.Else
			} else {
				g.w("} else {")
				g.buf.WriteString(pre)
				g.w("if %s {", c2.s)
				g.block(el.Then, tg)
				closes++
				cur = el.Else
			}
		default:
			g.fail(cur, "unsupported else branch %T", cur)
		}
	}
	for i := 0; i < closes; i++ {
		g.w("}")
	}
}

// ---- match ----

type bind struct {
	name string
	t    ty
	src  string
}

func (g *gen) patCond(p ast.Pattern, subj ev, binds *[]bind) string {
	switch x := p.(type) {
	case *ast.WildcardPat:
		return "true"
	case *ast.IdentPat:
		if subj.t.k == kADT {
			if vi, ok := g.variants[x.Name]; ok && vi.adtName == subj.t.name && !vi.isTuple && !vi.isRecord {
				return fmt.Sprintf("(%s.tag == %d)", subj.s, vi.tag)
			}
		}
		*binds = append(*binds, bind{x.Name, subj.t, subj.s})
		return "true"
	case *ast.VariantPat:
		if subj.t.k != kADT {
			g.fail(p, "variant pattern %s against non-ADT type %s", x.Name, subj.t)
		}
		vi, ok := g.variants[x.Name]
		if !ok || vi.adtName != subj.t.name {
			g.fail(p, "unknown variant %s for ADT %s", x.Name, subj.t.name)
		}
		if len(x.Args) != len(vi.tupleTypes) {
			g.fail(p, "variant pattern %s expects %d argument(s), got %d", x.Name, len(vi.tupleTypes), len(x.Args))
		}
		conds := []string{fmt.Sprintf("(%s.tag == %d)", subj.s, vi.tag)}
		for i, ap := range x.Args {
			sub := ev{s: fmt.Sprintf("%s.v%d_%d", subj.s, vi.tag, i), t: vi.tupleTypes[i], lit: true}
			c := g.patCond(ap, sub, binds)
			if c != "true" {
				conds = append(conds, c)
			}
		}
		return "(" + strings.Join(conds, " && ") + ")"
	case *ast.TuplePat:
		if subj.t.k != kTuple {
			g.fail(p, "tuple pattern against non-tuple type %s", subj.t)
		}
		if len(x.Elems) != len(subj.t.elems) {
			g.fail(p, "tuple pattern arity %d does not match %s", len(x.Elems), subj.t)
		}
		var conds []string
		for i, ep := range x.Elems {
			sub := ev{s: fmt.Sprintf("%s.F%d", subj.s, i), t: subj.t.elems[i], lit: true}
			c := g.patCond(ep, sub, binds)
			if c != "true" {
				conds = append(conds, c)
			}
		}
		if len(conds) == 0 {
			return "true"
		}
		return "(" + strings.Join(conds, " && ") + ")"
	case *ast.LitPat:
		v := g.expr(x.Value, subj.t)
		if subj.t.k == kRat && v.t.k == kInt {
			v = g.toRat(v)
		}
		if subj.t.k == kBigInt && v.t.k == kInt {
			v = g.toBigInt(v)
		}
		if !v.t.eq(subj.t) {
			g.fail(p, "literal pattern of type %s against %s", v.t, subj.t)
		}
		switch subj.t.k {
		case kInt, kFloat, kBool, kString, kStatus:
			return fmt.Sprintf("(%s == %s)", subj.s, v.s)
		case kRat, kBigInt:
			return fmt.Sprintf("(%s.Cmp(%s) == 0)", subj.s, v.s)
		}
		g.fail(p, "literal pattern on %s", subj.t)
	case *ast.OrPat:
		var parts []string
		for _, a := range x.Alts {
			var inner []bind
			parts = append(parts, g.patCond(a, subj, &inner))
			if len(inner) > 0 {
				g.fail(p, "bindings inside or-patterns are not supported")
			}
		}
		return "(" + strings.Join(parts, " || ") + ")"
	}
	g.fail(p, "pattern %T is not supported (supported: _, name, literals, a | b)", p)
	return ""
}

func (g *gen) matchStmt(m *ast.MatchExpr, tg *target) {
	subj := g.expr(m.Target, tNone)
	if !subj.lit {
		t := g.tmp()
		g.w("%s := %s", t, subj.s)
		subj = ev{s: t, t: subj.t, lit: true}
	}
	done := g.tmp()
	g.w("%s := false", done)
	for _, arm := range m.Arms {
		var binds []bind
		cond := g.patCond(arm.Pattern, subj, &binds)
		g.w("if !%s && %s {", done, cond)
		g.push()
		for _, b := range binds {
			s := g.declare(b.name, b.t)
			g.w("%s := %s", s.goName, b.src)
			g.w("_ = %s", s.goName)
		}
		closes := 1
		if arm.Guard != nil {
			c := g.cond(arm.Guard)
			g.w("if %s {", c.s)
			closes++
		}
		g.w("%s = true", done)
		g.tail(arm.Body, tg)
		for i := 0; i < closes; i++ {
			g.w("}")
		}
		g.pop()
	}
	g.w("if !%s {", done)
	g.w("noeFail(\"E_MATCH_NONEXHAUSTIVE\", \"no match arm matched\")")
	g.w("}")
}

// ---- statements ----

func (g *gen) declareLet(name string, te ast.TypeExpr, value ast.Expr, n ast.Node, mutable bool) {
	hint := tNone
	if te != nil {
		hint = g.tyOf(te)
	}
	v := g.expr(value, hint)
	t := v.t
	if hint.k != kNone {
		cv, ok := g.coerce(v, hint)
		if !ok {
			g.fail(n, "let %s: declared %s but value is %s", name, hint, v.t)
		}
		v = cv
		t = hint
		if hint.k == kQty {
			t = v.t
		}
	}
	if mutable && t.k == kQty {
		// a reassignable binding can later hold a magnitude of another kind (Int vs scaled Rat)
		t.qe = kNone
	}
	if g.atTop() {
		if _, dup := g.scopes[0][name]; dup {
			g.fail(n, "top-level binding %s is declared twice (shadowing at top level is not supported)", name)
		}
		s := g.declare(name, t)
		g.globals = append(g.globals, fmt.Sprintf("var %s %s", s.goName, t.goType(g)))
		g.w("%s = %s", s.goName, v.s)
		return
	}
	s := g.declare(name, t)
	g.w("%s := %s", s.goName, v.s)
	g.w("_ = %s", s.goName)
}

func (g *gen) lvalue(e ast.Expr) (string, ty) {
	switch x := e.(type) {
	case *ast.IdentExpr:
		s := g.lookup(x.Name)
		if s == nil {
			g.fail(e, "assignment to undefined %s", x.Name)
		}
		return s.goName, s.t
	case *ast.FieldExpr:
		base, bt := g.lvalue(x.Target)
		if bt.k != kRec {
			g.fail(e, "field assignment on non-record")
		}
		for _, f := range g.recs[bt.name].fields {
			if f.name == x.Field {
				return base + "." + f.goName, f.t
			}
		}
		g.fail(e, "record %s has no field %s", bt.name, x.Field)
	case *ast.IndexExpr:
		g.fail(e, "index assignment is rejected by Noether (immutable lists); use push/functional updates")
	}
	g.fail(e, "unsupported assignment target %T", e)
	return "", tNone
}

func (g *gen) stmt(n ast.Node) {
	switch s := n.(type) {
	case *ast.LetDecl:
		if g.stepOn {
			g.stepAdd(stepExprCost(s.Value))
		}
		g.declareLet(s.Name, s.Type, s.Value, n, s.Mutable)
		if g.stepOn {
			g.stepAdd(1)
		}
	case *ast.SymDecl:
		for _, nm := range s.Names {
			symObj := g.declare(nm, tSym)
			g.w("%s := noeSymVar(%q)", symObj.goName, nm)
		}
	case *ast.ConstDecl:
		if g.stepOn {
			g.stepAdd(stepExprCost(s.Value))
		}
		g.declareLet(s.Name, s.Type, s.Value, n, false)
		if g.stepOn {
			g.stepAdd(1)
		}
	case *ast.AssignStmt:
		if g.stepOn {
			if id, ok := s.Target.(*ast.IdentExpr); ok && g.stepLocal(id.Name) && stepSmallInc(id.Name, s.Value) {
				g.stepAdd(1)
			} else {
				g.stepAdd(stepExprCost(s.Value) + 1)
			}
		}
		lv, lt := g.lvalue(s.Target)
		v := g.expr(s.Value, lt)
		cv, ok := g.coerce(v, lt)
		if !ok {
			g.fail(n, "assignment type mismatch: %s = %s", lt, v.t)
		}
		g.w("%s = %s", lv, cv.s)
	case *ast.ReturnStmt:
		if !g.inFn {
			g.fail(n, "return outside a function")
		}
		if g.stepOn {
			if s.Value == nil {
				g.stepAdd(2)
			} else if ce, ok := s.Value.(*ast.CallExpr); ok && g.steps.tails[ce] {
				g.stepAdd(stepExprCost(s.Value)) // TAIL_CALL replaces CALL + RETURN
			} else {
				g.stepAdd(stepExprCost(s.Value) + 1)
			}
		}
		if s.Value == nil || g.fnRet.k == kUnit {
			if s.Value != nil {
				g.expr(s.Value, tNone)
			}
			g.w("return")
			return
		}
		v := g.expr(s.Value, g.fnRet)
		if g.fnRet.k == kNone {
			g.fnRet = v.t
			g.w("return %s", v.s)
			return
		}
		cv, ok := g.coerce(v, g.fnRet)
		if !ok {
			g.fail(n, "return type mismatch: declared %s, got %s", g.fnRet, v.t)
		}
		g.w("return %s", cv.s)
	case *ast.BreakStmt:
		g.w("break")
	case *ast.ContinueStmt:
		g.w("continue")
	case *ast.WhileStmt:
		if g.stepOn {
			g.whileSteps(s)
			return
		}
		var c ev
		pre := g.capture(func() { c = g.cond(s.Cond) })
		if pre == "" {
			g.w("for %s {", c.s)
		} else {
			g.w("for {")
			g.buf.WriteString(pre)
			g.w("if !(%s) {", c.s)
			g.w("break")
			g.w("}")
		}
		g.block(s.Body, &target{kind: tgNone})
		g.w("}")
	case *ast.ForStmt:
		g.forStmt(s)
	case *ast.ExprStmt:
		g.tail(s.Expr, &target{kind: tgNone})
	case *ast.TheoremDecl:
		g.w("// theorem %s: verified by the Noether kernel (not re-proved or enforced in Go)", s.Name)
	case *ast.TestDecl:
		g.w("// test %q: skipped by Go codegen (run with 'noether test')", s.Name)
	case *ast.BenchDecl:
		g.w("// bench %q: skipped by Go codegen", s.Name)
	default:
		g.fail(n, "unsupported statement %T", n)
	}
}

func (g *gen) forStmt(s *ast.ForStmt) {
	if be, ok := s.Iter.(*ast.BinaryExpr); ok && (be.Op == ".." || be.Op == "..=") {
		evs := g.seq([]ast.Expr{be.Left, be.Right}, nil)
		if evs[0].t.k != kInt || evs[1].t.k != kInt {
			g.fail(s, "range bounds must be Int")
		}
		lo, hi := g.tmp(), g.tmp()
		g.w("%s, %s := %s, %s", lo, hi, evs[0].s, evs[1].s)
		g.push()
		v := g.declare(s.Var, tInt)
		op := "<"
		if be.Op == "..=" {
			op = "<="
		}
		g.w("for %s := %s; %s %s %s; %s++ {", v.goName, lo, v.goName, op, hi, v.goName)
		g.w("_ = %s", v.goName)
		g.block(s.Body, &target{kind: tgNone})
		g.w("}")
		g.pop()
		return
	}
	it := g.expr(s.Iter, tNone)
	if it.t.k != kList {
		g.fail(s, "for-in supports Int ranges (a..b, a..=b) and [T] lists, got %s", it.t)
	}
	g.push()
	v := g.declare(s.Var, *it.t.elem)
	g.w("for _, %s := range %s {", v.goName, it.s)
	g.w("_ = %s", v.goName)
	g.block(s.Body, &target{kind: tgNone})
	g.w("}")
	g.pop()
}
