package codegen

import (
	"fmt"
	"math"
	"math/big"
	"strconv"
	"strings"

	"noether/internal/ast"
)

// adtVariant describes one variant of a non-generic ADT sum type.
type adtVariant struct {
	adtName    string
	name       string
	tag        int
	isTuple    bool
	isRecord   bool
	tupleTypes []ty
	fields     []recField
}

type adtInfo struct {
	name     string
	goName   string
	variants []*adtVariant
	decl     *ast.TypeDecl
}

type tupleInfo struct {
	key    string
	goName string
	elems  []ty
}

// ---- ADT codegen ----

func (g *gen) adtDecl(ai *adtInfo) string {
	var b strings.Builder
	fmt.Fprintf(&b, "type %s struct {\n\ttag int\n", ai.goName)
	hasNew := false
	for _, v := range ai.variants {
		for i, ft := range v.tupleTypes {
			fmt.Fprintf(&b, "\tv%d_%d %s\n", v.tag, i, ft.goType(g))
			if ft.hasNew(g) {
				hasNew = true
			}
		}
		for _, f := range v.fields {
			fmt.Fprintf(&b, "\tv%d_%s %s\n", v.tag, f.goName, f.t.goType(g))
			if f.t.hasNew(g) {
				hasNew = true
			}
		}
	}
	b.WriteString("}\n\n")
	repr := "noeRepr"
	if hasNew {
		repr = "noeReprX"
	}
	fmt.Fprintf(&b, "func (a %s) noeFmt() string {\n\tswitch a.tag {\n", ai.goName)
	for _, v := range ai.variants {
		fmt.Fprintf(&b, "\tcase %d:\n", v.tag)
		switch {
		case v.isTuple && len(v.tupleTypes) > 0:
			fmt.Fprintf(&b, "\t\treturn %q", v.name+"(")
			for i := range v.tupleTypes {
				sep := ", "
				if i == 0 {
					sep = ""
				}
				fmt.Fprintf(&b, " + %q + %s(a.v%d_%d)", sep, repr, v.tag, i)
			}
			b.WriteString(" + \")\"\n")
		case v.isRecord && len(v.fields) > 0:
			fmt.Fprintf(&b, "\t\treturn %q", v.name+" { ")
			for i, f := range v.fields {
				sep := ", "
				if i == 0 {
					sep = ""
				}
				fmt.Fprintf(&b, " + %q + %s(a.v%d_%s)", sep+f.name+": ", repr, v.tag, f.goName)
			}
			b.WriteString(" + \" }\"\n")
		default:
			fmt.Fprintf(&b, "\t\treturn %q\n", v.name)
		}
	}
	b.WriteString("\t}\n\treturn \"\"\n}\n\n")
	eqFn := "noeEq"
	if hasNew {
		eqFn = "noeEqX"
	}
	fmt.Fprintf(&b, "func (a %s) noeEq(o any) bool {\n\ty, ok := o.(%s)\n\tif !ok || a.tag != y.tag {\n\t\treturn false\n\t}\n\tswitch a.tag {\n", ai.goName, ai.goName)
	for _, v := range ai.variants {
		fmt.Fprintf(&b, "\tcase %d:\n\t\treturn true", v.tag)
		for i := range v.tupleTypes {
			fmt.Fprintf(&b, " && %s(a.v%d_%d, y.v%d_%d)", eqFn, v.tag, i, v.tag, i)
		}
		for _, f := range v.fields {
			fmt.Fprintf(&b, " && %s(a.v%d_%s, y.v%d_%s)", eqFn, v.tag, f.goName, v.tag, f.goName)
		}
		b.WriteString("\n")
	}
	b.WriteString("\t}\n\treturn false\n}\n\n")
	return b.String()
}

func (g *gen) variantCall(x *ast.CallExpr, v *adtVariant) ev {
	if !v.isTuple {
		g.fail(x, "variant %s is not a tuple variant", v.name)
	}
	if len(x.Args) != len(v.tupleTypes) {
		g.fail(x, "variant %s expects %d argument(s), got %d", v.name, len(v.tupleTypes), len(x.Args))
	}
	evs := g.seq(x.Args, func(i int, _ []ev) ty { return v.tupleTypes[i] })
	ai := g.adts[v.adtName]
	parts := []string{fmt.Sprintf("tag: %d", v.tag)}
	for i, a := range evs {
		ca, ok := g.coerce(a, v.tupleTypes[i])
		if !ok {
			g.fail(x, "variant %s arg %d expects %s, got %s", v.name, i+1, v.tupleTypes[i], a.t)
		}
		parts = append(parts, fmt.Sprintf("v%d_%d: %s", v.tag, i, ca.s))
	}
	return ev{s: ai.goName + "{" + strings.Join(parts, ", ") + "}", t: ty{k: kADT, name: v.adtName}}
}

func (g *gen) variantRecordLit(x *ast.RecordExpr, v *adtVariant) ev {
	if !v.isRecord {
		g.fail(x, "variant %s is not a record variant", v.name)
	}
	var exprs []ast.Expr
	fieldFor := map[int]recField{}
	for i, fi := range x.Fields {
		var rf *recField
		for j := range v.fields {
			if v.fields[j].name == fi.Name {
				rf = &v.fields[j]
			}
		}
		if rf == nil {
			g.fail(x, "variant %s has no field %s", v.name, fi.Name)
		}
		fieldFor[i] = *rf
		if fi.Value == nil {
			exprs = append(exprs, &ast.IdentExpr{Name: fi.Name, Span: fi.Span})
		} else {
			exprs = append(exprs, fi.Value)
		}
	}
	if len(x.Fields) != len(v.fields) {
		g.fail(x, "variant %s literal must initialise all %d fields", v.name, len(v.fields))
	}
	evs := g.seq(exprs, func(i int, _ []ev) ty { return fieldFor[i].t })
	ai := g.adts[v.adtName]
	parts := []string{fmt.Sprintf("tag: %d", v.tag)}
	for i, a := range evs {
		ca, ok := g.coerce(a, fieldFor[i].t)
		if !ok {
			g.fail(x, "variant %s field %s expects %s, got %s", v.name, fieldFor[i].name, fieldFor[i].t, a.t)
		}
		parts = append(parts, fmt.Sprintf("v%d_%s: %s", v.tag, fieldFor[i].goName, ca.s))
	}
	return ev{s: ai.goName + "{" + strings.Join(parts, ", ") + "}", t: ty{k: kADT, name: v.adtName}}
}

// ---- Tuple codegen ----

func (g *gen) tupleGoName(t ty) string {
	key := t.String()
	if ti, ok := g.tuples[key]; ok {
		return ti.goName
	}
	name := fmt.Sprintf("noeTup%d", len(g.tupleOrder)+1)
	ti := &tupleInfo{key: key, goName: name, elems: append([]ty(nil), t.elems...)}
	g.tuples[key] = ti
	g.tupleOrder = append(g.tupleOrder, key)
	return name
}

func (g *gen) tupleDecl(ti *tupleInfo) string {
	var b strings.Builder
	fmt.Fprintf(&b, "type %s struct {\n", ti.goName)
	hasNew := false
	for i, et := range ti.elems {
		fmt.Fprintf(&b, "\tF%d %s\n", i, et.goType(g))
		if et.hasNew(g) {
			hasNew = true
		}
	}
	b.WriteString("}\n\n")
	repr := "noeRepr"
	eqFn := "noeEq"
	if hasNew {
		repr = "noeReprX"
		eqFn = "noeEqX"
	}
	fmt.Fprintf(&b, "func (t %s) noeFmt() string {\n\treturn \"(\"", ti.goName)
	for i := range ti.elems {
		sep := ", "
		if i == 0 {
			sep = ""
		}
		fmt.Fprintf(&b, " + %q + %s(t.F%d)", sep, repr, i)
	}
	if len(ti.elems) == 1 {
		b.WriteString(" + \",\"")
	}
	b.WriteString(" + \")\"\n}\n\n")
	fmt.Fprintf(&b, "func (t %s) noeEq(o any) bool {\n\ty, ok := o.(%s)\n\treturn ok", ti.goName, ti.goName)
	for i := range ti.elems {
		fmt.Fprintf(&b, " && %s(t.F%d, y.F%d)", eqFn, i, i)
	}
	b.WriteString("\n}\n\n")
	return b.String()
}

func (g *gen) tupleLit(x *ast.TupleExpr, hint ty) ev {
	if len(x.Elems) == 0 {
		return g.unitEv()
	}
	evs := g.seq(x.Elems, func(i int, _ []ev) ty {
		if hint.k == kTuple && i < len(hint.elems) {
			return hint.elems[i]
		}
		return tNone
	})
	elems := make([]ty, len(evs))
	parts := make([]string, len(evs))
	for i, a := range evs {
		elems[i] = a.t
		parts[i] = fmt.Sprintf("F%d: %s", i, a.s)
	}
	tt := tupleOf(elems)
	gn := g.tupleGoName(tt)
	return ev{s: gn + "{" + strings.Join(parts, ", ") + "}", t: tt}
}

// ---- Map codegen ----

func (g *gen) mapLit(x *ast.MapExpr, hint ty) ev {
	if len(x.Entries) == 0 {
		if hint.k != kMap {
			g.fail(x, "cannot infer key/value types of an empty map; add a type annotation")
		}
		return ev{s: fmt.Sprintf("noeNewMap[%s, %s]()", hint.key.goType(g), hint.val.goType(g)), t: hint}
	}
	var keyExprs, valExprs []ast.Expr
	for _, en := range x.Entries {
		keyExprs = append(keyExprs, en.Key)
		valExprs = append(valExprs, en.Value)
	}
	kevs := g.seq(keyExprs, func(_ int, prev []ev) ty {
		if len(prev) > 0 {
			return prev[0].t
		}
		if hint.k == kMap {
			return *hint.key
		}
		return tNone
	})
	vevs := g.seq(valExprs, func(_ int, prev []ev) ty {
		if len(prev) > 0 {
			return prev[0].t
		}
		if hint.k == kMap {
			return *hint.val
		}
		return tNone
	})
	kt := kevs[0].t
	vt := vevs[0].t
	switch kt.k {
	case kInt, kFloat, kBool, kString, kStatus:
	default:
		g.fail(x, "map key type %s is not comparable in Go codegen", kt)
	}
	for i := range kevs {
		if !kevs[i].t.eq(kt) {
			g.fail(x, "map keys must share one type (got %s and %s)", kt, kevs[i].t)
		}
		cv, ok := g.coerce(vevs[i], vt)
		if !ok {
			g.fail(x, "map values must share one type (got %s and %s)", vt, vevs[i].t)
		}
		vevs[i] = cv
	}
	mt := mapOf(kt, vt)
	tmp := g.tmp()
	g.w("%s := noeNewMap[%s, %s]()", tmp, kt.goType(g), vt.goType(g))
	for i := range kevs {
		g.w("%s.Set(%s, %s)", tmp, kevs[i].s, vevs[i].s)
	}
	return ev{s: tmp, t: mt, lit: true}
}

// ---- Closure / Lambda codegen ----

func (g *gen) lambdaExpr(x *ast.LambdaExpr, hint ty) ev {
	paramTypes := make([]ty, len(x.Params))
	for i, p := range x.Params {
		if p.Type != nil {
			paramTypes[i] = g.tyOf(p.Type)
		} else if hint.k == kFn && i < len(hint.params) && hint.params[i].k != kNone {
			paramTypes[i] = hint.params[i]
		} else {
			g.fail(x, "lambda parameter %s needs a type annotation or contextual function type", p.Name)
		}
	}
	retHint := tNone
	if x.ReturnType != nil {
		retHint = g.tyOf(x.ReturnType)
	} else if hint.k == kFn && hint.ret != nil && hint.ret.k != kNone {
		retHint = *hint.ret
	}

	oldInFn, oldFnRet := g.inFn, g.fnRet
	g.inFn = true
	g.fnRet = retHint
	g.push()
	var paramDecls []string
	for i, p := range x.Params {
		s := g.declare(p.Name, paramTypes[i])
		paramDecls = append(paramDecls, s.goName+" "+paramTypes[i].goType(g))
	}

	var retType ty
	var bodyCode string
	if retHint.k != kNone {
		retType = retHint
		bodyCode = g.capture(func() {
			if blk, ok := x.Body.(*ast.Block); ok {
				g.block(blk, &target{kind: tgRet})
			} else {
				g.tail(x.Body, &target{kind: tgRet})
			}
		})
	} else {
		var inferred ev
		bodyCode = g.capture(func() {
			if blk, ok := x.Body.(*ast.Block); ok {
				inferred = g.valueOfStmt(blk, tNone)
			} else {
				inferred = g.expr(x.Body, tNone)
			}
		})
		retType = inferred.t
		if retType.k == kNone {
			retType = tUnit
		}
		if retType.k != kUnit {
			bodyCode += "return " + inferred.s + "\n"
		}
	}

	g.pop()
	g.inFn, g.fnRet = oldInFn, oldFnRet

	ft := fnOf(paramTypes, retType)
	retSig := ""
	if retType.k != kUnit {
		retSig = " " + retType.goType(g)
	}
	tmp := g.tmp()
	g.w("%s := func(%s)%s {", tmp, strings.Join(paramDecls, ", "), retSig)
	g.buf.WriteString(bodyCode)
	g.w("}")
	return ev{s: tmp, t: ft, lit: true}
}

func (g *gen) callFnValue(callee ev, x *ast.CallExpr) ev {
	if callee.t.k != kFn {
		g.fail(x, "cannot call value of type %s", callee.t)
	}
	if len(x.Args) != len(callee.t.params) {
		g.fail(x, "function value expects %d argument(s), got %d", len(callee.t.params), len(x.Args))
	}
	evs := g.seq(x.Args, func(i int, _ []ev) ty { return callee.t.params[i] })
	parts := make([]string, len(evs))
	for i, a := range evs {
		ca, ok := g.coerce(a, callee.t.params[i])
		if !ok {
			g.fail(x, "argument %d: expected %s, got %s", i+1, callee.t.params[i], a.t)
		}
		parts[i] = ca.s
	}
	call := fmt.Sprintf("%s(%s)", callee.s, strings.Join(parts, ", "))
	if callee.t.ret.k == kUnit {
		g.w("%s", call)
		return g.unitEv()
	}
	return ev{s: call, t: *callee.t.ret}
}

// ---- Untyped function monomorphization ----

type monoSpec struct {
	fd     *ast.FnDecl
	goName string
	params []ty
	ret    ty
}

func (g *gen) callUntypedFn(name string, fd *ast.FnDecl, x *ast.CallExpr) ev {
	if len(x.Args) != len(fd.Params) {
		g.fail(x, "function %s expects %d argument(s), got %d", name, len(fd.Params), len(x.Args))
	}
	evs := g.seq(x.Args, func(i int, _ []ev) ty {
		if fd.Params[i].Type != nil {
			return g.tyOf(fd.Params[i].Type)
		}
		return tNone
	})
	paramTys := make([]ty, len(evs))
	keyParts := make([]string, len(evs))
	for i, a := range evs {
		if fd.Params[i].Type != nil {
			want := g.tyOf(fd.Params[i].Type)
			ca, ok := g.coerce(a, want)
			if !ok {
				g.fail(x, "argument %d of %s: expected %s, got %s", i+1, name, want, a.t)
			}
			evs[i] = ca
			paramTys[i] = want
		} else {
			paramTys[i] = a.t
		}
		keyParts[i] = paramTys[i].String()
	}
	ms := g.instantiateMono(name, fd, paramTys)
	parts := make([]string, len(evs))
	for i, a := range evs {
		parts[i] = a.s
	}
	call := fmt.Sprintf("%s(%s)", ms.goName, strings.Join(parts, ", "))
	if ms.ret.k == kUnit {
		g.w("%s", call)
		return g.unitEv()
	}
	return ev{s: call, t: ms.ret}
}

// ---- BigInt support ----

func (g *gen) toBigInt(v ev) ev {
	if v.t.k == kBigInt {
		return v
	}
	if v.t.k == kInt {
		return ev{s: "noeBigI(" + v.s + ")", t: tBigInt}
	}
	panic("codegen: toBigInt on non-int")
}

func parseIntLitBig(x *ast.IntLit) (*big.Int, bool) {
	raw := strings.ReplaceAll(x.Raw, "_", "")
	bi, ok := new(big.Int).SetString(raw, 0)
	return bi, ok
}

func (g *gen) constBigIntBin(x *ast.BinaryExpr) (ev, bool) {
	lx, lok := x.Left.(*ast.IntLit)
	rx, rok := x.Right.(*ast.IntLit)
	if !lok || !rok {
		return ev{}, false
	}
	a, ok1 := parseIntLitBig(lx)
	b, ok2 := parseIntLitBig(rx)
	if !ok1 || !ok2 {
		return ev{}, false
	}
	var res *big.Int
	switch x.Op {
	case "+":
		res = new(big.Int).Add(a, b)
	case "-":
		res = new(big.Int).Sub(a, b)
	case "*":
		res = new(big.Int).Mul(a, b)
	case "^":
		if b.Sign() < 0 || !b.IsInt64() || b.Int64() > 10000 {
			return ev{}, false
		}
		res = new(big.Int).Exp(a, b, nil)
	default:
		return ev{}, false
	}
	if res.IsInt64() {
		return ev{}, false
	}
	return ev{s: "noeBigStr(" + strconv.Quote(res.String()) + ")", t: tBigInt, lit: true}, true
}

func (g *gen) bigIntBinary(x *ast.BinaryExpr, l, r ev) (ev, bool) {
	if l.t.k != kBigInt && r.t.k != kBigInt {
		return ev{}, false
	}
	if (l.t.k != kBigInt && l.t.k != kInt) || (r.t.k != kBigInt && r.t.k != kInt) {
		return ev{}, false
	}
	lb, rb := g.toBigInt(l), g.toBigInt(r)
	switch x.Op {
	case "+":
		return ev{s: fmt.Sprintf("noeBigAdd(%s, %s)", lb.s, rb.s), t: tBigInt}, true
	case "-":
		return ev{s: fmt.Sprintf("noeBigSub(%s, %s)", lb.s, rb.s), t: tBigInt}, true
	case "*":
		return ev{s: fmt.Sprintf("noeBigMul(%s, %s)", lb.s, rb.s), t: tBigInt}, true
	case "%":
		return ev{s: fmt.Sprintf("noeBigMod(%s, %s)", lb.s, rb.s), t: tBigInt}, true
	case "^":
		return ev{s: fmt.Sprintf("noeBigPow(%s, %s)", lb.s, rb.s), t: tBigInt}, true
	case "/":
		return ev{s: fmt.Sprintf("noeBigDivRat(%s, %s)", lb.s, rb.s), t: tRat}, true
	case "==", "!=", "<", "<=", ">", ">=":
		return ev{s: fmt.Sprintf("(noeBigCmp(%s, %s) %s 0)", lb.s, rb.s, x.Op), t: tBool}, true
	}
	return ev{}, false
}

// ---- Synthetic builtin record types ----

func (g *gen) ensureBuiltinRec(name string, fields []recField) ty {
	if _, ok := g.recs[name]; !ok {
		g.recs[name] = &recInfo{name: name, goName: name, fields: fields}
	}
	return ty{k: kRec, name: name}
}

// ---- Extended builtins (HOFs, ilog2, Collatz, Prime, verify_cert) ----

func (g *gen) callExt(x *ast.CallExpr, name string, args func(func(int, []ev) ty) []ev, hint ty) (ev, bool) {
	if v, ok := g.callV2(x, name, args); ok {
		return v, true
	}
	if v, ok := g.callSym(x, name, args); ok {
		return v, true
	}
	switch name {
	case "assert_eq":
		if len(x.Args) < 2 || len(x.Args) > 3 {
			return ev{}, false
		}
		evs := args(func(i int, prev []ev) ty {
			if i == 1 {
				return prev[0].t
			}
			return tNone
		})
		if evs[0].t.k == kBigInt || evs[1].t.k == kBigInt {
			if (evs[0].t.k == kBigInt || evs[0].t.k == kInt) && (evs[1].t.k == kBigInt || evs[1].t.k == kInt) {
				a, b := g.toBigInt(evs[0]), g.toBigInt(evs[1])
				msg := `""`
				if len(evs) == 3 {
					msg = "\": \" + " + g.disp(evs[2])
				}
				g.w("noeAssert(noeBigCmp(%s, %s) == 0, \"assert_eq failed: \" + (%s).String() + \" != \" + (%s).String() + %s)", a.s, b.s, a.s, b.s, msg)
				return g.unitEv(), true
			}
		}
		return ev{}, false
	case "steps":
		if !g.stepOn || !isStepsCall(x) {
			g.fail(x, "steps() is only supported as a let initialiser inside a function covered by the VM opcode cost model")
		}
		return ev{s: "noeSteps", t: tInt}, true
	case "ilog2":
		if len(x.Args) != 1 {
			g.fail(x, "ilog2() expects 1 argument, got %d", len(x.Args))
		}
		v := args(nil)[0]
		switch v.t.k {
		case kInt:
			return ev{s: "noeIlog2(" + v.s + ")", t: tInt}, true
		case kBigInt:
			return ev{s: "noeIlog2Big(" + v.s + ")", t: tInt}, true
		}
		g.fail(x, "ilog2() expects Int, got %s", v.t)
	case "map", "par_map":
		if name == "map" && len(x.Args) != 2 {
			g.fail(x, "map() expects 2 arguments, got %d", len(x.Args))
		}
		if name == "par_map" && (len(x.Args) < 2 || len(x.Args) > 3) {
			g.fail(x, "par_map() expects 2 or 3 arguments, got %d", len(x.Args))
		}
		evs := args(func(i int, prev []ev) ty {
			if i == 1 && prev[0].t.k == kList {
				return fnOf([]ty{*prev[0].t.elem}, tNone)
			}
			if i == 2 {
				return tInt
			}
			return tNone
		})
		if evs[0].t.k != kList || evs[1].t.k != kFn || len(evs[1].t.params) != 1 {
			g.fail(x, "%s() expects ([T], fn(T) -> R), got (%s, %s)", name, evs[0].t, evs[1].t)
		}
		if len(evs) == 3 && evs[2].t.k != kInt {
			g.fail(x, "par_map() workers argument must be Int, got %s", evs[2].t)
		}
		fn := "noeMapFn"
		if name == "par_map" {
			fn = "noeParMapFn"
		}
		return ev{s: fmt.Sprintf("%s(%s, %s)", fn, evs[0].s, evs[1].s), t: listOf(*evs[1].t.ret)}, true
	case "filter":
		if len(x.Args) != 2 {
			g.fail(x, "filter() expects 2 arguments, got %d", len(x.Args))
		}
		evs := args(func(i int, prev []ev) ty {
			if i == 1 && prev[0].t.k == kList {
				return fnOf([]ty{*prev[0].t.elem}, tBool)
			}
			return tNone
		})
		if evs[0].t.k != kList || evs[1].t.k != kFn || len(evs[1].t.params) != 1 || evs[1].t.ret.k != kBool {
			g.fail(x, "filter() expects ([T], fn(T) -> Bool), got (%s, %s)", evs[0].t, evs[1].t)
		}
		return ev{s: fmt.Sprintf("noeFilterFn(%s, %s)", evs[0].s, evs[1].s), t: evs[0].t}, true
	case "fold", "par_reduce":
		if name == "fold" && len(x.Args) != 3 {
			g.fail(x, "fold() expects 3 arguments, got %d", len(x.Args))
		}
		if name == "par_reduce" && (len(x.Args) < 3 || len(x.Args) > 4) {
			g.fail(x, "par_reduce() expects 3 or 4 arguments, got %d", len(x.Args))
		}
		evs := args(func(i int, prev []ev) ty {
			if i == 2 && prev[0].t.k == kList {
				return fnOf([]ty{prev[1].t, *prev[0].t.elem}, prev[1].t)
			}
			if i == 3 {
				return tInt
			}
			return tNone
		})
		if evs[0].t.k != kList || evs[2].t.k != kFn || len(evs[2].t.params) != 2 {
			g.fail(x, "%s() expects ([T], A, fn(A, T) -> A), got (%s, %s, %s)", name, evs[0].t, evs[1].t, evs[2].t)
		}
		return ev{s: fmt.Sprintf("noeFoldFn(%s, %s, %s)", evs[0].s, evs[1].s, evs[2].s), t: evs[1].t}, true
	case "par_range":
		if len(x.Args) < 3 || len(x.Args) > 4 {
			g.fail(x, "par_range() expects 3 or 4 arguments, got %d", len(x.Args))
		}
		evs := args(func(i int, _ []ev) ty {
			if i == 2 {
				return fnOf([]ty{tInt}, tNone)
			}
			return tInt
		})
		if evs[0].t.k != kInt || evs[1].t.k != kInt || evs[2].t.k != kFn || len(evs[2].t.params) != 1 {
			g.fail(x, "par_range() expects (Int, Int, fn(Int) -> R)")
		}
		return ev{s: fmt.Sprintf("noeParRangeFn(%s, %s, %s)", evs[0].s, evs[1].s, evs[2].s), t: listOf(*evs[2].t.ret)}, true
	case "ramsey_cnf":
		if len(x.Args) != 3 {
			g.fail(x, "ramsey_cnf() expects 3 arguments, got %d", len(x.Args))
		}
		evs := args(nil)
		if evs[0].t.k != kInt || evs[1].t.k != kInt || evs[2].t.k != kInt {
			g.fail(x, "ramsey_cnf() expects (Int, Int, Int)")
		}
		rt := g.ensureBuiltinRec("noeRamseyCNFRec", []recField{
			{name: "vars", goName: "vars", t: listOf(tString)},
			{name: "clauses", goName: "clauses", t: listOf(listOf(tInt))},
			{name: "num_vars", goName: "num_vars", t: tInt},
			{name: "num_clauses", goName: "num_clauses", t: tInt},
		})
		return ev{s: fmt.Sprintf("noeRamseyCNF(%s, %s, %s)", evs[0].s, evs[1].s, evs[2].s), t: rt}, true
	case "schur_cnf":
		if len(x.Args) != 2 {
			g.fail(x, "schur_cnf() expects 2 arguments, got %d", len(x.Args))
		}
		evs := args(nil)
		if evs[0].t.k != kInt || evs[1].t.k != kInt {
			g.fail(x, "schur_cnf() expects (Int, Int)")
		}
		rt := g.ensureBuiltinRec("noeSchurCNFRec", []recField{
			{name: "vars", goName: "vars", t: tInt},
			{name: "num_vars", goName: "num_vars", t: tInt},
			{name: "num_clauses", goName: "num_clauses", t: tInt},
			{name: "clauses", goName: "clauses", t: listOf(listOf(tInt))},
		})
		return ev{s: fmt.Sprintf("noeSchurCNF(%s, %s)", evs[0].s, evs[1].s), t: rt}, true
	case "solve_cnf":
		if len(x.Args) != 2 {
			g.fail(x, "solve_cnf() expects 2 arguments, got %d", len(x.Args))
		}
		evs := args(nil)
		if evs[0].t.k != kInt || !evs[1].t.eq(listOf(listOf(tInt))) {
			g.fail(x, "solve_cnf() expects (Int, [[Int]]), got (%s, %s)", evs[0].t, evs[1].t)
		}
		rt := g.satResultType()
		return ev{s: fmt.Sprintf("noeSolveCNF(%s, %s, nil)", evs[0].s, evs[1].s), t: rt}, true
	case "gcd":
		if len(x.Args) != 2 {
			return ev{}, false
		}
		evs := args(nil)
		if evs[0].t.k == kBigInt || evs[1].t.k == kBigInt {
			lb, rb := g.toBigInt(evs[0]), g.toBigInt(evs[1])
			return ev{s: fmt.Sprintf("noeGcdBig(%s, %s)", lb.s, rb.s), t: tBigInt}, true
		}
		return ev{}, false
	case "xgcd":
		if len(x.Args) != 2 {
			g.fail(x, "xgcd() expects 2 arguments, got %d", len(x.Args))
		}
		evs := args(nil)
		if evs[0].t.k == kBigInt || evs[1].t.k == kBigInt {
			lb, rb := g.toBigInt(evs[0]), g.toBigInt(evs[1])
			tt := tupleOf([]ty{tBigInt, tBigInt, tBigInt})
			gn := g.tupleGoName(tt)
			tmp := g.tmp()
			g.w("%s_0, %s_1, %s_2 := noeXgcdBig(%s, %s)", tmp, tmp, tmp, lb.s, rb.s)
			return ev{s: fmt.Sprintf("%s{F0: %s_0, F1: %s_1, F2: %s_2}", gn, tmp, tmp, tmp), t: tt}, true
		}
		if evs[0].t.k == kInt && evs[1].t.k == kInt {
			tt := tupleOf([]ty{tInt, tInt, tInt})
			gn := g.tupleGoName(tt)
			tmp := g.tmp()
			g.w("%s_0, %s_1, %s_2 := noeXgcdI(%s, %s)", tmp, tmp, tmp, evs[0].s, evs[1].s)
			return ev{s: fmt.Sprintf("%s{F0: %s_0, F1: %s_1, F2: %s_2}", gn, tmp, tmp, tmp), t: tt}, true
		}
		g.fail(x, "xgcd() expects Int arguments, got (%s, %s)", evs[0].t, evs[1].t)
	case "mod_inv":
		if len(x.Args) != 2 {
			g.fail(x, "mod_inv() expects 2 arguments, got %d", len(x.Args))
		}
		evs := args(nil)
		if evs[0].t.k == kBigInt || evs[1].t.k == kBigInt {
			lb, rb := g.toBigInt(evs[0]), g.toBigInt(evs[1])
			return ev{s: fmt.Sprintf("noeModInvBig(%s, %s)", lb.s, rb.s), t: tBigInt}, true
		}
		if evs[0].t.k == kInt && evs[1].t.k == kInt {
			return ev{s: fmt.Sprintf("noeModInvI(%s, %s)", evs[0].s, evs[1].s), t: tInt}, true
		}
		g.fail(x, "mod_inv() expects Int arguments")
	case "pow_mod":
		if len(x.Args) != 3 {
			g.fail(x, "pow_mod() expects 3 arguments, got %d", len(x.Args))
		}
		evs := args(nil)
		if evs[0].t.k == kBigInt || evs[1].t.k == kBigInt || evs[2].t.k == kBigInt {
			a, b, m := g.toBigInt(evs[0]), g.toBigInt(evs[1]), g.toBigInt(evs[2])
			return ev{s: fmt.Sprintf("noePowModBig(%s, %s, %s)", a.s, b.s, m.s), t: tBigInt}, true
		}
		if evs[0].t.k == kInt && evs[1].t.k == kInt && evs[2].t.k == kInt {
			return ev{s: fmt.Sprintf("noePowModI(%s, %s, %s)", evs[0].s, evs[1].s, evs[2].s), t: tInt}, true
		}
		g.fail(x, "pow_mod() expects Int arguments")
	case "is_prime":
		if len(x.Args) != 1 {
			g.fail(x, "is_prime() expects 1 argument, got %d", len(x.Args))
		}
		v := args(nil)[0]
		rt := g.ensureBuiltinRec("noeIsPrimeRec", []recField{
			{name: "status", goName: "status", t: tString},
			{name: "cert", goName: "cert", t: tCert},
		})
		switch v.t.k {
		case kInt:
			return ev{s: "noeIsPrimeBig(noeBigI(" + v.s + "))", t: rt}, true
		case kBigInt:
			return ev{s: "noeIsPrimeBig(" + v.s + ")", t: rt}, true
		}
		g.fail(x, "is_prime() expects Int, got %s", v.t)
	case "prime_cert":
		if len(x.Args) < 1 || len(x.Args) > 2 {
			g.fail(x, "prime_cert() expects 1..2 arguments, got %d", len(x.Args))
		}
		v := args(nil)[0]
		rt := g.ensureBuiltinRec("noePrimeCertRec", []recField{
			{name: "status", goName: "status", t: tStatus},
			{name: "prime_status", goName: "prime_status", t: tString},
			{name: "cert", goName: "cert", t: tCert},
		})
		switch v.t.k {
		case kInt:
			return ev{s: "noePrimeCertBig(noeBigI(" + v.s + "))", t: rt}, true
		case kBigInt:
			return ev{s: "noePrimeCertBig(" + v.s + ")", t: rt}, true
		}
		g.fail(x, "prime_cert() expects Int, got %s", v.t)
	case "prime_gaps":
		if len(x.Args) != 2 {
			g.fail(x, "prime_gaps() expects 2 arguments, got %d", len(x.Args))
		}
		evs := args(nil)
		if evs[0].t.k != kInt || evs[1].t.k != kInt {
			g.fail(x, "prime_gaps() expects (Int, Int)")
		}
		rt := g.ensureBuiltinRec("noePrimeGapsRec", []recField{
			{name: "count", goName: "count", t: tInt},
			{name: "max_gap", goName: "max_gap", t: tInt},
			{name: "gap_start", goName: "gap_start", t: tInt},
			{name: "gap_end", goName: "gap_end", t: tInt},
		})
		return ev{s: fmt.Sprintf("noePrimeGaps(%s, %s)", evs[0].s, evs[1].s), t: rt}, true
	case "collatz_steps":
		if len(x.Args) != 1 {
			g.fail(x, "collatz_steps() expects 1 argument, got %d", len(x.Args))
		}
		v := args(nil)[0]
		if v.t.k != kInt {
			g.fail(x, "collatz_steps() expects Int, got %s", v.t)
		}
		rt := g.ensureBuiltinRec("noeCollatzStepsRec", []recField{
			{name: "steps", goName: "steps", t: tInt},
			{name: "peak", goName: "peak", t: tInt},
		})
		return ev{s: "noeCollatzSteps(" + v.s + ")", t: rt}, true
	case "collatz_sieve":
		if len(x.Args) != 1 {
			g.fail(x, "collatz_sieve() expects 1 argument, got %d", len(x.Args))
		}
		v := args(nil)[0]
		if v.t.k != kInt {
			g.fail(x, "collatz_sieve() expects Int, got %s", v.t)
		}
		rt := g.ensureBuiltinRec("noeCollatzSieveRec", []recField{
			{name: "k", goName: "k", t: tInt},
			{name: "rule_count", goName: "rule_count", t: tInt},
			{name: "covered_residues", goName: "covered_residues", t: tInt},
			{name: "total_residues", goName: "total_residues", t: tInt},
			{name: "rules", goName: "rules", t: listOf(tString)},
			{name: "status", goName: "status", t: tStatus},
			{name: "cert", goName: "cert", t: tCert},
		})
		return ev{s: "noeCollatzSieve(" + v.s + ")", t: rt}, true
	case "collatz_range":
		if len(x.Args) != 2 {
			g.fail(x, "collatz_range() expects 2 arguments, got %d", len(x.Args))
		}
		evs := args(nil)
		if evs[0].t.k != kInt || evs[1].t.k != kInt {
			g.fail(x, "collatz_range() expects (Int, Int)")
		}
		rt := g.ensureBuiltinRec("noeCollatzRangeRec", []recField{
			{name: "lo", goName: "lo", t: tInt},
			{name: "hi", goName: "hi", t: tInt},
			{name: "max_steps", goName: "max_steps", t: tInt},
			{name: "max_steps_n", goName: "max_steps_n", t: tInt},
			{name: "max_peak", goName: "max_peak", t: tInt},
			{name: "max_peak_n", goName: "max_peak_n", t: tInt},
			{name: "status", goName: "status", t: tStatus},
			{name: "cert", goName: "cert", t: tCert},
		})
		return ev{s: fmt.Sprintf("noeCollatzRange(%s, %s)", evs[0].s, evs[1].s), t: rt}, true
	case "verify_cert":
		if len(x.Args) != 1 {
			g.fail(x, "verify_cert() expects 1 argument, got %d", len(x.Args))
		}
		v := args(nil)[0]
		if v.t.k != kCert {
			g.fail(x, "verify_cert() expects Cert, got %s", v.t)
		}
		return ev{s: "noeVerifyCert(" + v.s + ")", t: tBool}, true
	}
	return ev{}, false
}

var _ = math.MaxInt64

// instantiateMono returns (emitting it on first use) the monomorphic instance of an untyped function
// for the given parameter types.
func (g *gen) instantiateMono(name string, fd *ast.FnDecl, paramTys []ty) *monoSpec {
	keyParts := make([]string, len(paramTys))
	for i, pt := range paramTys {
		keyParts[i] = pt.String()
	}
	key := name + "(" + strings.Join(keyParts, ",") + ")"
	ms, ok := g.monos[key]
	if !ok {
		goName := mangle(name) + fmt.Sprintf("_m%d", len(g.monoOrder)+1)
		for g.pkg[goName] {
			goName += "_"
		}
		g.pkg[goName] = true
		retTy := tNone
		if fd.ReturnType != nil {
			retTy = g.tyOf(fd.ReturnType)
		}
		ms = &monoSpec{fd: fd, goName: goName, params: paramTys, ret: retTy}
		g.monos[key] = ms
		g.monoOrder = append(g.monoOrder, key)

		oldInFn, oldFnRet, oldUsed, oldScopes := g.inFn, g.fnRet, g.used, g.scopes
		g.inFn = true
		g.fnRet = retTy
		g.used = map[string]bool{}
		for k := range g.pkg {
			g.used[k] = true
		}
		g.scopes = []map[string]*sym{g.scopes[0], {}}
		var paramDecls []string
		for i, p := range fd.Params {
			s := g.declare(p.Name, paramTys[i])
			paramDecls = append(paramDecls, s.goName+" "+paramTys[i].goType(g))
		}
		var bodyCode string
		if retTy.k != kNone {
			bodyCode = g.capture(func() { g.block(fd.Body, &target{kind: tgRet}) })
		} else {
			retName := g.tmp()
			tg := &target{kind: tgAssign, name: retName}
			bodyCode = g.capture(func() {
				g.block(fd.Body, tg)
			})
			if tg.rt.k != kNone && tg.rt.k != kUnit {
				ms.ret = tg.rt
				bodyCode = fmt.Sprintf("var %s %s\n%sreturn %s\n", retName, ms.ret.goType(g), bodyCode, retName)
			} else if g.fnRet.k != kNone && g.fnRet.k != kUnit {
				ms.ret = g.fnRet
				bodyCode = bodyCode + fmt.Sprintf("panic(\"noether: function %s ended without a value\")\n", name)
			} else {
				ms.ret = tUnit
			}
		}
		g.inFn, g.fnRet, g.used, g.scopes = oldInFn, oldFnRet, oldUsed, oldScopes

		retSig := ""
		if ms.ret.k != kUnit {
			retSig = " " + ms.ret.goType(g)
		}
		var fnBuf strings.Builder
		fmt.Fprintf(&fnBuf, "func %s(%s)%s {\n%s", ms.goName, strings.Join(paramDecls, ", "), retSig, bodyCode)
		if ms.ret.k != kUnit && retTy.k != kNone {
			fmt.Fprintf(&fnBuf, "panic(\"noether: function %s ended without a value\")\n", name)
		}
		fnBuf.WriteString("}\n\n")
		g.monoCode.WriteString(fnBuf.String())
	}
	return ms
}
