package codegen

import (
	"fmt"
	"strings"

	"noether/internal/ast"
)

func (g *gen) toSym(v ev, n ast.Node) ev {
	switch v.t.k {
	case kSym:
		return v
	case kInt:
		return ev{s: "noeSymI(" + v.s + ")", t: tSym}
	case kRat:
		return ev{s: "noeSymR(" + v.s + ")", t: tSym}
	case kBigInt:
		return ev{s: "noeSymR(new(noebig.Rat).SetInt(" + v.s + "))", t: tSym}
	}
	g.fail(n, "cannot convert %s to Sym", v.t)
	return ev{}
}

func (g *gen) binarySym(x *ast.BinaryExpr, l, r ev) (ev, bool) {
	if l.t.k != kSym && r.t.k != kSym {
		return ev{}, false
	}
	if x.Op == "^" {
		if l.t.k != kSym || r.t.k != kInt {
			g.fail(x, "symbolic exponentiation requires (Sym, Int), got (%s, %s)", l.t, r.t)
		}
		return ev{s: fmt.Sprintf("noeSymPow(%s, %s)", l.s, r.s), t: tSym}, true
	}
	ls := g.toSym(l, x)
	rs := g.toSym(r, x)
	switch x.Op {
	case "+":
		return ev{s: fmt.Sprintf("noeSymAdd(%s, %s)", ls.s, rs.s), t: tSym}, true
	case "-":
		return ev{s: fmt.Sprintf("noeSymSub(%s, %s)", ls.s, rs.s), t: tSym}, true
	case "*":
		return ev{s: fmt.Sprintf("noeSymMul(%s, %s)", ls.s, rs.s), t: tSym}, true
	case "/":
		return ev{s: fmt.Sprintf("noeSymDiv(%s, %s)", ls.s, rs.s), t: tSym}, true
	case "==":
		return ev{s: fmt.Sprintf("(%s).noeEq(%s)", ls.s, rs.s), t: tBool}, true
	case "!=":
		return ev{s: fmt.Sprintf("(!(%s).noeEq(%s))", ls.s, rs.s), t: tBool}, true
	}
	g.fail(x, "unsupported symbolic operator %s", x.Op)
	return ev{}, false
}

func (g *gen) callSym(x *ast.CallExpr, name string, args func(func(int, []ev) ty) []ev) (ev, bool) {
	switch name {
	case "poly_eq":
		if len(x.Args) != 2 {
			g.fail(x, "poly_eq() expects 2 arguments, got %d", len(x.Args))
		}
		evs := args(nil)
		ls := g.toSym(evs[0], x)
		rs := g.toSym(evs[1], x)
		rt := g.ensureBuiltinRec("noePolyEqRec", []recField{
			{name: "status", goName: "status", t: tStatus},
			{name: "residual", goName: "residual", t: tSym},
			{name: "witness", goName: "witness", t: tString},
			{name: "cert", goName: "cert", t: tCert},
		})
		return ev{s: fmt.Sprintf("noePolyEq(%s, %s)", ls.s, rs.s), t: rt}, true
	case "verify_sos":
		if len(x.Args) != 3 {
			g.fail(x, "verify_sos() expects 3 arguments, got %d", len(x.Args))
		}
		evs := args(nil)
		p := g.toSym(evs[0], x)
		termsEv := evs[1]
		if termsEv.t.k != kList || termsEv.t.elem.k != kTuple || len(termsEv.t.elem.elems) != 2 {
			g.fail(x, "verify_sos() arg 2 must be [(Rat, Sym)], got %s", termsEv.t)
		}
		lb, ok := g.coerce(evs[2], tRat)
		if !ok {
			g.fail(x, "verify_sos() arg 3 must be Rat/Int, got %s", evs[2].t)
		}
		tmpTerms := g.tmp()
		g.w("%s := make([]noeSosTerm, len(%s))", tmpTerms, termsEv.s)
		g.w("for _i, _t := range %s {", termsEv.s)
		cExpr := "_t.F0"
		if termsEv.t.elem.elems[0].k == kInt {
			cExpr = "noebig.NewRat(_t.F0, 1)"
		}
		g.w("%s[_i] = noeSosTerm{coeff: %s, poly: _t.F1}", tmpTerms, cExpr)
		g.w("}")
		rt := g.ensureBuiltinRec("noeSosRec", []recField{
			{name: "status", goName: "status", t: tStatus},
			{name: "cert", goName: "cert", t: tCert},
		})
		return ev{s: fmt.Sprintf("noeVerifySos(%s, %s, %s)", p.s, tmpTerms, lb.s), t: rt}, true
	case "bisect_root":
		if len(x.Args) != 5 {
			g.fail(x, "bisect_root() expects 5 arguments, got %d", len(x.Args))
		}
		evs := args(nil)
		f := g.toSym(evs[0], x)
		v := g.toSym(evs[1], x)
		lo, ok1 := g.coerce(evs[2], tRat)
		hi, ok2 := g.coerce(evs[3], tRat)
		tol, ok3 := g.coerce(evs[4], tRat)
		if !ok1 || !ok2 || !ok3 {
			g.fail(x, "bisect_root() lo, hi, tol must be Int or Rat")
		}
		rt := g.ensureBuiltinRec("noeRootRec", []recField{
			{name: "status", goName: "status", t: tStatus},
			{name: "root", goName: "root", t: tIv},
			{name: "width", goName: "width", t: tFloat},
			{name: "iters", goName: "iters", t: tInt},
			{name: "cert", goName: "cert", t: tCert},
		})
		return ev{s: fmt.Sprintf("noeBisectRoot(%s, %s, %s, %s, %s)", f.s, v.s, lo.s, hi.s, tol.s), t: rt}, true
	case "lo":
		if len(x.Args) != 1 {
			g.fail(x, "lo() expects 1 argument, got %d", len(x.Args))
		}
		v := args(nil)[0]
		if v.t.k != kIv {
			g.fail(x, "lo() expects Interval, got %s", v.t)
		}
		return ev{s: "(" + v.s + ").loF64()", t: tFloat}, true
	case "hi":
		if len(x.Args) != 1 {
			g.fail(x, "hi() expects 1 argument, got %d", len(x.Args))
		}
		v := args(nil)[0]
		if v.t.k != kIv {
			g.fail(x, "hi() expects Interval, got %s", v.t)
		}
		return ev{s: "(" + v.s + ").hiF64()", t: tFloat}, true
	case "interval":
		if len(x.Args) < 2 || len(x.Args) > 3 {
			g.fail(x, "interval() expects 2 or 3 arguments, got %d", len(x.Args))
		}
		evs := args(nil)
		if len(evs) == 3 {
			a, ok1 := g.coerce(evs[0], tRat)
			b, ok2 := g.coerce(evs[1], tRat)
			if ok1 && ok2 && evs[2].t.k == kInt {
				return ev{s: fmt.Sprintf("noeIvFromRatPrec(%s, %s, %s)", a.s, b.s, evs[2].s), t: tIv}, true
			}
		}
		a, ok1 := g.coerce(evs[0], tFloat)
		b, ok2 := g.coerce(evs[1], tFloat)
		if !ok1 || !ok2 {
			g.fail(x, "interval() expects numeric bounds")
		}
		return ev{s: fmt.Sprintf("noeIvFromF64(%s, %s)", a.s, b.s), t: tIv}, true
	case "grobner":
		if len(x.Args) != 3 {
			g.fail(x, "grobner() expects 3 arguments, got %d", len(x.Args))
		}
		evs := args(nil)
		rt := g.ensureBuiltinRec("noeGrobnerRec", []recField{
			{name: "order", goName: "order", t: tString},
			{name: "vars", goName: "vars", t: listOf(tString)},
			{name: "basis", goName: "basis", t: listOf(tSym)},
			{name: "count", goName: "count", t: tInt},
		})
		return ev{s: fmt.Sprintf("noeGrobner(%s, %s, %s)", evs[0].s, evs[1].s, evs[2].s), t: rt}, true
	case "ideal_mem":
		if len(x.Args) != 4 {
			g.fail(x, "ideal_mem() expects 4 arguments, got %d", len(x.Args))
		}
		evs := args(nil)
		goal := g.toSym(evs[2], x)
		rt := g.ensureBuiltinRec("noeIdealMemRec", []recField{
			{name: "member", goName: "member", t: tBool},
			{name: "cofactors", goName: "cofactors", t: listOf(tSym)},
			{name: "remainder", goName: "remainder", t: tSym},
			{name: "status", goName: "status", t: tStatus},
			{name: "cert", goName: "cert", t: tCert},
		})
		return ev{s: fmt.Sprintf("noeIdealMem(%s, %s, %s, %s)", evs[0].s, evs[1].s, goal.s, evs[3].s), t: rt}, true
	case "nullstellensatz":
		if len(x.Args) != 3 {
			g.fail(x, "nullstellensatz() expects 3 arguments, got %d", len(x.Args))
		}
		evs := args(nil)
		rt := g.ensureBuiltinRec("noeNullstellensatzRec", []recField{
			{name: "inconsistent", goName: "inconsistent", t: tBool},
			{name: "cofactors", goName: "cofactors", t: listOf(tSym)},
			{name: "status", goName: "status", t: tStatus},
			{name: "cert", goName: "cert", t: tCert},
		})
		return ev{s: fmt.Sprintf("noeNullstellensatz(%s, %s, %s)", evs[0].s, evs[1].s, evs[2].s), t: rt}, true
	case "mat_det":
		if len(x.Args) != 1 {
			g.fail(x, "mat_det() expects 1 argument, got %d", len(x.Args))
		}
		evs := args(nil)
		rt := g.ensureBuiltinRec("noeMatDetRec", []recField{
			{name: "det", goName: "det", t: tRat},
			{name: "status", goName: "status", t: tStatus},
			{name: "cert", goName: "cert", t: tCert},
		})
		return ev{s: fmt.Sprintf("noeMatDet(%s)", evs[0].s), t: rt}, true
	case "mat_inv":
		if len(x.Args) != 1 {
			g.fail(x, "mat_inv() expects 1 argument, got %d", len(x.Args))
		}
		evs := args(nil)
		rt := g.ensureBuiltinRec("noeMatInvRec", []recField{
			{name: "inv", goName: "inv", t: listOf(listOf(tRat))},
			{name: "status", goName: "status", t: tStatus},
			{name: "cert", goName: "cert", t: tCert},
		})
		return ev{s: fmt.Sprintf("noeMatInv(%s)", evs[0].s), t: rt}, true
	case "mat_charpoly":
		if len(x.Args) != 1 {
			g.fail(x, "mat_charpoly() expects 1 argument, got %d", len(x.Args))
		}
		evs := args(nil)
		rt := g.ensureBuiltinRec("noeMatCharpolyRec", []recField{
			{name: "coeffs", goName: "coeffs", t: listOf(tRat)},
			{name: "status", goName: "status", t: tStatus},
			{name: "cert", goName: "cert", t: tCert},
		})
		return ev{s: fmt.Sprintf("noeMatCharpoly(%s)", evs[0].s), t: rt}, true
	case "krawczyk_solve":
		if len(x.Args) != 3 {
			g.fail(x, "krawczyk_solve() expects 3 arguments, got %d", len(x.Args))
		}
		evs := args(nil)
		rt := g.ensureBuiltinRec("noeKrawczykRec", []recField{
			{name: "unique", goName: "unique", t: tBool},
			{name: "status", goName: "status", t: tStatus},
			{name: "iters", goName: "iters", t: tInt},
			{name: "box", goName: "box", t: listOf(tIv)},
			{name: "cert", goName: "cert", t: tCert},
		})
		return ev{s: fmt.Sprintf("noeKrawczykSolve(%s, %s, %s)", evs[0].s, evs[1].s, evs[2].s), t: rt}, true
	case "euler_lagrange":
		if len(x.Args) != 3 {
			g.fail(x, "euler_lagrange() expects 3 arguments, got %d", len(x.Args))
		}
		evs := args(nil)
		L := g.toSym(evs[0], x)
		if !evs[1].t.eq(listOf(tSym)) || !evs[2].t.eq(listOf(tSym)) {
			g.fail(x, "euler_lagrange() expects (Sym, [Sym], [Sym])")
		}
		return ev{s: fmt.Sprintf("noeEulerLagrange(%s, %s, %s)", L.s, evs[1].s, evs[2].s), t: listOf(tSym)}, true
	case "legendre":
		if len(x.Args) != 4 {
			g.fail(x, "legendre() expects 4 arguments, got %d", len(x.Args))
		}
		evs := args(nil)
		L := g.toSym(evs[0], x)
		if !evs[1].t.eq(listOf(tSym)) || !evs[2].t.eq(listOf(tSym)) || !evs[3].t.eq(listOf(tSym)) {
			g.fail(x, "legendre() expects (Sym, [Sym], [Sym], [Sym])")
		}
		return ev{s: fmt.Sprintf("noeLegendre(%s, %s, %s, %s)", L.s, evs[1].s, evs[2].s, evs[3].s), t: tSym}, true
	case "hamilton_eqs":
		if len(x.Args) != 3 {
			g.fail(x, "hamilton_eqs() expects 3 arguments, got %d", len(x.Args))
		}
		evs := args(nil)
		H := g.toSym(evs[0], x)
		if !evs[1].t.eq(listOf(tSym)) || !evs[2].t.eq(listOf(tSym)) {
			g.fail(x, "hamilton_eqs() expects (Sym, [Sym], [Sym])")
		}
		rt := g.ensureBuiltinRec("noeHamiltonEqsRec", []recField{
			{name: "qd", goName: "qd", t: listOf(tSym)},
			{name: "pd", goName: "pd", t: listOf(tSym)},
		})
		return ev{s: fmt.Sprintf("noeHamiltonEqs(%s, %s, %s)", H.s, evs[1].s, evs[2].s), t: rt}, true
	case "poisson":
		if len(x.Args) != 4 {
			g.fail(x, "poisson() expects 4 arguments, got %d", len(x.Args))
		}
		evs := args(nil)
		f := g.toSym(evs[0], x)
		gv := g.toSym(evs[1], x)
		if !evs[2].t.eq(listOf(tSym)) || !evs[3].t.eq(listOf(tSym)) {
			g.fail(x, "poisson() expects (Sym, Sym, [Sym], [Sym])")
		}
		return ev{s: fmt.Sprintf("noePoisson(%s, %s, %s, %s)", f.s, gv.s, evs[2].s, evs[3].s), t: tSym}, true
	case "buckingham_pi":
		if len(x.Args) != 1 {
			g.fail(x, "buckingham_pi() expects 1 argument, got %d", len(x.Args))
		}
		me, ok := x.Args[0].(*ast.MapExpr)
		if !ok {
			g.fail(x, "buckingham_pi() requires a map literal of dimensioned quantities")
		}
		var names []string
		var expRows []string
		for _, entry := range me.Entries {
			var kName string
			switch k := entry.Key.(type) {
			case *ast.IdentExpr:
				kName = k.Name
			case *ast.StringLit:
				kName = k.Value
			default:
				g.fail(entry.Key, "buckingham_pi() map keys must be identifiers or strings")
			}
			vev := g.expr(entry.Value, tNone)
			if vev.t.k != kQty {
				g.fail(entry.Value, "buckingham_pi() entries must be Qty values, got %s", vev.t)
			}
			dv := g.dimVecs[vev.t.dim]
			var row [7]string
			for i := 0; i < 7; i++ {
				if dv.SI[i] == nil {
					row[i] = "noebig.NewRat(0, 1)"
				} else {
					row[i] = fmt.Sprintf("noebig.NewRat(%d, %d)", dv.SI[i].Num().Int64(), dv.SI[i].Denom().Int64())
				}
			}
			names = append(names, fmt.Sprintf("%q", kName))
			expRows = append(expRows, "{"+strings.Join(row[:], ", ")+"}")
		}
		rt := g.ensureBuiltinRec("noeBuckinghamRec", []recField{
			{name: "rank", goName: "rank", t: tInt},
			{name: "num_groups", goName: "num_groups", t: tInt},
			{name: "formatted", goName: "formatted", t: listOf(tString)},
			{name: "status", goName: "status", t: tStatus},
			{name: "cert", goName: "cert", t: tCert},
		})
		return ev{s: fmt.Sprintf("noeBuckinghamPi([]string{%s}, [][7]*noebig.Rat{%s})", strings.Join(names, ", "), strings.Join(expRows, ", ")), t: rt}, true
	}
	return ev{}, false
}

func (g *gen) simulateExpr(x *ast.SimulateExpr) ev {
	sys := g.toSym(g.expr(x.System, tSym), x)
	method := `"yoshida4"`
	stateStr := "noeNewMap[string, float64]()"
	paramsStr := "noeNewMap[string, float64]()"
	dtStr := "0.01"
	stepsStr := "int64(100)"
	tolStr := "1e-3"
	toF := func(v ev, n ast.Node) string {
		switch v.t.k {
		case kFloat:
			return v.s
		case kInt:
			return "float64(" + v.s + ")"
		case kRat:
			return "noeRToF(" + v.s + ")"
		default:
			g.fail(n, "simulate numeric field expects Float, Int, or Rat, got %s", v.t)
			return "0"
		}
	}
	for _, fi := range x.Fields {
		v := g.expr(fi.Value, tNone)
		switch fi.Name {
		case "method":
			if v.t.k != kString {
				g.fail(fi.Value, "simulate method must be String")
			}
			method = v.s
		case "state":
			if v.t.k != kMap {
				g.fail(fi.Value, "simulate state must be Map")
			}
			stateStr = "noeMapToF64(" + v.s + ")"
		case "params":
			if v.t.k != kMap {
				g.fail(fi.Value, "simulate params must be Map")
			}
			paramsStr = "noeMapToF64(" + v.s + ")"
		case "dt":
			dtStr = toF(v, fi.Value)
		case "steps":
			if v.t.k != kInt {
				g.fail(fi.Value, "simulate steps must be Int")
			}
			stepsStr = v.s
		case "tol":
			tolStr = toF(v, fi.Value)
		case "invariants":
			// Evaluated for side-effect/type check; H and L are monitored automatically.
		}
	}
	rt := g.ensureBuiltinRec("noeSimRec", []recField{
		{name: "status", goName: "status", t: tStatus},
		{name: "method", goName: "method", t: tString},
		{name: "steps", goName: "steps", t: tInt},
		{name: "h0", goName: "h0", t: tFloat},
		{name: "h_end", goName: "h_end", t: tFloat},
		{name: "max_dh", goName: "max_dh", t: tFloat},
		{name: "end_dh", goName: "end_dh", t: tFloat},
		{name: "rel_drift", goName: "rel_drift", t: tFloat},
		{name: "drift_slope", goName: "drift_slope", t: tFloat},
		{name: "max_dp", goName: "max_dp", t: tFloat},
		{name: "max_dl", goName: "max_dl", t: tFloat},
		{name: "liouville_err", goName: "liouville_err", t: tFloat},
		{name: "symplectic_err", goName: "symplectic_err", t: tFloat},
		{name: "drift_violation", goName: "drift_violation", t: tBool},
		{name: "final_state", goName: "final_state", t: mapOf(tString, tFloat)},
		{name: "cert", goName: "cert", t: tCert},
	})
	return ev{s: fmt.Sprintf("noeSimulate(%s, %s, %s, %s, %s, %s, %s)", sys.s, method, stateStr, paramsStr, dtStr, stepsStr, tolStr), t: rt}
}
