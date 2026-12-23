package codegen

import (
	"fmt"
	"strings"

	"noether/internal/ast"
)

// emit_v2.go lowers the engine builtins (smt_solve, bmc_check, synthesize, ...) whose runtime is the
// vendored reference engine plus the glue in rtglue/*.txt. Their spec arguments are lowered into
// untyped Go values (noeSpec maps / []any lists / typed scalars) that the glue decodes exactly like the
// interpreter decodes its value.Value spec maps.

// specAny lowers an expression into a Go expression of dynamic type any.
func (g *gen) specAny(e ast.Expr) string {
	switch x := e.(type) {
	case *ast.MapExpr:
		var parts []string
		for _, en := range x.Entries {
			var key string
			switch k := en.Key.(type) {
			case *ast.IdentExpr:
				key = k.Name
			case *ast.StringLit:
				key = k.Value
			default:
				g.fail(en.Key, "spec map keys must be identifiers or string literals")
			}
			parts = append(parts, fmt.Sprintf("%q: %s", key, g.specAny(en.Value)))
		}
		return "noeSpec{" + strings.Join(parts, ", ") + "}"
	case *ast.ListExpr:
		parts := make([]string, len(x.Elems))
		for i, el := range x.Elems {
			parts[i] = g.specAny(el)
		}
		return "[]any{" + strings.Join(parts, ", ") + "}"
	}
	v := g.expr(e, tNone)
	switch v.t.k {
	case kInt:
		return "int64(" + v.s + ")"
	case kFloat:
		return "float64(" + v.s + ")"
	}
	return v.s
}

func (g *gen) callV2(x *ast.CallExpr, name string, args func(func(int, []ev) ty) []ev) (ev, bool) {
	switch name {
	case "rev_grad":
		return g.revGradCall(x), true
	case "dual", "dual_val", "dual_deriv":
		return g.dualCall(x, name, args), true
	case "sqrt", "sin", "cos", "tan", "exp", "ln", "log", "tanh", "sinh", "cosh", "atan":
		return g.transCall(x, name, args)
	case "pauli_x", "pauli_y", "pauli_z":
		if len(x.Args) != 0 {
			g.fail(x, "%s() expects 0 arguments, got %d", name, len(x.Args))
		}
		k := map[string]int{"pauli_x": 0, "pauli_y": 1, "pauli_z": 2}[name]
		return ev{s: fmt.Sprintf("noeQuant_Pauli(%d)", k), t: listOf(listOf(tCx))}, true
	case "kron", "commutator":
		evs := args(nil)
		if len(evs) != 2 {
			g.fail(x, "%s() expects 2 arguments, got %d", name, len(evs))
		}
		mode := g.qMode(x, evs[0].t)
		if !evs[0].t.eq(evs[1].t) {
			g.fail(x, "%s() cannot mix Complex matrix kinds (%s vs %s)", name, evs[0].t, evs[1].t)
		}
		op := "kron"
		if name == "commutator" {
			op = "comm"
		}
		return ev{s: fmt.Sprintf("noeQuant_Op2%s(%q, %s, %s)", mode, op, evs[0].s, evs[1].s), t: evs[0].t}, true
	case "is_hermitian", "is_unitary":
		evs := args(nil)
		if len(evs) != 1 {
			g.fail(x, "%s() expects 1 argument, got %d", name, len(evs))
		}
		mode := g.qMode(x, evs[0].t)
		rt := g.ensureGenRec("noeQuantChkRec", []recField{
			{name: "ok", goName: "ok", t: tBool},
			{name: "status", goName: "status", t: tStatus},
			{name: "cert", goName: "cert", t: tCert},
		})
		return ev{s: fmt.Sprintf("noeQuant_Chk%s(%v, %s)", mode, name == "is_hermitian", evs[0].s), t: rt}, true
	case "expect":
		evs := args(nil)
		if len(evs) != 2 {
			g.fail(x, "expect() expects 2 arguments, got %d", len(evs))
		}
		mode := g.qMode(x, evs[1].t)
		if !evs[0].t.eq(listOf(g.qElem(mode))) {
			g.fail(x, "expect() state vector must be a List of the matrix's complex kind, got %s", evs[0].t)
		}
		return ev{s: fmt.Sprintf("noeQuant_Expect%s(%s, %s)", mode, evs[0].s, evs[1].s), t: g.qElem(mode)}, true
	case "heisenberg_check":
		evs := args(nil)
		if len(evs) != 3 {
			g.fail(x, "heisenberg_check() expects 3 arguments, got %d", len(evs))
		}
		mode := g.qMode(x, evs[1].t)
		if !evs[1].t.eq(evs[2].t) || !evs[0].t.eq(listOf(g.qElem(mode))) {
			g.fail(x, "heisenberg_check() cannot mix Complex kinds")
		}
		rt := g.ensureGenRec("noeQuantHeisRec", []recField{
			{name: "ok", goName: "ok", t: tBool},
			{name: "tight", goName: "tight", t: tBool},
			{name: "status", goName: "status", t: tStatus},
			{name: "cert", goName: "cert", t: tCert},
		})
		return ev{s: fmt.Sprintf("noeQuant_Heis%s(%s, %s, %s)", mode, evs[0].s, evs[1].s, evs[2].s), t: rt}, true
	case "complex_iv":
		evs := args(nil)
		if len(evs) != 2 {
			g.fail(x, "complex_iv() expects 2 arguments, got %d", len(evs))
		}
		parts := make([]string, 2)
		for i, v := range evs {
			switch v.t.k {
			case kIv:
				parts[i] = v.s
			case kInt, kRat:
				parts[i] = "noeIvFromRat(" + g.toRat(v).s + ")"
			default:
				g.fail(x, "complex_iv() arg %d: cannot convert %s to Interval", i+1, v.t)
			}
		}
		return ev{s: fmt.Sprintf("noeQuant_CivMk(%s, %s)", parts[0], parts[1]), t: tCiv}, true
	case "schrodinger_split_step", "schrodinger_cn":
		if len(x.Args) != 1 {
			g.fail(x, "%s() expects 1 argument, got %d", name, len(x.Args))
		}
		rt := g.ensureGenRec("noeSchrodRec", []recField{
			{name: "status", goName: "status", t: tStatus},
			{name: "steps", goName: "steps", t: tInt},
			{name: "max_norm_err", goName: "max_norm_err", t: tFloat},
			{name: "unitarity_err", goName: "unitarity_err", t: tFloat},
			{name: "energy0", goName: "energy0", t: tFloat},
			{name: "max_energy_drift", goName: "max_energy_drift", t: tFloat},
			{name: "mean_x", goName: "mean_x", t: tFloat},
			{name: "prob", goName: "prob", t: listOf(tFloat)},
			{name: "x", goName: "x", t: listOf(tFloat)},
			{name: "cert", goName: "cert", t: tCert},
		})
		return ev{s: fmt.Sprintf("noeQuant_Schrod(%s, %v)", g.specAny(x.Args[0]), name == "schrodinger_split_step"), t: rt}, true
	case "navier_stokes_2d":
		if len(x.Args) != 1 {
			g.fail(x, "navier_stokes_2d() expects 1 argument, got %d", len(x.Args))
		}
		rt := g.ensureGenRec("noeNS2DRec", []recField{
			{name: "status", goName: "status", t: tStatus},
			{name: "scheme", goName: "scheme", t: tString},
			{name: "n", goName: "n", t: tInt},
			{name: "adv_cfl", goName: "adv_cfl", t: tFloat},
			{name: "diff_cfl", goName: "diff_cfl", t: tFloat},
			{name: "max_div", goName: "max_div", t: tFloat},
			{name: "energy0", goName: "energy0", t: tFloat},
			{name: "energy_end", goName: "energy_end", t: tFloat},
			{name: "energy_ratio", goName: "energy_ratio", t: tFloat},
			{name: "enstrophy0", goName: "enstrophy0", t: tFloat},
			{name: "enstrophy_end", goName: "enstrophy_end", t: tFloat},
			{name: "dissipation_err", goName: "dissipation_err", t: tFloat},
			{name: "exact_err", goName: "exact_err", t: tFloat},
			{name: "omega", goName: "omega", t: listOf(tFloat)},
			{name: "cert", goName: "cert", t: tCert},
		})
		return ev{s: "noeNavierStokes2D(" + g.specAny(x.Args[0]) + ")", t: rt}, true
	case "pde_heat_1d":
		if len(x.Args) != 1 {
			g.fail(x, "pde_heat_1d() expects 1 argument, got %d", len(x.Args))
		}
		rt := g.ensureGenRec("noePDE1DRec", []recField{
			{name: "status", goName: "status", t: tStatus},
			{name: "scheme", goName: "scheme", t: tString},
			{name: "cfl", goName: "cfl", t: tFloat},
			{name: "cfl_limit", goName: "cfl_limit", t: tFloat},
			{name: "exact_err", goName: "exact_err", t: tFloat},
			{name: "u", goName: "u", t: listOf(tFloat)},
			{name: "x", goName: "x", t: listOf(tFloat)},
			{name: "cert", goName: "cert", t: tCert},
		})
		return ev{s: "noePdeHeat1D(" + g.specAny(x.Args[0]) + ")", t: rt}, true
	case "midpoint":
		evs := args(nil)
		if len(evs) != 1 || evs[0].t.k != kIv {
			g.fail(x, "midpoint() expects Interval")
		}
		return ev{s: "noeIvMidpoint(" + evs[0].s + ")", t: tFloat}, true
	case "iv_pi", "iv_e":
		evs := args(nil)
		prec := "128"
		if len(evs) > 1 {
			g.fail(x, "%s() expects 0 or 1 argument(s), got %d", name, len(evs))
		}
		if len(evs) == 1 {
			if evs[0].t.k != kInt {
				g.fail(x, "%s() precision must be Int", name)
			}
			prec = "int64(" + evs[0].s + ")"
		}
		fn := map[string]string{"iv_pi": "noeIvConst(true, ", "iv_e": "noeIvConst(false, "}[name]
		return ev{s: fn + prec + ")", t: tIv}, true
	case "plot_curve_svg", "plot_heatmap_svg":
		if len(x.Args) != 1 {
			g.fail(x, "%s() expects 1 argument, got %d", name, len(x.Args))
		}
		fn := map[string]string{"plot_curve_svg": "noePlotCurveSVG", "plot_heatmap_svg": "noePlotHeatmapSVG"}[name]
		return ev{s: fn + "(" + g.specAny(x.Args[0]) + ")", t: tString}, true
	case "plot_svg":
		evs := args(nil)
		if len(evs) != 2 || evs[0].t.k != kString || evs[1].t.k != kString {
			g.fail(x, "plot_svg() expects (String, String)")
		}
		return ev{s: fmt.Sprintf("noePlotSVG(%s, %s)", evs[0].s, evs[1].s), t: tString}, true
	case "ode_enclose":
		if len(x.Args) != 1 {
			g.fail(x, "ode_enclose() expects 1 argument, got %d", len(x.Args))
		}
		rt := g.ensureGenRec("noeOdeRec", []recField{
			{name: "status", goName: "status", t: tStatus},
			{name: "verified", goName: "verified", t: tBool},
			{name: "steps", goName: "steps", t: tInt},
			{name: "t_end", goName: "t_end", t: tIv},
			{name: "y_end", goName: "y_end", t: listOf(tIv)},
			{name: "widths", goName: "widths", t: listOf(tFloat)},
			{name: "cert", goName: "cert", t: tCert},
		})
		return ev{s: "noeOdeEnclose(" + g.specAny(x.Args[0]) + ")", t: rt}, true
	case "smt_solve", "bmc_check", "synthesize":
		if len(x.Args) != 1 {
			g.fail(x, "%s() expects 1 argument, got %d", name, len(x.Args))
		}
		spec := g.specAny(x.Args[0])
		switch name {
		case "smt_solve":
			rt := g.ensureGenRec("noeSmtSolveRec", []recField{
				{name: "status", goName: "status", t: tStatus},
				{name: "sat", goName: "sat", t: tBool},
				{name: "model", goName: "model", t: mapOf(tString, tBool)},
				{name: "rat_env", goName: "rat_env", t: mapOf(tString, tRat)},
				{name: "lemmas", goName: "lemmas", t: tInt},
				{name: "rup_clauses", goName: "rup_clauses", t: tInt},
				{name: "cert", goName: "cert", t: tCert},
			})
			return ev{s: "noeSmtSolve(" + spec + ")", t: rt}, true
		case "bmc_check":
			rt := g.ensureGenRec("noeBmcRec", []recField{
				{name: "status", goName: "status", t: tStatus},
				{name: "mode", goName: "mode", t: tString},
				{name: "bound", goName: "bound", t: tInt},
				{name: "trace", goName: "trace", t: listOf(mapOf(tString, tBool))},
				{name: "failing_step", goName: "failing_step", t: tInt},
				{name: "cert", goName: "cert", t: tCert},
			})
			return ev{s: "noeBmcCheck(" + spec + ")", t: rt}, true
		default:
			rt := g.ensureGenRec("noeSynthRec", []recField{
				{name: "status", goName: "status", t: tStatus},
				{name: "candidate", goName: "candidate", t: tString},
				{name: "params", goName: "params", t: mapOf(tString, tInt)},
				{name: "iterations", goName: "iterations", t: tInt},
				{name: "counterexamples", goName: "counterexamples", t: tInt},
				{name: "cert", goName: "cert", t: tCert},
			})
			return ev{s: "noeSynthesize(" + spec + ")", t: rt}, true
		}
	}
	return ev{}, false
}

// ensureGenRec registers a builtin result record whose Go struct is generated into the program
// (with the usual noeFmt/noeEq methods), unlike ensureBuiltinRec whose struct lives in a fixed runtime.
func (g *gen) ensureGenRec(name string, fields []recField) ty {
	if _, ok := g.recs[name]; !ok {
		g.recs[name] = &recInfo{name: name, goName: name, fields: fields}
		g.recList = append(g.recList, name)
	}
	return ty{k: kRec, name: name}
}

// ---- reverse-mode AD, dual numbers, transcendental functions ----

func (g *gen) floatOf(v ev, n ast.Node) string {
	switch v.t.k {
	case kFloat:
		return v.s
	case kInt:
		return "float64(" + v.s + ")"
	case kRat:
		return "noeRToF(" + v.s + ")"
	}
	g.fail(n, "expected a number, got %s", v.t)
	return ""
}

func (g *gen) revGradCall(x *ast.CallExpr) ev {
	if len(x.Args) != 2 {
		g.fail(x, "rev_grad() expects 2 arguments, got %d", len(x.Args))
	}
	id, ok := x.Args[0].(*ast.IdentExpr)
	if !ok || g.lookup(id.Name) != nil {
		g.fail(x.Args[0], "rev_grad() supports a named function as its first argument")
	}
	var fexpr string
	if fd, ok := g.untypedFns[id.Name]; ok {
		if len(fd.Params) != 1 {
			g.fail(x.Args[0], "rev_grad() function must take one list argument")
		}
		ms := g.instantiateMono(id.Name, fd, []ty{listOf(tTape)})
		switch ms.ret.k {
		case kTape:
			fexpr = "func(ys []noeTape) noeTape { return " + ms.goName + "(ys) }"
		case kFloat:
			fexpr = "func(ys []noeTape) noeTape { return noeTpLift(ys[0], " + ms.goName + "(ys)) }"
		default:
			g.fail(x.Args[0], "rev_grad() function must return a scalar, got %s", ms.ret)
		}
	} else if sig, ok := g.fns[id.Name]; ok && len(sig.params) == 1 && sig.params[0].eq(listOf(tTape)) && sig.ret.k == kTape {
		fexpr = "func(ys []noeTape) noeTape { return " + sig.goName + "(ys) }"
	} else {
		g.fail(x.Args[0], "rev_grad(): %s is not a function this backend can differentiate", id.Name)
	}
	xs := g.expr(x.Args[1], listOf(tFloat))
	if !xs.t.eq(listOf(tFloat)) {
		g.fail(x.Args[1], "rev_grad() expects List[Float], got %s", xs.t)
	}
	rt := g.ensureGenRec("noeRevGradRec", []recField{
		{name: "value", goName: "value", t: tFloat},
		{name: "grad", goName: "grad", t: listOf(tFloat)},
		{name: "status", goName: "status", t: tStatus},
	})
	return ev{s: "noeRevGrad(" + fexpr + ", " + xs.s + ")", t: rt}
}

func (g *gen) dualCall(x *ast.CallExpr, name string, args func(func(int, []ev) ty) []ev) ev {
	evs := args(nil)
	switch name {
	case "dual":
		if len(evs) != 2 || evs[0].t.k != kFloat || evs[1].t.k != kFloat {
			g.fail(x, "dual() is supported for (Float, Float) in compiled code")
		}
		return ev{s: fmt.Sprintf("noeDual{v: %s, d: %s}", evs[0].s, evs[1].s), t: tDual}
	}
	if len(evs) != 1 || evs[0].t.k != kDual {
		g.fail(x, "%s() expects Dual", name)
	}
	if name == "dual_val" {
		return ev{s: "(" + evs[0].s + ").v", t: tFloat}
	}
	return ev{s: "(" + evs[0].s + ").d", t: tFloat}
}

var floatTrans = map[string]string{"sin": "math.Sin", "cos": "math.Cos", "tan": "math.Tan", "exp": "math.Exp", "tanh": "math.Tanh", "sinh": "math.Sinh", "cosh": "math.Cosh", "atan": "math.Atan"}

func (g *gen) transCall(x *ast.CallExpr, name string, args func(func(int, []ev) ty) []ev) (ev, bool) {
	if len(x.Args) != 1 {
		return ev{}, false
	}
	v := args(nil)[0]
	switch v.t.k {
	case kTape:
		fn := name
		if fn == "log" {
			fn = "ln"
		}
		return ev{s: fmt.Sprintf("noeTpFn(%q, %s)", fn, v.s), t: tTape}, true
	case kFloat:
		if name == "sqrt" {
			return ev{}, false
		}
		if name == "ln" || name == "log" {
			return ev{s: fmt.Sprintf("noeLnF(%q, %s)", name, v.s), t: tFloat}, true
		}
		return ev{s: floatTrans[name] + "(" + v.s + ")", t: tFloat}, true
	case kInt, kRat:
		if name == "sqrt" {
			return ev{}, false
		}
		return ev{s: fmt.Sprintf("noeIvFnRat(%q, %s)", name, g.toRat(v).s), t: tIv}, true
	case kIv:
		if name == "sqrt" {
			return ev{}, false
		}
		return ev{s: fmt.Sprintf("noeIvFnIv(%q, %s)", name, v.s), t: tIv}, true
	}
	return ev{}, false
}

// tapeBinary lowers arithmetic/comparison where at least one operand is a reverse-mode AD variable.
func (g *gen) tapeBinary(x *ast.BinaryExpr, l, r ev) (ev, bool) {
	if l.t.k != kTape && r.t.k != kTape {
		return ev{}, false
	}
	isNum := func(v ev) bool { return v.t.k == kFloat || v.t.k == kInt || v.t.k == kRat }
	switch x.Op {
	case "+", "-", "*", "/":
		switch {
		case l.t.k == kTape && r.t.k == kTape:
			return ev{s: fmt.Sprintf("noeTpOp(%q, %s, %s)", x.Op, l.s, r.s), t: tTape}, true
		case l.t.k == kTape && isNum(r):
			t := g.tmp()
			g.w("%s := %s", t, l.s)
			return ev{s: fmt.Sprintf("noeTpOp(%q, %s, noeTpLift(%s, %s))", x.Op, t, t, g.floatOf(r, x)), t: tTape}, true
		case r.t.k == kTape && isNum(l):
			t := g.tmp()
			g.w("%s := %s", t, r.s)
			return ev{s: fmt.Sprintf("noeTpOp(%q, noeTpLift(%s, %s), %s)", x.Op, t, g.floatOf(l, x), t), t: tTape}, true
		}
	case "^":
		if l.t.k == kTape && isNum(r) {
			return ev{s: fmt.Sprintf("noeTpPow(%s, %s)", l.s, g.floatOf(r, x)), t: tTape}, true
		}
	case "<", "<=", ">", ">=":
		val := func(v ev) string {
			if v.t.k == kTape {
				return "noeTpVal(" + v.s + ")"
			}
			if !isNum(v) {
				g.fail(x, "cannot compare TapeVar with %s", v.t)
			}
			return g.floatOf(v, x)
		}
		return ev{s: fmt.Sprintf("(%s %s %s)", val(l), x.Op, val(r)), t: tBool}, true
	}
	g.fail(x, "operator %s is not supported on TapeVar", x.Op)
	return ev{}, false
}

// qMode classifies a complex matrix type: "Rat", "IV" or "F64".
func (g *gen) qMode(n ast.Node, t ty) string {
	if t.k == kList && t.elem.k == kList {
		switch t.elem.elem.k {
		case kCx:
			return "Rat"
		case kCiv:
			return "IV"
		case kCf:
			return "F64"
		}
	}
	g.fail(n, "expected a matrix of Complex values, got %s", t)
	return ""
}

func (g *gen) qElem(mode string) ty {
	switch mode {
	case "Rat":
		return tCx
	case "IV":
		return tCiv
	}
	return tCf
}
