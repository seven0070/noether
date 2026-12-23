package codegen

import (
	"fmt"
	"math/big"
	"strconv"
	"strings"

	"noether/internal/ast"
	"noether/internal/dim"
	"noether/internal/num"
)

// This file lowers the exact-number extensions of the Level-6 subset: Rat (math/big), Complex
// (exact ComplexRat and binary64 ComplexFloat) and physical quantities Qty[...]. Dimensional
// consistency is established by the Noether type checker before codegen runs (emitGraph aborts on
// type errors); here dimensions are tracked statically only to reproduce the interpreter's display
// state and to resolve dimensionless results.

func isExact(t ty) bool { return t.k == kInt || t.k == kRat }

func ratLitExpr(r *big.Rat) string { return "noeRatLit(" + strconv.Quote(r.String()) + ")" }

// toRat widens an Int expression to Rat (Rat is returned unchanged).
func (g *gen) toRat(v ev) ev {
	if v.t.k == kInt {
		return ev{s: "noeRatI(" + v.s + ")", t: tRat}
	}
	return v
}

// coerce implements Noether's only implicit conversion in value positions: Int -> Rat (widening).
// It also keeps the more precise static Qty magnitude kind. ok=false means the types do not fit.
func (g *gen) coerce(v ev, want ty) (ev, bool) {
	if want.k == kNone {
		return v, true
	}
	if v.t.eq(want) {
		if v.t.k == kQty {
			if v.t.qe == kNone && want.qe != kNone {
				v.t = want
			}
		}
		return v, true
	}
	if want.k == kRat && v.t.k == kInt {
		return g.toRat(v), true
	}
	if want.k == kRat && v.t.k == kBigInt {
		return ev{s: "new(noebig.Rat).SetInt(" + v.s + ")", t: tRat}, true
	}
	if want.k == kBigInt && v.t.k == kInt {
		return g.toBigInt(v), true
	}
	return v, false
}

// unify promotes Int to Rat when the two operands are an Int/Rat mix.
func (g *gen) unify(l, r ev) (ev, ev, bool) {
	if l.t.eq(r.t) {
		return l, r, true
	}
	if l.t.k == kInt && r.t.k == kRat {
		return g.toRat(l), r, true
	}
	if l.t.k == kRat && r.t.k == kInt {
		return l, g.toRat(r), true
	}
	return l, r, false
}

func (g *gen) ratLit(x *ast.DecLit) ev {
	raw := strings.ReplaceAll(x.Raw, "_", "")
	r, err := num.ParseDec(raw)
	if err != nil {
		g.fail(x, "bad decimal literal %q: %v", x.Raw, err)
	}
	return ev{s: ratLitExpr(r.ToBigRat()), t: tRat}
}

func isNegIntLit(e ast.Expr) bool {
	u, ok := e.(*ast.UnaryExpr)
	if !ok || u.Op != "-" {
		return false
	}
	_, isInt := u.Operand.(*ast.IntLit)
	return isInt
}

// constRat folds an exact constant expression (Int/Dec literals, unary -, + - * / of constants).
func constRat(e ast.Expr) (*big.Rat, bool) {
	switch x := e.(type) {
	case *ast.IntLit:
		r, ok := new(big.Rat).SetString(strings.ReplaceAll(x.Raw, "_", ""))
		return r, ok
	case *ast.DecLit:
		r, err := num.ParseDec(strings.ReplaceAll(x.Raw, "_", ""))
		if err != nil {
			return nil, false
		}
		return r.ToBigRat(), true
	case *ast.UnaryExpr:
		if x.Op != "-" {
			return nil, false
		}
		v, ok := constRat(x.Operand)
		if !ok {
			return nil, false
		}
		return new(big.Rat).Neg(v), true
	case *ast.BinaryExpr:
		l, ok1 := constRat(x.Left)
		r, ok2 := constRat(x.Right)
		if !ok1 || !ok2 {
			return nil, false
		}
		switch x.Op {
		case "+":
			return new(big.Rat).Add(l, r), true
		case "-":
			return new(big.Rat).Sub(l, r), true
		case "*":
			return new(big.Rat).Mul(l, r), true
		case "/":
			if r.Sign() == 0 {
				return nil, false
			}
			return new(big.Rat).Quo(l, r), true
		}
	}
	return nil, false
}

// ---- dimensions / units ----

func (g *gen) dimKey(v dim.Vec) string {
	k := v.String()
	if _, ok := g.dimVecs[k]; !ok {
		g.dimVecs[k] = v
	}
	return k
}

func (g *gen) qtyType(v dim.Vec, qe kind) ty {
	return ty{k: kQty, dim: g.dimKey(v), qe: qe}
}

func (g *gen) evalDim(n ast.Node, arg ast.Node) dim.Vec {
	txt := strings.TrimSpace(ast.PrintNode(arg))
	v, err := g.reg.EvalDimExpr(txt)
	if err != nil {
		if u, ok := g.reg.LookupUnit(txt); ok {
			return u.Dim
		}
		g.fail(n, "unknown dimension %q: %v", txt, err)
	}
	return v
}

// qtyTyOf resolves Qty[D] / Qty[T, D] annotations. The element type is only trusted when it is
// Float (Int and Rat magnitudes mix at runtime through unit scaling).
func (g *gen) qtyTyOf(x *ast.NamedType) ty {
	var dimArg ast.Node
	qe := kNone
	switch len(x.Args) {
	case 1:
		dimArg = x.Args[0]
	case 2:
		dimArg = x.Args[1]
		if et, ok := x.Args[0].(*ast.NamedType); ok && et.Name == "Float" && len(et.Args) == 0 {
			qe = kFloat
		} else if ok && (et.Name == "Int" || et.Name == "Rat") && len(et.Args) == 0 {
			qe = kNone
		} else {
			g.fail(x, "Qty element type must be Int, Rat or Float for Go codegen (Complex/Interval magnitudes are not supported)")
		}
	default:
		g.fail(x, "Qty expects Qty[D] or Qty[T, D]")
	}
	d := g.evalDim(x, dimArg)
	if d.IsDimensionless() {
		g.fail(x, "dimensionless Qty types are not supported (Noether normalises them to the plain element type)")
	}
	return g.qtyType(d, qe)
}

func (g *gen) unitOf(n ast.Node, u ast.UnitExpr) (dim.Unit, string) {
	label := strings.TrimSpace(ast.PrintNode(u))
	un, err := g.reg.EvalUnitExpr(ast.PrintNode(u))
	if err != nil {
		g.fail(n, "unknown unit [%s]: %v", label, err)
	}
	if un.Factor != dim.ConstNone {
		g.fail(n, "unit [%s] carries an irrational (pi) factor; the interval-valued conversion is not supported by Go codegen", label)
	}
	return un, label
}

func (g *gen) qtyLit(x *ast.QtyLit) ev {
	v := g.expr(x.Value, tNone)
	un, label := g.unitOf(x, x.Unit)
	if un.Dim.IsDimensionless() {
		g.fail(x, "dimensionless unit [%s] on a numeric literal is not supported", label)
	}
	mag := v.s
	one := big.NewRat(1, 1)
	scaled := un.Scale != nil && un.Scale.Cmp(one) != 0
	qe := v.t.k
	switch v.t.k {
	case kInt:
		if scaled {
			mag = "noeRMul(noeRatI(" + v.s + "), " + ratLitExpr(un.Scale) + ")"
			qe = kRat
		}
	case kRat:
		if scaled {
			mag = "noeRMul(" + v.s + ", " + ratLitExpr(un.Scale) + ")"
		}
	case kFloat:
		if scaled {
			sf, _ := un.Scale.Float64()
			mag = "float64(" + v.s + " * noeF(" + strconv.FormatFloat(sf, 'g', -1, 64) + "))"
		}
	default:
		g.fail(x, "a unit literal needs an Int, Rat (decimal) or Float magnitude, got %s", v.t)
	}
	return ev{
		s: fmt.Sprintf("noeQty{M: %s, D: %s, U: %s}", mag, strconv.Quote(un.Dim.String()), strconv.Quote(label)),
		t: g.qtyType(un.Dim, qe),
	}
}

func (g *gen) unitConv(x *ast.UnitConvExpr) ev {
	v := g.expr(x.Expr, tNone)
	if v.t.k != kQty {
		g.fail(x, "unit conversion 'to [..]' requires a Qty, got %s", v.t)
	}
	un, label := g.unitOf(x, x.Unit)
	if !un.Dim.Equal(g.dimVecs[v.t.dim]) {
		g.fail(x, "cannot convert dimension %s to unit [%s] (%s)", v.t.dim, label, un.Dim)
	}
	return ev{s: fmt.Sprintf("noeQTo(%s, %s, %s)", v.s, strconv.Quote(label), ratLitExpr(un.Scale)), t: v.t}
}

// ---- binary operators ----

func (g *gen) numBinary(n ast.Node, op string, l, r ev, rhs ast.Expr) (ev, bool) {
	lk, rk := l.t.k, r.t.k
	switch {
	case lk == kQty || rk == kQty:
		return g.qtyBinary(n, op, l, r, rhs), true
	case lk == kCx || rk == kCx || lk == kCf || rk == kCf:
		return g.complexBinary(n, op, l, r), true
	case lk == kInt && rk == kInt && op == "/":
		return ev{s: fmt.Sprintf("noeRDivI(%s, %s)", l.s, r.s), t: tRat}, true
	case lk == kInt && rk == kInt && op == "^" && rhs != nil && isNegIntLit(rhs):
		return ev{s: fmt.Sprintf("noeRPow(noeRatI(%s), noeRatI(%s))", l.s, r.s), t: tRat}, true
	case lk == kFloat && rk == kInt && op == "^":
		return ev{s: fmt.Sprintf("math.Pow(%s, float64(%s))", l.s, r.s), t: tFloat}, true
	case lk == kRat || rk == kRat:
		return g.ratBinary(n, op, l, r), true
	}
	return ev{}, false
}

func (g *gen) ratBinary(n ast.Node, op string, l, r ev) ev {
	if !isExact(l.t) || !isExact(r.t) {
		g.fail(n, "operator %s needs exact Int/Rat operands (got %s and %s); Float never mixes silently with exact numbers", op, l.t, r.t)
	}
	a, b := g.toRat(l), g.toRat(r)
	arith := map[string]string{"+": "noeRAdd", "-": "noeRSub", "*": "noeRMul", "/": "noeRDiv", "^": "noeRPow"}
	if fn, ok := arith[op]; ok {
		return ev{s: fmt.Sprintf("%s(%s, %s)", fn, a.s, b.s), t: tRat}
	}
	switch op {
	case "==", "!=", "<", "<=", ">", ">=":
		cop := op
		return ev{s: fmt.Sprintf("(%s.Cmp(%s) %s 0)", a.s, b.s, cop), t: tBool}
	}
	g.fail(n, "operator %s is not supported on Rat (the interpreter has no Rat %% either)", op)
	return ev{}
}

func (g *gen) complexBinary(n ast.Node, op string, l, r ev) ev {
	exact := l.t.k == kCx || r.t.k == kCx
	flt := l.t.k == kCf || r.t.k == kCf
	if exact && flt {
		g.fail(n, "cannot mix Complex[Rat] and Complex[Float]; convert explicitly")
	}
	cmp := func(fn string, a, b ev) ev {
		s := fmt.Sprintf("%s(%s, %s)", fn, a.s, b.s)
		if op == "!=" {
			s = "(!" + s + ")"
		}
		return ev{s: s, t: tBool}
	}
	if exact {
		lift := func(v ev) ev {
			switch v.t.k {
			case kCx:
				return v
			case kInt, kRat:
				return ev{s: "noeCxLift(" + g.toRat(v).s + ")", t: tCx}
			}
			g.fail(n, "cannot mix Complex[Rat] with %s (use exact Int/Rat operands)", v.t)
			return ev{}
		}
		fns := map[string]string{"+": "noeCxAdd", "-": "noeCxSub", "*": "noeCxMul", "/": "noeCxDiv"}
		switch op {
		case "+", "-", "*", "/":
			a, b := lift(l), lift(r)
			return ev{s: fmt.Sprintf("%s(%s, %s)", fns[op], a.s, b.s), t: tCx}
		case "^":
			if l.t.k != kCx || r.t.k != kInt {
				g.fail(n, "Complex[Rat] ^ needs an Int exponent (other exponents are not exact)")
			}
			return ev{s: fmt.Sprintf("noeCxPowInt(%s, %s)", l.s, r.s), t: tCx}
		case "==", "!=":
			if l.t.k != kCx || r.t.k != kCx {
				g.fail(n, "Complex[Rat] equality needs two Complex[Rat] operands")
			}
			return cmp("noeCxEq", l, r)
		}
		g.fail(n, "operator %s is not supported on Complex[Rat]", op)
	}
	lift := func(v ev) ev {
		switch v.t.k {
		case kCf:
			return v
		case kFloat:
			return ev{s: "noeCfMk(" + v.s + ", 0)", t: tCf}
		}
		g.fail(n, "cannot mix Complex[Float] with %s; convert explicitly with to_float()", v.t)
		return ev{}
	}
	fns := map[string]string{"+": "noeCfAdd", "-": "noeCfSub", "*": "noeCfMul", "/": "noeCfDiv"}
	switch op {
	case "+", "-", "*", "/":
		a, b := lift(l), lift(r)
		return ev{s: fmt.Sprintf("%s(%s, %s)", fns[op], a.s, b.s), t: tCf}
	case "^":
		if l.t.k == kCf && r.t.k == kInt {
			return ev{s: fmt.Sprintf("noeCfPowInt(%s, %s)", l.s, r.s), t: tCf}
		}
		a, b := lift(l), lift(r)
		return ev{s: fmt.Sprintf("noeCfPow(%s, %s)", a.s, b.s), t: tCf}
	case "==", "!=":
		if l.t.k != kCf || r.t.k != kCf {
			g.fail(n, "Complex[Float] equality needs two Complex[Float] operands")
		}
		t := fmt.Sprintf("%s.noeEq(%s)", paren(l.s), r.s)
		if op == "!=" {
			t = "(!" + t + ")"
		}
		return ev{s: t, t: tBool}
	}
	g.fail(n, "operator %s is not supported on Complex[Float]", op)
	return ev{}
}

func paren(s string) string { return "(" + s + ")" }

// qtyMag returns the dynamic magnitude expression, dimension and static magnitude kind of an operand.
func (g *gen) qtyMag(n ast.Node, v ev) (string, dim.Vec, kind) {
	switch v.t.k {
	case kQty:
		return paren(v.s) + ".M", g.dimVecs[v.t.dim], v.t.qe
	case kInt, kRat, kFloat:
		return "any(" + v.s + ")", dim.Dimensionless(), v.t.k
	}
	g.fail(n, "a Qty cannot be combined with %s", v.t)
	return "", dim.Dimensionless(), kNone
}

// promoteElem mirrors the interpreter's runtime magnitude promotion for statically known kinds.
func promoteElem(op string, a, b kind, expNonNeg bool) kind {
	if a == kNone || b == kNone {
		return kNone
	}
	switch {
	case a == kFloat && b == kFloat:
		return kFloat
	case a == kFloat && b == kInt && op == "^":
		return kFloat
	case a == kFloat || b == kFloat:
		return kNone
	case a == kInt && b == kInt:
		switch op {
		case "+", "-", "*", "%":
			return kInt
		case "/":
			return kRat
		case "^":
			if expNonNeg {
				return kInt
			}
		}
		return kNone
	}
	switch op {
	case "+", "-", "*", "/", "^":
		return kRat
	}
	return kNone
}

func (g *gen) qtyBinary(n ast.Node, op string, l, r ev, rhs ast.Expr) ev {
	lm, ld, lq := g.qtyMag(n, l)
	rm, rd, rq := g.qtyMag(n, r)
	switch op {
	case "==", "!=", "<", "<=", ">", ">=":
		if l.t.k != kQty || r.t.k != kQty || !ld.Equal(rd) {
			g.fail(n, "comparison %s needs two quantities of one dimension (got %s and %s)", op, l.t, r.t)
		}
		return ev{s: fmt.Sprintf("(noeNCmp(%s, %s) %s 0)", lm, rm, op), t: tBool}
	case "+", "-":
		if !ld.Equal(rd) {
			g.fail(n, "cannot %s quantities with mismatched dimensions (%s vs %s)", op, ld, rd)
		}
		return g.qtyResult(n, fmt.Sprintf("noeNArith(%q, %s, %s)", op, lm, rm), ld, promoteElem(op, lq, rq, false), l, r)
	case "*":
		return g.qtyResult(n, fmt.Sprintf("noeNArith(%q, %s, %s)", op, lm, rm), ld.Add(rd), promoteElem(op, lq, rq, false), l, r)
	case "/":
		return g.qtyResult(n, fmt.Sprintf("noeNArith(%q, %s, %s)", op, lm, rm), ld.Sub(rd), promoteElem(op, lq, rq, false), l, r)
	case "^":
		if r.t.k == kQty {
			g.fail(n, "the exponent of a quantity must be a plain exact number")
		}
		exp, ok := constRat(rhs)
		if !ok {
			g.fail(n, "the exponent of a dimensioned quantity must be a compile-time rational constant")
		}
		nd := ld.Scale(exp)
		nonNeg := exp.IsInt() && exp.Sign() >= 0
		return g.qtyResult(n, fmt.Sprintf("noeNArith(%q, %s, %s)", op, lm, rm), nd, promoteElem(op, lq, rq, nonNeg), l, r)
	}
	g.fail(n, "operator %s is not supported on Qty", op)
	return ev{}
}

// qtyResult wraps a dynamic magnitude result: a Qty with the (static) result dimension, or - when
// the dimensions cancel - the plain element value (as the interpreter normalises).
func (g *gen) qtyResult(n ast.Node, mag string, d dim.Vec, qe kind, l, r ev) ev {
	if d.IsDimensionless() {
		switch qe {
		case kInt:
			return ev{s: mag + ".(int64)", t: tInt}
		case kRat:
			return ev{s: mag + ".(*noebig.Rat)", t: tRat}
		case kFloat:
			return ev{s: mag + ".(float64)", t: tFloat}
		}
		g.fail(n, "dimensionless result of Qty arithmetic with a statically unknown magnitude kind (declare Qty[Float, D] or build the operands from literals/immutable lets)")
	}
	return ev{s: fmt.Sprintf("noeQty{M: %s, D: %s}", mag, strconv.Quote(d.String())), t: g.qtyType(d, qe)}
}

// ---- unary ----

func (g *gen) numUnaryNeg(n ast.Node, o ev) (ev, bool) {
	switch o.t.k {
	case kRat:
		return ev{s: "noeRNeg(" + o.s + ")", t: tRat}, true
	case kQty:
		return ev{s: "noeQNeg(" + o.s + ")", t: o.t}, true
	case kCx, kCf:
		// The reference interpreter itself rejects negating a Complex at runtime (E_TYPE_MISMATCH);
		// reproduce that failure instead of inventing semantics.
		return ev{s: "noeFailT[" + o.t.goType(g) + "](\"E_TYPE_MISMATCH\", \"unary - not supported for Complex\")", t: o.t}, true
	}
	return ev{}, false
}

// ---- builtins ----

// callNum lowers builtins that involve Rat / Complex / Qty. It returns ok=false (leaving the already
// evaluated arguments cached in args) when the call is entirely plain and the legacy lowering applies.
func (g *gen) callNum(x *ast.CallExpr, name string, args func(h func(i int, prev []ev) ty) []ev) (ev, bool) {
	arity := func(n int) {
		if len(x.Args) != n {
			g.fail(x, "%s() expects %d argument(s), got %d", name, n, len(x.Args))
		}
	}
	prevHint := func(i int, prev []ev) ty {
		if i == 1 {
			return prev[0].t
		}
		return tNone
	}
	f64 := func(v ev) string {
		switch v.t.k {
		case kFloat:
			return v.s
		case kInt:
			return "float64(" + v.s + ")"
		case kRat:
			return "noeRToF(" + v.s + ")"
		}
		g.fail(x, "%s() expects numeric arguments, got %s", name, v.t)
		return ""
	}
	switch name {
	case "complex":
		arity(2)
		evs := args(nil)
		for _, v := range evs {
			if !isExact(v.t) {
				g.fail(x, "complex() expects exact Int or Rat arguments; use complex_f64() for Float parts")
			}
		}
		return ev{s: fmt.Sprintf("noeCxMk(%s, %s)", g.toRat(evs[0]).s, g.toRat(evs[1]).s), t: tCx}, true
	case "complex_f64":
		arity(2)
		evs := args(nil)
		return ev{s: fmt.Sprintf("noeCfMk(%s, %s)", f64(evs[0]), f64(evs[1])), t: tCf}, true
	case "c_re", "c_im", "c_conj", "c_abs2", "c_abs", "c_arg", "c_exp", "c_sqrt":
		arity(1)
		v := args(nil)[0]
		field := "re"
		if name == "c_im" {
			field = "im"
		}
		switch v.t.k {
		case kCx:
			switch name {
			case "c_re", "c_im":
				return ev{s: paren(v.s) + "." + field, t: tRat}, true
			case "c_conj":
				return ev{s: "noeCxConj(" + v.s + ")", t: tCx}, true
			case "c_abs2":
				return ev{s: "noeCxAbs2(" + v.s + ")", t: tRat}, true
			}
			g.fail(x, "%s() of an exact Complex[Rat] yields a certified interval enclosure, which Go codegen does not support", name)
		case kCf:
			switch name {
			case "c_re", "c_im":
				return ev{s: paren(v.s) + "." + field, t: tFloat}, true
			case "c_conj":
				return ev{s: "noeCfConj(" + v.s + ")", t: tCf}, true
			case "c_abs2":
				return ev{s: "noeCfAbs2(" + v.s + ")", t: tFloat}, true
			case "c_abs":
				return ev{s: "noeCfAbs(" + v.s + ")", t: tFloat}, true
			case "c_arg":
				return ev{s: "noeCfArg(" + v.s + ")", t: tFloat}, true
			case "c_exp":
				return ev{s: "noeCfExp(" + v.s + ")", t: tCf}, true
			case "c_sqrt":
				return ev{s: "noeCfSqrt(" + v.s + ")", t: tCf}, true
			}
		}
		g.fail(x, "%s() supports Complex[Rat] and Complex[Float] arguments, got %s", name, v.t)
	case "sqrt":
		arity(1)
		v := args(nil)[0]
		switch v.t.k {
		case kCf:
			return ev{s: "noeCfSqrt(" + v.s + ")", t: tCf}, true
		case kCx, kRat, kQty:
			g.fail(x, "sqrt() of %s yields an Interval enclosure, which Go codegen does not support", v.t)
		}
		return ev{}, false
	case "rat":
		if len(x.Args) < 1 || len(x.Args) > 2 {
			g.fail(x, "rat() expects 1 or 2 Int arguments")
		}
		evs := args(nil)
		for _, v := range evs {
			if v.t.k != kInt {
				g.fail(x, "rat() expects Int arguments, got %s", v.t)
			}
		}
		if len(evs) == 1 {
			return ev{s: "noeRatI(" + evs[0].s + ")", t: tRat}, true
		}
		return ev{s: fmt.Sprintf("noeRDivI(%s, %s)", evs[0].s, evs[1].s), t: tRat}, true
	case "num", "den":
		arity(1)
		v := args(nil)[0]
		if !isExact(v.t) {
			g.fail(x, "%s() expects Rat or Int, got %s", name, v.t)
		}
		if name == "num" {
			return ev{s: "noeRNum(" + g.toRat(v).s + ")", t: tInt}, true
		}
		return ev{s: "noeRDen(" + g.toRat(v).s + ")", t: tInt}, true
	case "int":
		arity(1)
		v := args(nil)[0]
		switch v.t.k {
		case kInt:
			return v, true
		case kRat:
			return ev{s: "noeRTrunc(" + v.s + ")", t: tInt}, true
		}
		g.fail(x, "int() is supported on Int and Rat only, got %s", v.t)
	case "abs":
		arity(1)
		v := args(nil)[0]
		switch v.t.k {
		case kRat:
			return ev{s: "noeRAbs(" + v.s + ")", t: tRat}, true
		case kQty:
			return ev{s: "noeQAbs(" + v.s + ")", t: v.t}, true
		}
		return ev{}, false
	case "floor", "ceil":
		arity(1)
		v := args(nil)[0]
		if v.t.k == kRat {
			fn := "noeRFloor"
			if name == "ceil" {
				fn = "noeRCeil"
			}
			return ev{s: fn + "(" + v.s + ")", t: tInt}, true
		}
		return ev{}, false
	case "to_float":
		arity(1)
		v := args(nil)[0]
		if v.t.k == kRat {
			return ev{s: "noeRToF(" + v.s + ")", t: tFloat}, true
		}
		return ev{}, false
	case "min", "max":
		arity(2)
		evs := args(prevHint)
		a, b := evs[0], evs[1]
		switch {
		case a.t.k == kQty && b.t.k == kQty && a.t.eq(b.t):
			fn := "noeQMin"
			if name == "max" {
				fn = "noeQMax"
			}
			return ev{s: fmt.Sprintf("%s(%s, %s)", fn, a.s, b.s), t: joinQty(a.t, b.t)}, true
		case a.t.k == kQty || b.t.k == kQty:
			g.fail(x, "%s() on quantities needs two quantities of one dimension", name)
		case a.t.k == kRat || b.t.k == kRat:
			if !isExact(a.t) || !isExact(b.t) {
				g.fail(x, "%s() needs two exact Int/Rat operands (or two Float)", name)
			}
			fn := "noeRMin"
			if name == "max" {
				fn = "noeRMax"
			}
			return ev{s: fmt.Sprintf("%s(%s, %s)", fn, g.toRat(a).s, g.toRat(b).s), t: tRat}, true
		}
		return ev{}, false
	case "pow":
		arity(2)
		evs := args(nil)
		if v, ok := g.numBinary(x, "^", evs[0], evs[1], x.Args[1]); ok {
			return v, true
		}
		return ev{}, false
	case "assert_eq":
		if len(x.Args) < 2 || len(x.Args) > 3 {
			g.fail(x, "assert_eq() expects 2..3 arguments, got %d", len(x.Args))
		}
		evs := args(prevHint)
		if !evs[0].t.hasNew(g) && !evs[1].t.hasNew(g) {
			return ev{}, false
		}
		a, b, ok := g.unify(evs[0], evs[1])
		if !ok {
			g.fail(x, "assert_eq operands must share a type (got %s and %s)", evs[0].t, evs[1].t)
		}
		msg := `""`
		if len(evs) == 3 {
			msg = "\": \" + " + g.disp(evs[2])
		}
		g.w("noeAssertEqX(%s, %s, %s)", a.s, b.s, msg)
		return g.unitEv(), true
	}
	return ev{}, false
}
