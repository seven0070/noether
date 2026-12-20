package vm

import (
	"fmt"
	"math"
	"math/big"
	"sort"
	"strconv"
	"strings"

	"noether/internal/diag"
	"noether/internal/dim"
	"noether/internal/kernel"
	"noether/internal/num"
	"noether/internal/sym"
	"noether/internal/types"
	"noether/internal/value"
)

func isKnownDomainBuiltin(name string) bool {
	_, ok := types.BuiltinSigs[name]
	return ok
}

const (
	maxStringBytes = 16 << 20  // 16 MiB
	maxBigIntBits  = 1_000_000 // 1M bits
	maxRangeLen    = 10_000_000
)

func runtimeErr(code string, span diag.Span, msg string) error {
	return &diag.RuntimeError{
		Diag: diag.Diagnostic{
			Code:     code,
			Severity: "error",
			Span:     span,
			Message:  msg,
		},
	}
}

func dimMismatchErr(span diag.Span, expected, actual dim.Vec, msg string) error {
	return &diag.RuntimeError{
		Diag: diag.Diagnostic{
			Code:     "E_DIM_MISMATCH",
			Severity: "error",
			Span:     span,
			Message:  msg,
			Expected: expected.String(),
			Actual:   actual.String(),
			DimDiff:  expected.Diff(actual),
		},
	}
}

func intBitLen(n *num.Int) int {
	if n == nil || n.V == nil {
		return 0
	}
	return n.V.BitLen()
}

func checkPowBits(base, exp *num.Int, span diag.Span) error {
	if exp == nil || exp.Sign() <= 0 || base == nil {
		return nil
	}
	if base.IsZero() || base.Equal(num.NewInt(1)) || base.Equal(num.NewInt(-1)) {
		return nil
	}
	e64, err := exp.ToInt64()
	if err != nil || e64 > maxBigIntBits {
		return runtimeErr("E_STEP_LIMIT", span, "integer exponentiation exceeds maximum bit length (1_000_000)")
	}
	baseBits := int64(intBitLen(base) - 1)
	if baseBits < 1 {
		baseBits = 1
	}
	if e64 > maxBigIntBits/baseBits {
		return runtimeErr("E_STEP_LIMIT", span, "integer exponentiation exceeds maximum bit length (1_000_000)")
	}
	return nil
}

func cleanNumRaw(s string) string {
	return strings.ReplaceAll(s, "_", "")
}

func parseIntLit(raw string) (*num.Int, error) {
	return num.IntFromString(raw)
}

func parseDecLit(raw string) (*num.Rat, error) {
	return num.ParseDec(raw)
}

func toExactRat(v value.Value) (*num.Rat, bool) {
	switch x := v.(type) {
	case value.IntVal:
		return x.V.Rat(), true
	case value.RatVal:
		return x.V, true
	default:
		return nil, false
	}
}

func toIntervalExact(v value.Value, prec uint) (*num.Interval, error) {
	switch x := v.(type) {
	case value.IntervalVal:
		return x.V, nil
	case value.IntVal:
		return num.NewIntervalFromInt(x.V, prec), nil
	case value.RatVal:
		return num.NewIntervalFromRat(x.V, prec), nil
	case value.FloatVal:
		return nil, fmt.Errorf("E_PROMO_UNCERTIFIED: cannot mix Interval and Float; use interval_from_float() or interval_ulp()")
	default:
		return nil, fmt.Errorf("E_TYPE_MISMATCH: cannot convert %s to Interval", v.Kind())
	}
}

func toSymExpr(v value.Value) (sym.Expr, bool) {
	switch x := v.(type) {
	case value.SymVal:
		return x.Expr, true
	case value.IntVal:
		return sym.ConstBigInt(x.V.ToBigInt()), true
	case value.RatVal:
		return sym.ConstRat(x.V.ToBigRat()), true
	default:
		return nil, false
	}
}

func mergeDimEnvs(a, b map[string]dim.Vec) map[string]dim.Vec {
	if len(a) == 0 && len(b) == 0 {
		return nil
	}
	if len(b) == 0 {
		return a
	}
	if len(a) == 0 {
		return b
	}
	out := make(map[string]dim.Vec, len(a)+len(b))
	for k, v := range a {
		out[k] = v
	}
	for k, v := range b {
		out[k] = v
	}
	return out
}

func symBinary(op string, l, r sym.Expr, env map[string]dim.Vec, span diag.Span) (value.Value, error) {
	switch op {
	case "+":
		return value.SymVal{Expr: sym.Add(l, r), DimEnv: env}, nil
	case "-":
		return value.SymVal{Expr: sym.Sub(l, r), DimEnv: env}, nil
	case "*":
		return value.SymVal{Expr: sym.Mul(l, r), DimEnv: env}, nil
	case "/":
		return value.SymVal{Expr: sym.Div(l, r), DimEnv: env}, nil
	case "^":
		return value.SymVal{Expr: sym.Pow(l, r), DimEnv: env}, nil
	default:
		return nil, runtimeErr("E_TYPE_MISMATCH", span, fmt.Sprintf("operator %s not supported on Sym", op))
	}
}

func applyUnitScale(mag value.Value, scale *big.Rat, factor dim.ConstTag, span diag.Span) (value.Value, error) {
	if factor == dim.ConstPi {
		pi := num.IVConstPi(128)
		iv, err := toIntervalExact(mag, 128)
		if err != nil {
			if f, ok := mag.(value.FloatVal); ok {
				s, _ := scale.Float64()
				return value.Float(f.V * s * math.Pi), nil
			}
			return nil, runtimeErr("E_TYPE_MISMATCH", span, err.Error())
		}
		sc := num.NewIntervalFromBigRat(scale, 128)
		return value.Interval(iv.Mul(sc).Mul(pi)), nil
	}
	if scale == nil || scale.Cmp(big.NewRat(1, 1)) == 0 {
		return mag, nil
	}
	switch x := mag.(type) {
	case value.IntVal:
		sr := num.NewRatFromBig(scale)
		return value.Rat(x.V.Rat().Mul(sr)), nil
	case value.RatVal:
		sr := num.NewRatFromBig(scale)
		return value.Rat(x.V.Mul(sr)), nil
	case value.FloatVal:
		sf, _ := scale.Float64()
		return value.Float(x.V * sf), nil
	case value.IntervalVal:
		sc := num.NewIntervalFromBigRat(scale, x.V.Prec)
		return value.Interval(x.V.Mul(sc)), nil
	default:
		return nil, runtimeErr("E_TYPE_MISMATCH", span, fmt.Sprintf("cannot attach unit to %s", mag.Kind()))
	}
}

func convertToUnit(lhs value.Value, tmpl value.QtyVal, span diag.Span) (value.Value, error) {
	q, ok := lhs.(value.QtyVal)
	if !ok {
		return nil, runtimeErr("E_TYPE_MISMATCH", span, fmt.Sprintf("unit conversion `to [%s]` requires Qty, got %s", tmpl.Unit, lhs.Kind()))
	}
	if !q.Dim.Equal(tmpl.Dim) {
		return nil, dimMismatchErr(span, tmpl.Dim, q.Dim, fmt.Sprintf("cannot convert dimension %s to unit [%s] (%s)", q.Dim, tmpl.Unit, tmpl.Dim))
	}
	return value.QtyVal{
		Mag:           q.Mag,
		Dim:           q.Dim,
		Unit:          tmpl.Unit,
		DisplayScale:  tmpl.DisplayScale,
		DisplayFactor: tmpl.DisplayFactor,
	}, nil
}

func (v *VM) evalUnary(op string, val value.Value, span diag.Span) (value.Value, error) {
	switch op {
	case "!":
		bv, ok := val.(value.BoolVal)
		if !ok {
			if v.opts.DomainArith != nil {
				if out, ok2, err := v.opts.DomainArith("u!", []value.Value{val}, v.callCtx(span)); ok2 {
					return out, err
				}
			}
			return nil, runtimeErr("E_TYPE_MISMATCH", span, fmt.Sprintf("operator ! requires Bool, got %s", val.Kind()))
		}
		return value.Bool(!bv.V), nil
	case "-":
		switch x := val.(type) {
		case value.IntVal:
			return value.Int(x.V.Neg()), nil
		case value.RatVal:
			return value.Rat(x.V.Neg()), nil
		case value.FloatVal:
			return value.Float(-x.V), nil
		case value.IntervalVal:
			return value.Interval(x.V.Neg()), nil
		case value.QtyVal:
			nm, err := v.evalUnary("-", x.Mag, span)
			if err != nil {
				return nil, err
			}
			return value.Qty(nm, x.Dim, x.Unit), nil
		case value.SymVal:
			return value.SymVal{Expr: sym.Neg(x.Expr), DimEnv: x.DimEnv}, nil
		case value.DualVal:
			nv, err := v.evalUnary("-", x.Val, span)
			if err != nil {
				return nil, err
			}
			nd, err := v.evalUnary("-", x.Deriv, span)
			if err != nil {
				return nil, err
			}
			return value.DualVal{Val: nv, Deriv: nd, DimVal: x.DimVal, DimSeed: x.DimSeed}, nil
		default:
			if v.opts.DomainArith != nil {
				if out, ok2, err := v.opts.DomainArith("u-", []value.Value{val}, v.callCtx(span)); ok2 {
					return out, err
				}
			}
			return nil, runtimeErr("E_TYPE_MISMATCH", span, fmt.Sprintf("unary - not supported for %s", val.Kind()))
		}
	default:
		return nil, runtimeErr("E_PARSE_SYNTAX", span, fmt.Sprintf("unknown unary operator %q", op))
	}
}

func (v *VM) evalArith(op string, lv, rv value.Value, span diag.Span) (value.Value, error) {
	// Dispatch v2 extension value kinds (Complex, Tensor, TapeVar) BEFORE Float/Int promo guards.
	if v.opts.DomainArith != nil {
		if lk, rk := lv.Kind(), rv.Kind(); lk == value.KindComplex || rk == value.KindComplex || lk == value.KindTensor || rk == value.KindTensor || lk == value.KindTapeVar || rk == value.KindTapeVar {
			if out, ok, err := v.opts.DomainArith(op, []value.Value{lv, rv}, v.callCtx(span)); ok {
				return out, err
			}
		}
	}

	// String concatenation on +
	if op == "+" {
		if ls, ok := lv.(value.StringVal); ok {
			if rs, ok2 := rv.(value.StringVal); ok2 {
				if len(ls.V) > maxStringBytes || len(rs.V) > maxStringBytes-len(ls.V) {
					return nil, runtimeErr("E_STEP_LIMIT", span, "string concatenation exceeds maximum length (16 MiB)")
				}
				return value.String(ls.V + rs.V), nil
			}
		}
	}

	// Symbolic promotion
	if ls, ok := lv.(value.SymVal); ok {
		rs, ok := toSymExpr(rv)
		if !ok {
			return nil, runtimeErr("E_TYPE_MISMATCH", span, fmt.Sprintf("cannot apply %s to Sym and %s", op, rv.Kind()))
		}
		var rEnv map[string]dim.Vec
		if rsv, ok := rv.(value.SymVal); ok {
			rEnv = rsv.DimEnv
		}
		return symBinary(op, ls.Expr, rs, mergeDimEnvs(ls.DimEnv, rEnv), span)
	}
	if rs, ok := rv.(value.SymVal); ok {
		ls, ok := toSymExpr(lv)
		if !ok {
			return nil, runtimeErr("E_TYPE_MISMATCH", span, fmt.Sprintf("cannot apply %s to %s and Sym", op, lv.Kind()))
		}
		return symBinary(op, ls, rs.Expr, rs.DimEnv, span)
	}

	// Quantity arithmetic
	if lq, ok := lv.(value.QtyVal); ok {
		return v.evalQtyArith(op, lq, rv, span)
	}
	if rq, ok := rv.(value.QtyVal); ok {
		return v.evalQtyArith(op, value.QtyVal{Mag: lv, Dim: dim.Dimensionless()}, rq, span)
	}

	// Interval arithmetic (never mix silently with Float)
	if liv, ok := lv.(value.IntervalVal); ok {
		return evalIntervalArith(op, liv.V, rv, span)
	}
	if riv, ok := rv.(value.IntervalVal); ok {
		return evalIntervalArithLeft(op, lv, riv.V, span)
	}

	// Float arithmetic (never mix silently with Int/Rat/Interval)
	if lf, ok := lv.(value.FloatVal); ok {
		rf, ok2 := rv.(value.FloatVal)
		if !ok2 {
			if op == "^" {
				if ri, ok := rv.(value.IntVal); ok {
					fi, err := ri.V.ToInt64()
					if err == nil {
						return value.Float(math.Pow(lf.V, float64(fi))), nil
					}
				}
			}
			return nil, runtimeErr("E_PROMO_UNCERTIFIED", span, fmt.Sprintf("cannot mix Float and %s with %s; convert explicitly with to_float()", rv.Kind(), op))
		}
		return evalFloatArith(op, lf.V, rf.V, span)
	}
	if _, ok := rv.(value.FloatVal); ok {
		return nil, runtimeErr("E_PROMO_UNCERTIFIED", span, fmt.Sprintf("cannot mix %s and Float with %s; convert explicitly with to_float()", lv.Kind(), op))
	}

	// Exact Int / Rat arithmetic
	li, lIsInt := lv.(value.IntVal)
	ri, rIsInt := rv.(value.IntVal)
	if lIsInt && rIsInt {
		switch op {
		case "+":
			if intBitLen(li.V) >= maxBigIntBits || intBitLen(ri.V) >= maxBigIntBits {
				return nil, runtimeErr("E_STEP_LIMIT", span, "integer result exceeds maximum bit length (1_000_000)")
			}
			return value.Int(li.V.Add(ri.V)), nil
		case "-":
			if intBitLen(li.V) >= maxBigIntBits || intBitLen(ri.V) >= maxBigIntBits {
				return nil, runtimeErr("E_STEP_LIMIT", span, "integer result exceeds maximum bit length (1_000_000)")
			}
			return value.Int(li.V.Sub(ri.V)), nil
		case "*":
			if !li.V.IsZero() && !ri.V.IsZero() && intBitLen(li.V)+intBitLen(ri.V) > maxBigIntBits+1 {
				return nil, runtimeErr("E_STEP_LIMIT", span, "integer multiplication exceeds maximum bit length (1_000_000)")
			}
			return value.Int(li.V.Mul(ri.V)), nil
		case "/":
			if ri.V.IsZero() {
				return nil, runtimeErr("E_RUNTIME_DIV_ZERO", span, "division by zero")
			}
			r, err := num.NewRatFromInts(li.V, ri.V)
			if err != nil {
				return nil, runtimeErr("E_RUNTIME_DIV_ZERO", span, err.Error())
			}
			return value.Rat(r), nil
		case "%":
			rem, err := li.V.Rem(ri.V)
			if err != nil {
				return nil, runtimeErr("E_RUNTIME_DIV_ZERO", span, err.Error())
			}
			return value.Int(rem), nil
		case "^":
			if ri.V.Sign() >= 0 {
				if err := checkPowBits(li.V, ri.V, span); err != nil {
					return nil, err
				}
				p, err := li.V.Pow(ri.V)
				if err != nil {
					return nil, runtimeErr("E_RUNTIME_DOMAIN", span, err.Error())
				}
				return value.Int(p), nil
			}
			if !li.V.IsZero() && !li.V.Equal(num.NewInt(1)) && !li.V.Equal(num.NewInt(-1)) {
				if err := checkPowBits(li.V, ri.V.Abs(), span); err != nil {
					return nil, err
				}
			}
			exp, err := ri.V.ToInt64()
			if err != nil {
				return nil, runtimeErr("E_RUNTIME_DOMAIN", span, "negative exponent too large")
			}
			r, err := li.V.Rat().PowInt(exp)
			if err != nil {
				return nil, runtimeErr("E_RUNTIME_DIV_ZERO", span, err.Error())
			}
			return value.Rat(r), nil
		}
	}

	lr, lOk := toExactRat(lv)
	rr, rOk := toExactRat(rv)
	if lOk && rOk {
		switch op {
		case "+":
			return value.Rat(lr.Add(rr)), nil
		case "-":
			return value.Rat(lr.Sub(rr)), nil
		case "*":
			if !lr.IsZero() && !rr.IsZero() && (intBitLen(lr.Num())+intBitLen(rr.Num()) > maxBigIntBits+1 || intBitLen(lr.Den())+intBitLen(rr.Den()) > maxBigIntBits+1) {
				return nil, runtimeErr("E_STEP_LIMIT", span, "rational multiplication exceeds maximum bit length (1_000_000)")
			}
			return value.Rat(lr.Mul(rr)), nil
		case "/":
			q, err := lr.Quo(rr)
			if err != nil {
				return nil, runtimeErr("E_RUNTIME_DIV_ZERO", span, err.Error())
			}
			return value.Rat(q), nil
		case "^":
			if !rr.Den().Equal(num.NewInt(1)) {
				return nil, runtimeErr("E_RUNTIME_DOMAIN", span, "fractional exponent requires interval or float")
			}
			absExp := rr.Num().Abs()
			if err := checkPowBits(lr.Num(), absExp, span); err != nil {
				return nil, err
			}
			if err := checkPowBits(lr.Den(), absExp, span); err != nil {
				return nil, err
			}
			exp, err := rr.Num().ToInt64()
			if err != nil {
				return nil, runtimeErr("E_RUNTIME_DOMAIN", span, "exponent too large")
			}
			p, err := lr.PowInt(exp)
			if err != nil {
				return nil, runtimeErr("E_RUNTIME_DIV_ZERO", span, err.Error())
			}
			return value.Rat(p), nil
		}
	}

	if v.opts.DomainArith != nil {
		if out, ok, err := v.opts.DomainArith(op, []value.Value{lv, rv}, v.callCtx(span)); ok {
			return out, err
		}
	}
	return nil, runtimeErr("E_TYPE_MISMATCH", span, fmt.Sprintf("operator %s not supported for (%s, %s)", op, lv.Kind(), rv.Kind()))
}

func (v *VM) evalQtyArith(op string, lq value.QtyVal, rv value.Value, span diag.Span) (value.Value, error) {
	rq, rIsQty := rv.(value.QtyVal)
	if !rIsQty {
		rq = value.QtyVal{Mag: rv, Dim: dim.Dimensionless()}
	}
	switch op {
	case "+", "-":
		if !lq.Dim.Equal(rq.Dim) {
			return nil, dimMismatchErr(span, lq.Dim, rq.Dim, fmt.Sprintf("cannot %s quantities with mismatched dimensions", op))
		}
		mag, err := v.evalArith(op, lq.Mag, rq.Mag, span)
		if err != nil {
			return nil, err
		}
		if lq.Dim.IsDimensionless() {
			return mag, nil
		}
		return value.Qty(mag, lq.Dim, ""), nil
	case "*":
		mag, err := v.evalArith("*", lq.Mag, rq.Mag, span)
		if err != nil {
			return nil, err
		}
		nd := lq.Dim.Add(rq.Dim)
		if nd.IsDimensionless() {
			return mag, nil
		}
		return value.Qty(mag, nd, ""), nil
	case "/":
		mag, err := v.evalArith("/", lq.Mag, rq.Mag, span)
		if err != nil {
			return nil, err
		}
		nd := lq.Dim.Sub(rq.Dim)
		if nd.IsDimensionless() {
			return mag, nil
		}
		return value.Qty(mag, nd, ""), nil
	case "^":
		if rIsQty && !rq.Dim.IsDimensionless() {
			return nil, runtimeErr("E_DIM_NOT_DIMENSIONLESS", span, "exponent must be dimensionless")
		}
		rr, ok := toExactRat(rq.Mag)
		if !ok {
			if lq.Dim.IsDimensionless() {
				return v.evalArith("^", lq.Mag, rq.Mag, span)
			}
			return nil, runtimeErr("E_DIM_NONCONST_EXP", span, "exponent of dimensioned quantity must be a rational constant")
		}
		mag, err := v.evalArith("^", lq.Mag, rq.Mag, span)
		if err != nil {
			return nil, err
		}
		nd := lq.Dim.Scale(rr.ToBigRat())
		if nd.IsDimensionless() {
			return mag, nil
		}
		return value.Qty(mag, nd, ""), nil
	default:
		return nil, runtimeErr("E_TYPE_MISMATCH", span, fmt.Sprintf("operator %s not supported on Qty", op))
	}
}

func evalFloatArith(op string, a, b float64, span diag.Span) (value.Value, error) {
	switch op {
	case "+":
		return value.Float(a + b), nil
	case "-":
		return value.Float(a - b), nil
	case "*":
		return value.Float(a * b), nil
	case "/":
		if b == 0 {
			return nil, runtimeErr("E_RUNTIME_DIV_ZERO", span, "float division by zero")
		}
		return value.Float(a / b), nil
	case "%":
		if b == 0 {
			return nil, runtimeErr("E_RUNTIME_DIV_ZERO", span, "float modulo by zero")
		}
		return value.Float(math.Mod(a, b)), nil
	case "^":
		return value.Float(math.Pow(a, b)), nil
	default:
		return nil, runtimeErr("E_TYPE_MISMATCH", span, fmt.Sprintf("operator %s not supported on Float", op))
	}
}

func evalIntervalArith(op string, a *num.Interval, rv value.Value, span diag.Span) (value.Value, error) {
	if rv.Kind() == value.KindFloat {
		return nil, runtimeErr("E_PROMO_UNCERTIFIED", span, "cannot mix Interval and Float; use interval_from_float() or interval_ulp()")
	}
	prec := a.Prec
	if prec < 53 {
		prec = 128
	}
	if op == "^" {
		if ri, ok := rv.(value.IntVal); ok {
			if exp, err := ri.V.ToInt64(); err == nil {
				out, err := a.PowInt(exp)
				if err != nil {
					return nil, runtimeErr("E_RUNTIME_DOMAIN", span, err.Error())
				}
				return value.Interval(out), nil
			}
		}
		if rr, ok := rv.(value.RatVal); ok {
			out, err := a.PowRat(rr.V)
			if err != nil {
				return nil, runtimeErr("E_RUNTIME_DOMAIN", span, err.Error())
			}
			return value.Interval(out), nil
		}
	}
	b, err := toIntervalExact(rv, prec)
	if err != nil {
		return nil, runtimeErr("E_TYPE_MISMATCH", span, err.Error())
	}
	return evalIntervalBin(op, a, b, span)
}

func evalIntervalArithLeft(op string, lv value.Value, b *num.Interval, span diag.Span) (value.Value, error) {
	if lv.Kind() == value.KindFloat {
		return nil, runtimeErr("E_PROMO_UNCERTIFIED", span, "cannot mix Float and Interval; use interval_from_float() or interval_ulp()")
	}
	prec := b.Prec
	if prec < 53 {
		prec = 128
	}
	a, err := toIntervalExact(lv, prec)
	if err != nil {
		return nil, runtimeErr("E_TYPE_MISMATCH", span, err.Error())
	}
	return evalIntervalBin(op, a, b, span)
}

func evalIntervalBin(op string, a, b *num.Interval, span diag.Span) (value.Value, error) {
	switch op {
	case "+":
		return value.Interval(a.Add(b)), nil
	case "-":
		return value.Interval(a.Sub(b)), nil
	case "*":
		return value.Interval(a.Mul(b)), nil
	case "/":
		out, err := a.Div(b)
		if err != nil {
			return nil, runtimeErr("E_RUNTIME_DIV_ZERO", span, err.Error())
		}
		return value.Interval(out), nil
	case "^":
		out, err := a.Pow(b)
		if err != nil {
			return nil, runtimeErr("E_RUNTIME_DOMAIN", span, err.Error())
		}
		return value.Interval(out), nil
	default:
		return nil, runtimeErr("E_TYPE_MISMATCH", span, fmt.Sprintf("operator %s not supported on Interval", op))
	}
}

func evalCmp(op string, lv, rv value.Value, span diag.Span) (bool, error) {
	if _, isIV := lv.(value.IntervalVal); isIV {
		return false, runtimeErr("E_INTERVAL_COERCE", span, "interval comparison returns TriBool and cannot silently coerce to Bool; use lo(iv)/hi(iv)")
	}
	if _, isIV := rv.(value.IntervalVal); isIV {
		return false, runtimeErr("E_INTERVAL_COERCE", span, "interval comparison returns TriBool and cannot silently coerce to Bool; use lo(iv)/hi(iv)")
	}
	if lq, ok := lv.(value.QtyVal); ok {
		rq, ok2 := rv.(value.QtyVal)
		if !ok2 {
			if lq.Dim.IsDimensionless() {
				return evalCmp(op, lq.Mag, rv, span)
			}
			return false, dimMismatchErr(span, lq.Dim, dim.Dimensionless(), "cannot compare dimensioned quantity with dimensionless value")
		}
		if !lq.Dim.Equal(rq.Dim) {
			return false, dimMismatchErr(span, lq.Dim, rq.Dim, fmt.Sprintf("dimension mismatch in comparison %s", op))
		}
		return evalCmp(op, lq.Mag, rq.Mag, span)
	}
	if rq, ok := rv.(value.QtyVal); ok {
		if rq.Dim.IsDimensionless() {
			return evalCmp(op, lv, rq.Mag, span)
		}
		return false, dimMismatchErr(span, dim.Dimensionless(), rq.Dim, "cannot compare dimensionless value with dimensioned quantity")
	}

	var cmp int
	switch x := lv.(type) {
	case value.IntVal:
		switch y := rv.(type) {
		case value.IntVal:
			cmp = x.V.Cmp(y.V)
		case value.RatVal:
			cmp = x.V.Rat().Cmp(y.V)
		case value.FloatVal:
			return false, runtimeErr("E_PROMO_UNCERTIFIED", span, "cannot compare Int and Float; use to_float(x)")
		default:
			return false, runtimeErr("E_TYPE_MISMATCH", span, fmt.Sprintf("cannot compare %s and %s", lv.Kind(), rv.Kind()))
		}
	case value.RatVal:
		switch y := rv.(type) {
		case value.IntVal:
			cmp = x.V.Cmp(y.V.Rat())
		case value.RatVal:
			cmp = x.V.Cmp(y.V)
		case value.FloatVal:
			return false, runtimeErr("E_PROMO_UNCERTIFIED", span, "cannot compare Rat and Float; use to_float(x)")
		default:
			return false, runtimeErr("E_TYPE_MISMATCH", span, fmt.Sprintf("cannot compare %s and %s", lv.Kind(), rv.Kind()))
		}
	case value.FloatVal:
		y, ok := rv.(value.FloatVal)
		if !ok {
			if rv.Kind() == value.KindInt || rv.Kind() == value.KindRat || rv.Kind() == value.KindInterval {
				return false, runtimeErr("E_PROMO_UNCERTIFIED", span, fmt.Sprintf("cannot compare Float and %s; convert explicitly", rv.Kind()))
			}
			return false, runtimeErr("E_TYPE_MISMATCH", span, fmt.Sprintf("cannot compare Float and %s", rv.Kind()))
		}
		if math.IsNaN(x.V) || math.IsNaN(y.V) {
			return false, nil
		}
		if x.V < y.V {
			cmp = -1
		} else if x.V > y.V {
			cmp = 1
		}
	case value.StringVal:
		y, ok := rv.(value.StringVal)
		if !ok {
			return false, runtimeErr("E_TYPE_MISMATCH", span, fmt.Sprintf("cannot compare String and %s", rv.Kind()))
		}
		cmp = strings.Compare(x.V, y.V)
	default:
		return false, runtimeErr("E_TYPE_MISMATCH", span, fmt.Sprintf("operator %s not supported for %s", op, lv.Kind()))
	}

	switch op {
	case "<":
		return cmp < 0, nil
	case "<=":
		return cmp <= 0, nil
	case ">":
		return cmp > 0, nil
	case ">=":
		return cmp >= 0, nil
	default:
		return false, nil
	}
}

func evalIn(lv, rv value.Value, span diag.Span) (bool, error) {
	switch c := rv.(type) {
	case value.ListVal:
		for _, it := range c.Items {
			eq, err := value.Equal(lv, it)
			if err != nil {
				return false, err
			}
			if eq {
				return true, nil
			}
		}
		return false, nil
	case *value.MapVal:
		_, ok, err := c.GetEntry(lv)
		return ok, err
	case value.StringVal:
		s, ok := lv.(value.StringVal)
		if !ok {
			return false, runtimeErr("E_TYPE_MISMATCH", span, "left side of `in String` must be String")
		}
		return strings.Contains(c.V, s.V), nil
	default:
		return false, runtimeErr("E_TYPE_MISMATCH", span, fmt.Sprintf("operator `in` not supported for %s", rv.Kind()))
	}
}

func evalIndex(tgt, idx value.Value, span diag.Span) (value.Value, error) {
	switch c := tgt.(type) {
	case value.ListVal:
		iv, ok := idx.(value.IntVal)
		if !ok {
			return nil, runtimeErr("E_TYPE_MISMATCH", span, "list index must be Int")
		}
		i, err := iv.V.ToInt64()
		if err != nil || i < 0 || i >= int64(len(c.Items)) {
			return nil, runtimeErr("E_RUNTIME_BOUNDS", span, fmt.Sprintf("list index %s out of bounds (len %d)", iv.String(), len(c.Items)))
		}
		return c.Items[i], nil
	case value.TupleVal:
		iv, ok := idx.(value.IntVal)
		if !ok {
			return nil, runtimeErr("E_TYPE_MISMATCH", span, "tuple index must be Int")
		}
		i, err := iv.V.ToInt64()
		if err != nil || i < 0 || i >= int64(len(c.Items)) {
			return nil, runtimeErr("E_RUNTIME_BOUNDS", span, fmt.Sprintf("tuple index %s out of bounds (len %d)", iv.String(), len(c.Items)))
		}
		return c.Items[i], nil
	case *value.MapVal:
		v, ok, err := c.GetEntry(idx)
		if err != nil {
			return nil, err
		}
		if !ok {
			return nil, runtimeErr("E_RUNTIME_BOUNDS", span, fmt.Sprintf("map key %s not found", value.FormatRepr(idx)))
		}
		return v, nil
	case value.StringVal:
		iv, ok := idx.(value.IntVal)
		if !ok {
			return nil, runtimeErr("E_TYPE_MISMATCH", span, "string index must be Int")
		}
		rs := []rune(c.V)
		i, err := iv.V.ToInt64()
		if err != nil || i < 0 || i >= int64(len(rs)) {
			return nil, runtimeErr("E_RUNTIME_BOUNDS", span, fmt.Sprintf("string index %s out of bounds (len %d)", iv.String(), len(rs)))
		}
		return value.String(string(rs[i])), nil
	default:
		return nil, runtimeErr("E_TYPE_MISMATCH", span, fmt.Sprintf("cannot index value of type %s", tgt.Kind()))
	}
}

func evalField(tgt value.Value, field string, span diag.Span) (value.Value, error) {
	// Internal pattern-matching positional ADT unpack ("\x00#<i>").
	if strings.HasPrefix(field, "\x00#") {
		if a, ok := tgt.(*value.ADTVal); ok {
			if i, err := strconv.Atoi(field[2:]); err == nil && i >= 0 && i < len(a.Fields) {
				return a.Fields[i], nil
			}
		}
	}
	switch c := tgt.(type) {
	case *value.RecordVal:
		v, ok := c.Get(field)
		if !ok {
			return nil, runtimeErr("E_UNDEFINED", span, fmt.Sprintf("record has no field %q", field))
		}
		return v, nil
	case *value.ADTVal:
		if c.Named != nil {
			if v, ok := c.Named[field]; ok {
				return v, nil
			}
		}
		return nil, runtimeErr("E_UNDEFINED", span, fmt.Sprintf("variant %s has no field %q", c.Variant, field))
	case *value.MapVal:
		if v, ok := c.GetString(field); ok {
			return v, nil
		}
		return nil, runtimeErr("E_UNDEFINED", span, fmt.Sprintf("map has no key %q", field))
	case value.TupleVal:
		if i, err := strconv.Atoi(field); err == nil && i >= 0 && i < len(c.Items) {
			return c.Items[i], nil
		}
		return nil, runtimeErr("E_UNDEFINED", span, fmt.Sprintf("tuple has no field %q", field))
	default:
		return nil, runtimeErr("E_TYPE_MISMATCH", span, fmt.Sprintf("cannot access field .%s on %s", field, tgt.Kind()))
	}
}

func materializeRange(lo, hi int64, inclusive bool, span diag.Span) (value.Value, error) {
	length := new(big.Int).Sub(big.NewInt(hi), big.NewInt(lo))
	if inclusive {
		length.Add(length, big.NewInt(1))
	}
	if length.Sign() <= 0 {
		return value.List(nil), nil
	}
	if length.Cmp(big.NewInt(maxRangeLen)) > 0 {
		return nil, runtimeErr("E_STEP_LIMIT", span, "range exceeds materialization limit (10_000_000)")
	}
	n := int(length.Int64())
	items := make([]value.Value, n)
	for i := 0; i < n; i++ {
		items[i] = value.Int64(lo + int64(i))
	}
	return value.List(items), nil
}

// installBuiltins registers ProofStatus constants and standalone core builtins.
func (v *VM) installBuiltins() {
	for _, s := range []kernel.Status{
		kernel.StatusProved,
		kernel.StatusRefuted,
		kernel.StatusCertified,
		kernel.StatusBounded,
		kernel.StatusChecked,
		kernel.StatusUnknown,
	} {
		v.defineGlobalConst(string(s), valFromValue(value.Status(s)))
	}

	reg := func(name string, fn value.BuiltinFunc) {
		v.defineGlobalConst(name, valFromValue(&value.BuiltinVal{Name: name, Fn: fn}))
	}

	reqArity := func(name string, args []value.Value, want int, span diag.Span) error {
		if len(args) != want {
			return runtimeErr("E_ARITY", span, fmt.Sprintf("%s expects %d argument(s), got %d", name, want, len(args)))
		}
		return nil
	}

	reg("print", func(ctx *value.CallContext, args []value.Value) (value.Value, error) {
		if (v.isWorker || (ctx != nil && ctx.Meter != v.Meter)) && v.opts.DomainCall != nil {
			if out, ok, err := v.opts.DomainCall("print", ctx, args); ok {
				return out, err
			}
		}
		parts := make([]string, len(args))
		for i, a := range args {
			parts[i] = value.FormatDisplay(a)
		}
		v.stdout(strings.Join(parts, " "))
		return value.Unit(), nil
	})
	reg("println", func(ctx *value.CallContext, args []value.Value) (value.Value, error) {
		if (v.isWorker || (ctx != nil && ctx.Meter != v.Meter)) && v.opts.DomainCall != nil {
			if out, ok, err := v.opts.DomainCall("println", ctx, args); ok {
				return out, err
			}
		}
		parts := make([]string, len(args))
		for i, a := range args {
			parts[i] = value.FormatDisplay(a)
		}
		v.stdout(strings.Join(parts, " ") + "\n")
		return value.Unit(), nil
	})
	reg("len", func(ctx *value.CallContext, args []value.Value) (value.Value, error) {
		if err := reqArity("len", args, 1, ctx.Span); err != nil {
			return nil, err
		}
		switch x := args[0].(type) {
		case value.StringVal:
			return value.Int64(int64(len([]rune(x.V)))), nil
		case value.ListVal:
			return value.Int64(int64(len(x.Items))), nil
		case value.TupleVal:
			return value.Int64(int64(len(x.Items))), nil
		case *value.MapVal:
			return value.Int64(int64(x.Len())), nil
		default:
			return nil, runtimeErr("E_TYPE_MISMATCH", ctx.Span, fmt.Sprintf("len() not supported on %s", args[0].Kind()))
		}
	})
	reg("str", func(ctx *value.CallContext, args []value.Value) (value.Value, error) {
		if err := reqArity("str", args, 1, ctx.Span); err != nil {
			return nil, err
		}
		return value.String(value.FormatDisplay(args[0])), nil
	})
	reg("append_str", func(ctx *value.CallContext, args []value.Value) (value.Value, error) {
		if err := reqArity("append_str", args, 2, ctx.Span); err != nil {
			return nil, err
		}
		a, ok1 := args[0].(value.StringVal)
		b, ok2 := args[1].(value.StringVal)
		if !ok1 || !ok2 {
			return nil, runtimeErr("E_TYPE_MISMATCH", ctx.Span, "append_str expects (String, String)")
		}
		if len(a.V) > maxStringBytes || len(b.V) > maxStringBytes-len(a.V) {
			return nil, runtimeErr("E_STEP_LIMIT", ctx.Span, "string exceeds maximum length (16 MiB)")
		}
		return value.String(a.V + b.V), nil
	})
	reg("assert", func(ctx *value.CallContext, args []value.Value) (value.Value, error) {
		if len(args) < 1 || len(args) > 2 {
			return nil, runtimeErr("E_ARITY", ctx.Span, fmt.Sprintf("assert expects 1 or 2 argument(s), got %d", len(args)))
		}
		bv, ok := args[0].(value.BoolVal)
		if !ok {
			if _, isIV := args[0].(value.IntervalVal); isIV {
				return nil, runtimeErr("E_INTERVAL_COERCE", ctx.Span, "interval cannot coerce to Bool in assert")
			}
			return nil, runtimeErr("E_TYPE_MISMATCH", ctx.Span, fmt.Sprintf("assert expects Bool, got %s", args[0].Kind()))
		}
		if !bv.V {
			msg := "assertion failed"
			if len(args) == 2 {
				msg = value.FormatDisplay(args[1])
			}
			return nil, runtimeErr("E_RUNTIME_ASSERT", ctx.Span, msg)
		}
		return value.Unit(), nil
	})
	reg("assert_eq", func(ctx *value.CallContext, args []value.Value) (value.Value, error) {
		if len(args) < 2 || len(args) > 3 {
			return nil, runtimeErr("E_ARITY", ctx.Span, fmt.Sprintf("assert_eq expects 2 or 3 argument(s), got %d", len(args)))
		}
		eq, err := value.Equal(args[0], args[1])
		if err != nil {
			return nil, err
		}
		if !eq {
			msg := fmt.Sprintf("assert_eq failed: left=%s, right=%s", value.FormatRepr(args[0]), value.FormatRepr(args[1]))
			if len(args) == 3 {
				msg = value.FormatDisplay(args[2]) + ": " + msg
			}
			return nil, runtimeErr("E_RUNTIME_ASSERT", ctx.Span, msg)
		}
		return value.Unit(), nil
	})
	reg("idiv", func(ctx *value.CallContext, args []value.Value) (value.Value, error) {
		if err := reqArity("idiv", args, 2, ctx.Span); err != nil {
			return nil, err
		}
		a, ok1 := args[0].(value.IntVal)
		b, ok2 := args[1].(value.IntVal)
		if !ok1 || !ok2 {
			return nil, runtimeErr("E_TYPE_MISMATCH", ctx.Span, "idiv expects (Int, Int)")
		}
		q, err := a.V.Quo(b.V)
		if err != nil {
			return nil, runtimeErr("E_RUNTIME_DIV_ZERO", ctx.Span, err.Error())
		}
		return value.Int(q), nil
	})
	reg("floor_div", func(ctx *value.CallContext, args []value.Value) (value.Value, error) {
		if err := reqArity("floor_div", args, 2, ctx.Span); err != nil {
			return nil, err
		}
		a, ok1 := args[0].(value.IntVal)
		b, ok2 := args[1].(value.IntVal)
		if !ok1 || !ok2 {
			return nil, runtimeErr("E_TYPE_MISMATCH", ctx.Span, "floor_div expects (Int, Int)")
		}
		q, err := a.V.FloorDiv(b.V)
		if err != nil {
			return nil, runtimeErr("E_RUNTIME_DIV_ZERO", ctx.Span, err.Error())
		}
		return value.Int(q), nil
	})
	reg("abs", func(ctx *value.CallContext, args []value.Value) (value.Value, error) {
		if err := reqArity("abs", args, 1, ctx.Span); err != nil {
			return nil, err
		}
		switch x := args[0].(type) {
		case value.IntVal:
			return value.Int(x.V.Abs()), nil
		case value.RatVal:
			return value.Rat(x.V.Abs()), nil
		case value.FloatVal:
			return value.Float(math.Abs(x.V)), nil
		case value.IntervalVal:
			return value.Interval(x.V.Abs()), nil
		case value.QtyVal:
			if m, ok := x.Mag.(value.IntVal); ok {
				return value.Qty(value.Int(m.V.Abs()), x.Dim, x.Unit), nil
			}
			if m, ok := x.Mag.(value.RatVal); ok {
				return value.Qty(value.Rat(m.V.Abs()), x.Dim, x.Unit), nil
			}
			if m, ok := x.Mag.(value.FloatVal); ok {
				return value.Qty(value.Float(math.Abs(m.V)), x.Dim, x.Unit), nil
			}
			return nil, runtimeErr("E_TYPE_MISMATCH", ctx.Span, "abs() not supported on Qty magnitude")
		default:
			return nil, runtimeErr("E_TYPE_MISMATCH", ctx.Span, fmt.Sprintf("abs() not supported on %s", args[0].Kind()))
		}
	})
	reg("min", func(ctx *value.CallContext, args []value.Value) (value.Value, error) {
		if err := reqArity("min", args, 2, ctx.Span); err != nil {
			return nil, err
		}
		lt, err := evalCmp("<", args[0], args[1], ctx.Span)
		if err != nil {
			return nil, err
		}
		if lt {
			return args[0], nil
		}
		return args[1], nil
	})
	reg("max", func(ctx *value.CallContext, args []value.Value) (value.Value, error) {
		if err := reqArity("max", args, 2, ctx.Span); err != nil {
			return nil, err
		}
		gt, err := evalCmp(">", args[0], args[1], ctx.Span)
		if err != nil {
			return nil, err
		}
		if gt {
			return args[0], nil
		}
		return args[1], nil
	})
	reg("int", func(ctx *value.CallContext, args []value.Value) (value.Value, error) {
		if err := reqArity("int", args, 1, ctx.Span); err != nil {
			return nil, err
		}
		switch x := args[0].(type) {
		case value.IntVal:
			return x, nil
		case value.RatVal:
			q := new(big.Int).Quo(x.V.ToBigRat().Num(), x.V.ToBigRat().Denom())
			return value.IntBig(q), nil
		case value.FloatVal:
			if math.IsNaN(x.V) || math.IsInf(x.V, 0) {
				return nil, runtimeErr("E_RUNTIME_DOMAIN", ctx.Span, "cannot convert NaN/Inf to Int")
			}
			return value.Int64(int64(x.V)), nil
		case value.StringVal:
			n, err := parseIntLit(x.V)
			if err != nil {
				return nil, runtimeErr("E_RUNTIME_DOMAIN", ctx.Span, err.Error())
			}
			return value.Int(n), nil
		default:
			return nil, runtimeErr("E_TYPE_MISMATCH", ctx.Span, fmt.Sprintf("cannot convert %s to Int", args[0].Kind()))
		}
	})
	reg("rat", func(ctx *value.CallContext, args []value.Value) (value.Value, error) {
		if len(args) == 1 {
			switch x := args[0].(type) {
			case value.IntVal:
				return value.Rat(x.V.Rat()), nil
			case value.RatVal:
				return x, nil
			case value.StringVal:
				r, err := parseDecLit(x.V)
				if err != nil {
					return nil, runtimeErr("E_RUNTIME_DOMAIN", ctx.Span, err.Error())
				}
				return value.Rat(r), nil
			default:
				return nil, runtimeErr("E_TYPE_MISMATCH", ctx.Span, fmt.Sprintf("cannot convert %s to Rat", args[0].Kind()))
			}
		}
		if len(args) == 2 {
			p, ok1 := args[0].(value.IntVal)
			q, ok2 := args[1].(value.IntVal)
			if !ok1 || !ok2 {
				return nil, runtimeErr("E_TYPE_MISMATCH", ctx.Span, "rat(p, q) expects (Int, Int)")
			}
			r, err := num.NewRatFromInts(p.V, q.V)
			if err != nil {
				return nil, runtimeErr("E_RUNTIME_DIV_ZERO", ctx.Span, err.Error())
			}
			return value.Rat(r), nil
		}
		return nil, runtimeErr("E_ARITY", ctx.Span, "rat expects 1 or 2 arguments")
	})
	reg("to_float", func(ctx *value.CallContext, args []value.Value) (value.Value, error) {
		if err := reqArity("to_float", args, 1, ctx.Span); err != nil {
			return nil, err
		}
		switch x := args[0].(type) {
		case value.FloatVal:
			return x, nil
		case value.IntVal:
			f, _ := new(big.Float).SetInt(x.V.ToBigInt()).Float64()
			return value.Float(f), nil
		case value.RatVal:
			f, _ := x.V.ToBigRat().Float64()
			return value.Float(f), nil
		case value.IntervalVal:
			f, _ := x.V.Midpoint().Float64()
			return value.Float(f), nil
		default:
			return nil, runtimeErr("E_TYPE_MISMATCH", ctx.Span, fmt.Sprintf("cannot convert %s to Float", args[0].Kind()))
		}
	})
	reg("push", func(ctx *value.CallContext, args []value.Value) (value.Value, error) {
		if err := reqArity("push", args, 2, ctx.Span); err != nil {
			return nil, err
		}
		lv, ok := args[0].(value.ListVal)
		if !ok {
			return nil, runtimeErr("E_TYPE_MISMATCH", ctx.Span, "push expects List as first argument")
		}
		n := len(lv.Items) + 1
		allocBytes := int64(n) * 16
		if ctx != nil && ctx.Meter != nil && ctx.Meter != v.Meter {
			ctx.Meter.AllocBytes += allocBytes
			if v.MaxAllocBytes > 0 && ctx.Meter.AllocBytes > v.MaxAllocBytes {
				return nil, runtimeErr("E_OOM", ctx.Span, fmt.Sprintf("VM memory limit exceeded (%d bytes)", v.MaxAllocBytes))
			}
		} else if err := v.chargeAlloc(allocBytes, ctx.Span); err != nil {
			return nil, err
		}
		out := make([]value.Value, n)
		copy(out, lv.Items)
		out[len(lv.Items)] = args[1]
		return value.List(out), nil
	})
	reg("slice", func(ctx *value.CallContext, args []value.Value) (value.Value, error) {
		if err := reqArity("slice", args, 3, ctx.Span); err != nil {
			return nil, err
		}
		lv, ok := args[0].(value.ListVal)
		if !ok {
			return nil, runtimeErr("E_TYPE_MISMATCH", ctx.Span, "slice expects List")
		}
		loV, ok1 := args[1].(value.IntVal)
		hiV, ok2 := args[2].(value.IntVal)
		if !ok1 || !ok2 {
			return nil, runtimeErr("E_TYPE_MISMATCH", ctx.Span, "slice bounds must be Int")
		}
		lo, err1 := loV.V.ToInt64()
		hi, err2 := hiV.V.ToInt64()
		if err1 != nil || err2 != nil || lo < 0 || hi > int64(len(lv.Items)) || lo > hi {
			return nil, runtimeErr("E_RUNTIME_BOUNDS", ctx.Span, "slice bounds out of range")
		}
		out := make([]value.Value, hi-lo)
		copy(out, lv.Items[lo:hi])
		return value.List(out), nil
	})
	reg("range", func(ctx *value.CallContext, args []value.Value) (value.Value, error) {
		if len(args) != 2 && len(args) != 3 {
			return nil, runtimeErr("E_ARITY", ctx.Span, "range expects 2 or 3 arguments")
		}
		loV, ok1 := args[0].(value.IntVal)
		hiV, ok2 := args[1].(value.IntVal)
		if !ok1 || !ok2 {
			return nil, runtimeErr("E_TYPE_MISMATCH", ctx.Span, "range bounds must be Int")
		}
		lo, err1 := loV.V.ToInt64()
		hi, err2 := hiV.V.ToInt64()
		if err1 != nil || err2 != nil {
			return nil, runtimeErr("E_RUNTIME_DOMAIN", ctx.Span, "range bounds overflow int64")
		}
		step := int64(1)
		if len(args) == 3 {
			sv, ok3 := args[2].(value.IntVal)
			if !ok3 {
				return nil, runtimeErr("E_TYPE_MISMATCH", ctx.Span, "range step must be Int")
			}
			var err3 error
			step, err3 = sv.V.ToInt64()
			if err3 != nil || step == 0 {
				return nil, runtimeErr("E_RUNTIME_DOMAIN", ctx.Span, "range step must be non-zero int64")
			}
		}
		spanLen := new(big.Int).Sub(big.NewInt(hi), big.NewInt(lo))
		var count *big.Int
		if step > 0 {
			if spanLen.Sign() <= 0 {
				return value.List(nil), nil
			}
			// ceil(spanLen / step)
			st := big.NewInt(step)
			count = new(big.Int).Quo(new(big.Int).Add(spanLen, new(big.Int).Sub(st, big.NewInt(1))), st)
		} else {
			if spanLen.Sign() >= 0 {
				return value.List(nil), nil
			}
			spanLen.Neg(spanLen)
			st := big.NewInt(-step)
			count = new(big.Int).Quo(new(big.Int).Add(spanLen, new(big.Int).Sub(st, big.NewInt(1))), st)
		}
		if count.Cmp(big.NewInt(maxRangeLen)) > 0 {
			return nil, runtimeErr("E_STEP_LIMIT", ctx.Span, "range exceeds materialization limit")
		}
		n := int(count.Int64())
		out := make([]value.Value, n)
		cur := lo
		for k := 0; k < n; k++ {
			out[k] = value.Int64(cur)
			cur += step
		}
		return value.List(out), nil
	})
	reg("map", func(ctx *value.CallContext, args []value.Value) (value.Value, error) {
		if err := reqArity("map", args, 2, ctx.Span); err != nil {
			return nil, err
		}
		lv, ok := args[0].(value.ListVal)
		if !ok {
			return nil, runtimeErr("E_TYPE_MISMATCH", ctx.Span, "map expects List")
		}
		out := make([]value.Value, len(lv.Items))
		for i, it := range lv.Items {
			res, err := ctx.Invoke(args[1], []value.Value{it}, ctx.Span)
			if err != nil {
				return nil, err
			}
			out[i] = res
		}
		return value.List(out), nil
	})
	reg("filter", func(ctx *value.CallContext, args []value.Value) (value.Value, error) {
		if err := reqArity("filter", args, 2, ctx.Span); err != nil {
			return nil, err
		}
		lv, ok := args[0].(value.ListVal)
		if !ok {
			return nil, runtimeErr("E_TYPE_MISMATCH", ctx.Span, "filter expects List")
		}
		var out []value.Value
		for _, it := range lv.Items {
			res, err := ctx.Invoke(args[1], []value.Value{it}, ctx.Span)
			if err != nil {
				return nil, err
			}
			bv, ok := res.(value.BoolVal)
			if !ok {
				return nil, runtimeErr("E_TYPE_MISMATCH", ctx.Span, "filter predicate must return Bool")
			}
			if bv.V {
				out = append(out, it)
			}
		}
		return value.List(out), nil
	})
	reg("fold", func(ctx *value.CallContext, args []value.Value) (value.Value, error) {
		if err := reqArity("fold", args, 3, ctx.Span); err != nil {
			return nil, err
		}
		lv, ok := args[0].(value.ListVal)
		if !ok {
			return nil, runtimeErr("E_TYPE_MISMATCH", ctx.Span, "fold expects List")
		}
		acc := args[1]
		for _, it := range lv.Items {
			var err error
			acc, err = ctx.Invoke(args[2], []value.Value{acc, it}, ctx.Span)
			if err != nil {
				return nil, err
			}
		}
		return acc, nil
	})
	reg("sorted", func(ctx *value.CallContext, args []value.Value) (value.Value, error) {
		if err := reqArity("sorted", args, 1, ctx.Span); err != nil {
			return nil, err
		}
		lv, ok := args[0].(value.ListVal)
		if !ok {
			return nil, runtimeErr("E_TYPE_MISMATCH", ctx.Span, "sorted expects List")
		}
		for i := 1; i < len(lv.Items); i++ {
			le, err := evalCmp("<=", lv.Items[i-1], lv.Items[i], ctx.Span)
			if err != nil {
				return nil, err
			}
			if !le {
				return value.Bool(false), nil
			}
		}
		return value.Bool(true), nil
	})
	reg("keys", func(ctx *value.CallContext, args []value.Value) (value.Value, error) {
		if err := reqArity("keys", args, 1, ctx.Span); err != nil {
			return nil, err
		}
		m, ok := args[0].(*value.MapVal)
		if !ok {
			return nil, runtimeErr("E_TYPE_MISMATCH", ctx.Span, "keys expects Map")
		}
		out := make([]value.Value, 0, len(m.Order))
		for _, ck := range m.Order {
			out = append(out, m.Keys[ck])
		}
		return value.List(out), nil
	})
	reg("values", func(ctx *value.CallContext, args []value.Value) (value.Value, error) {
		if err := reqArity("values", args, 1, ctx.Span); err != nil {
			return nil, err
		}
		m, ok := args[0].(*value.MapVal)
		if !ok {
			return nil, runtimeErr("E_TYPE_MISMATCH", ctx.Span, "values expects Map")
		}
		out := make([]value.Value, 0, len(m.Order))
		for _, ck := range m.Order {
			out = append(out, m.Entries[ck])
		}
		return value.List(out), nil
	})
	reg("has_key", func(ctx *value.CallContext, args []value.Value) (value.Value, error) {
		if err := reqArity("has_key", args, 2, ctx.Span); err != nil {
			return nil, err
		}
		m, ok := args[0].(*value.MapVal)
		if !ok {
			return nil, runtimeErr("E_TYPE_MISMATCH", ctx.Span, "has_key expects Map")
		}
		_, found, err := m.GetEntry(args[1])
		if err != nil {
			return nil, err
		}
		return value.Bool(found), nil
	})
	reg("get", func(ctx *value.CallContext, args []value.Value) (value.Value, error) {
		if len(args) != 2 && len(args) != 3 {
			return nil, runtimeErr("E_ARITY", ctx.Span, "get expects 2 or 3 arguments")
		}
		m, ok := args[0].(*value.MapVal)
		if !ok {
			return nil, runtimeErr("E_TYPE_MISMATCH", ctx.Span, "get expects Map")
		}
		val, found, err := m.GetEntry(args[1])
		if err != nil {
			return nil, err
		}
		if found {
			return val, nil
		}
		if len(args) == 3 {
			return args[2], nil
		}
		return nil, runtimeErr("E_RUNTIME_BOUNDS", ctx.Span, fmt.Sprintf("map key %s not found", value.FormatRepr(args[1])))
	})
	reg("set", func(ctx *value.CallContext, args []value.Value) (value.Value, error) {
		if err := reqArity("set", args, 3, ctx.Span); err != nil {
			return nil, err
		}
		m, ok := args[0].(*value.MapVal)
		if !ok {
			return nil, runtimeErr("E_TYPE_MISMATCH", ctx.Span, "set expects Map")
		}
		cp := m.Clone()
		if err := cp.SetEntry(args[1], args[2]); err != nil {
			return nil, err
		}
		return cp, nil
	})
	reg("steps", func(ctx *value.CallContext, args []value.Value) (value.Value, error) {
		if err := reqArity("steps", args, 0, ctx.Span); err != nil {
			return nil, err
		}
		if ctx != nil && ctx.Meter != nil {
			return value.Int64(ctx.Meter.Steps), nil
		}
		return value.Int64(v.Meter.Steps), nil
	})
	reg("status_of", func(ctx *value.CallContext, args []value.Value) (value.Value, error) {
		if err := reqArity("status_of", args, 1, ctx.Span); err != nil {
			return nil, err
		}
		switch x := args[0].(type) {
		case value.StatusVal:
			return x, nil
		case *value.RecordVal:
			if s, ok := x.Get("status"); ok {
				return s, nil
			}
		case *value.CertVal:
			if x.Obl != nil {
				return value.Status(x.Obl.Status), nil
			}
			if x.Cert != nil {
				return value.Status(x.Cert.OverallStatus), nil
			}
		}
		return nil, runtimeErr("E_TYPE_MISMATCH", ctx.Span, fmt.Sprintf("status_of not supported on %s", args[0].Kind()))
	})
	reg("verify_cert", func(ctx *value.CallContext, args []value.Value) (value.Value, error) {
		if err := reqArity("verify_cert", args, 1, ctx.Span); err != nil {
			return nil, err
		}
		cv, ok := args[0].(*value.CertVal)
		if !ok {
			return nil, runtimeErr("E_TYPE_MISMATCH", ctx.Span, fmt.Sprintf("verify_cert expects Cert, got %s", args[0].Kind()))
		}
		if cv.Obl != nil {
			if err := kernel.VerifyObligation(cv.Obl); err != nil {
				return value.Bool(false), nil
			}
			return value.Bool(true), nil
		}
		if cv.Cert != nil {
			if err := kernel.Verify(cv.Cert); err != nil {
				return value.Bool(false), nil
			}
			return value.Bool(true), nil
		}
		return value.Bool(false), nil
	})
	reg("interval", func(ctx *value.CallContext, args []value.Value) (value.Value, error) {
		if len(args) < 1 || len(args) > 3 {
			return nil, runtimeErr("E_ARITY", ctx.Span, "interval() expects 1 to 3 arguments")
		}
		lo, ok := toExactRat(args[0])
		if !ok {
			return nil, runtimeErr("E_PROMO_UNCERTIFIED", ctx.Span, "interval() expects exact Int or Rat endpoints; use interval_from_float() for Float")
		}
		hi := lo
		if len(args) >= 2 {
			hi, ok = toExactRat(args[1])
			if !ok {
				return nil, runtimeErr("E_PROMO_UNCERTIFIED", ctx.Span, "interval() expects exact Int or Rat endpoints")
			}
		}
		prec := uint(128)
		if len(args) == 3 {
			pv, ok := args[2].(value.IntVal)
			if !ok {
				return nil, runtimeErr("E_TYPE_MISMATCH", ctx.Span, "interval prec must be Int")
			}
			p64, err := pv.V.ToInt64()
			if err != nil || p64 < 53 {
				return nil, runtimeErr("E_RUNTIME_DOMAIN", ctx.Span, "interval prec must be >= 53")
			}
			prec = uint(p64)
		}
		iv, err := num.NewIntervalFromEndpoints(lo.ToBigRat(), hi.ToBigRat(), prec)
		if err != nil {
			return nil, runtimeErr("E_RUNTIME_DOMAIN", ctx.Span, err.Error())
		}
		return value.Interval(iv), nil
	})
	reg("lo", func(ctx *value.CallContext, args []value.Value) (value.Value, error) {
		if err := reqArity("lo", args, 1, ctx.Span); err != nil {
			return nil, err
		}
		iv, ok := args[0].(value.IntervalVal)
		if !ok {
			return nil, runtimeErr("E_TYPE_MISMATCH", ctx.Span, "lo() expects Interval")
		}
		return value.Float(iv.V.LoFloat()), nil
	})
	reg("hi", func(ctx *value.CallContext, args []value.Value) (value.Value, error) {
		if err := reqArity("hi", args, 1, ctx.Span); err != nil {
			return nil, err
		}
		iv, ok := args[0].(value.IntervalVal)
		if !ok {
			return nil, runtimeErr("E_TYPE_MISMATCH", ctx.Span, "hi() expects Interval")
		}
		return value.Float(iv.V.HiFloat()), nil
	})
	reg("midpoint", func(ctx *value.CallContext, args []value.Value) (value.Value, error) {
		if err := reqArity("midpoint", args, 1, ctx.Span); err != nil {
			return nil, err
		}
		iv, ok := args[0].(value.IntervalVal)
		if !ok {
			return nil, runtimeErr("E_TYPE_MISMATCH", ctx.Span, "midpoint() expects Interval")
		}
		f, _ := iv.V.Midpoint().Float64()
		return value.Float(f), nil
	})
	reg("width", func(ctx *value.CallContext, args []value.Value) (value.Value, error) {
		if err := reqArity("width", args, 1, ctx.Span); err != nil {
			return nil, err
		}
		iv, ok := args[0].(value.IntervalVal)
		if !ok {
			return nil, runtimeErr("E_TYPE_MISMATCH", ctx.Span, "width() expects Interval")
		}
		return value.Float(iv.V.Width()), nil
	})
	reg("sqrt", func(ctx *value.CallContext, args []value.Value) (value.Value, error) {
		if v.opts.DomainCall != nil {
			if out, ok, err := v.opts.DomainCall("sqrt", ctx, args); ok {
				return out, err
			}
		}
		if err := reqArity("sqrt", args, 1, ctx.Span); err != nil {
			return nil, err
		}
		switch x := args[0].(type) {
		case value.FloatVal:
			if x.V < 0 {
				return nil, runtimeErr("E_RUNTIME_DOMAIN", ctx.Span, "sqrt of negative float")
			}
			return value.Float(math.Sqrt(x.V)), nil
		case value.IntervalVal:
			out, err := x.V.Sqrt()
			if err != nil {
				return nil, runtimeErr("E_RUNTIME_DOMAIN", ctx.Span, err.Error())
			}
			return value.Interval(out), nil
		case value.IntVal:
			iv := num.NewIntervalFromInt(x.V, 128)
			out, err := iv.Sqrt()
			if err != nil {
				return nil, runtimeErr("E_RUNTIME_DOMAIN", ctx.Span, err.Error())
			}
			return value.Interval(out), nil
		case value.RatVal:
			iv := num.NewIntervalFromRat(x.V, 128)
			out, err := iv.Sqrt()
			if err != nil {
				return nil, runtimeErr("E_RUNTIME_DOMAIN", ctx.Span, err.Error())
			}
			return value.Interval(out), nil
		default:
			return nil, runtimeErr("E_TYPE_MISMATCH", ctx.Span, fmt.Sprintf("sqrt not supported on %s", args[0].Kind()))
		}
	})
}

func sortStrings(ss []string) []string {
	out := make([]string, len(ss))
	copy(out, ss)
	sort.Strings(out)
	return out
}
