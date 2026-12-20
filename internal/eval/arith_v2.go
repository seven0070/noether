package eval

import (
	"fmt"
	"math"
	"math/big"

	"noether/internal/diag"
	"noether/internal/dim"
	"noether/internal/num"
	"noether/internal/revad"
	"noether/internal/tensor"
	"noether/internal/value"
)

func evalComplexUnary(op string, c value.ComplexVal, span diag.Span) (value.Value, error) {
	if op != "-" {
		return nil, runtimeErr("E_TYPE_MISMATCH", span, fmt.Sprintf("unary %s not supported for Complex", op))
	}
	switch c.Mode {
	case value.ComplexModeRat:
		return value.ComplexRat(c.Rat.Neg()), nil
	case value.ComplexModeIV:
		return value.ComplexIV(c.IV.Neg()), nil
	case value.ComplexModeFloat:
		return value.ComplexFloat(c.Flt.Neg()), nil
	default:
		return nil, runtimeErr("E_TYPE_MISMATCH", span, "invalid Complex mode")
	}
}

func evalComplexArith(op string, lv, rv value.Value, span diag.Span) (value.Value, error) {
	lc, lIsC := lv.(value.ComplexVal)
	rc, rIsC := rv.(value.ComplexVal)

	if lIsC && rIsC {
		if lc.Mode != rc.Mode {
			if lc.Mode == value.ComplexModeFloat || rc.Mode == value.ComplexModeFloat {
				return nil, runtimeErr("E_PROMO_UNCERTIFIED", span, fmt.Sprintf("cannot mix Complex(%s) and Complex(%s) with %s; convert explicitly", lc.Mode, rc.Mode, op))
			}
			// ComplexRat + ComplexIV -> promote exact rat into outward-rounded IV at IV precision.
			if lc.Mode == value.ComplexModeRat && rc.Mode == value.ComplexModeIV {
				p := complexIVPrec(rc.IV)
				lc = value.ComplexVal{Mode: value.ComplexModeIV, IV: complexRatToIV(lc.Rat, p)}
			} else if lc.Mode == value.ComplexModeIV && rc.Mode == value.ComplexModeRat {
				p := complexIVPrec(lc.IV)
				rc = value.ComplexVal{Mode: value.ComplexModeIV, IV: complexRatToIV(rc.Rat, p)}
			}
		}
		switch lc.Mode {
		case value.ComplexModeRat:
			switch op {
			case "+":
				return value.ComplexRat(lc.Rat.Add(rc.Rat)), nil
			case "-":
				return value.ComplexRat(lc.Rat.Sub(rc.Rat)), nil
			case "*":
				return value.ComplexRat(lc.Rat.Mul(rc.Rat)), nil
			case "/":
				q, err := lc.Rat.Div(rc.Rat)
				if err != nil {
					return nil, runtimeErr("E_RUNTIME_DIV_ZERO", span, err.Error())
				}
				return value.ComplexRat(q), nil
			default:
				return nil, runtimeErr("E_TYPE_MISMATCH", span, fmt.Sprintf("operator %s not supported for Complex(rat)", op))
			}
		case value.ComplexModeIV:
			switch op {
			case "+":
				return value.ComplexIV(lc.IV.Add(rc.IV)), nil
			case "-":
				return value.ComplexIV(lc.IV.Sub(rc.IV)), nil
			case "*":
				return value.ComplexIV(lc.IV.Mul(rc.IV)), nil
			case "/":
				q, err := lc.IV.Div(rc.IV)
				if err != nil {
					return nil, runtimeErr("E_RUNTIME_DIV_ZERO", span, err.Error())
				}
				return value.ComplexIV(q), nil
			case "^":
				q, err := lc.IV.Pow(rc.IV)
				if err != nil {
					return nil, runtimeErr("E_RUNTIME_DOMAIN", span, err.Error())
				}
				return value.ComplexIV(q), nil
			default:
				return nil, runtimeErr("E_TYPE_MISMATCH", span, fmt.Sprintf("operator %s not supported for Complex(iv)", op))
			}
		case value.ComplexModeFloat:
			switch op {
			case "+":
				return value.ComplexFloat(lc.Flt.Add(rc.Flt)), nil
			case "-":
				return value.ComplexFloat(lc.Flt.Sub(rc.Flt)), nil
			case "*":
				return value.ComplexFloat(lc.Flt.Mul(rc.Flt)), nil
			case "/":
				q, err := lc.Flt.Div(rc.Flt)
				if err != nil {
					return nil, runtimeErr("E_RUNTIME_DIV_ZERO", span, err.Error())
				}
				return value.ComplexFloat(q), nil
			case "^":
				return value.ComplexFloat(lc.Flt.Pow(rc.Flt)), nil
			default:
				return nil, runtimeErr("E_TYPE_MISMATCH", span, fmt.Sprintf("operator %s not supported for Complex(float)", op))
			}
		}
	}

	// Handle Complex op Int exponent (PowInt)
	if op == "^" && lIsC {
		if ri, ok := rv.(value.IntVal); ok {
			exp, err := ri.V.ToInt64()
			if err != nil {
				return nil, runtimeErr("E_RUNTIME_DOMAIN", span, "complex exponent too large")
			}
			switch lc.Mode {
			case value.ComplexModeRat:
				p, err := lc.Rat.PowInt(exp)
				if err != nil {
					return nil, runtimeErr("E_RUNTIME_DIV_ZERO", span, err.Error())
				}
				return value.ComplexRat(p), nil
			case value.ComplexModeIV:
				p, err := lc.IV.PowInt(exp)
				if err != nil {
					return nil, runtimeErr("E_RUNTIME_DOMAIN", span, err.Error())
				}
				return value.ComplexIV(p), nil
			case value.ComplexModeFloat:
				p, err := lc.Flt.PowInt(exp)
				if err != nil {
					return nil, runtimeErr("E_RUNTIME_DIV_ZERO", span, err.Error())
				}
				return value.ComplexFloat(p), nil
			}
		}
	}

	// Lift scalar operand to match the Complex mode (zero silent Float<->exact mixing!).
	mode := lc.Mode
	if !lIsC {
		mode = rc.Mode
	}
	var lcv, rcv value.Value
	if lIsC {
		lcv = lc
	} else {
		var err error
		lcv, err = liftScalarToComplex(lv, mode, complexIVPrecOf(rc), span)
		if err != nil {
			return nil, err
		}
	}
	if rIsC {
		rcv = rc
	} else {
		var err error
		rcv, err = liftScalarToComplex(rv, mode, complexIVPrecOf(lc), span)
		if err != nil {
			return nil, err
		}
	}
	return evalComplexArith(op, lcv, rcv, span)
}

func complexIVPrec(z *num.ComplexIV) uint {
	if z != nil && z.Re != nil && z.Re.Prec >= 53 {
		return z.Re.Prec
	}
	if z != nil && z.Im != nil && z.Im.Prec >= 53 {
		return z.Im.Prec
	}
	return 128
}

func complexIVPrecOf(c value.ComplexVal) uint {
	if c.Mode == value.ComplexModeIV {
		return complexIVPrec(c.IV)
	}
	return 128
}

func complexRatToIV(z *num.ComplexRat, prec uint) *num.ComplexIV {
	if prec < 53 {
		prec = 128
	}
	re := num.NewRat(0, 1)
	im := num.NewRat(0, 1)
	if z != nil {
		if z.Re != nil {
			re = z.Re
		}
		if z.Im != nil {
			im = z.Im
		}
	}
	return num.NewComplexIV(num.NewIntervalFromRat(re, prec), num.NewIntervalFromRat(im, prec))
}

func liftScalarToComplex(v value.Value, mode value.ComplexMode, prec uint, span diag.Span) (value.Value, error) {
	switch mode {
	case value.ComplexModeRat:
		r, ok := toExactRat(v)
		if !ok {
			if v.Kind() == value.KindFloat || v.Kind() == value.KindInterval {
				return nil, runtimeErr("E_PROMO_UNCERTIFIED", span, fmt.Sprintf("cannot mix Complex(rat) and %s; convert explicitly", v.Kind()))
			}
			return nil, runtimeErr("E_TYPE_MISMATCH", span, fmt.Sprintf("cannot convert %s to Complex(rat)", v.Kind()))
		}
		return value.ComplexRat(num.NewComplexRat(r, num.NewRat(0, 1))), nil
	case value.ComplexModeIV:
		if v.Kind() == value.KindFloat {
			return nil, runtimeErr("E_PROMO_UNCERTIFIED", span, "cannot mix Complex(iv) and Float; convert explicitly")
		}
		iv, err := toIntervalExact(v, prec)
		if err != nil {
			return nil, runtimeErr("E_TYPE_MISMATCH", span, err.Error())
		}
		return value.ComplexIV(num.NewComplexIV(iv, ivZero(prec))), nil
	case value.ComplexModeFloat:
		fv, ok := v.(value.FloatVal)
		if !ok {
			if v.Kind() == value.KindInt || v.Kind() == value.KindRat || v.Kind() == value.KindInterval {
				return nil, runtimeErr("E_PROMO_UNCERTIFIED", span, fmt.Sprintf("cannot mix Complex(float) and %s; convert explicitly with to_float()", v.Kind()))
			}
			return nil, runtimeErr("E_TYPE_MISMATCH", span, fmt.Sprintf("cannot convert %s to Complex(float)", v.Kind()))
		}
		return value.ComplexFloat64(fv.V, 0), nil
	default:
		return nil, runtimeErr("E_TYPE_MISMATCH", span, "invalid Complex mode")
	}
}

func evalTensorUnary(op string, tv value.TensorVal, span diag.Span) (value.Value, error) {
	if op != "-" {
		return nil, runtimeErr("E_TYPE_MISMATCH", span, fmt.Sprintf("unary %s not supported for Tensor", op))
	}
	if tv.T == nil {
		return nil, runtimeErr("E_RUNTIME_DOMAIN", span, "nil tensor")
	}
	return value.Tensor(tv.T.Scale(-1)), nil
}

func tensorScalarFloat(v value.Value, span diag.Span) (float64, dim.Vec, error) {
	switch x := v.(type) {
	case value.FloatVal:
		return x.V, dim.Dimensionless(), nil
	case value.IntVal:
		f, _ := new(big.Float).SetInt(x.V.ToBigInt()).Float64()
		return f, dim.Dimensionless(), nil
	case value.RatVal:
		f, _ := x.V.ToBigRat().Float64()
		return f, dim.Dimensionless(), nil
	case value.QtyVal:
		f, d, err := tensorScalarFloat(x.Mag, span)
		if err != nil {
			return 0, dim.Dimensionless(), err
		}
		return f, d.Add(x.Dim), nil
	default:
		return 0, dim.Dimensionless(), runtimeErr("E_TYPE_MISMATCH", span, fmt.Sprintf("cannot combine Tensor with %s", v.Kind()))
	}
}

func evalTensorArith(op string, lv, rv value.Value, span diag.Span) (value.Value, error) {
	lt, lIsT := lv.(value.TensorVal)
	rt, rIsT := rv.(value.TensorVal)
	if lIsT && rIsT {
		if lt.T == nil || rt.T == nil {
			return nil, runtimeErr("E_RUNTIME_DOMAIN", span, "nil tensor")
		}
		var out *tensor.Tensor
		var err error
		switch op {
		case "+":
			out, err = lt.T.Add(rt.T)
		case "-":
			out, err = lt.T.Sub(rt.T)
		case "*":
			out, err = lt.T.Mul(rt.T)
		case "/":
			out, err = lt.T.Div(rt.T)
		default:
			return nil, runtimeErr("E_TYPE_MISMATCH", span, fmt.Sprintf("operator %s not supported on Tensor", op))
		}
		if err != nil {
			return nil, attachSpan(err, span)
		}
		return value.Tensor(out), nil
	}
	if lIsT {
		if lt.T == nil {
			return nil, runtimeErr("E_RUNTIME_DOMAIN", span, "nil tensor")
		}
		s, sd, err := tensorScalarFloat(rv, span)
		if err != nil {
			return nil, err
		}
		switch op {
		case "*":
			return value.Tensor(lt.T.ScaleDim(s, sd)), nil
		case "/":
			if s == 0 {
				return nil, runtimeErr("E_RUNTIME_DIV_ZERO", span, "division by zero")
			}
			return value.Tensor(lt.T.ScaleDim(1.0/s, dim.Dimensionless().Sub(sd))), nil
		case "+":
			if !lt.T.Dim.Equal(sd) {
				return nil, dimMismatchErr(span, lt.T.Dim, sd, "dimension mismatch adding scalar to Tensor")
			}
			return value.Tensor(lt.T.Map(func(x float64) float64 { return x + s })), nil
		case "-":
			if !lt.T.Dim.Equal(sd) {
				return nil, dimMismatchErr(span, lt.T.Dim, sd, "dimension mismatch subtracting scalar from Tensor")
			}
			return value.Tensor(lt.T.Map(func(x float64) float64 { return x - s })), nil
		case "^":
			if !sd.IsDimensionless() {
				return nil, runtimeErr("E_DIM_NOT_DIMENSIONLESS", span, "tensor exponent must be dimensionless")
			}
			return value.Tensor(lt.T.Map(func(x float64) float64 { return math.Pow(x, s) })), nil
		default:
			return nil, runtimeErr("E_TYPE_MISMATCH", span, fmt.Sprintf("operator %s not supported on Tensor", op))
		}
	}
	// rIsT
	if rt.T == nil {
		return nil, runtimeErr("E_RUNTIME_DOMAIN", span, "nil tensor")
	}
	s, sd, err := tensorScalarFloat(lv, span)
	if err != nil {
		return nil, err
	}
	switch op {
	case "*":
		return value.Tensor(rt.T.ScaleDim(s, sd)), nil
	case "/":
		st, err := tensor.FromSlice([]float64{s}, 1)
		if err != nil {
			return nil, err
		}
		st.Dim = sd
		out, err := st.Div(rt.T)
		if err != nil {
			return nil, attachSpan(err, span)
		}
		return value.Tensor(out), nil
	case "+":
		if !rt.T.Dim.Equal(sd) {
			return nil, dimMismatchErr(span, sd, rt.T.Dim, "dimension mismatch adding Tensor to scalar")
		}
		return value.Tensor(rt.T.Map(func(x float64) float64 { return s + x })), nil
	case "-":
		if !rt.T.Dim.Equal(sd) {
			return nil, dimMismatchErr(span, sd, rt.T.Dim, "dimension mismatch subtracting Tensor from scalar")
		}
		return value.Tensor(rt.T.Map(func(x float64) float64 { return s - x })), nil
	default:
		return nil, runtimeErr("E_TYPE_MISMATCH", span, fmt.Sprintf("operator %s not supported on Tensor", op))
	}
}

func tapeFromVal(tv value.TapeVarVal, span diag.Span) (*revad.Tape, revad.Var, error) {
	tp, ok := tv.Tape.(*revad.Tape)
	if !ok || tp == nil {
		return nil, revad.Var{}, runtimeErr("E_REVAD_INVALID_VAR", span, "invalid or inactive RevAD tape variable")
	}
	return tp, revad.Var{ID: tv.VarID, Dim: tv.Dim}, nil
}

func wrapTapeVar(tapeID int64, tp *revad.Tape, v revad.Var) value.Value {
	return value.TapeVar(tapeID, v.ID, tp.Value(v), v.Dim, tp)
}

func liftToTapeVar(tapeID int64, tp *revad.Tape, v value.Value, span diag.Span) (revad.Var, error) {
	switch x := v.(type) {
	case value.TapeVarVal:
		if x.TapeID != tapeID || x.Tape != tp {
			return revad.Var{}, runtimeErr("E_REVAD_INVALID_VAR", span, "cannot mix RevAD variables from different tapes")
		}
		return revad.Var{ID: x.VarID, Dim: x.Dim}, nil
	case value.FloatVal:
		return tp.Const(x.V, dim.Dimensionless()), nil
	case value.IntVal:
		f, _ := x.V.Rat().ToBigRat().Float64()
		return tp.Const(f, dim.Dimensionless()), nil
	case value.RatVal:
		f, _ := x.V.ToBigRat().Float64()
		return tp.Const(f, dim.Dimensionless()), nil
	case value.QtyVal:
		var f float64
		switch m := x.Mag.(type) {
		case value.FloatVal:
			f = m.V
		case value.IntVal:
			f, _ = m.V.Rat().ToBigRat().Float64()
		case value.RatVal:
			f, _ = m.V.ToBigRat().Float64()
		case value.TapeVarVal:
			if m.TapeID != tapeID || m.Tape != tp {
				return revad.Var{}, runtimeErr("E_REVAD_INVALID_VAR", span, "cannot mix RevAD variables from different tapes")
			}
			return revad.Var{ID: m.VarID, Dim: m.Dim.Add(x.Dim)}, nil
		default:
			return revad.Var{}, runtimeErr("E_TYPE_MISMATCH", span, fmt.Sprintf("cannot lift Qty(%s) onto RevAD tape", x.Mag.Kind()))
		}
		return tp.Const(f, x.Dim), nil
	default:
		return revad.Var{}, runtimeErr("E_TYPE_MISMATCH", span, fmt.Sprintf("cannot lift %s onto RevAD tape", v.Kind()))
	}
}

func evalTapeVarUnary(op string, tv value.TapeVarVal, span diag.Span) (value.Value, error) {
	if op != "-" {
		return nil, runtimeErr("E_TYPE_MISMATCH", span, fmt.Sprintf("unary %s not supported for TapeVar", op))
	}
	tp, v, err := tapeFromVal(tv, span)
	if err != nil {
		return nil, err
	}
	out, err := tp.Neg(v)
	if err != nil {
		return nil, attachSpan(err, span)
	}
	return wrapTapeVar(tv.TapeID, tp, out), nil
}

func evalTapeVarArith(op string, lv, rv value.Value, span diag.Span) (value.Value, error) {
	var ref value.TapeVarVal
	if tv, ok := lv.(value.TapeVarVal); ok {
		ref = tv
	} else if tv, ok := rv.(value.TapeVarVal); ok {
		ref = tv
	} else {
		return nil, runtimeErr("E_REVAD_INVALID_VAR", span, "expected TapeVar operand")
	}
	tp, _, err := tapeFromVal(ref, span)
	if err != nil {
		return nil, err
	}
	a, err := liftToTapeVar(ref.TapeID, tp, lv, span)
	if err != nil {
		return nil, err
	}
	if op == "^" {
		exp, _, err := tensorScalarFloat(rv, span)
		if err != nil {
			return nil, err
		}
		out, err := tp.PowConst(a, exp)
		if err != nil {
			return nil, attachSpan(err, span)
		}
		return wrapTapeVar(ref.TapeID, tp, out), nil
	}
	b, err := liftToTapeVar(ref.TapeID, tp, rv, span)
	if err != nil {
		return nil, err
	}
	var out revad.Var
	switch op {
	case "+":
		out, err = tp.Add(a, b)
	case "-":
		out, err = tp.Sub(a, b)
	case "*":
		out, err = tp.Mul(a, b)
	case "/":
		out, err = tp.Div(a, b)
	default:
		return nil, runtimeErr("E_TYPE_MISMATCH", span, fmt.Sprintf("operator %s not supported on TapeVar", op))
	}
	if err != nil {
		return nil, attachSpan(err, span)
	}
	return wrapTapeVar(ref.TapeID, tp, out), nil
}

func evalTapeVarTranscendental(name string, tv value.TapeVarVal, span diag.Span) (value.Value, error) {
	tp, v, err := tapeFromVal(tv, span)
	if err != nil {
		return nil, err
	}
	var out revad.Var
	switch name {
	case "sqrt":
		out, err = tp.Sqrt(v)
	case "sin":
		out, err = tp.Sin(v)
	case "cos":
		out, err = tp.Cos(v)
	case "exp":
		out, err = tp.Exp(v)
	case "ln", "log":
		out, err = tp.Ln(v)
	case "tanh":
		out, err = tp.Tanh(v)
	case "relu":
		out, err = tp.ReLU(v)
	default:
		return nil, runtimeErr("E_TYPE_MISMATCH", span, fmt.Sprintf("%s() not supported for RevAD TapeVar", name))
	}
	if err != nil {
		return nil, attachSpan(err, span)
	}
	return wrapTapeVar(tv.TapeID, tp, out), nil
}

func evalTapeVarCmp(op string, lv, rv value.Value, span diag.Span) (value.Value, error) {
	lf, _, err := scalarOrTapeFloat(lv, span)
	if err != nil {
		return nil, err
	}
	rf, _, err := scalarOrTapeFloat(rv, span)
	if err != nil {
		return nil, err
	}
	if math.IsNaN(lf) || math.IsNaN(rf) {
		return value.Bool(false), nil
	}
	switch op {
	case "<":
		return value.Bool(lf < rf), nil
	case "<=":
		return value.Bool(lf <= rf), nil
	case ">":
		return value.Bool(lf > rf), nil
	case ">=":
		return value.Bool(lf >= rf), nil
	default:
		return value.Bool(false), nil
	}
}

func scalarOrTapeFloat(v value.Value, span diag.Span) (float64, dim.Vec, error) {
	if tv, ok := v.(value.TapeVarVal); ok {
		return tv.Val, tv.Dim, nil
	}
	return tensorScalarFloat(v, span)
}

func attachSpan(err error, span diag.Span) error {
	if re, ok := err.(*diag.RuntimeError); ok {
		if re.Diag.Span.File == "" && re.Diag.Span.Line == 0 {
			cp := *re
			cp.Diag.Span = span
			return &cp
		}
		return re
	}
	return runtimeErr("E_RUNTIME_DOMAIN", span, err.Error())
}
