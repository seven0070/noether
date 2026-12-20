package eval

import (
	"fmt"
	"math"
	"math/big"
	"strconv"
	"strings"

	"noether/internal/ast"
	"noether/internal/diag"
	"noether/internal/dim"
	"noether/internal/kernel"
	"noether/internal/num"
	"noether/internal/sym"
	"noether/internal/value"
)

func (e *Evaluator) evalExpr(expr ast.Expr, env *value.Env, tail bool) (value.Value, error) {
	fl, err := e.evalExprFlow(expr, env, false)
	if err != nil {
		return nil, err
	}
	if fl.val == nil {
		return value.Unit(), nil
	}
	return fl.val, nil
}

func (e *Evaluator) evalExprFlow(expr ast.Expr, env *value.Env, tail bool) (flow, error) {
	if expr == nil {
		return flow{kind: ctrlNone, val: value.Unit()}, nil
	}
	if err := e.Meter.Step(expr.GetSpan()); err != nil {
		return flow{}, err
	}
	switch x := expr.(type) {
	case *ast.IntLit:
		n, err := parseIntLit(x.Raw)
		if err != nil {
			return flow{}, runtimeErr("E_PARSE_SYNTAX", x.Span, fmt.Sprintf("invalid integer literal %q: %v", x.Raw, err))
		}
		return flow{kind: ctrlNone, val: value.Int(n)}, nil

	case *ast.DecLit:
		r, err := parseDecLit(x.Raw)
		if err != nil {
			return flow{}, runtimeErr("E_PARSE_SYNTAX", x.Span, fmt.Sprintf("invalid decimal literal %q: %v", x.Raw, err))
		}
		return flow{kind: ctrlNone, val: value.Rat(r)}, nil

	case *ast.FloatLit:
		raw := strings.TrimSuffix(strings.TrimSuffix(cleanNumRaw(x.Raw), "f"), "F")
		f, err := strconv.ParseFloat(raw, 64)
		if err != nil {
			return flow{}, runtimeErr("E_PARSE_SYNTAX", x.Span, fmt.Sprintf("invalid float literal %q: %v", x.Raw, err))
		}
		return flow{kind: ctrlNone, val: value.Float(f)}, nil

	case *ast.QtyLit:
		mag, err := e.evalExpr(x.Value, env, false)
		if err != nil {
			return flow{}, err
		}
		u, err := e.evalUnitExpr(x.Unit)
		if err != nil {
			return flow{}, runtimeErr("E_DIM_UNKNOWN_UNIT", x.Span, err.Error())
		}
		unitStr := strings.TrimSpace(ast.PrintNode(x.Unit))
		// Store quantity in SI base magnitude for exact unit arithmetic & conversions.
		scaled, err := applyUnitScale(mag, u.Scale, u.Factor, x.Span)
		if err != nil {
			return flow{}, err
		}
		return flow{kind: ctrlNone, val: value.Qty(scaled, u.Dim, unitStr)}, nil

	case *ast.StringLit:
		return flow{kind: ctrlNone, val: value.String(x.Value)}, nil

	case *ast.BoolLit:
		return flow{kind: ctrlNone, val: value.Bool(x.Value)}, nil

	case *ast.StatusLit:
		return flow{kind: ctrlNone, val: value.Status(kernel.Status(x.Value))}, nil

	case *ast.IdentExpr:
		if v, ok := env.Lookup(x.Name); ok {
			return flow{kind: ctrlNone, val: v}, nil
		}
		return flow{}, runtimeErr("E_UNDEFINED", x.Span, fmt.Sprintf("undefined identifier %q", x.Name))

	case *ast.UnaryExpr:
		op, err := e.evalExpr(x.Operand, env, false)
		if err != nil {
			return flow{}, err
		}
		v, err := e.evalUnary(x.Op, op, x.Span)
		if err != nil {
			return flow{}, err
		}
		return flow{kind: ctrlNone, val: v}, nil

	case *ast.BinaryExpr:
		return e.evalBinaryFlow(x, env)

	case *ast.UnitConvExpr:
		lhs, err := e.evalExpr(x.Expr, env, false)
		if err != nil {
			return flow{}, err
		}
		u, err := e.evalUnitExpr(x.Unit)
		if err != nil {
			return flow{}, runtimeErr("E_DIM_UNKNOWN_UNIT", x.Span, err.Error())
		}
		unitStr := strings.TrimSpace(ast.PrintNode(x.Unit))
		v, err := e.convertToUnit(lhs, u, unitStr, x.Span)
		if err != nil {
			return flow{}, err
		}
		return flow{kind: ctrlNone, val: v}, nil

	case *ast.CallExpr:
		callee, err := e.evalExpr(x.Callee, env, false)
		if err != nil {
			return flow{}, err
		}
		args := make([]value.Value, len(x.Args))
		for i, a := range x.Args {
			av, err := e.evalExpr(a, env, false)
			if err != nil {
				return flow{}, err
			}
			args[i] = av
		}
		if tail {
			if _, ok := callee.(*value.FnVal); ok {
				return flow{kind: ctrlTailCall, tailFn: callee, tailArgs: args, span: x.Span}, nil
			}
		}
		res, err := e.Invoke(callee, args, x.Span)
		if err != nil {
			return flow{}, err
		}
		return flow{kind: ctrlNone, val: res}, nil

	case *ast.IndexExpr:
		tgt, err := e.evalExpr(x.Target, env, false)
		if err != nil {
			return flow{}, err
		}
		idx, err := e.evalExpr(x.Index, env, false)
		if err != nil {
			return flow{}, err
		}
		v, err := evalIndex(tgt, idx, x.Span)
		if err != nil {
			return flow{}, err
		}
		return flow{kind: ctrlNone, val: v}, nil

	case *ast.FieldExpr:
		tgt, err := e.evalExpr(x.Target, env, false)
		if err != nil {
			return flow{}, err
		}
		v, err := evalField(tgt, x.Field, x.Span)
		if err != nil {
			return flow{}, err
		}
		return flow{kind: ctrlNone, val: v}, nil

	case *ast.ListExpr:
		items := make([]value.Value, len(x.Elems))
		for i, el := range x.Elems {
			v, err := e.evalExpr(el, env, false)
			if err != nil {
				return flow{}, err
			}
			items[i] = v
		}
		return flow{kind: ctrlNone, val: value.List(items)}, nil

	case *ast.MapExpr:
		m := value.NewMapVal()
		for _, ent := range x.Entries {
			var k value.Value
			var err error
			if ent.BareKey {
				if sl, ok := ent.Key.(*ast.StringLit); ok {
					k = value.String(sl.Value)
				} else {
					k, err = e.evalExpr(ent.Key, env, false)
					if err != nil {
						return flow{}, err
					}
				}
			} else {
				k, err = e.evalExpr(ent.Key, env, false)
				if err != nil {
					return flow{}, err
				}
			}
			v, err := e.evalExpr(ent.Value, env, false)
			if err != nil {
				return flow{}, err
			}
			if err := m.SetEntry(k, v); err != nil {
				return flow{}, err
			}
		}
		return flow{kind: ctrlNone, val: m}, nil

	case *ast.TupleExpr:
		if len(x.Elems) == 0 {
			return flow{kind: ctrlNone, val: value.Unit()}, nil
		}
		items := make([]value.Value, len(x.Elems))
		for i, el := range x.Elems {
			v, err := e.evalExpr(el, env, false)
			if err != nil {
				return flow{}, err
			}
			items[i] = v
		}
		return flow{kind: ctrlNone, val: value.Tuple(items)}, nil

	case *ast.RecordExpr:
		fields := make(map[string]value.Value, len(x.Fields))
		order := make([]string, 0, len(x.Fields))
		for _, fi := range x.Fields {
			var v value.Value
			var err error
			if fi.Value == nil {
				var ok bool
				v, ok = env.Lookup(fi.Name)
				if !ok {
					return flow{}, runtimeErr("E_UNDEFINED", fi.Span, fmt.Sprintf("undefined field shorthand %q", fi.Name))
				}
			} else {
				v, err = e.evalExpr(fi.Value, env, false)
				if err != nil {
					return flow{}, err
				}
			}
			fields[fi.Name] = v
			order = append(order, fi.Name)
		}
		// Check if this is an ADT struct variant constructor
		if x.TypeName != "" {
			for tname, info := range e.Types {
				if vdef, ok := info.Variants[x.TypeName]; ok && vdef.IsRecord {
					return flow{kind: ctrlNone, val: &value.ADTVal{
						TypeName:   tname,
						Variant:    x.TypeName,
						FieldNames: order,
						Named:      fields,
					}}, nil
				}
			}
		}
		return flow{kind: ctrlNone, val: value.NewRecordVal(x.TypeName, fields, order)}, nil

	case *ast.Block:
		return e.evalBlock(x, value.NewEnv(env), tail)

	case *ast.IfExpr:
		cond, err := e.evalBoolStrict(x.Cond, env)
		if err != nil {
			return flow{}, err
		}
		if cond {
			return e.evalBlock(x.Then, value.NewEnv(env), tail)
		}
		if x.Else == nil {
			return flow{kind: ctrlNone, val: value.Unit()}, nil
		}
		if b, ok := x.Else.(*ast.Block); ok {
			return e.evalBlock(b, value.NewEnv(env), tail)
		}
		return e.evalExprFlow(x.Else, env, tail)

	case *ast.MatchExpr:
		tgt, err := e.evalExpr(x.Target, env, false)
		if err != nil {
			return flow{}, err
		}
		for _, arm := range x.Arms {
			armEnv := value.NewEnv(env)
			if matchPattern(arm.Pattern, tgt, armEnv) {
				if arm.Guard != nil {
					ok, err := e.evalBoolStrict(arm.Guard, armEnv)
					if err != nil {
						return flow{}, err
					}
					if !ok {
						continue
					}
				}
				return e.evalExprFlow(arm.Body, armEnv, tail)
			}
		}
		return flow{}, runtimeErr("E_MATCH_NONEXHAUSTIVE", x.Span, fmt.Sprintf("non-exhaustive match on value %s", value.FormatRepr(tgt)))

	case *ast.LambdaExpr:
		params := make([]string, len(x.Params))
		for i, p := range x.Params {
			params[i] = p.Name
		}
		fn := &value.FnVal{
			Name:     "<lambda>",
			Params:   params,
			ExprBody: x.Body,
			Closure:  env,
			IsLambda: true,
			Span:     x.Span,
		}
		if b, ok := x.Body.(*ast.Block); ok {
			fn.BlockBody = b
			fn.ExprBody = nil
		}
		return flow{kind: ctrlNone, val: fn}, nil

	case *ast.QuantExpr:
		v, err := e.evalQuant(x, env)
		if err != nil {
			return flow{}, err
		}
		return flow{kind: ctrlNone, val: v}, nil

	case *ast.MechExpr:
		v, err := e.evalMech(x, env)
		if err != nil {
			return flow{}, err
		}
		return flow{kind: ctrlNone, val: v}, nil

	case *ast.ReasonExpr:
		v, err := e.evalReason(x, env)
		if err != nil {
			return flow{}, err
		}
		return flow{kind: ctrlNone, val: v}, nil

	case *ast.SolveExpr:
		v, err := e.evalSolve(x, env)
		if err != nil {
			return flow{}, err
		}
		return flow{kind: ctrlNone, val: v}, nil

	case *ast.SimulateExpr:
		v, err := e.evalSimulate(x, env)
		if err != nil {
			return flow{}, err
		}
		return flow{kind: ctrlNone, val: v}, nil

	default:
		value.Exhaustive(expr)
		return flow{}, nil
	}
}

func (e *Evaluator) evalUnary(op string, v value.Value, span diag.Span) (value.Value, error) {
	switch op {
	case "!":
		bv, ok := v.(value.BoolVal)
		if !ok {
			return nil, runtimeErr("E_TYPE_MISMATCH", span, fmt.Sprintf("operator ! requires Bool, got %s", v.Kind()))
		}
		return value.Bool(!bv.V), nil
	case "-":
		switch x := v.(type) {
		case value.IntVal:
			return value.Int(x.V.Neg()), nil
		case value.RatVal:
			return value.Rat(x.V.Neg()), nil
		case value.FloatVal:
			return value.Float(-x.V), nil
		case value.IntervalVal:
			return value.Interval(x.V.Neg()), nil
		case value.QtyVal:
			nm, err := e.evalUnary("-", x.Mag, span)
			if err != nil {
				return nil, err
			}
			return value.Qty(nm, x.Dim, x.Unit), nil
		case value.SymVal:
			return value.SymVal{Expr: sym.Neg(x.Expr), DimEnv: x.DimEnv}, nil
		case value.DualVal:
			nv, err := e.evalUnary("-", x.Val, span)
			if err != nil {
				return nil, err
			}
			nd, err := e.evalUnary("-", x.Deriv, span)
			if err != nil {
				return nil, err
			}
			return value.DualVal{Val: nv, Deriv: nd, DimVal: x.DimVal, DimSeed: x.DimSeed}, nil
		case value.ComplexVal:
			return evalComplexUnary(op, x, span)
		case value.TensorVal:
			return evalTensorUnary(op, x, span)
		case value.TapeVarVal:
			return evalTapeVarUnary(op, x, span)
		default:
			return nil, runtimeErr("E_TYPE_MISMATCH", span, fmt.Sprintf("unary - not supported for %s", v.Kind()))
		}
	default:
		return nil, runtimeErr("E_PARSE_SYNTAX", span, fmt.Sprintf("unknown unary operator %q", op))
	}
}

func (e *Evaluator) evalBinaryFlow(b *ast.BinaryExpr, env *value.Env) (flow, error) {
	// Short-circuit logical ops
	if b.Op == "&&" {
		lv, err := e.evalBoolStrict(b.Left, env)
		if err != nil {
			return flow{}, err
		}
		if !lv {
			return flow{kind: ctrlNone, val: value.Bool(false)}, nil
		}
		rv, err := e.evalBoolStrict(b.Right, env)
		if err != nil {
			return flow{}, err
		}
		return flow{kind: ctrlNone, val: value.Bool(rv)}, nil
	}
	if b.Op == "||" {
		lv, err := e.evalBoolStrict(b.Left, env)
		if err != nil {
			return flow{}, err
		}
		if lv {
			return flow{kind: ctrlNone, val: value.Bool(true)}, nil
		}
		rv, err := e.evalBoolStrict(b.Right, env)
		if err != nil {
			return flow{}, err
		}
		return flow{kind: ctrlNone, val: value.Bool(rv)}, nil
	}
	if b.Op == "=>" {
		lv, err := e.evalBoolStrict(b.Left, env)
		if err != nil {
			return flow{}, err
		}
		if !lv {
			return flow{kind: ctrlNone, val: value.Bool(true)}, nil
		}
		rv, err := e.evalBoolStrict(b.Right, env)
		if err != nil {
			return flow{}, err
		}
		return flow{kind: ctrlNone, val: value.Bool(rv)}, nil
	}
	if b.Op == "<=>" {
		lv, err := e.evalBoolStrict(b.Left, env)
		if err != nil {
			return flow{}, err
		}
		rv, err := e.evalBoolStrict(b.Right, env)
		if err != nil {
			return flow{}, err
		}
		return flow{kind: ctrlNone, val: value.Bool(lv == rv)}, nil
	}

	lv, err := e.evalExpr(b.Left, env, false)
	if err != nil {
		return flow{}, err
	}
	rv, err := e.evalExpr(b.Right, env, false)
	if err != nil {
		return flow{}, err
	}
	res, err := e.evalBinary(b.Op, lv, rv, b.Span)
	if err != nil {
		return flow{}, err
	}
	return flow{kind: ctrlNone, val: res}, nil
}

func (e *Evaluator) evalBinary(op string, lv, rv value.Value, span diag.Span) (value.Value, error) {
	switch op {
	case "==", "!=":
		// Equality between Sym values or non-interval values
		eq, err := value.Equal(lv, rv)
		if err != nil {
			return nil, err
		}
		if op == "!=" {
			return value.Bool(!eq), nil
		}
		return value.Bool(eq), nil

	case "<", "<=", ">", ">=":
		return e.evalCmp(op, lv, rv, span)

	case "in":
		return evalIn(lv, rv, span)

	case "..", "..=":
		li, ok1 := lv.(value.IntVal)
		ri, ok2 := rv.(value.IntVal)
		if !ok1 || !ok2 {
			return nil, runtimeErr("E_TYPE_MISMATCH", span, "range bounds must be Int")
		}
		lo, err := li.V.ToInt64()
		if err != nil {
			return nil, runtimeErr("E_RUNTIME_DOMAIN", span, "range start overflows int64")
		}
		hi, err := ri.V.ToInt64()
		if err != nil {
			return nil, runtimeErr("E_RUNTIME_DOMAIN", span, "range end overflows int64")
		}
		length := new(big.Int).Sub(big.NewInt(hi), big.NewInt(lo))
		if op == "..=" {
			length.Add(length, big.NewInt(1))
		}
		if length.Sign() <= 0 {
			return value.List(nil), nil
		}
		if length.Cmp(big.NewInt(10_000_000)) > 0 {
			return nil, runtimeErr("E_STEP_LIMIT", span, "range exceeds materialization limit (10_000_000)")
		}
		n := int(length.Int64())
		items := make([]value.Value, 0, n)
		for i := 0; i < n; i++ {
			items = append(items, value.Int64(lo+int64(i)))
		}
		return value.List(items), nil

	case "+", "-", "*", "/", "%", "^":
		return e.evalArith(op, lv, rv, span)

	default:
		return nil, runtimeErr("E_PARSE_SYNTAX", span, fmt.Sprintf("unknown binary operator %q", op))
	}
}

func (e *Evaluator) evalCmp(op string, lv, rv value.Value, span diag.Span) (value.Value, error) {
	e.Meter.CountOp("cmp")
	if lv.Kind() == value.KindTapeVar || rv.Kind() == value.KindTapeVar {
		return evalTapeVarCmp(op, lv, rv, span)
	}
	if _, isIV := lv.(value.IntervalVal); isIV {
		return nil, runtimeErr("E_INTERVAL_COERCE", span, "interval comparison returns TriBool and cannot silently coerce to Bool; use lo(iv)/hi(iv)")
	}
	if _, isIV := rv.(value.IntervalVal); isIV {
		return nil, runtimeErr("E_INTERVAL_COERCE", span, "interval comparison returns TriBool and cannot silently coerce to Bool; use lo(iv)/hi(iv)")
	}
	if lq, ok := lv.(value.QtyVal); ok {
		rq, ok2 := rv.(value.QtyVal)
		if !ok2 {
			if lq.Dim.IsDimensionless() {
				return e.evalCmp(op, lq.Mag, rv, span)
			}
			return nil, dimMismatchErr(span, lq.Dim, dim.Dimensionless(), "cannot compare dimensioned quantity with dimensionless value")
		}
		if !lq.Dim.Equal(rq.Dim) {
			return nil, dimMismatchErr(span, lq.Dim, rq.Dim, fmt.Sprintf("dimension mismatch in comparison %s", op))
		}
		return e.evalCmp(op, lq.Mag, rq.Mag, span)
	}
	if rq, ok := rv.(value.QtyVal); ok {
		if rq.Dim.IsDimensionless() {
			return e.evalCmp(op, lv, rq.Mag, span)
		}
		return nil, dimMismatchErr(span, dim.Dimensionless(), rq.Dim, "cannot compare dimensionless value with dimensioned quantity")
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
			return nil, runtimeErr("E_PROMO_UNCERTIFIED", span, "cannot compare Int and Float; use to_float(x)")
		default:
			return nil, runtimeErr("E_TYPE_MISMATCH", span, fmt.Sprintf("cannot compare %s and %s", lv.Kind(), rv.Kind()))
		}
	case value.RatVal:
		switch y := rv.(type) {
		case value.IntVal:
			cmp = x.V.Cmp(y.V.Rat())
		case value.RatVal:
			cmp = x.V.Cmp(y.V)
		case value.FloatVal:
			return nil, runtimeErr("E_PROMO_UNCERTIFIED", span, "cannot compare Rat and Float; use to_float(x)")
		default:
			return nil, runtimeErr("E_TYPE_MISMATCH", span, fmt.Sprintf("cannot compare %s and %s", lv.Kind(), rv.Kind()))
		}
	case value.FloatVal:
		y, ok := rv.(value.FloatVal)
		if !ok {
			if rv.Kind() == value.KindInt || rv.Kind() == value.KindRat || rv.Kind() == value.KindInterval {
				return nil, runtimeErr("E_PROMO_UNCERTIFIED", span, fmt.Sprintf("cannot compare Float and %s; convert explicitly", rv.Kind()))
			}
			return nil, runtimeErr("E_TYPE_MISMATCH", span, fmt.Sprintf("cannot compare Float and %s", rv.Kind()))
		}
		if math.IsNaN(x.V) || math.IsNaN(y.V) {
			return value.Bool(false), nil
		}
		if x.V < y.V {
			cmp = -1
		} else if x.V > y.V {
			cmp = 1
		}
	case value.StringVal:
		y, ok := rv.(value.StringVal)
		if !ok {
			return nil, runtimeErr("E_TYPE_MISMATCH", span, fmt.Sprintf("cannot compare String and %s", rv.Kind()))
		}
		cmp = strings.Compare(x.V, y.V)
	default:
		return nil, runtimeErr("E_TYPE_MISMATCH", span, fmt.Sprintf("operator %s not supported for %s", op, lv.Kind()))
	}

	switch op {
	case "<":
		return value.Bool(cmp < 0), nil
	case "<=":
		return value.Bool(cmp <= 0), nil
	case ">":
		return value.Bool(cmp > 0), nil
	case ">=":
		return value.Bool(cmp >= 0), nil
	default:
		return value.Bool(false), nil
	}
}

func evalIn(lv, rv value.Value, span diag.Span) (value.Value, error) {
	switch c := rv.(type) {
	case value.ListVal:
		for _, it := range c.Items {
			eq, err := value.Equal(lv, it)
			if err != nil {
				return nil, err
			}
			if eq {
				return value.Bool(true), nil
			}
		}
		return value.Bool(false), nil
	case *value.MapVal:
		_, ok, err := c.GetEntry(lv)
		if err != nil {
			return nil, err
		}
		return value.Bool(ok), nil
	case value.StringVal:
		s, ok := lv.(value.StringVal)
		if !ok {
			return nil, runtimeErr("E_TYPE_MISMATCH", span, "left side of `in String` must be String")
		}
		return value.Bool(strings.Contains(c.V, s.V)), nil
	default:
		return nil, runtimeErr("E_TYPE_MISMATCH", span, fmt.Sprintf("operator `in` not supported for %s", rv.Kind()))
	}
}

const (
	maxStringBytes = 16 << 20  // 16 MiB
	maxBigIntBits  = 1_000_000 // 1M bits
)

func intBitLen(n *num.Int) int {
	if n == nil || n.V == nil {
		return 0
	}
	return n.V.BitLen()
}

func checkPowBits(base *num.Int, exp *num.Int, span diag.Span) error {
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

func (e *Evaluator) evalArith(op string, lv, rv value.Value, span diag.Span) (value.Value, error) {
	e.Meter.CountOp(op)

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

	// Symbolic promotion: if either operand is SymVal, lift the other (must be exact num or sym).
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

	// v2 Reverse-mode AD TapeVar, N-D Tensor, and Complex dispatch
	if lv.Kind() == value.KindTapeVar || rv.Kind() == value.KindTapeVar {
		return evalTapeVarArith(op, lv, rv, span)
	}
	if lv.Kind() == value.KindTensor || rv.Kind() == value.KindTensor {
		return evalTensorArith(op, lv, rv, span)
	}
	if lv.Kind() == value.KindComplex || rv.Kind() == value.KindComplex {
		return evalComplexArith(op, lv, rv, span)
	}

	// Quantity arithmetic
	if lq, ok := lv.(value.QtyVal); ok {
		return e.evalQtyArith(op, lq, rv, span)
	}
	if rq, ok := rv.(value.QtyVal); ok {
		return e.evalQtyArith(op, value.QtyVal{Mag: lv, Dim: dim.Dimensionless()}, rq, span)
	}

	// Interval arithmetic (NEVER silently mix with Float!)
	if liv, ok := lv.(value.IntervalVal); ok {
		return evalIntervalArith(op, liv.V, rv, span)
	}
	if riv, ok := rv.(value.IntervalVal); ok {
		return evalIntervalArithLeft(op, lv, riv.V, span)
	}

	// Float arithmetic (NEVER silently mix with Int/Rat/Interval!)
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

	return nil, runtimeErr("E_TYPE_MISMATCH", span, fmt.Sprintf("operator %s not supported for (%s, %s)", op, lv.Kind(), rv.Kind()))
}

func (e *Evaluator) evalQtyArith(op string, lq value.QtyVal, rv value.Value, span diag.Span) (value.Value, error) {
	rq, rIsQty := rv.(value.QtyVal)
	if !rIsQty {
		rq = value.QtyVal{Mag: rv, Dim: dim.Dimensionless()}
	}
	switch op {
	case "+", "-":
		if !lq.Dim.Equal(rq.Dim) {
			return nil, dimMismatchErr(span, lq.Dim, rq.Dim, fmt.Sprintf("cannot %s quantities with mismatched dimensions", op))
		}
		mag, err := e.evalArith(op, lq.Mag, rq.Mag, span)
		if err != nil {
			return nil, err
		}
		if lq.Dim.IsDimensionless() {
			return mag, nil
		}
		return value.Qty(mag, lq.Dim, ""), nil
	case "*":
		mag, err := e.evalArith("*", lq.Mag, rq.Mag, span)
		if err != nil {
			return nil, err
		}
		nd := lq.Dim.Add(rq.Dim)
		if nd.IsDimensionless() {
			return mag, nil
		}
		return value.Qty(mag, nd, ""), nil
	case "/":
		mag, err := e.evalArith("/", lq.Mag, rq.Mag, span)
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
				return e.evalArith("^", lq.Mag, rq.Mag, span)
			}
			return nil, runtimeErr("E_DIM_NONCONST_EXP", span, "exponent of dimensioned quantity must be a rational constant")
		}
		mag, err := e.evalArith("^", lq.Mag, rq.Mag, span)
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
			exp, err := ri.V.ToInt64()
			if err == nil {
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

func (e *Evaluator) convertToUnit(lhs value.Value, u dim.Unit, unitStr string, span diag.Span) (value.Value, error) {
	q, ok := lhs.(value.QtyVal)
	if !ok {
		return nil, runtimeErr("E_TYPE_MISMATCH", span, fmt.Sprintf("unit conversion `to [%s]` requires Qty, got %s", unitStr, lhs.Kind()))
	}
	if !q.Dim.Equal(u.Dim) {
		return nil, dimMismatchErr(span, u.Dim, q.Dim, fmt.Sprintf("cannot convert dimension %s to unit [%s] (%s)", q.Dim, unitStr, u.Dim))
	}
	return value.QtyVal{
		Mag:           q.Mag,
		Dim:           q.Dim,
		Unit:          unitStr,
		DisplayScale:  u.Scale,
		DisplayFactor: u.Factor,
	}, nil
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

func matchPattern(p ast.Pattern, v value.Value, env *value.Env) bool {
	if p == nil {
		return false
	}
	switch pt := p.(type) {
	case *ast.WildcardPat:
		return true
	case *ast.IdentPat:
		// If it matches a zero-arg ADT variant name in scope, compare as variant rather than binding!
		if existing, ok := env.Lookup(pt.Name); ok {
			if ea, ok := existing.(*value.ADTVal); ok && len(ea.Fields) == 0 && len(ea.Named) == 0 {
				va, ok2 := v.(*value.ADTVal)
				return ok2 && va.Variant == ea.Variant && len(va.Fields) == 0 && len(va.Named) == 0
			}
		}
		env.DefineLet(pt.Name, v, false)
		return true
	case *ast.LitPat:
		switch lit := pt.Value.(type) {
		case *ast.IntLit:
			n, err := parseIntLit(lit.Raw)
			if err != nil {
				return false
			}
			eq, err := value.Equal(value.Int(n), v)
			return err == nil && eq
		case *ast.DecLit:
			r, err := parseDecLit(lit.Raw)
			if err != nil {
				return false
			}
			eq, err := value.Equal(value.Rat(r), v)
			return err == nil && eq
		case *ast.StringLit:
			sv, ok := v.(value.StringVal)
			return ok && sv.V == lit.Value
		case *ast.BoolLit:
			bv, ok := v.(value.BoolVal)
			return ok && bv.V == lit.Value
		case *ast.StatusLit:
			sv, ok := v.(value.StatusVal)
			return ok && string(sv.V) == lit.Value
		default:
			return false
		}
	case *ast.VariantPat:
		av, ok := v.(*value.ADTVal)
		if !ok || av.Variant != pt.Name || len(av.Fields) != len(pt.Args) {
			return false
		}
		for i, ap := range pt.Args {
			if !matchPattern(ap, av.Fields[i], env) {
				return false
			}
		}
		return true
	case *ast.RecordPat:
		switch rv := v.(type) {
		case *value.RecordVal:
			if pt.Name != "" && rv.TypeName != "" && pt.Name != rv.TypeName {
				return false
			}
			for _, fp := range pt.Fields {
				fv, ok := rv.Get(fp.Name)
				if !ok {
					return false
				}
				if fp.Pattern == nil {
					env.DefineLet(fp.Name, fv, false)
				} else if !matchPattern(fp.Pattern, fv, env) {
					return false
				}
			}
			return true
		case *value.ADTVal:
			if pt.Name != "" && rv.Variant != pt.Name {
				return false
			}
			for _, fp := range pt.Fields {
				fv, ok := rv.Named[fp.Name]
				if !ok {
					return false
				}
				if fp.Pattern == nil {
					env.DefineLet(fp.Name, fv, false)
				} else if !matchPattern(fp.Pattern, fv, env) {
					return false
				}
			}
			return true
		default:
			return false
		}
	case *ast.TuplePat:
		tv, ok := v.(value.TupleVal)
		if !ok || len(tv.Items) != len(pt.Elems) {
			return false
		}
		for i, ep := range pt.Elems {
			if !matchPattern(ep, tv.Items[i], env) {
				return false
			}
		}
		return true
	case *ast.ListPat:
		lv, ok := v.(value.ListVal)
		if !ok {
			return false
		}
		if pt.HasRest {
			if len(lv.Items) < len(pt.Elems) {
				return false
			}
			for i, ep := range pt.Elems {
				if !matchPattern(ep, lv.Items[i], env) {
					return false
				}
			}
			if pt.Rest != "" {
				rest := make([]value.Value, len(lv.Items)-len(pt.Elems))
				copy(rest, lv.Items[len(pt.Elems):])
				env.DefineLet(pt.Rest, value.List(rest), false)
			}
			return true
		}
		if len(lv.Items) != len(pt.Elems) {
			return false
		}
		for i, ep := range pt.Elems {
			if !matchPattern(ep, lv.Items[i], env) {
				return false
			}
		}
		return true
	case *ast.OrPat:
		for _, alt := range pt.Alts {
			altEnv := value.NewEnv(env)
			if matchPattern(alt, v, altEnv) {
				for _, name := range altEnv.Names() {
					val, _ := altEnv.Lookup(name)
					env.DefineLet(name, val, false)
				}
				return true
			}
		}
		return false
	default:
		return false
	}
}
