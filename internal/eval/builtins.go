package eval

import (
	"encoding/json"
	"fmt"
	"math"
	"math/big"
	"sort"
	"strings"
	"sync/atomic"

	"noether/internal/diag"
	"noether/internal/dim"
	"noether/internal/kernel"
	"noether/internal/num"
	"noether/internal/sat"
	"noether/internal/sat/rup"
	"noether/internal/sym"
	"noether/internal/value"
)

func (e *Evaluator) installBuiltins() {
	if e.Meter != nil {
		e.Meter.Ctx = e.Opts.Ctx
		e.Meter.Sandbox = e.Opts.Sandbox
		if e.Opts.MaxAllocBytes > 0 {
			e.Meter.MaxAllocBytes = e.Opts.MaxAllocBytes
		} else if e.Opts.Sandbox {
			e.Meter.MaxAllocBytes = DefaultSandboxMaxAllocBytes
		}
	}
	maxStdout := e.Opts.MaxStdoutBytes
	if maxStdout <= 0 && e.Opts.Sandbox {
		maxStdout = DefaultSandboxMaxStdoutBytes
	}
	var stdoutWritten atomic.Int64
	writeStdout := func(s string, span diag.Span) error {
		if maxStdout > 0 {
			n := int64(len(s))
			for {
				cur := stdoutWritten.Load()
				if n > maxStdout-cur {
					return runtimeErr("E_STEP_LIMIT", span, fmt.Sprintf("stdout output limit exceeded (%d bytes)", maxStdout))
				}
				if stdoutWritten.CompareAndSwap(cur, cur+n) {
					break
				}
			}
		}
		if e.Stdout != nil {
			e.Stdout(s)
		}
		return nil
	}

	// Epistemic ProofStatus constants
	for _, s := range []kernel.Status{
		kernel.StatusProved,
		kernel.StatusRefuted,
		kernel.StatusCertified,
		kernel.StatusBounded,
		kernel.StatusChecked,
		kernel.StatusUnknown,
	} {
		e.Global.DefineConst(string(s), value.Status(s))
	}

	reg := func(name string, fn value.BuiltinFunc) {
		e.Global.DefineConst(name, &value.BuiltinVal{Name: name, Fn: e.guardHostEffect(name, fn)})
	}

	// --- Core IO / Assertions / Utility ---
	reg("print", func(ctx *value.CallContext, args []value.Value) (value.Value, error) {
		parts := make([]string, len(args))
		for i, a := range args {
			parts[i] = value.FormatDisplay(a)
		}
		if err := writeStdout(strings.Join(parts, " "), ctx.Span); err != nil {
			return nil, err
		}
		return value.Unit(), nil
	})
	reg("println", func(ctx *value.CallContext, args []value.Value) (value.Value, error) {
		parts := make([]string, len(args))
		for i, a := range args {
			parts[i] = value.FormatDisplay(a)
		}
		if err := writeStdout(strings.Join(parts, " ")+"\n", ctx.Span); err != nil {
			return nil, err
		}
		return value.Unit(), nil
	})
	reg("len", func(ctx *value.CallContext, args []value.Value) (value.Value, error) {
		if err := requireArity("len", args, 1, ctx.Span); err != nil {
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
			return nil, runtimeErr("E_TYPE_MISMATCH", ctx.Span, fmt.Sprintf("len() not supported for %s", args[0].Kind()))
		}
	})
	reg("str", func(ctx *value.CallContext, args []value.Value) (value.Value, error) {
		if err := requireArity("str", args, 1, ctx.Span); err != nil {
			return nil, err
		}
		return value.String(value.FormatDisplay(args[0])), nil
	})
	reg("append_str", func(ctx *value.CallContext, args []value.Value) (value.Value, error) {
		if err := requireArity("append_str", args, 2, ctx.Span); err != nil {
			return nil, err
		}
		return value.String(value.FormatDisplay(args[0]) + value.FormatDisplay(args[1])), nil
	})
	reg("fmt", func(ctx *value.CallContext, args []value.Value) (value.Value, error) {
		parts := make([]string, len(args))
		for i, a := range args {
			parts[i] = value.FormatDisplay(a)
		}
		return value.String(strings.Join(parts, " ")), nil
	})
	reg("assert", func(ctx *value.CallContext, args []value.Value) (value.Value, error) {
		if len(args) < 1 || len(args) > 2 {
			return nil, runtimeErr("E_ARITY", ctx.Span, "assert() expects 1 or 2 arguments")
		}
		bv, ok := args[0].(value.BoolVal)
		if !ok {
			return nil, runtimeErr("E_TYPE_MISMATCH", ctx.Span, fmt.Sprintf("assert() condition must be Bool, got %s", args[0].Kind()))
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
			return nil, runtimeErr("E_ARITY", ctx.Span, "assert_eq() expects 2 or 3 arguments")
		}
		eq, err := value.Equal(args[0], args[1])
		if err != nil {
			return nil, err
		}
		if !eq {
			msg := fmt.Sprintf("assert_eq failed: got %s, want %s", value.FormatRepr(args[0]), value.FormatRepr(args[1]))
			if len(args) == 3 {
				msg = fmt.Sprintf("%s (got %s, want %s)", value.FormatDisplay(args[2]), value.FormatRepr(args[0]), value.FormatRepr(args[1]))
			}
			return nil, runtimeErr("E_RUNTIME_ASSERT", ctx.Span, msg)
		}
		return value.Unit(), nil
	})

	// --- Exact Integer / Rational / Conversion ---
	reg("idiv", func(ctx *value.CallContext, args []value.Value) (value.Value, error) {
		if err := requireArity("idiv", args, 2, ctx.Span); err != nil {
			return nil, err
		}
		a, err := asInt(args[0], ctx.Span, "idiv")
		if err != nil {
			return nil, err
		}
		b, err := asInt(args[1], ctx.Span, "idiv")
		if err != nil {
			return nil, err
		}
		q, err := a.Quo(b)
		if err != nil {
			return nil, runtimeErr("E_RUNTIME_DIV_ZERO", ctx.Span, err.Error())
		}
		return value.Int(q), nil
	})
	reg("floor_div", func(ctx *value.CallContext, args []value.Value) (value.Value, error) {
		if err := requireArity("floor_div", args, 2, ctx.Span); err != nil {
			return nil, err
		}
		a, err := asInt(args[0], ctx.Span, "floor_div")
		if err != nil {
			return nil, err
		}
		b, err := asInt(args[1], ctx.Span, "floor_div")
		if err != nil {
			return nil, err
		}
		q, err := a.FloorDiv(b)
		if err != nil {
			return nil, runtimeErr("E_RUNTIME_DIV_ZERO", ctx.Span, err.Error())
		}
		return value.Int(q), nil
	})
	reg("abs", func(ctx *value.CallContext, args []value.Value) (value.Value, error) {
		if err := requireArity("abs", args, 1, ctx.Span); err != nil {
			return nil, err
		}
		return evalAbs(args[0], ctx.Span)
	})
	reg("min", func(ctx *value.CallContext, args []value.Value) (value.Value, error) {
		if err := requireArity("min", args, 2, ctx.Span); err != nil {
			return nil, err
		}
		res, err := e.evalCmp("<=", args[0], args[1], ctx.Span)
		if err != nil {
			return nil, err
		}
		if res.(value.BoolVal).V {
			return args[0], nil
		}
		return args[1], nil
	})
	reg("max", func(ctx *value.CallContext, args []value.Value) (value.Value, error) {
		if err := requireArity("max", args, 2, ctx.Span); err != nil {
			return nil, err
		}
		res, err := e.evalCmp(">=", args[0], args[1], ctx.Span)
		if err != nil {
			return nil, err
		}
		if res.(value.BoolVal).V {
			return args[0], nil
		}
		return args[1], nil
	})
	reg("floor", func(ctx *value.CallContext, args []value.Value) (value.Value, error) {
		if err := requireArity("floor", args, 1, ctx.Span); err != nil {
			return nil, err
		}
		switch x := args[0].(type) {
		case value.IntVal:
			return x, nil
		case value.RatVal:
			return value.Int(x.V.Floor()), nil
		case value.FloatVal:
			return value.Int64(int64(math.Floor(x.V))), nil
		default:
			return nil, runtimeErr("E_TYPE_MISMATCH", ctx.Span, "floor() expects Int, Rat, or Float")
		}
	})
	reg("ceil", func(ctx *value.CallContext, args []value.Value) (value.Value, error) {
		if err := requireArity("ceil", args, 1, ctx.Span); err != nil {
			return nil, err
		}
		switch x := args[0].(type) {
		case value.IntVal:
			return x, nil
		case value.RatVal:
			return value.Int(x.V.Ceil()), nil
		case value.FloatVal:
			return value.Int64(int64(math.Ceil(x.V))), nil
		default:
			return nil, runtimeErr("E_TYPE_MISMATCH", ctx.Span, "ceil() expects Int, Rat, or Float")
		}
	})
	reg("ilog2", func(ctx *value.CallContext, args []value.Value) (value.Value, error) {
		if err := requireArity("ilog2", args, 1, ctx.Span); err != nil {
			return nil, err
		}
		n, err := asInt(args[0], ctx.Span, "ilog2")
		if err != nil {
			return nil, err
		}
		k, err := n.ILog2()
		if err != nil {
			return nil, runtimeErr("E_RUNTIME_DOMAIN", ctx.Span, err.Error())
		}
		return value.Int64(int64(k)), nil
	})
	reg("int", func(ctx *value.CallContext, args []value.Value) (value.Value, error) {
		if err := requireArity("int", args, 1, ctx.Span); err != nil {
			return nil, err
		}
		switch x := args[0].(type) {
		case value.IntVal:
			return x, nil
		case value.RatVal:
			q := new(big.Int).Quo(x.V.ToBigRat().Num(), x.V.ToBigRat().Denom())
			return value.IntBig(q), nil
		case value.BoolVal:
			if x.V {
				return value.Int64(1), nil
			}
			return value.Int64(0), nil
		case value.StringVal:
			n, err := num.IntFromString(x.V)
			if err != nil {
				return nil, runtimeErr("E_RUNTIME_DOMAIN", ctx.Span, err.Error())
			}
			return value.Int(n), nil
		default:
			return nil, runtimeErr("E_TYPE_MISMATCH", ctx.Span, fmt.Sprintf("cannot convert %s to Int", args[0].Kind()))
		}
	})
	reg("rat", func(ctx *value.CallContext, args []value.Value) (value.Value, error) {
		if len(args) < 1 || len(args) > 2 {
			return nil, runtimeErr("E_ARITY", ctx.Span, "rat() expects 1 or 2 Int arguments")
		}
		p, err := asInt(args[0], ctx.Span, "rat")
		if err != nil {
			return nil, err
		}
		q := num.NewInt(1)
		if len(args) == 2 {
			q, err = asInt(args[1], ctx.Span, "rat")
			if err != nil {
				return nil, err
			}
		}
		r, err := num.NewRatFromInts(p, q)
		if err != nil {
			return nil, runtimeErr("E_RUNTIME_DIV_ZERO", ctx.Span, err.Error())
		}
		return value.Rat(r), nil
	})
	reg("num", func(ctx *value.CallContext, args []value.Value) (value.Value, error) {
		if err := requireArity("num", args, 1, ctx.Span); err != nil {
			return nil, err
		}
		r, ok := toExactRat(args[0])
		if !ok {
			return nil, runtimeErr("E_TYPE_MISMATCH", ctx.Span, "num() expects Rat or Int")
		}
		return value.Int(r.Num()), nil
	})
	reg("den", func(ctx *value.CallContext, args []value.Value) (value.Value, error) {
		if err := requireArity("den", args, 1, ctx.Span); err != nil {
			return nil, err
		}
		r, ok := toExactRat(args[0])
		if !ok {
			return nil, runtimeErr("E_TYPE_MISMATCH", ctx.Span, "den() expects Rat or Int")
		}
		return value.Int(r.Den()), nil
	})
	reg("to_float", func(ctx *value.CallContext, args []value.Value) (value.Value, error) {
		if err := requireArity("to_float", args, 1, ctx.Span); err != nil {
			return nil, err
		}
		switch x := args[0].(type) {
		case value.FloatVal:
			return x, nil
		case value.IntVal:
			f, _ := x.V.Rat().Float64()
			return value.Float(f), nil
		case value.RatVal:
			f, _ := x.V.Float64()
			return value.Float(f), nil
		case value.IntervalVal:
			f, _ := x.V.Midpoint().Float64()
			return value.Float(f), nil
		default:
			return nil, runtimeErr("E_TYPE_MISMATCH", ctx.Span, fmt.Sprintf("to_float() not supported for %s", args[0].Kind()))
		}
	})
	reg("rat_exact_ieee", func(ctx *value.CallContext, args []value.Value) (value.Value, error) {
		if err := requireArity("rat_exact_ieee", args, 1, ctx.Span); err != nil {
			return nil, err
		}
		fv, ok := args[0].(value.FloatVal)
		if !ok {
			return nil, runtimeErr("E_TYPE_MISMATCH", ctx.Span, "rat_exact_ieee() expects Float")
		}
		r, err := num.FromFloat64Exact(fv.V)
		if err != nil {
			return nil, runtimeErr("E_RUNTIME_DOMAIN", ctx.Span, err.Error())
		}
		return value.Rat(r), nil
	})

	// --- Interval Builtins ---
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
			pi, err := asInt(args[2], ctx.Span, "interval")
			if err != nil {
				return nil, err
			}
			pv, err := pi.ToInt64()
			if err != nil || pv < 53 {
				return nil, runtimeErr("E_RUNTIME_DOMAIN", ctx.Span, "interval precision must be >= 53")
			}
			prec = uint(pv)
		}
		iv, err := num.NewIntervalFromEndpoints(lo.ToBigRat(), hi.ToBigRat(), prec)
		if err != nil {
			return nil, runtimeErr("E_RUNTIME_DOMAIN", ctx.Span, err.Error())
		}
		return value.Interval(iv), nil
	})
	reg("interval_from_float", func(ctx *value.CallContext, args []value.Value) (value.Value, error) {
		if err := requireArity("interval_from_float", args, 1, ctx.Span); err != nil {
			return nil, err
		}
		fv, ok := args[0].(value.FloatVal)
		if !ok {
			return nil, runtimeErr("E_TYPE_MISMATCH", ctx.Span, "interval_from_float() expects Float")
		}
		iv, err := num.NewIntervalFromFloatExact(fv.V, 128)
		if err != nil {
			return nil, runtimeErr("E_RUNTIME_DOMAIN", ctx.Span, err.Error())
		}
		return value.Interval(iv), nil
	})
	reg("interval_ulp", func(ctx *value.CallContext, args []value.Value) (value.Value, error) {
		if err := requireArity("interval_ulp", args, 1, ctx.Span); err != nil {
			return nil, err
		}
		fv, ok := args[0].(value.FloatVal)
		if !ok {
			return nil, runtimeErr("E_TYPE_MISMATCH", ctx.Span, "interval_ulp() expects Float")
		}
		iv, err := num.NewIntervalULP(fv.V, 128)
		if err != nil {
			return nil, runtimeErr("E_RUNTIME_DOMAIN", ctx.Span, err.Error())
		}
		return value.Interval(iv), nil
	})
	reg("lo", func(ctx *value.CallContext, args []value.Value) (value.Value, error) {
		if err := requireArity("lo", args, 1, ctx.Span); err != nil {
			return nil, err
		}
		iv, ok := args[0].(value.IntervalVal)
		if !ok {
			return nil, runtimeErr("E_TYPE_MISMATCH", ctx.Span, "lo() expects Interval")
		}
		return value.Float(iv.V.LoFloat()), nil
	})
	reg("hi", func(ctx *value.CallContext, args []value.Value) (value.Value, error) {
		if err := requireArity("hi", args, 1, ctx.Span); err != nil {
			return nil, err
		}
		iv, ok := args[0].(value.IntervalVal)
		if !ok {
			return nil, runtimeErr("E_TYPE_MISMATCH", ctx.Span, "hi() expects Interval")
		}
		return value.Float(iv.V.HiFloat()), nil
	})
	reg("midpoint", func(ctx *value.CallContext, args []value.Value) (value.Value, error) {
		if err := requireArity("midpoint", args, 1, ctx.Span); err != nil {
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
		if err := requireArity("width", args, 1, ctx.Span); err != nil {
			return nil, err
		}
		iv, ok := args[0].(value.IntervalVal)
		if !ok {
			return nil, runtimeErr("E_TYPE_MISMATCH", ctx.Span, "width() expects Interval")
		}
		return value.Float(iv.V.Width()), nil
	})
	reg("iv_pi", func(ctx *value.CallContext, args []value.Value) (value.Value, error) {
		if len(args) > 1 {
			return nil, runtimeErr("E_ARITY", ctx.Span, fmt.Sprintf("iv_pi() expects 0 or 1 argument(s), got %d", len(args)))
		}
		prec := uint(128)
		if len(args) == 1 {
			n, err := asInt(args[0], ctx.Span, "iv_pi")
			if err != nil {
				return nil, err
			}
			v, err := n.ToInt64()
			if err != nil || v < 53 {
				return nil, runtimeErr("E_RUNTIME_DOMAIN", ctx.Span, "iv_pi precision must be >= 53")
			}
			prec = uint(v)
		}
		return value.Interval(num.IVConstPi(prec)), nil
	})
	reg("iv_e", func(ctx *value.CallContext, args []value.Value) (value.Value, error) {
		if len(args) > 1 {
			return nil, runtimeErr("E_ARITY", ctx.Span, fmt.Sprintf("iv_e() expects 0 or 1 argument(s), got %d", len(args)))
		}
		prec := uint(128)
		if len(args) == 1 {
			n, err := asInt(args[0], ctx.Span, "iv_e")
			if err != nil {
				return nil, err
			}
			v, err := n.ToInt64()
			if err != nil || v < 53 {
				return nil, runtimeErr("E_RUNTIME_DOMAIN", ctx.Span, "iv_e precision must be >= 53")
			}
			prec = uint(v)
		}
		return value.Interval(num.IVConstE(prec)), nil
	})

	// --- Math / Transcendentals (strict dimensionless check!) ---
	reg("sqrt", func(ctx *value.CallContext, args []value.Value) (value.Value, error) {
		if err := requireArity("sqrt", args, 1, ctx.Span); err != nil {
			return nil, err
		}
		switch x := args[0].(type) {
		case value.FloatVal:
			if x.V < 0 {
				return nil, runtimeErr("E_RUNTIME_DOMAIN", ctx.Span, "sqrt of negative Float")
			}
			return value.Float(math.Sqrt(x.V)), nil
		case value.IntVal:
			iv, err := num.NewIntervalFromInt(x.V, 128).Sqrt()
			if err != nil {
				return nil, runtimeErr("E_RUNTIME_DOMAIN", ctx.Span, err.Error())
			}
			return value.Interval(iv), nil
		case value.RatVal:
			iv, err := num.NewIntervalFromRat(x.V, 128).Sqrt()
			if err != nil {
				return nil, runtimeErr("E_RUNTIME_DOMAIN", ctx.Span, err.Error())
			}
			return value.Interval(iv), nil
		case value.IntervalVal:
			iv, err := x.V.Sqrt()
			if err != nil {
				return nil, runtimeErr("E_RUNTIME_DOMAIN", ctx.Span, err.Error())
			}
			return value.Interval(iv), nil
		case value.SymVal:
			return value.SymVal{Expr: sym.Call("sqrt", x.Expr), DimEnv: x.DimEnv}, nil
		case value.TapeVarVal:
			return evalTapeVarTranscendental("sqrt", x, ctx.Span)
		case value.ComplexVal:
			switch x.Mode {
			case value.ComplexModeRat:
				out, err := complexRatToIV(x.Rat, 128).Sqrt()
				if err != nil {
					return nil, runtimeErr("E_RUNTIME_DOMAIN", ctx.Span, err.Error())
				}
				return value.ComplexIV(out), nil
			case value.ComplexModeIV:
				out, err := x.IV.Sqrt()
				if err != nil {
					return nil, runtimeErr("E_RUNTIME_DOMAIN", ctx.Span, err.Error())
				}
				return value.ComplexIV(out), nil
			default:
				return value.ComplexFloat(x.Flt.Sqrt()), nil
			}
		case value.QtyVal:
			m, err := e.Invoke(&value.BuiltinVal{Name: "sqrt", Fn: func(c *value.CallContext, a []value.Value) (value.Value, error) {
				if iv, ok := a[0].(value.IntervalVal); ok {
					out, err := iv.V.Sqrt()
					if err != nil {
						return nil, runtimeErr("E_RUNTIME_DOMAIN", c.Span, err.Error())
					}
					return value.Interval(out), nil
				}
				if f, ok := a[0].(value.FloatVal); ok {
					return value.Float(math.Sqrt(f.V)), nil
				}
				if r, ok := toExactRat(a[0]); ok {
					out, err := num.NewIntervalFromRat(r, 128).Sqrt()
					if err != nil {
						return nil, runtimeErr("E_RUNTIME_DOMAIN", c.Span, err.Error())
					}
					return value.Interval(out), nil
				}
				return nil, runtimeErr("E_TYPE_MISMATCH", c.Span, "unsupported Qty magnitude for sqrt")
			}}, []value.Value{x.Mag}, ctx.Span)
			if err != nil {
				return nil, err
			}
			return value.Qty(m, x.Dim.Scale(big.NewRat(1, 2)), ""), nil
		default:
			return nil, runtimeErr("E_TYPE_MISMATCH", ctx.Span, fmt.Sprintf("sqrt() not supported for %s", args[0].Kind()))
		}
	})
	reg("pow", func(ctx *value.CallContext, args []value.Value) (value.Value, error) {
		if err := requireArity("pow", args, 2, ctx.Span); err != nil {
			return nil, err
		}
		return e.evalArith("^", args[0], args[1], ctx.Span)
	})
	for _, fnName := range []string{
		"sin", "cos", "tan",
		"asin", "acos", "atan",
		"sinh", "cosh", "tanh",
		"exp", "ln", "log", "log2", "log10",
	} {
		name := fnName
		reg(name, func(ctx *value.CallContext, args []value.Value) (value.Value, error) {
			if err := requireArity(name, args, 1, ctx.Span); err != nil {
				return nil, err
			}
			return evalTranscendental(name, args[0], ctx.Span)
		})
	}
	reg("atan2", func(ctx *value.CallContext, args []value.Value) (value.Value, error) {
		if err := requireArity("atan2", args, 2, ctx.Span); err != nil {
			return nil, err
		}
		return evalAtan2(args[0], args[1], ctx.Span)
	})

	// --- Number Theory ---
	reg("gcd", func(ctx *value.CallContext, args []value.Value) (value.Value, error) {
		if err := requireArity("gcd", args, 2, ctx.Span); err != nil {
			return nil, err
		}
		a, err := asInt(args[0], ctx.Span, "gcd")
		if err != nil {
			return nil, err
		}
		b, err := asInt(args[1], ctx.Span, "gcd")
		if err != nil {
			return nil, err
		}
		return value.Int(a.GCD(b)), nil
	})
	reg("xgcd", func(ctx *value.CallContext, args []value.Value) (value.Value, error) {
		if err := requireArity("xgcd", args, 2, ctx.Span); err != nil {
			return nil, err
		}
		a, err := asInt(args[0], ctx.Span, "xgcd")
		if err != nil {
			return nil, err
		}
		b, err := asInt(args[1], ctx.Span, "xgcd")
		if err != nil {
			return nil, err
		}
		g, x, y := a.XGCD(b)
		return value.Tuple([]value.Value{value.Int(g), value.Int(x), value.Int(y)}), nil
	})
	reg("mod_inv", func(ctx *value.CallContext, args []value.Value) (value.Value, error) {
		if err := requireArity("mod_inv", args, 2, ctx.Span); err != nil {
			return nil, err
		}
		a, err := asInt(args[0], ctx.Span, "mod_inv")
		if err != nil {
			return nil, err
		}
		m, err := asInt(args[1], ctx.Span, "mod_inv")
		if err != nil {
			return nil, err
		}
		inv, err := a.ModInv(m)
		if err != nil {
			return nil, runtimeErr("E_RUNTIME_DOMAIN", ctx.Span, err.Error())
		}
		return value.Int(inv), nil
	})
	reg("pow_mod", func(ctx *value.CallContext, args []value.Value) (value.Value, error) {
		if err := requireArity("pow_mod", args, 3, ctx.Span); err != nil {
			return nil, err
		}
		a, err := asInt(args[0], ctx.Span, "pow_mod")
		if err != nil {
			return nil, err
		}
		exp, err := asInt(args[1], ctx.Span, "pow_mod")
		if err != nil {
			return nil, err
		}
		m, err := asInt(args[2], ctx.Span, "pow_mod")
		if err != nil {
			return nil, err
		}
		res, err := a.PowMod(exp, m)
		if err != nil {
			return nil, runtimeErr("E_RUNTIME_DOMAIN", ctx.Span, err.Error())
		}
		return value.Int(res), nil
	})
	reg("is_prime", func(ctx *value.CallContext, args []value.Value) (value.Value, error) {
		if err := requireArity("is_prime", args, 1, ctx.Span); err != nil {
			return nil, err
		}
		n, err := asInt(args[0], ctx.Span, "is_prime")
		if err != nil {
			return nil, err
		}
		ps, pc := num.IsPrime(n)
		status := kernel.StatusUnknown
		switch ps {
		case num.ProvedPrime:
			status = kernel.StatusProved
		case num.Composite:
			status = kernel.StatusRefuted
		}
		obl := makePrimeObligation(e.nextID("prime"), ctx.Span, n, status, ps, pc)
		e.recordObligation(obl)
		return value.NewRecordVal("", map[string]value.Value{
			"status": value.String(string(ps)),
			"cert":   value.CertObl(&obl),
		}, []string{"status", "cert"}), nil
	})
	reg("prime_cert", func(ctx *value.CallContext, args []value.Value) (value.Value, error) {
		if len(args) < 1 || len(args) > 2 {
			return nil, runtimeErr("E_ARITY", ctx.Span, fmt.Sprintf("prime_cert() expects 1 or 2 argument(s), got %d", len(args)))
		}
		n, err := asInt(args[0], ctx.Span, "prime_cert")
		if err != nil {
			return nil, err
		}
		ps, pc := num.IsPrime(n)
		if ps == num.ProbabilisticPrime {
			if gen, gerr := num.GeneratePrattCert(n); gerr == nil {
				pc = gen
				ps = gen.Status
			}
		}
		status := kernel.StatusUnknown
		switch ps {
		case num.ProvedPrime:
			status = kernel.StatusProved
		case num.Composite:
			status = kernel.StatusRefuted
		}
		obl := makePrimeObligation(e.nextID("prime_cert"), ctx.Span, n, status, ps, pc)
		e.recordObligation(obl)
		return value.NewRecordVal("", map[string]value.Value{
			"status":       value.Status(status),
			"prime_status": value.String(string(ps)),
			"cert":         value.CertObl(&obl),
		}, []string{"status", "prime_status", "cert"}), nil
	})
	reg("prime_gaps", func(ctx *value.CallContext, args []value.Value) (value.Value, error) {
		if err := requireArity("prime_gaps", args, 2, ctx.Span); err != nil {
			return nil, err
		}
		lo, err := asInt(args[0], ctx.Span, "prime_gaps")
		if err != nil {
			return nil, err
		}
		hi, err := asInt(args[1], ctx.Span, "prime_gaps")
		if err != nil {
			return nil, err
		}
		res, err := num.PrimeGaps(lo, hi)
		if err != nil {
			return nil, runtimeErr("E_RUNTIME_DOMAIN", ctx.Span, err.Error())
		}
		return value.NewRecordVal("", map[string]value.Value{
			"count":     value.Int64(int64(res.Count)),
			"max_gap":   value.Int64(res.MaxGap),
			"gap_start": value.Int(res.GapStart),
			"gap_end":   value.Int(res.GapEnd),
		}, []string{"count", "max_gap", "gap_start", "gap_end"}), nil
	})

	// --- Collatz ---
	reg("collatz_steps", func(ctx *value.CallContext, args []value.Value) (value.Value, error) {
		if err := requireArity("collatz_steps", args, 1, ctx.Span); err != nil {
			return nil, err
		}
		n, err := asInt(args[0], ctx.Span, "collatz_steps")
		if err != nil {
			return nil, err
		}
		steps, peak, err := num.CollatzSteps(n)
		if err != nil {
			return nil, runtimeErr("E_RUNTIME_DOMAIN", ctx.Span, err.Error())
		}
		return value.NewRecordVal("", map[string]value.Value{
			"steps": value.Int64(int64(steps)),
			"peak":  value.Int(peak),
		}, []string{"steps", "peak"}), nil
	})
	reg("collatz_sieve", func(ctx *value.CallContext, args []value.Value) (value.Value, error) {
		if err := requireArity("collatz_sieve", args, 1, ctx.Span); err != nil {
			return nil, err
		}
		ki, err := asInt(args[0], ctx.Span, "collatz_sieve")
		if err != nil {
			return nil, err
		}
		k64, err := ki.ToInt64()
		if err != nil || k64 < 1 || k64 > 20 {
			return nil, runtimeErr("E_RUNTIME_DOMAIN", ctx.Span, "collatz_sieve k must be in [1, 20]")
		}
		k := int(k64)
		rules, err := num.CollatzSieve(k)
		if err != nil {
			return nil, runtimeErr("E_RUNTIME_DOMAIN", ctx.Span, err.Error())
		}
		ruleStrs := make([]value.Value, 0, len(rules))
		ruleEvs := make([]kernel.CollatzRuleEvidence, 0, len(rules))
		for _, r := range rules {
			ruleEvs = append(ruleEvs, kernel.CollatzRuleEvidence{
				Residue: r.Residue.String(),
				Steps:   r.Steps,
				A:       r.A.String(),
				B:       r.B.String(),
			})
			ruleStrs = append(ruleStrs, value.String(fmt.Sprintf("n = 2^%d*t + %s (n >= 2) -> %s*t + %s < n in %d steps",
				r.K, r.Residue.String(), r.A.String(), r.B.String(), r.Steps)))
		}
		total := int64(1) << k
		obl, err := kernel.NewObligation(e.nextID("collatz_sieve"), ctx.Span, kernel.StatusBounded, kernel.RuleCollatzSieve,
			fmt.Sprintf("collatz_sieve(k=%d): %d/%d residues contracted", k, len(rules), total),
			kernel.CollatzSieveEvidence{
				K:     k,
				Total: total,
				Rules: ruleEvs,
			})
		if err != nil {
			return nil, runtimeErr("E_CERT_INVALID", ctx.Span, err.Error())
		}
		e.recordObligation(obl)
		return value.NewRecordVal("", map[string]value.Value{
			"k":                value.Int64(k64),
			"rule_count":       value.Int64(int64(len(rules))),
			"covered_residues": value.Int64(int64(len(rules))),
			"total_residues":   value.Int64(total),
			"rules":            value.List(ruleStrs),
			"status":           value.Status(kernel.StatusBounded),
			"cert":             value.CertObl(&obl),
		}, []string{"k", "rule_count", "covered_residues", "total_residues", "rules", "status", "cert"}), nil
	})
	reg("collatz_range", func(ctx *value.CallContext, args []value.Value) (value.Value, error) {
		if err := requireArity("collatz_range", args, 2, ctx.Span); err != nil {
			return nil, err
		}
		lo, err := asInt(args[0], ctx.Span, "collatz_range")
		if err != nil {
			return nil, err
		}
		hi, err := asInt(args[1], ctx.Span, "collatz_range")
		if err != nil {
			return nil, err
		}
		res, err := num.CollatzRange(lo, hi)
		if err != nil {
			return nil, runtimeErr("E_RUNTIME_DOMAIN", ctx.Span, err.Error())
		}
		spanLen := new(big.Int).Sub(hi.ToBigInt(), lo.ToBigInt())
		limit := spanLen.Int64() + 1
		if limit < 1 {
			limit = 1
		}
		obl, err := kernel.NewObligation(e.nextID("collatz_range"), ctx.Span, kernel.StatusBounded, kernel.RuleCollatzRange,
			fmt.Sprintf("collatz terminates on [%s, %s] (max_steps=%d at n=%s, max_peak=%s at n=%s)",
				lo.String(), hi.String(), res.MaxSteps, res.MaxStepN.String(), res.MaxPeak.String(), res.MaxPeakN.String()),
			kernel.CollatzRangeEvidence{
				Lo:       lo.String(),
				Hi:       hi.String(),
				Limit:    limit,
				MaxSteps: res.MaxSteps,
				MaxStepN: res.MaxStepN.String(),
				MaxPeak:  res.MaxPeak.String(),
				MaxPeakN: res.MaxPeakN.String(),
			})
		if err != nil {
			return nil, runtimeErr("E_CERT_INVALID", ctx.Span, err.Error())
		}
		e.recordObligation(obl)
		return value.NewRecordVal("", map[string]value.Value{
			"lo":          value.Int(res.Lo),
			"hi":          value.Int(res.Hi),
			"max_steps":   value.Int64(int64(res.MaxSteps)),
			"max_steps_n": value.Int(res.MaxStepN),
			"max_peak":    value.Int(res.MaxPeak),
			"max_peak_n":  value.Int(res.MaxPeakN),
			"status":      value.Status(kernel.StatusBounded),
			"cert":        value.CertObl(&obl),
		}, []string{"lo", "hi", "max_steps", "max_steps_n", "max_peak", "max_peak_n", "status", "cert"}), nil
	})

	// --- Root Isolation & SOS ---
	reg("bisect_root", func(ctx *value.CallContext, args []value.Value) (value.Value, error) {
		if err := requireArity("bisect_root", args, 5, ctx.Span); err != nil {
			return nil, err
		}
		exprSym, ok := args[0].(value.SymVal)
		if !ok {
			return nil, runtimeErr("E_TYPE_MISMATCH", ctx.Span, "bisect_root() arg 1 must be Sym")
		}
		varName, err := asVarName(args[1], ctx.Span, "bisect_root")
		if err != nil {
			return nil, err
		}
		lo, ok1 := toExactRat(args[2])
		hi, ok2 := toExactRat(args[3])
		tol, ok3 := toExactRat(args[4])
		if !ok1 || !ok2 || !ok3 {
			return nil, runtimeErr("E_TYPE_MISMATCH", ctx.Span, "bisect_root() lo, hi, tol must be Int or Rat")
		}
		dfExpr := sym.Diff(exprSym.Expr, varName)
		prec := uint(128)
		fEval := func(iv *num.Interval) (*num.Interval, error) {
			return sym.EvalInterval(exprSym.Expr, map[string]*num.Interval{varName: iv}, prec)
		}
		dfEval := func(iv *num.Interval) (*num.Interval, error) {
			return sym.EvalInterval(dfExpr, map[string]*num.Interval{varName: iv}, prec)
		}
		res, err := num.BisectRoot(fEval, dfEval, lo.ToBigRat(), hi.ToBigRat(), tol.ToBigRat(), prec, 250)
		if err != nil {
			return nil, runtimeErr("E_RUNTIME_DOMAIN", ctx.Span, err.Error())
		}
		rLo, _ := res.Root.Lo.Rat(nil)
		rHi, _ := res.Root.Hi.Rat(nil)
		fLo, _ := sym.EvalInterval(exprSym.Expr, map[string]*num.Interval{varName: num.NewIntervalFromBigRat(rLo, prec)}, prec)
		fHi, _ := sym.EvalInterval(exprSym.Expr, map[string]*num.Interval{varName: num.NewIntervalFromBigRat(rHi, prec)}, prec)
		status := kernel.StatusCertified
		var obl kernel.Obligation
		exprStr := exprSym.Expr.String()
		if fLo != nil && fHi != nil && fLo.Hi.Sign() < 0 && fHi.Lo.Sign() > 0 {
			loSub, _ := kernel.NewObligation(e.nextID("root_lo"), ctx.Span, kernel.StatusCertified, kernel.RuleIntervalBound,
				fmt.Sprintf("%s < 0 at %s", exprStr, rLo.RatString()),
				kernel.IntervalBoundEvidence{
					Expr:  exprStr,
					Vars:  []string{varName},
					Boxes: []kernel.IntervalBox{{Bounds: map[string][2]string{varName: {rLo.RatString(), rLo.RatString()}}}},
					Op:    "<",
					Prec:  prec,
				})
			obl, err = kernel.NewObligation(e.nextID("root"), ctx.Span, status, kernel.RuleIntervalBound,
				fmt.Sprintf("root of %s = 0 in [%s, %s]", exprStr, res.Root.Lo.Text('g', -1), res.Root.Hi.Text('g', -1)),
				kernel.IntervalBoundEvidence{
					Expr:  exprStr,
					Vars:  []string{varName},
					Boxes: []kernel.IntervalBox{{Bounds: map[string][2]string{varName: {rHi.RatString(), rHi.RatString()}}}},
					Op:    ">",
					Prec:  prec,
				}, loSub)
		} else {
			hiSub, _ := kernel.NewObligation(e.nextID("root_hi"), ctx.Span, kernel.StatusCertified, kernel.RuleIntervalBound,
				fmt.Sprintf("%s < 0 at %s", exprStr, rHi.RatString()),
				kernel.IntervalBoundEvidence{
					Expr:  exprStr,
					Vars:  []string{varName},
					Boxes: []kernel.IntervalBox{{Bounds: map[string][2]string{varName: {rHi.RatString(), rHi.RatString()}}}},
					Op:    "<",
					Prec:  prec,
				})
			obl, err = kernel.NewObligation(e.nextID("root"), ctx.Span, status, kernel.RuleIntervalBound,
				fmt.Sprintf("root of %s = 0 in [%s, %s]", exprStr, res.Root.Lo.Text('g', -1), res.Root.Hi.Text('g', -1)),
				kernel.IntervalBoundEvidence{
					Expr:  exprStr,
					Vars:  []string{varName},
					Boxes: []kernel.IntervalBox{{Bounds: map[string][2]string{varName: {rLo.RatString(), rLo.RatString()}}}},
					Op:    ">",
					Prec:  prec,
				}, hiSub)
		}
		if err != nil {
			return nil, runtimeErr("E_CERT_INVALID", ctx.Span, err.Error())
		}
		e.recordObligation(obl)
		return value.NewRecordVal("", map[string]value.Value{
			"status": value.Status(status),
			"root":   value.Interval(res.Root),
			"width":  value.Float(res.Width),
			"iters":  value.Int64(int64(res.Iters)),
			"cert":   value.CertObl(&obl),
		}, []string{"status", "root", "width", "iters", "cert"}), nil
	})
	reg("verify_sos", func(ctx *value.CallContext, args []value.Value) (value.Value, error) {
		if err := requireArity("verify_sos", args, 3, ctx.Span); err != nil {
			return nil, err
		}
		polySym, ok := args[0].(value.SymVal)
		if !ok {
			return nil, runtimeErr("E_TYPE_MISMATCH", ctx.Span, "verify_sos() arg 1 must be Sym")
		}
		termsList, ok := args[1].(value.ListVal)
		if !ok {
			return nil, runtimeErr("E_TYPE_MISMATCH", ctx.Span, "verify_sos() arg 2 must be List[(Rat, Sym)]")
		}
		lb, ok := toExactRat(args[2])
		if !ok {
			return nil, runtimeErr("E_TYPE_MISMATCH", ctx.Span, "verify_sos() arg 3 (lower_bound) must be Int or Rat")
		}
		var terms []kernel.SOSTerm
		for _, item := range termsList.Items {
			tup, ok := item.(value.TupleVal)
			if !ok || len(tup.Items) != 2 {
				return nil, runtimeErr("E_TYPE_MISMATCH", ctx.Span, "verify_sos() term must be tuple (coeff, poly)")
			}
			c, ok1 := toExactRat(tup.Items[0])
			q, ok2 := tup.Items[1].(value.SymVal)
			if !ok1 || !ok2 {
				return nil, runtimeErr("E_TYPE_MISMATCH", ctx.Span, "verify_sos() term must be (Rat, Sym)")
			}
			terms = append(terms, kernel.SOSTerm{
				Coeff: c.ToBigRat().RatString(),
				Poly:  q.Expr.String(),
			})
		}
		vars := sym.Vars(polySym.Expr)
		ev := kernel.SOSEvidence{
			Poly:       polySym.Expr.String(),
			LowerBound: lb.ToBigRat().RatString(),
			Terms:      terms,
			Vars:       vars,
		}
		obl, err := kernel.NewObligation(e.nextID("sos"), ctx.Span, kernel.StatusProved, kernel.RuleSOS,
			fmt.Sprintf("%s >= %s", ev.Poly, ev.LowerBound), ev)
		if err != nil {
			return nil, runtimeErr("E_CERT_INVALID", ctx.Span, err.Error())
		}
		status := kernel.StatusProved
		if verr := kernel.VerifyObligation(&obl); verr != nil {
			status = kernel.StatusRefuted
			obl.Status = status
		}
		e.recordObligation(obl)
		return value.NewRecordVal("", map[string]value.Value{
			"status": value.Status(status),
			"cert":   value.CertObl(&obl),
		}, []string{"status", "cert"}), nil
	})

	// --- Symbolic CAS, AD & Analytical Mechanics ---
	reg("diff", func(ctx *value.CallContext, args []value.Value) (value.Value, error) {
		if err := requireArity("diff", args, 2, ctx.Span); err != nil {
			return nil, err
		}
		s, ok := args[0].(value.SymVal)
		if !ok {
			return nil, runtimeErr("E_TYPE_MISMATCH", ctx.Span, "diff() arg 1 must be Sym")
		}
		v, err := asVarName(args[1], ctx.Span, "diff")
		if err != nil {
			return nil, err
		}
		return value.SymVal{Expr: sym.Diff(s.Expr, v), DimEnv: s.DimEnv}, nil
	})
	reg("grad", func(ctx *value.CallContext, args []value.Value) (value.Value, error) {
		if err := requireArity("grad", args, 2, ctx.Span); err != nil {
			return nil, err
		}
		s, ok := args[0].(value.SymVal)
		if !ok {
			return nil, runtimeErr("E_TYPE_MISMATCH", ctx.Span, "grad() arg 1 must be Sym")
		}
		vars, err := asVarList(args[1], ctx.Span, "grad")
		if err != nil {
			return nil, err
		}
		g := sym.Grad(s.Expr, vars)
		out := make([]value.Value, len(g))
		for i, gi := range g {
			out[i] = value.SymVal{Expr: gi, DimEnv: s.DimEnv}
		}
		return value.List(out), nil
	})
	reg("jacobian", func(ctx *value.CallContext, args []value.Value) (value.Value, error) {
		if err := requireArity("jacobian", args, 2, ctx.Span); err != nil {
			return nil, err
		}
		es, err := asSymList(args[0], ctx.Span, "jacobian")
		if err != nil {
			return nil, err
		}
		vars, err := asVarList(args[1], ctx.Span, "jacobian")
		if err != nil {
			return nil, err
		}
		jac := sym.Jacobian(es, vars)
		rows := make([]value.Value, len(jac))
		for i, r := range jac {
			cols := make([]value.Value, len(r))
			for j, c := range r {
				cols[j] = value.SymVal{Expr: c}
			}
			rows[i] = value.List(cols)
		}
		return value.List(rows), nil
	})
	reg("hessian", func(ctx *value.CallContext, args []value.Value) (value.Value, error) {
		if err := requireArity("hessian", args, 2, ctx.Span); err != nil {
			return nil, err
		}
		s, ok := args[0].(value.SymVal)
		if !ok {
			return nil, runtimeErr("E_TYPE_MISMATCH", ctx.Span, "hessian() arg 1 must be Sym")
		}
		vars, err := asVarList(args[1], ctx.Span, "hessian")
		if err != nil {
			return nil, err
		}
		hess := sym.Hessian(s.Expr, vars)
		rows := make([]value.Value, len(hess))
		for i, r := range hess {
			cols := make([]value.Value, len(r))
			for j, c := range r {
				cols[j] = value.SymVal{Expr: c}
			}
			rows[i] = value.List(cols)
		}
		return value.List(rows), nil
	})
	reg("taylor", func(ctx *value.CallContext, args []value.Value) (value.Value, error) {
		if err := requireArity("taylor", args, 4, ctx.Span); err != nil {
			return nil, err
		}
		s, ok := args[0].(value.SymVal)
		if !ok {
			return nil, runtimeErr("E_TYPE_MISMATCH", ctx.Span, "taylor() arg 1 must be Sym")
		}
		v, err := asVarName(args[1], ctx.Span, "taylor")
		if err != nil {
			return nil, err
		}
		x0, ok := toSymExpr(args[2])
		if !ok {
			return nil, runtimeErr("E_TYPE_MISMATCH", ctx.Span, "taylor() x0 must be Int, Rat, or Sym")
		}
		ord, err := asInt(args[3], ctx.Span, "taylor")
		if err != nil {
			return nil, err
		}
		o64, err := ord.ToInt64()
		if err != nil {
			return nil, runtimeErr("E_RUNTIME_DOMAIN", ctx.Span, err.Error())
		}
		res, err := sym.Taylor(s.Expr, v, x0, int(o64))
		if err != nil {
			return nil, runtimeErr("E_RUNTIME_DOMAIN", ctx.Span, err.Error())
		}
		return value.SymVal{Expr: res, DimEnv: s.DimEnv}, nil
	})
	reg("simplify", func(ctx *value.CallContext, args []value.Value) (value.Value, error) {
		if err := requireArity("simplify", args, 1, ctx.Span); err != nil {
			return nil, err
		}
		s, ok := args[0].(value.SymVal)
		if !ok {
			return nil, runtimeErr("E_TYPE_MISMATCH", ctx.Span, "simplify() expects Sym")
		}
		return value.SymVal{Expr: sym.Simplify(s.Expr), DimEnv: s.DimEnv}, nil
	})
	reg("poly_eq", func(ctx *value.CallContext, args []value.Value) (value.Value, error) {
		if err := requireArity("poly_eq", args, 2, ctx.Span); err != nil {
			return nil, err
		}
		l, ok1 := toSymExpr(args[0])
		r, ok2 := toSymExpr(args[1])
		if !ok1 || !ok2 {
			return nil, runtimeErr("E_TYPE_MISMATCH", ctx.Span, "poly_eq() expects Sym, Int, or Rat arguments")
		}
		proved, residual, witness, err := sym.PolyEq(l, r)
		if err != nil {
			return nil, runtimeErr("E_RUNTIME_DOMAIN", ctx.Span, err.Error())
		}
		ev := kernel.PolyEqEvidence{LHS: l.String(), RHS: r.String()}
		status := kernel.StatusProved
		witStr := ""
		if !proved {
			status = kernel.StatusRefuted
			ev.Witness = ratMapToStringMap(witness)
			witStr = formatRatWitness(witness)
		}
		obl, oerr := kernel.NewObligation(e.nextID("polyeq"), ctx.Span, status, kernel.RulePolyEq,
			fmt.Sprintf("%s == %s", ev.LHS, ev.RHS), ev)
		if oerr != nil {
			return nil, runtimeErr("E_CERT_INVALID", ctx.Span, oerr.Error())
		}
		e.recordObligation(obl)
		return value.NewRecordVal("", map[string]value.Value{
			"status":   value.Status(status),
			"residual": value.SymVal{Expr: residual},
			"witness":  value.String(witStr),
			"cert":     value.CertObl(&obl),
		}, []string{"status", "residual", "witness", "cert"}), nil
	})
	reg("subst", func(ctx *value.CallContext, args []value.Value) (value.Value, error) {
		if err := requireArity("subst", args, 2, ctx.Span); err != nil {
			return nil, err
		}
		s, ok := args[0].(value.SymVal)
		if !ok {
			return nil, runtimeErr("E_TYPE_MISMATCH", ctx.Span, "subst() arg 1 must be Sym")
		}
		m, ok := args[1].(*value.MapVal)
		if !ok {
			return nil, runtimeErr("E_TYPE_MISMATCH", ctx.Span, "subst() arg 2 must be Map")
		}
		envMap := make(map[string]sym.Expr, m.Len())
		for _, ck := range m.Order {
			if ks, ok := m.Keys[ck].(value.StringVal); ok {
				if se, ok := toSymExpr(m.Entries[ck]); ok {
					envMap[ks.V] = se
				}
			}
		}
		return value.SymVal{Expr: sym.Subst(s.Expr, envMap), DimEnv: s.DimEnv}, nil
	})
	reg("eval_sym", func(ctx *value.CallContext, args []value.Value) (value.Value, error) {
		if err := requireArity("eval_sym", args, 2, ctx.Span); err != nil {
			return nil, err
		}
		s, ok := args[0].(value.SymVal)
		if !ok {
			return nil, runtimeErr("E_TYPE_MISMATCH", ctx.Span, "eval_sym() arg 1 must be Sym")
		}
		m, ok := args[1].(*value.MapVal)
		if !ok {
			return nil, runtimeErr("E_TYPE_MISMATCH", ctx.Span, "eval_sym() arg 2 must be Map")
		}
		ratEnv := make(map[string]*big.Rat, m.Len())
		allRat := true
		floatEnv := make(map[string]float64, m.Len())
		for _, ck := range m.Order {
			if ks, ok := m.Keys[ck].(value.StringVal); ok {
				v := m.Entries[ck]
				if r, ok := toExactRat(v); ok {
					ratEnv[ks.V] = r.ToBigRat()
					f, _ := r.Float64()
					floatEnv[ks.V] = f
				} else if fv, ok := v.(value.FloatVal); ok {
					allRat = false
					floatEnv[ks.V] = fv.V
				}
			}
		}
		if allRat {
			if res, err := sym.EvalRat(s.Expr, ratEnv); err == nil {
				return value.Rat(num.NewRatFromBig(res)), nil
			}
		}
		res, err := sym.EvalFloat(s.Expr, floatEnv)
		if err != nil {
			return nil, runtimeErr("E_RUNTIME_DOMAIN", ctx.Span, err.Error())
		}
		return value.Float(res), nil
	})
	reg("dual", func(ctx *value.CallContext, args []value.Value) (value.Value, error) {
		if err := requireArity("dual", args, 2, ctx.Span); err != nil {
			return nil, err
		}
		dv := dim.Dimensionless()
		ds := dim.Dimensionless()
		if q, ok := args[0].(value.QtyVal); ok {
			dv = q.Dim
		}
		if q, ok := args[1].(value.QtyVal); ok {
			ds = dv.Sub(q.Dim)
		}
		return value.DualVal{Val: args[0], Deriv: args[1], DimVal: dv, DimSeed: ds}, nil
	})
	reg("dual_val", func(ctx *value.CallContext, args []value.Value) (value.Value, error) {
		if err := requireArity("dual_val", args, 1, ctx.Span); err != nil {
			return nil, err
		}
		d, ok := args[0].(value.DualVal)
		if !ok {
			return nil, runtimeErr("E_TYPE_MISMATCH", ctx.Span, "dual_val() expects Dual")
		}
		return d.Val, nil
	})
	reg("dual_deriv", func(ctx *value.CallContext, args []value.Value) (value.Value, error) {
		if err := requireArity("dual_deriv", args, 1, ctx.Span); err != nil {
			return nil, err
		}
		d, ok := args[0].(value.DualVal)
		if !ok {
			return nil, runtimeErr("E_TYPE_MISMATCH", ctx.Span, "dual_deriv() expects Dual")
		}
		return d.Deriv, nil
	})
	reg("euler_lagrange", func(ctx *value.CallContext, args []value.Value) (value.Value, error) {
		if err := requireArity("euler_lagrange", args, 3, ctx.Span); err != nil {
			return nil, err
		}
		L, ok := args[0].(value.SymVal)
		if !ok {
			return nil, runtimeErr("E_TYPE_MISMATCH", ctx.Span, "euler_lagrange() arg 1 must be Sym")
		}
		qs, err := asVarList(args[1], ctx.Span, "euler_lagrange")
		if err != nil {
			return nil, err
		}
		qds, err := asVarList(args[2], ctx.Span, "euler_lagrange")
		if err != nil {
			return nil, err
		}
		eqs, err := sym.EulerLagrange(L.Expr, qs, qds)
		if err != nil {
			return nil, runtimeErr("E_RUNTIME_DOMAIN", ctx.Span, err.Error())
		}
		out := make([]value.Value, len(eqs))
		for i, eq := range eqs {
			out[i] = value.SymVal{Expr: eq}
		}
		return value.List(out), nil
	})
	reg("legendre", func(ctx *value.CallContext, args []value.Value) (value.Value, error) {
		if err := requireArity("legendre", args, 4, ctx.Span); err != nil {
			return nil, err
		}
		L, ok := args[0].(value.SymVal)
		if !ok {
			return nil, runtimeErr("E_TYPE_MISMATCH", ctx.Span, "legendre() arg 1 must be Sym")
		}
		qs, err := asVarList(args[1], ctx.Span, "legendre")
		if err != nil {
			return nil, err
		}
		qds, err := asVarList(args[2], ctx.Span, "legendre")
		if err != nil {
			return nil, err
		}
		ps, err := asVarList(args[3], ctx.Span, "legendre")
		if err != nil {
			return nil, err
		}
		H, err := sym.Legendre(L.Expr, qs, qds, ps)
		if err != nil {
			return nil, runtimeErr("E_RUNTIME_DOMAIN", ctx.Span, err.Error())
		}
		return value.SymVal{Expr: H, DimEnv: L.DimEnv}, nil
	})
	reg("hamilton_eqs", func(ctx *value.CallContext, args []value.Value) (value.Value, error) {
		if err := requireArity("hamilton_eqs", args, 3, ctx.Span); err != nil {
			return nil, err
		}
		H, ok := args[0].(value.SymVal)
		if !ok {
			return nil, runtimeErr("E_TYPE_MISMATCH", ctx.Span, "hamilton_eqs() arg 1 must be Sym")
		}
		qs, err := asVarList(args[1], ctx.Span, "hamilton_eqs")
		if err != nil {
			return nil, err
		}
		ps, err := asVarList(args[2], ctx.Span, "hamilton_eqs")
		if err != nil {
			return nil, err
		}
		qd, pd, err := sym.HamiltonEqs(H.Expr, qs, ps)
		if err != nil {
			return nil, runtimeErr("E_RUNTIME_DOMAIN", ctx.Span, err.Error())
		}
		qdVals := make([]value.Value, len(qd))
		pdVals := make([]value.Value, len(pd))
		for i := range qd {
			qdVals[i] = value.SymVal{Expr: qd[i]}
			pdVals[i] = value.SymVal{Expr: pd[i]}
		}
		return value.NewRecordVal("", map[string]value.Value{
			"qd": value.List(qdVals),
			"pd": value.List(pdVals),
		}, []string{"qd", "pd"}), nil
	})
	reg("poisson", func(ctx *value.CallContext, args []value.Value) (value.Value, error) {
		if err := requireArity("poisson", args, 4, ctx.Span); err != nil {
			return nil, err
		}
		f, ok1 := args[0].(value.SymVal)
		g, ok2 := args[1].(value.SymVal)
		if !ok1 || !ok2 {
			return nil, runtimeErr("E_TYPE_MISMATCH", ctx.Span, "poisson() args 1 and 2 must be Sym")
		}
		qs, qDims, qHasDim, err := asVarListWithDims(args[2], f.DimEnv, g.DimEnv, ctx.Span, "poisson")
		if err != nil {
			return nil, err
		}
		ps, pDims, pHasDim, err := asVarListWithDims(args[3], f.DimEnv, g.DimEnv, ctx.Span, "poisson")
		if err != nil {
			return nil, err
		}
		if len(qs) == 0 || len(qs) != len(ps) {
			return nil, runtimeErr("E_RUNTIME_DOMAIN", ctx.Span, fmt.Sprintf("poisson() expects matching non-empty qs (%d) and ps (%d)", len(qs), len(ps)))
		}
		seenQ := make(map[string]bool, len(qs))
		for _, q := range qs {
			if seenQ[q] {
				return nil, runtimeErr("E_RUNTIME_DOMAIN", ctx.Span, fmt.Sprintf("poisson() duplicate coordinate %q", q))
			}
			seenQ[q] = true
		}
		seenP := make(map[string]bool, len(ps))
		for _, p := range ps {
			if seenP[p] {
				return nil, runtimeErr("E_RUNTIME_DOMAIN", ctx.Span, fmt.Sprintf("poisson() duplicate momentum %q", p))
			}
			if seenQ[p] {
				return nil, runtimeErr("E_RUNTIME_DOMAIN", ctx.Span, fmt.Sprintf("poisson() coordinate and momentum overlap on %q", p))
			}
			seenP[p] = true
		}
		if qHasDim || pHasDim {
			action0 := qDims[0].Add(pDims[0])
			for i := 1; i < len(qs); i++ {
				ai := qDims[i].Add(pDims[i])
				if !ai.Equal(action0) {
					return nil, dimMismatchErr(ctx.Span, action0, ai, fmt.Sprintf("poisson() canonical pair (%s, %s) action dimension does not match (%s, %s)", qs[i], ps[i], qs[0], ps[0]))
				}
			}
		}
		res, err := sym.Poisson(f.Expr, g.Expr, qs, ps)
		if err != nil {
			return nil, runtimeErr("E_RUNTIME_DOMAIN", ctx.Span, err.Error())
		}
		return value.SymVal{Expr: res, DimEnv: mergeDimEnvs(f.DimEnv, g.DimEnv)}, nil
	})
	reg("buckingham_pi", func(ctx *value.CallContext, args []value.Value) (value.Value, error) {
		if err := requireArity("buckingham_pi", args, 1, ctx.Span); err != nil {
			return nil, err
		}
		m, ok := args[0].(*value.MapVal)
		if !ok {
			return nil, runtimeErr("E_TYPE_MISMATCH", ctx.Span, "buckingham_pi() expects Map[String, Qty]")
		}
		names := make([]string, 0, m.Len())
		dims := make([]dim.Vec, 0, m.Len())
		dimStrs := make([]string, 0, m.Len())
		for _, ck := range m.Order {
			ks, ok := m.Keys[ck].(value.StringVal)
			if !ok {
				return nil, runtimeErr("E_TYPE_MISMATCH", ctx.Span, "buckingham_pi() map keys must be String")
			}
			var dv dim.Vec
			if q, ok := m.Entries[ck].(value.QtyVal); ok {
				dv = q.Dim
			} else {
				dv = dim.Dimensionless()
			}
			names = append(names, ks.V)
			dims = append(dims, dv)
			dimStrs = append(dimStrs, e.formatKernelDimVec(dv))
		}
		res, err := dim.BuckinghamPi(names, dims)
		if err != nil {
			return nil, runtimeErr("E_RUNTIME_DOMAIN", ctx.Span, err.Error())
		}
		groups := make([]value.Value, len(res.Groups))
		vecs := make([][]string, len(res.Groups))
		formatted := make([]value.Value, len(res.Formatted))
		for g, vec := range res.Groups {
			gm := value.NewMapVal()
			vs := make([]string, len(vec))
			for j, ex := range vec {
				gm.SetString(names[j], value.Rat(num.NewRatFromBig(ex)))
				vs[j] = ex.RatString()
			}
			groups[g] = gm
			vecs[g] = vs
			formatted[g] = value.String(res.Formatted[g])
		}
		obl, err := kernel.NewObligation(e.nextID("pi"), ctx.Span, kernel.StatusProved, kernel.RuleBuckinghamPi,
			fmt.Sprintf("buckingham_pi(%s)", strings.Join(names, ", ")),
			kernel.BuckinghamPiEvidence{
				Names:   names,
				Dims:    dimStrs,
				Vectors: vecs,
			})
		if err != nil {
			return nil, runtimeErr("E_CERT_INVALID", ctx.Span, err.Error())
		}
		e.recordObligation(obl)
		return value.NewRecordVal("", map[string]value.Value{
			"rank":       value.Int64(int64(res.Rank)),
			"num_groups": value.Int64(int64(len(res.Groups))),
			"groups":     value.List(groups),
			"formatted":  value.List(formatted),
			"status":     value.Status(kernel.StatusProved),
			"cert":       value.CertObl(&obl),
		}, []string{"rank", "num_groups", "groups", "formatted", "status", "cert"}), nil
	})

	// --- Lists / Maps / Higher-order / Complexity ---
	reg("push", func(ctx *value.CallContext, args []value.Value) (value.Value, error) {
		if err := requireArity("push", args, 2, ctx.Span); err != nil {
			return nil, err
		}
		l, ok := args[0].(value.ListVal)
		if !ok {
			return nil, runtimeErr("E_TYPE_MISMATCH", ctx.Span, "push() arg 1 must be List")
		}
		out := make([]value.Value, len(l.Items)+1)
		copy(out, l.Items)
		out[len(l.Items)] = args[1]
		return value.List(out), nil
	})
	reg("slice", func(ctx *value.CallContext, args []value.Value) (value.Value, error) {
		if err := requireArity("slice", args, 3, ctx.Span); err != nil {
			return nil, err
		}
		l, ok := args[0].(value.ListVal)
		if !ok {
			return nil, runtimeErr("E_TYPE_MISMATCH", ctx.Span, "slice() arg 1 must be List")
		}
		lo, err := asInt(args[1], ctx.Span, "slice")
		if err != nil {
			return nil, err
		}
		hi, err := asInt(args[2], ctx.Span, "slice")
		if err != nil {
			return nil, err
		}
		l64, err := lo.ToInt64()
		if err != nil {
			return nil, runtimeErr("E_RUNTIME_DOMAIN", ctx.Span, "slice() start index overflows int64")
		}
		h64, err := hi.ToInt64()
		if err != nil {
			return nil, runtimeErr("E_RUNTIME_DOMAIN", ctx.Span, "slice() end index overflows int64")
		}
		if l64 < 0 {
			l64 = 0
		}
		if h64 > int64(len(l.Items)) {
			h64 = int64(len(l.Items))
		}
		if l64 >= h64 {
			return value.List(nil), nil
		}
		out := make([]value.Value, h64-l64)
		copy(out, l.Items[l64:h64])
		return value.List(out), nil
	})
	reg("range", func(ctx *value.CallContext, args []value.Value) (value.Value, error) {
		if err := requireArity("range", args, 2, ctx.Span); err != nil {
			return nil, err
		}
		lo, err := asInt(args[0], ctx.Span, "range")
		if err != nil {
			return nil, err
		}
		hi, err := asInt(args[1], ctx.Span, "range")
		if err != nil {
			return nil, err
		}
		l64, err := lo.ToInt64()
		if err != nil {
			return nil, runtimeErr("E_RUNTIME_DOMAIN", ctx.Span, "range() start overflows int64")
		}
		h64, err := hi.ToInt64()
		if err != nil {
			return nil, runtimeErr("E_RUNTIME_DOMAIN", ctx.Span, "range() end overflows int64")
		}
		length := new(big.Int).Sub(big.NewInt(h64), big.NewInt(l64))
		if length.Sign() <= 0 {
			return value.List(nil), nil
		}
		if length.Cmp(big.NewInt(10_000_000)) > 0 {
			return nil, runtimeErr("E_STEP_LIMIT", ctx.Span, "range exceeds materialization limit")
		}
		n := int(length.Int64())
		activeMeter := e.Meter
		if ctx != nil && ctx.Meter != nil {
			activeMeter = ctx.Meter
		}
		if err := activeMeter.AddAlloc(int64(n)*16, ctx.Span); err != nil {
			return nil, err
		}
		out := make([]value.Value, 0, n)
		for i := 0; i < n; i++ {
			out = append(out, value.Int64(l64+int64(i)))
		}
		return value.List(out), nil
	})
	reg("map", func(ctx *value.CallContext, args []value.Value) (value.Value, error) {
		if err := requireArity("map", args, 2, ctx.Span); err != nil {
			return nil, err
		}
		l, ok := args[0].(value.ListVal)
		if !ok {
			return nil, runtimeErr("E_TYPE_MISMATCH", ctx.Span, "map() arg 1 must be List")
		}
		out := make([]value.Value, len(l.Items))
		for i, it := range l.Items {
			v, err := ctx.Invoke(args[1], []value.Value{it}, ctx.Span)
			if err != nil {
				return nil, err
			}
			out[i] = v
		}
		return value.List(out), nil
	})
	reg("filter", func(ctx *value.CallContext, args []value.Value) (value.Value, error) {
		if err := requireArity("filter", args, 2, ctx.Span); err != nil {
			return nil, err
		}
		l, ok := args[0].(value.ListVal)
		if !ok {
			return nil, runtimeErr("E_TYPE_MISMATCH", ctx.Span, "filter() arg 1 must be List")
		}
		var out []value.Value
		for _, it := range l.Items {
			v, err := ctx.Invoke(args[1], []value.Value{it}, ctx.Span)
			if err != nil {
				return nil, err
			}
			bv, ok := v.(value.BoolVal)
			if !ok {
				return nil, runtimeErr("E_TYPE_MISMATCH", ctx.Span, "filter() predicate must return Bool")
			}
			if bv.V {
				out = append(out, it)
			}
		}
		return value.List(out), nil
	})
	reg("fold", func(ctx *value.CallContext, args []value.Value) (value.Value, error) {
		if err := requireArity("fold", args, 3, ctx.Span); err != nil {
			return nil, err
		}
		l, ok := args[0].(value.ListVal)
		if !ok {
			return nil, runtimeErr("E_TYPE_MISMATCH", ctx.Span, "fold() arg 1 must be List")
		}
		acc := args[1]
		for _, it := range l.Items {
			var err error
			acc, err = ctx.Invoke(args[2], []value.Value{acc, it}, ctx.Span)
			if err != nil {
				return nil, err
			}
		}
		return acc, nil
	})
	reg("sorted", func(ctx *value.CallContext, args []value.Value) (value.Value, error) {
		if err := requireArity("sorted", args, 1, ctx.Span); err != nil {
			return nil, err
		}
		l, ok := args[0].(value.ListVal)
		if !ok {
			return nil, runtimeErr("E_TYPE_MISMATCH", ctx.Span, "sorted() expects List")
		}
		for i := 1; i < len(l.Items); i++ {
			res, err := e.evalCmp("<=", l.Items[i-1], l.Items[i], ctx.Span)
			if err != nil {
				return nil, err
			}
			if !res.(value.BoolVal).V {
				return value.Bool(false), nil
			}
		}
		return value.Bool(true), nil
	})
	reg("keys", func(ctx *value.CallContext, args []value.Value) (value.Value, error) {
		if err := requireArity("keys", args, 1, ctx.Span); err != nil {
			return nil, err
		}
		m, ok := args[0].(*value.MapVal)
		if !ok {
			return nil, runtimeErr("E_TYPE_MISMATCH", ctx.Span, "keys() expects Map")
		}
		out := make([]value.Value, 0, len(m.Order))
		for _, ck := range m.Order {
			out = append(out, m.Keys[ck])
		}
		return value.List(out), nil
	})
	reg("values", func(ctx *value.CallContext, args []value.Value) (value.Value, error) {
		if err := requireArity("values", args, 1, ctx.Span); err != nil {
			return nil, err
		}
		m, ok := args[0].(*value.MapVal)
		if !ok {
			return nil, runtimeErr("E_TYPE_MISMATCH", ctx.Span, "values() expects Map")
		}
		out := make([]value.Value, 0, len(m.Order))
		for _, ck := range m.Order {
			out = append(out, m.Entries[ck])
		}
		return value.List(out), nil
	})
	reg("has_key", func(ctx *value.CallContext, args []value.Value) (value.Value, error) {
		if err := requireArity("has_key", args, 2, ctx.Span); err != nil {
			return nil, err
		}
		m, ok := args[0].(*value.MapVal)
		if !ok {
			return nil, runtimeErr("E_TYPE_MISMATCH", ctx.Span, "has_key() arg 1 must be Map")
		}
		_, found, err := m.GetEntry(args[1])
		if err != nil {
			return nil, err
		}
		return value.Bool(found), nil
	})
	reg("get", func(ctx *value.CallContext, args []value.Value) (value.Value, error) {
		if len(args) < 2 || len(args) > 3 {
			return nil, runtimeErr("E_ARITY", ctx.Span, "get() expects 2 or 3 arguments")
		}
		m, ok := args[0].(*value.MapVal)
		if !ok {
			return nil, runtimeErr("E_TYPE_MISMATCH", ctx.Span, "get() arg 1 must be Map")
		}
		v, found, err := m.GetEntry(args[1])
		if err != nil {
			return nil, err
		}
		if found {
			return v, nil
		}
		if len(args) == 3 {
			return args[2], nil
		}
		return nil, runtimeErr("E_RUNTIME_BOUNDS", ctx.Span, fmt.Sprintf("key %s not found in map", value.FormatRepr(args[1])))
	})
	reg("set", func(ctx *value.CallContext, args []value.Value) (value.Value, error) {
		if err := requireArity("set", args, 3, ctx.Span); err != nil {
			return nil, err
		}
		m, ok := args[0].(*value.MapVal)
		if !ok {
			return nil, runtimeErr("E_TYPE_MISMATCH", ctx.Span, "set() arg 1 must be Map")
		}
		cp := m.Clone()
		if err := cp.SetEntry(args[1], args[2]); err != nil {
			return nil, err
		}
		return cp, nil
	})
	reg("steps", func(ctx *value.CallContext, args []value.Value) (value.Value, error) {
		if err := requireArity("steps", args, 0, ctx.Span); err != nil {
			return nil, err
		}
		return value.Int64(ctx.Meter.Steps), nil
	})
	reg("verify_cert", func(ctx *value.CallContext, args []value.Value) (value.Value, error) {
		if err := requireArity("verify_cert", args, 1, ctx.Span); err != nil {
			return nil, err
		}
		cv, ok := args[0].(*value.CertVal)
		if !ok {
			return nil, runtimeErr("E_TYPE_MISMATCH", ctx.Span, "verify_cert() expects Cert")
		}
		if cv.Cert != nil {
			return value.Bool(kernel.Verify(cv.Cert) == nil), nil
		}
		if cv.Obl != nil {
			return value.Bool(kernel.VerifyObligation(cv.Obl) == nil), nil
		}
		return value.Bool(false), nil
	})
	reg("ramsey_cnf", func(ctx *value.CallContext, args []value.Value) (value.Value, error) {
		if err := requireArity("ramsey_cnf", args, 3, ctx.Span); err != nil {
			return nil, err
		}
		ni, err := asInt(args[0], ctx.Span, "ramsey_cnf")
		if err != nil {
			return nil, err
		}
		ri, err := asInt(args[1], ctx.Span, "ramsey_cnf")
		if err != nil {
			return nil, err
		}
		si, err := asInt(args[2], ctx.Span, "ramsey_cnf")
		if err != nil {
			return nil, err
		}
		n, _ := ni.ToInt64()
		r, _ := ri.ToInt64()
		s, _ := si.ToInt64()
		cnf, _ := sat.RamseyCNF(int(n), int(r), int(s))
		clauses := make([]value.Value, len(cnf.Clauses))
		for i, cl := range cnf.Clauses {
			lits := make([]value.Value, len(cl))
			for j, lit := range cl {
				// DIMACS signed 1-indexed literals: +(v+1) or -(v+1)
				v := int64(rup.LitVar(lit) + 1)
				if rup.LitNeg(lit) {
					v = -v
				}
				lits[j] = value.Int64(v)
			}
			clauses[i] = value.List(lits)
		}
		vars := make([]value.Value, cnf.NumVars)
		for i := 0; i < cnf.NumVars; i++ {
			vars[i] = value.String(fmt.Sprintf("e%d", i+1))
		}
		return value.NewRecordVal("", map[string]value.Value{
			"vars":        value.List(vars),
			"clauses":     value.List(clauses),
			"num_vars":    value.Int64(int64(cnf.NumVars)),
			"num_clauses": value.Int64(int64(len(cnf.Clauses))),
		}, []string{"vars", "clauses", "num_vars", "num_clauses"}), nil
	})
	reg("solve_cnf", func(ctx *value.CallContext, args []value.Value) (value.Value, error) {
		if err := requireArity("solve_cnf", args, 2, ctx.Span); err != nil {
			return nil, err
		}
		ni, err := asInt(args[0], ctx.Span, "solve_cnf")
		if err != nil {
			return nil, err
		}
		n64, err := ni.ToInt64()
		if err != nil || n64 < 0 {
			return nil, runtimeErr("E_RUNTIME_DOMAIN", ctx.Span, "solve_cnf num_vars must be non-negative Int")
		}
		clList, ok := args[1].(value.ListVal)
		if !ok {
			return nil, runtimeErr("E_TYPE_MISMATCH", ctx.Span, "solve_cnf arg 2 must be List[List[Int]]")
		}
		clauses := make([]rup.Clause, len(clList.Items))
		for i, cval := range clList.Items {
			ll, ok := cval.(value.ListVal)
			if !ok {
				return nil, runtimeErr("E_TYPE_MISMATCH", ctx.Span, "solve_cnf clause must be List[Int]")
			}
			cl := make(rup.Clause, len(ll.Items))
			for j, lv := range ll.Items {
				li, err := asInt(lv, ctx.Span, "solve_cnf")
				if err != nil {
					return nil, err
				}
				d, err := li.ToInt64()
				if err != nil || d == 0 {
					return nil, runtimeErr("E_RUNTIME_DOMAIN", ctx.Span, "DIMACS literal must be nonzero Int")
				}
				if d > 0 {
					cl[j] = rup.Lit(int(d-1), false)
				} else {
					cl[j] = rup.Lit(int(-d-1), true)
				}
			}
			clauses[i] = cl
		}
		return e.runSATWithResult(sat.CNF{NumVars: int(n64), Clauses: clauses}, nil, ctx.Span, "solve_cnf")
	})
	reg("is_sat", func(ctx *value.CallContext, args []value.Value) (value.Value, error) {
		if err := requireArity("is_sat", args, 1, ctx.Span); err != nil {
			return nil, err
		}
		r, ok := args[0].(*value.RecordVal)
		if !ok {
			return nil, runtimeErr("E_TYPE_MISMATCH", ctx.Span, "is_sat() expects solver result record")
		}
		v, ok := r.Get("sat")
		if !ok {
			return value.Bool(false), nil
		}
		return v, nil
	})
	reg("status_of", func(ctx *value.CallContext, args []value.Value) (value.Value, error) {
		if err := requireArity("status_of", args, 1, ctx.Span); err != nil {
			return nil, err
		}
		if r, ok := args[0].(*value.RecordVal); ok {
			if v, ok := r.Get("status"); ok {
				return v, nil
			}
		}
		if cv, ok := args[0].(*value.CertVal); ok && cv.Obl != nil {
			return value.Status(cv.Obl.Status), nil
		}
		return value.Status(kernel.StatusUnknown), nil
	})

	e.installBuiltinsV2(reg)
	for _, install := range extraBuiltinInstallers {
		install(e, reg)
	}
}

func requireArity(name string, args []value.Value, want int, span diag.Span) error {
	if len(args) != want {
		return runtimeErr("E_ARITY", span, fmt.Sprintf("%s() expects %d argument(s), got %d", name, want, len(args)))
	}
	return nil
}

func asInt(v value.Value, span diag.Span, fn string) (*num.Int, error) {
	iv, ok := v.(value.IntVal)
	if !ok {
		return nil, runtimeErr("E_TYPE_MISMATCH", span, fmt.Sprintf("%s() expects Int, got %s", fn, v.Kind()))
	}
	return iv.V, nil
}

func asVarName(v value.Value, span diag.Span, fn string) (string, error) {
	switch x := v.(type) {
	case value.StringVal:
		return x.V, nil
	case value.SymVal:
		if name, ok := sym.AsVar(x.Expr); ok {
			return name, nil
		}
		return "", runtimeErr("E_TYPE_MISMATCH", span, fmt.Sprintf("%s() variable must be a single Sym var", fn))
	default:
		return "", runtimeErr("E_TYPE_MISMATCH", span, fmt.Sprintf("%s() variable must be Sym or String, got %s", fn, v.Kind()))
	}
}

func asVarList(v value.Value, span diag.Span, fn string) ([]string, error) {
	lv, ok := v.(value.ListVal)
	if !ok {
		return nil, runtimeErr("E_TYPE_MISMATCH", span, fmt.Sprintf("%s() expects List[Sym]", fn))
	}
	out := make([]string, len(lv.Items))
	for i, it := range lv.Items {
		name, err := asVarName(it, span, fn)
		if err != nil {
			return nil, err
		}
		out[i] = name
	}
	return out, nil
}

func asVarListWithDims(v value.Value, fEnv, gEnv map[string]dim.Vec, span diag.Span, fn string) ([]string, []dim.Vec, bool, error) {
	lv, ok := v.(value.ListVal)
	if !ok {
		return nil, nil, false, runtimeErr("E_TYPE_MISMATCH", span, fmt.Sprintf("%s() expects List[Sym]", fn))
	}
	names := make([]string, len(lv.Items))
	dims := make([]dim.Vec, len(lv.Items))
	hasDim := false
	for i, it := range lv.Items {
		var d dim.Vec
		if q, ok := it.(value.QtyVal); ok {
			d = q.Dim
			if !d.IsDimensionless() {
				hasDim = true
			}
			it = q.Mag
		}
		name, err := asVarName(it, span, fn)
		if err != nil {
			return nil, nil, false, err
		}
		if d.IsDimensionless() {
			if sv, ok := it.(value.SymVal); ok && sv.DimEnv != nil {
				if dv, found := sv.DimEnv[name]; found && !dv.IsDimensionless() {
					d = dv
					hasDim = true
				}
			}
			if d.IsDimensionless() && fEnv != nil {
				if dv, found := fEnv[name]; found && !dv.IsDimensionless() {
					d = dv
					hasDim = true
				}
			}
			if d.IsDimensionless() && gEnv != nil {
				if dv, found := gEnv[name]; found && !dv.IsDimensionless() {
					d = dv
					hasDim = true
				}
			}
		}
		names[i] = name
		dims[i] = d
	}
	return names, dims, hasDim, nil
}

func asSymList(v value.Value, span diag.Span, fn string) ([]sym.Expr, error) {
	lv, ok := v.(value.ListVal)
	if !ok {
		return nil, runtimeErr("E_TYPE_MISMATCH", span, fmt.Sprintf("%s() expects List[Sym]", fn))
	}
	out := make([]sym.Expr, len(lv.Items))
	for i, it := range lv.Items {
		s, ok := toSymExpr(it)
		if !ok {
			return nil, runtimeErr("E_TYPE_MISMATCH", span, fmt.Sprintf("%s() list element must be Sym", fn))
		}
		out[i] = s
	}
	return out, nil
}

func evalAbs(v value.Value, span diag.Span) (value.Value, error) {
	switch x := v.(type) {
	case value.IntVal:
		return value.Int(x.V.Abs()), nil
	case value.RatVal:
		return value.Rat(x.V.Abs()), nil
	case value.FloatVal:
		return value.Float(math.Abs(x.V)), nil
	case value.IntervalVal:
		return value.Interval(x.V.Abs()), nil
	case value.QtyVal:
		m, err := evalAbs(x.Mag, span)
		if err != nil {
			return nil, err
		}
		return value.Qty(m, x.Dim, x.Unit), nil
	case value.SymVal:
		return value.SymVal{Expr: sym.Call("abs", x.Expr), DimEnv: x.DimEnv}, nil
	default:
		return nil, runtimeErr("E_TYPE_MISMATCH", span, fmt.Sprintf("abs() not supported for %s", v.Kind()))
	}
}

func evalTranscendental(name string, v value.Value, span diag.Span) (value.Value, error) {
	if q, ok := v.(value.QtyVal); ok {
		if !q.Dim.IsDimensionless() {
			return nil, runtimeErr("E_DIM_NOT_DIMENSIONLESS", span, fmt.Sprintf("%s() requires dimensionless argument, got dimension %s", name, q.Dim))
		}
		return evalTranscendental(name, q.Mag, span)
	}
	switch x := v.(type) {
	case value.FloatVal:
		switch name {
		case "sin":
			return value.Float(math.Sin(x.V)), nil
		case "cos":
			return value.Float(math.Cos(x.V)), nil
		case "tan":
			return value.Float(math.Tan(x.V)), nil
		case "asin":
			if x.V < -1 || x.V > 1 || math.IsNaN(x.V) {
				return nil, runtimeErr("E_RUNTIME_DOMAIN", span, "asin() requires argument in [-1, 1]")
			}
			return value.Float(math.Asin(x.V)), nil
		case "acos":
			if x.V < -1 || x.V > 1 || math.IsNaN(x.V) {
				return nil, runtimeErr("E_RUNTIME_DOMAIN", span, "acos() requires argument in [-1, 1]")
			}
			return value.Float(math.Acos(x.V)), nil
		case "atan":
			return value.Float(math.Atan(x.V)), nil
		case "sinh":
			return value.Float(math.Sinh(x.V)), nil
		case "cosh":
			return value.Float(math.Cosh(x.V)), nil
		case "tanh":
			return value.Float(math.Tanh(x.V)), nil
		case "exp":
			return value.Float(math.Exp(x.V)), nil
		case "ln", "log":
			if x.V <= 0 || math.IsNaN(x.V) {
				return nil, runtimeErr("E_RUNTIME_DOMAIN", span, fmt.Sprintf("%s() requires positive argument", name))
			}
			return value.Float(math.Log(x.V)), nil
		case "log2":
			if x.V <= 0 || math.IsNaN(x.V) {
				return nil, runtimeErr("E_RUNTIME_DOMAIN", span, "log2() requires positive argument")
			}
			return value.Float(math.Log2(x.V)), nil
		case "log10":
			if x.V <= 0 || math.IsNaN(x.V) {
				return nil, runtimeErr("E_RUNTIME_DOMAIN", span, "log10() requires positive argument")
			}
			return value.Float(math.Log10(x.V)), nil
		}
	case value.IntervalVal:
		var out *num.Interval
		var err error
		switch name {
		case "sin":
			out, err = num.IVSin(x.V)
		case "cos":
			out, err = num.IVCos(x.V)
		case "tan":
			out, err = num.IVTan(x.V)
		case "asin":
			out, err = ivAsin(x.V)
		case "acos":
			out, err = ivAcos(x.V)
		case "atan":
			out, err = ivAtan(x.V)
		case "sinh":
			out, err = ivSinh(x.V)
		case "cosh":
			out, err = ivCosh(x.V)
		case "tanh":
			out, err = ivTanh(x.V)
		case "exp":
			out, err = num.IVExp(x.V)
		case "ln", "log":
			out, err = num.IVLn(x.V)
		case "log2":
			out, err = ivLog2(x.V)
		case "log10":
			out, err = ivLog10(x.V)
		}
		if err != nil {
			return nil, runtimeErr("E_RUNTIME_DOMAIN", span, err.Error())
		}
		return value.Interval(out), nil
	case value.IntVal:
		return evalTranscendental(name, value.Interval(num.NewIntervalFromInt(x.V, 128)), span)
	case value.RatVal:
		return evalTranscendental(name, value.Interval(num.NewIntervalFromRat(x.V, 128)), span)
	case value.SymVal:
		return value.SymVal{Expr: sym.Call(name, x.Expr), DimEnv: x.DimEnv}, nil
	case value.TapeVarVal:
		return evalTapeVarTranscendental(name, x, span)
	}
	return nil, runtimeErr("E_TYPE_MISMATCH", span, fmt.Sprintf("%s() not supported for %s", name, v.Kind()))
}

func evalAtan2(yVal, xVal value.Value, span diag.Span) (value.Value, error) {
	yDim, xDim := dim.Dimensionless(), dim.Dimensionless()
	yMag, xMag := yVal, xVal
	if q, ok := yVal.(value.QtyVal); ok {
		yDim = q.Dim
		yMag = q.Mag
	}
	if q, ok := xVal.(value.QtyVal); ok {
		xDim = q.Dim
		xMag = q.Mag
	}
	if !yDim.Equal(xDim) {
		return nil, dimMismatchErr(span, yDim, xDim, fmt.Sprintf("atan2() requires equal dimensions, got %s and %s", yDim, xDim))
	}

	// Symbolic promotion
	if sy, ok := yMag.(value.SymVal); ok {
		sx, ok2 := toSymExpr(xMag)
		if !ok2 {
			return nil, runtimeErr("E_TYPE_MISMATCH", span, fmt.Sprintf("atan2() not supported for (Sym, %s)", xMag.Kind()))
		}
		var xEnv map[string]dim.Vec
		if sxv, ok := xMag.(value.SymVal); ok {
			xEnv = sxv.DimEnv
		}
		return value.SymVal{Expr: sym.Call("atan2", sy.Expr, sx), DimEnv: mergeDimEnvs(sy.DimEnv, xEnv)}, nil
	}
	if sx, ok := xMag.(value.SymVal); ok {
		sy, ok2 := toSymExpr(yMag)
		if !ok2 {
			return nil, runtimeErr("E_TYPE_MISMATCH", span, fmt.Sprintf("atan2() not supported for (%s, Sym)", yMag.Kind()))
		}
		return value.SymVal{Expr: sym.Call("atan2", sy, sx.Expr), DimEnv: sx.DimEnv}, nil
	}

	// Float path (never silently mix Float with Int/Rat/Interval)
	if yf, yIsF := yMag.(value.FloatVal); yIsF {
		xf, xIsF := xMag.(value.FloatVal)
		if !xIsF {
			return nil, runtimeErr("E_PROMO_UNCERTIFIED", span, fmt.Sprintf("cannot mix Float and %s in atan2(); convert explicitly", xMag.Kind()))
		}
		return value.Float(math.Atan2(yf.V, xf.V)), nil
	}
	if _, xIsF := xMag.(value.FloatVal); xIsF {
		return nil, runtimeErr("E_PROMO_UNCERTIFIED", span, fmt.Sprintf("cannot mix %s and Float in atan2(); convert explicitly", yMag.Kind()))
	}

	// Exact/Interval path
	prec := uint(128)
	if yiv, ok := yMag.(value.IntervalVal); ok && yiv.V.Prec > prec {
		prec = yiv.V.Prec
	}
	if xiv, ok := xMag.(value.IntervalVal); ok && xiv.V.Prec > prec {
		prec = xiv.V.Prec
	}
	yiv, err := toIntervalExact(yMag, prec)
	if err != nil {
		return nil, runtimeErr("E_TYPE_MISMATCH", span, fmt.Sprintf("atan2() arg 1: %s", err.Error()))
	}
	xiv, err := toIntervalExact(xMag, prec)
	if err != nil {
		return nil, runtimeErr("E_TYPE_MISMATCH", span, fmt.Sprintf("atan2() arg 2: %s", err.Error()))
	}
	out, err := ivAtan2(yiv, xiv)
	if err != nil {
		return nil, runtimeErr("E_RUNTIME_DOMAIN", span, err.Error())
	}
	return value.Interval(out), nil
}

func ivZero(prec uint) *num.Interval {
	return num.NewIntervalFromInt(num.NewInt(0), prec)
}

func ivOne(prec uint) *num.Interval {
	return num.NewIntervalFromInt(num.NewInt(1), prec)
}

func ivTwo(prec uint) *num.Interval {
	return num.NewIntervalFromInt(num.NewInt(2), prec)
}

func ivAtanPoint(x *big.Float, prec uint) (*num.Interval, error) {
	if prec < 53 {
		prec = 128
	}
	wp := prec + 32
	if x.IsInf() {
		piHalf, err := num.IVConstPi(wp).Div(ivTwo(wp))
		if err != nil {
			return nil, err
		}
		if x.Sign() < 0 {
			piHalf = piHalf.Neg()
		}
		return num.NewInterval(piHalf.Lo, piHalf.Hi, prec)
	}
	if x.Sign() == 0 {
		return ivZero(prec), nil
	}
	neg := x.Sign() < 0
	ax := new(big.Float).SetPrec(wp).Abs(x)
	u, err := num.NewInterval(ax, ax, wp)
	if err != nil {
		return nil, err
	}
	one := ivOne(wp)
	invert := false
	if u.Lo.Cmp(big.NewFloat(1)) > 0 {
		u, err = one.Div(u)
		if err != nil {
			return nil, err
		}
		invert = true
	}
	// Half-angle reduction: atan(u) = 2 * atan(u / (1 + sqrt(1 + u^2)))
	thresh := big.NewFloat(0.125)
	halvings := 0
	for u.Hi.Cmp(thresh) > 0 && halvings < 128 {
		sq, err := one.Add(u.Mul(u)).Sqrt()
		if err != nil {
			return nil, err
		}
		u, err = u.Div(one.Add(sq))
		if err != nil {
			return nil, err
		}
		halvings++
	}
	// Alternating Taylor series on |u| <= 1/8 with rigorous remainder bound.
	u2 := u.Mul(u)
	pow := u
	sum := ivZero(wp)
	eps := new(big.Float).SetPrec(wp).SetMantExp(big.NewFloat(1), -int(prec+16))
	converged := false
	for k := 0; k < 2000; k++ {
		term, err := pow.Div(num.NewIntervalFromInt(num.NewInt(int64(2*k+1)), wp))
		if err != nil {
			return nil, err
		}
		if k%2 == 0 {
			sum = sum.Add(term)
		} else {
			sum = sum.Sub(term)
		}
		pow = pow.Mul(u2)
		nextTerm, err := pow.Div(num.NewIntervalFromInt(num.NewInt(int64(2*k+3)), wp))
		if err != nil {
			return nil, err
		}
		if nextTerm.Hi.Cmp(eps) <= 0 || k == 1999 {
			if k == 1999 && nextTerm.Hi.Cmp(eps) > 0 {
				return nil, fmt.Errorf("atan() series did not converge at prec=%d", prec)
			}
			lo := new(big.Float).SetPrec(wp).SetMode(big.ToNegativeInf).Sub(sum.Lo, nextTerm.Hi)
			hi := new(big.Float).SetPrec(wp).SetMode(big.ToPositiveInf).Add(sum.Hi, nextTerm.Hi)
			sum, err = num.NewInterval(lo, hi, wp)
			if err != nil {
				return nil, err
			}
			converged = true
			break
		}
	}
	if !converged {
		return nil, fmt.Errorf("atan() series did not converge at prec=%d", prec)
	}
	if halvings > 0 {
		scale := new(big.Int).Lsh(big.NewInt(1), uint(halvings))
		sum = sum.Mul(num.NewIntervalFromInt(num.NewIntFromBig(scale), wp))
	}
	if invert {
		piHalf, err := num.IVConstPi(wp).Div(ivTwo(wp))
		if err != nil {
			return nil, err
		}
		sum = piHalf.Sub(sum)
	}
	if neg {
		sum = sum.Neg()
	}
	return num.NewInterval(sum.Lo, sum.Hi, prec)
}

func ivAtan(x *num.Interval) (*num.Interval, error) {
	lo, err := ivAtanPoint(x.Lo, x.Prec)
	if err != nil {
		return nil, err
	}
	hi, err := ivAtanPoint(x.Hi, x.Prec)
	if err != nil {
		return nil, err
	}
	return num.NewInterval(lo.Lo, hi.Hi, x.Prec)
}

func ivAsinPoint(p *big.Float, prec uint) (*num.Interval, error) {
	wp := prec + 32
	one := big.NewFloat(1)
	negOne := big.NewFloat(-1)
	if p.Cmp(negOne) < 0 || p.Cmp(one) > 0 {
		return nil, fmt.Errorf("asin() requires argument in [-1, 1]")
	}
	piHalf, err := num.IVConstPi(wp).Div(ivTwo(wp))
	if err != nil {
		return nil, err
	}
	if p.Cmp(one) == 0 {
		return num.NewInterval(piHalf.Lo, piHalf.Hi, prec)
	}
	if p.Cmp(negOne) == 0 {
		n := piHalf.Neg()
		return num.NewInterval(n.Lo, n.Hi, prec)
	}
	if p.Sign() == 0 {
		return ivZero(prec), nil
	}
	piv, err := num.NewInterval(p, p, wp)
	if err != nil {
		return nil, err
	}
	rad := ivOne(wp).Sub(piv.Mul(piv))
	if rad.Lo.Sign() <= 0 {
		sqHi, err := num.NewInterval(rad.Hi, rad.Hi, wp)
		if err != nil {
			return nil, err
		}
		rt, err := sqHi.Sqrt()
		if err != nil {
			return nil, err
		}
		ratio, err := piv.Div(rt)
		if err != nil {
			return nil, err
		}
		at, err := ivAtan(ratio)
		if err != nil {
			return nil, err
		}
		if p.Sign() > 0 {
			return num.NewInterval(at.Lo, piHalf.Hi, prec)
		}
		return num.NewInterval(new(big.Float).SetPrec(wp).Neg(piHalf.Hi), at.Hi, prec)
	}
	sq, err := rad.Sqrt()
	if err != nil {
		return nil, err
	}
	ratio, err := piv.Div(sq)
	if err != nil {
		return nil, err
	}
	res, err := ivAtan(ratio)
	if err != nil {
		return nil, err
	}
	return num.NewInterval(res.Lo, res.Hi, prec)
}

func ivAsin(x *num.Interval) (*num.Interval, error) {
	lo, err := ivAsinPoint(x.Lo, x.Prec)
	if err != nil {
		return nil, err
	}
	hi, err := ivAsinPoint(x.Hi, x.Prec)
	if err != nil {
		return nil, err
	}
	return num.NewInterval(lo.Lo, hi.Hi, x.Prec)
}

func ivAcos(x *num.Interval) (*num.Interval, error) {
	s, err := ivAsin(x)
	if err != nil {
		return nil, err
	}
	wp := x.Prec + 32
	piHalf, err := num.IVConstPi(wp).Div(ivTwo(wp))
	if err != nil {
		return nil, err
	}
	res := piHalf.Sub(s)
	lo := res.Lo
	if lo.Sign() < 0 {
		lo = big.NewFloat(0)
	}
	pi := num.IVConstPi(wp)
	hi := res.Hi
	if hi.Cmp(pi.Hi) > 0 {
		hi = pi.Hi
	}
	return num.NewInterval(lo, hi, x.Prec)
}

func ivAtan2(y, x *num.Interval) (*num.Interval, error) {
	prec := y.Prec
	if x.Prec > prec {
		prec = x.Prec
	}
	wp := prec + 32
	pi := num.IVConstPi(wp)
	piHalf, err := pi.Div(ivTwo(wp))
	if err != nil {
		return nil, err
	}
	if x.Lo.Sign() > 0 {
		r, err := y.Div(x)
		if err != nil {
			return nil, err
		}
		res, err := ivAtan(r)
		if err != nil {
			return nil, err
		}
		return num.NewInterval(res.Lo, res.Hi, prec)
	}
	if x.Hi.Sign() < 0 {
		if y.Lo.Sign() >= 0 {
			r, err := y.Div(x)
			if err != nil {
				return nil, err
			}
			at, err := ivAtan(r)
			if err != nil {
				return nil, err
			}
			res := at.Add(pi)
			return num.NewInterval(res.Lo, res.Hi, prec)
		}
		if y.Hi.Sign() < 0 {
			r, err := y.Div(x)
			if err != nil {
				return nil, err
			}
			at, err := ivAtan(r)
			if err != nil {
				return nil, err
			}
			res := at.Sub(pi)
			return num.NewInterval(res.Lo, res.Hi, prec)
		}
		// Straddles negative real axis branch cut.
		return num.NewInterval(new(big.Float).SetPrec(wp).Neg(pi.Hi), pi.Hi, prec)
	}
	if x.Lo.Sign() == 0 && x.Hi.Sign() == 0 {
		if y.Lo.Sign() > 0 {
			return num.NewInterval(piHalf.Lo, piHalf.Hi, prec)
		}
		if y.Hi.Sign() < 0 {
			n := piHalf.Neg()
			return num.NewInterval(n.Lo, n.Hi, prec)
		}
		if y.Lo.Sign() == 0 && y.Hi.Sign() == 0 {
			return nil, fmt.Errorf("atan2(0, 0) is undefined")
		}
		return num.NewInterval(new(big.Float).SetPrec(wp).Neg(piHalf.Hi), piHalf.Hi, prec)
	}
	// x contains 0 in interior.
	if y.Lo.Sign() > 0 {
		lo := big.NewFloat(0)
		hi := pi.Hi
		if x.Hi.Sign() > 0 {
			r, err := num.NewInterval(y.Lo, y.Lo, wp)
			if err == nil {
				xd, err := num.NewInterval(x.Hi, x.Hi, wp)
				if err == nil {
					q, err := r.Div(xd)
					if err == nil {
						if at, err := ivAtan(q); err == nil {
							lo = at.Lo
						}
					}
				}
			}
		}
		if x.Lo.Sign() < 0 {
			r, err := num.NewInterval(y.Lo, y.Lo, wp)
			if err == nil {
				xd, err := num.NewInterval(x.Lo, x.Lo, wp)
				if err == nil {
					q, err := r.Div(xd)
					if err == nil {
						if at, err := ivAtan(q); err == nil {
							hi = at.Add(pi).Hi
						}
					}
				}
			}
		}
		return num.NewInterval(lo, hi, prec)
	}
	if y.Hi.Sign() < 0 {
		lo := new(big.Float).SetPrec(wp).Neg(pi.Hi)
		hi := big.NewFloat(0)
		if x.Lo.Sign() < 0 {
			r, err := num.NewInterval(y.Hi, y.Hi, wp)
			if err == nil {
				xd, err := num.NewInterval(x.Lo, x.Lo, wp)
				if err == nil {
					q, err := r.Div(xd)
					if err == nil {
						if at, err := ivAtan(q); err == nil {
							lo = at.Sub(pi).Lo
						}
					}
				}
			}
		}
		if x.Hi.Sign() > 0 {
			r, err := num.NewInterval(y.Hi, y.Hi, wp)
			if err == nil {
				xd, err := num.NewInterval(x.Hi, x.Hi, wp)
				if err == nil {
					q, err := r.Div(xd)
					if err == nil {
						if at, err := ivAtan(q); err == nil {
							hi = at.Hi
						}
					}
				}
			}
		}
		return num.NewInterval(lo, hi, prec)
	}
	return num.NewInterval(new(big.Float).SetPrec(wp).Neg(pi.Hi), pi.Hi, prec)
}

func ivSinhPoint(p *big.Float, prec uint) (*num.Interval, error) {
	wp := prec + 32
	piv, err := num.NewInterval(p, p, wp)
	if err != nil {
		return nil, err
	}
	ep, err := num.IVExp(piv)
	if err != nil {
		return nil, err
	}
	em, err := num.IVExp(piv.Neg())
	if err != nil {
		return nil, err
	}
	res, err := ep.Sub(em).Div(ivTwo(wp))
	if err != nil {
		return nil, err
	}
	return num.NewInterval(res.Lo, res.Hi, prec)
}

func ivSinh(x *num.Interval) (*num.Interval, error) {
	lo, err := ivSinhPoint(x.Lo, x.Prec)
	if err != nil {
		return nil, err
	}
	hi, err := ivSinhPoint(x.Hi, x.Prec)
	if err != nil {
		return nil, err
	}
	return num.NewInterval(lo.Lo, hi.Hi, x.Prec)
}

func ivCoshPoint(p *big.Float, prec uint) (*num.Interval, error) {
	wp := prec + 32
	piv, err := num.NewInterval(p, p, wp)
	if err != nil {
		return nil, err
	}
	ep, err := num.IVExp(piv)
	if err != nil {
		return nil, err
	}
	em, err := num.IVExp(piv.Neg())
	if err != nil {
		return nil, err
	}
	res, err := ep.Add(em).Div(ivTwo(wp))
	if err != nil {
		return nil, err
	}
	return num.NewInterval(res.Lo, res.Hi, prec)
}

func ivCosh(x *num.Interval) (*num.Interval, error) {
	if x.Lo.Sign() >= 0 {
		lo, err := ivCoshPoint(x.Lo, x.Prec)
		if err != nil {
			return nil, err
		}
		hi, err := ivCoshPoint(x.Hi, x.Prec)
		if err != nil {
			return nil, err
		}
		return num.NewInterval(lo.Lo, hi.Hi, x.Prec)
	}
	if x.Hi.Sign() <= 0 {
		lo, err := ivCoshPoint(x.Hi, x.Prec)
		if err != nil {
			return nil, err
		}
		hi, err := ivCoshPoint(x.Lo, x.Prec)
		if err != nil {
			return nil, err
		}
		return num.NewInterval(lo.Lo, hi.Hi, x.Prec)
	}
	hiL, err := ivCoshPoint(x.Lo, x.Prec)
	if err != nil {
		return nil, err
	}
	hiR, err := ivCoshPoint(x.Hi, x.Prec)
	if err != nil {
		return nil, err
	}
	hi := hiL.Hi
	if hiR.Hi.Cmp(hi) > 0 {
		hi = hiR.Hi
	}
	return num.NewInterval(big.NewFloat(1), hi, x.Prec)
}

func ivTanhPoint(p *big.Float, prec uint) (*num.Interval, error) {
	wp := prec + 32
	if p.Sign() == 0 {
		return ivZero(prec), nil
	}
	piv, err := num.NewInterval(p, p, wp)
	if err != nil {
		return nil, err
	}
	twoP := piv.Mul(ivTwo(wp))
	one := ivOne(wp)
	if p.Sign() > 0 {
		e, err := num.IVExp(twoP.Neg())
		if err != nil {
			return num.NewInterval(big.NewFloat(0), big.NewFloat(1), prec)
		}
		res, err := one.Sub(e).Div(one.Add(e))
		if err != nil {
			return nil, err
		}
		return num.NewInterval(res.Lo, res.Hi, prec)
	}
	e, err := num.IVExp(twoP)
	if err != nil {
		return num.NewInterval(big.NewFloat(-1), big.NewFloat(0), prec)
	}
	res, err := e.Sub(one).Div(e.Add(one))
	if err != nil {
		return nil, err
	}
	return num.NewInterval(res.Lo, res.Hi, prec)
}

func ivTanh(x *num.Interval) (*num.Interval, error) {
	lo, err := ivTanhPoint(x.Lo, x.Prec)
	if err != nil {
		return nil, err
	}
	hi, err := ivTanhPoint(x.Hi, x.Prec)
	if err != nil {
		return nil, err
	}
	return num.NewInterval(lo.Lo, hi.Hi, x.Prec)
}

func ivLog2(x *num.Interval) (*num.Interval, error) {
	lnX, err := num.IVLn(x)
	if err != nil {
		return nil, err
	}
	return lnX.Div(num.IVLn2(x.Prec))
}

func ivLog10(x *num.Interval) (*num.Interval, error) {
	lnX, err := num.IVLn(x)
	if err != nil {
		return nil, err
	}
	ln10, err := num.IVLn(num.NewIntervalFromInt(num.NewInt(10), x.Prec))
	if err != nil {
		return nil, err
	}
	return lnX.Div(ln10)
}

func makePrimeObligation(id string, span diag.Span, n *num.Int, status kernel.Status, ps num.PrimeStatus, pc num.PrimeCert) kernel.Obligation {
	ev := kernel.PrimeCertEvidence{
		N:      n.String(),
		Kind:   pc.Kind,
		Status: string(ps),
	}
	if ps == num.Composite {
		ev.Kind = "composite"
		if factor := findNonTrivialFactor(n.ToBigInt()); factor != nil {
			ev.Cert = kernel.MustMarshalEvidence(kernel.CompositeCert{Factor: factor.String()})
		}
	} else if pc.Kind == "pratt" {
		raw, _ := json.Marshal(convertPrattCert(pc))
		ev.Cert = raw
	} else if ps == num.ProbabilisticPrime {
		ev.Kind = "bpsw"
		if status == kernel.StatusProved || status == kernel.StatusCertified {
			status = kernel.StatusUnknown
		}
	}
	obl, _ := kernel.NewObligation(id, span, status, kernel.RulePrimeCert, fmt.Sprintf("is_prime(%s) == %s", n.String(), ps), ev)
	return obl
}

func convertPrattCert(pc num.PrimeCert) kernel.PrattCert {
	out := kernel.PrattCert{
		N: pc.N,
		G: pc.Base,
	}
	for _, f := range pc.Factors {
		pf := kernel.PrattFactor{P: f.Prime}
		if f.Cert != nil && f.Cert.Kind == "pratt" {
			sub := convertPrattCert(*f.Cert)
			pf.Cert = &sub
		}
		out.Factors = append(out.Factors, pf)
	}
	return out
}

func findNonTrivialFactor(n *big.Int) *big.Int {
	if n.Cmp(big.NewInt(4)) < 0 {
		return nil
	}
	if new(big.Int).And(n, big.NewInt(1)).Sign() == 0 {
		return big.NewInt(2)
	}
	mod := new(big.Int)
	for d := int64(3); d <= 10_000; d += 2 {
		db := big.NewInt(d)
		if new(big.Int).Mul(db, db).Cmp(n) > 0 {
			break
		}
		if mod.Rem(n, db).Sign() == 0 {
			return db
		}
	}
	// Brent's Pollard Rho for larger composites (e.g. ~10^24 semiprimes)
	one := big.NewInt(1)
	for c := int64(1); c <= 32; c++ {
		cb := big.NewInt(c)
		y := big.NewInt(2)
		r := int64(1)
		q := big.NewInt(1)
		g := big.NewInt(1)
		var x, ys *big.Int
		const m = int64(128)
		step := func(v *big.Int) {
			v.Mul(v, v)
			v.Add(v, cb)
			v.Mod(v, n)
		}
		for g.Cmp(one) == 0 {
			x = new(big.Int).Set(y)
			for i := int64(0); i < r; i++ {
				step(y)
			}
			k := int64(0)
			for k < r && g.Cmp(one) == 0 {
				ys = new(big.Int).Set(y)
				lim := m
				if r-k < lim {
					lim = r - k
				}
				diff := new(big.Int)
				for i := int64(0); i < lim; i++ {
					step(y)
					diff.Sub(x, y)
					if diff.Sign() < 0 {
						diff.Neg(diff)
					}
					q.Mul(q, diff)
					q.Mod(q, n)
				}
				g.GCD(nil, nil, q, n)
				k += lim
			}
			r *= 2
		}
		if g.Cmp(n) == 0 {
			diff := new(big.Int)
			for {
				step(ys)
				diff.Sub(x, ys)
				if diff.Sign() < 0 {
					diff.Neg(diff)
				}
				g.GCD(nil, nil, diff, n)
				if g.Cmp(one) > 0 {
					break
				}
			}
		}
		if g.Cmp(one) > 0 && g.Cmp(n) < 0 {
			return g
		}
	}
	return nil
}

func (e *Evaluator) formatKernelDimVec(d dim.Vec) string {
	names := [dim.NumSI]string{"L", "M", "T", "I", "Theta", "N", "J"}
	var parts []string
	for i := 0; i < dim.NumSI; i++ {
		if d.SI[i] != nil && d.SI[i].Sign() != 0 {
			if d.SI[i].Cmp(big.NewRat(1, 1)) == 0 {
				parts = append(parts, names[i])
			} else {
				parts = append(parts, fmt.Sprintf("%s^%s", names[i], d.SI[i].RatString()))
			}
		}
	}
	for _, c := range d.Custom {
		if c.Exp == nil || c.Exp.Sign() == 0 {
			continue
		}
		name := fmt.Sprintf("D%d", c.ID)
		if e != nil && e.Dims != nil {
			if n, ok := e.Dims.CustomName(c.ID); ok && n != "" {
				name = n
			}
		}
		if c.Exp.Cmp(big.NewRat(1, 1)) == 0 {
			parts = append(parts, name)
		} else {
			parts = append(parts, fmt.Sprintf("%s^%s", name, c.Exp.RatString()))
		}
	}
	if len(parts) == 0 {
		return "1"
	}
	sort.Strings(parts)
	return strings.Join(parts, "*")
}
