package eval

import (
	"fmt"
	"math"
	"math/big"
	"sync/atomic"

	"noether/internal/diag"
	"noether/internal/dim"
	"noether/internal/kernel"
	"noether/internal/num"
	"noether/internal/plot"
	"noether/internal/revad"
	"noether/internal/tensor"
	"noether/internal/value"
)

var nextRevADTapeID atomic.Int64

func (e *Evaluator) installBuiltinsV2(reg func(string, value.BuiltinFunc)) {
	e.installParBuiltins(reg)
	e.installComplexBuiltins(reg)
	e.installTensorBuiltins(reg)
	e.installRevADBuiltins(reg)
	e.installGrobnerLinAlgBuiltins(reg)
	e.installSmtOdeBmcBuiltins(reg)
	e.installQuantumPdeBuiltins(reg)
	e.installModelBuiltins(reg)
	e.installPlotBuiltins(reg)
}

// ============================================================================
// 1. Complex Numbers & Certified Inverse-Trig / Hyperbolic (internal/num)
// ============================================================================

func (e *Evaluator) installComplexBuiltins(reg func(string, value.BuiltinFunc)) {
	reg("complex", func(ctx *value.CallContext, args []value.Value) (value.Value, error) {
		if err := requireArity("complex", args, 2, ctx.Span); err != nil {
			return nil, err
		}
		re, ok1 := toExactRat(args[0])
		im, ok2 := toExactRat(args[1])
		if !ok1 || !ok2 {
			return nil, runtimeErr("E_TYPE_MISMATCH", ctx.Span, "complex() expects exact Int or Rat arguments; use complex_f64() or complex_iv()")
		}
		return value.ComplexRat(num.NewComplexRat(re, im)), nil
	})
	reg("complex_iv", func(ctx *value.CallContext, args []value.Value) (value.Value, error) {
		if err := requireArity("complex_iv", args, 2, ctx.Span); err != nil {
			return nil, err
		}
		re, err := toIntervalExact(args[0], 128)
		if err != nil {
			return nil, runtimeErr("E_TYPE_MISMATCH", ctx.Span, fmt.Sprintf("complex_iv() arg 1: %v", err))
		}
		im, err := toIntervalExact(args[1], 128)
		if err != nil {
			return nil, runtimeErr("E_TYPE_MISMATCH", ctx.Span, fmt.Sprintf("complex_iv() arg 2: %v", err))
		}
		return value.ComplexIV(num.NewComplexIV(re, im)), nil
	})
	reg("complex_f64", func(ctx *value.CallContext, args []value.Value) (value.Value, error) {
		if err := requireArity("complex_f64", args, 2, ctx.Span); err != nil {
			return nil, err
		}
		re, err := asFloat64(args[0], ctx.Span, "complex_f64")
		if err != nil {
			return nil, err
		}
		im, err := asFloat64(args[1], ctx.Span, "complex_f64")
		if err != nil {
			return nil, err
		}
		return value.ComplexFloat64(re, im), nil
	})
	reg("c_re", func(ctx *value.CallContext, args []value.Value) (value.Value, error) {
		if err := requireArity("c_re", args, 1, ctx.Span); err != nil {
			return nil, err
		}
		c, err := asComplex(args[0], ctx.Span, "c_re")
		if err != nil {
			return nil, err
		}
		switch c.Mode {
		case value.ComplexModeRat:
			return value.Rat(c.Rat.Re), nil
		case value.ComplexModeIV:
			return value.Interval(c.IV.Re), nil
		default:
			return value.Float(c.Flt.Re), nil
		}
	})
	reg("c_im", func(ctx *value.CallContext, args []value.Value) (value.Value, error) {
		if err := requireArity("c_im", args, 1, ctx.Span); err != nil {
			return nil, err
		}
		c, err := asComplex(args[0], ctx.Span, "c_im")
		if err != nil {
			return nil, err
		}
		switch c.Mode {
		case value.ComplexModeRat:
			return value.Rat(c.Rat.Im), nil
		case value.ComplexModeIV:
			return value.Interval(c.IV.Im), nil
		default:
			return value.Float(c.Flt.Im), nil
		}
	})
	reg("c_conj", func(ctx *value.CallContext, args []value.Value) (value.Value, error) {
		if err := requireArity("c_conj", args, 1, ctx.Span); err != nil {
			return nil, err
		}
		c, err := asComplex(args[0], ctx.Span, "c_conj")
		if err != nil {
			return nil, err
		}
		switch c.Mode {
		case value.ComplexModeRat:
			return value.ComplexRat(c.Rat.Conj()), nil
		case value.ComplexModeIV:
			return value.ComplexIV(c.IV.Conj()), nil
		default:
			return value.ComplexFloat(c.Flt.Conj()), nil
		}
	})
	reg("c_abs2", func(ctx *value.CallContext, args []value.Value) (value.Value, error) {
		if err := requireArity("c_abs2", args, 1, ctx.Span); err != nil {
			return nil, err
		}
		c, err := asComplex(args[0], ctx.Span, "c_abs2")
		if err != nil {
			return nil, err
		}
		switch c.Mode {
		case value.ComplexModeRat:
			return value.Rat(c.Rat.Abs2()), nil
		case value.ComplexModeIV:
			return value.Interval(c.IV.Abs2()), nil
		default:
			return value.Float(c.Flt.Abs2()), nil
		}
	})
	reg("c_abs", func(ctx *value.CallContext, args []value.Value) (value.Value, error) {
		if err := requireArity("c_abs", args, 1, ctx.Span); err != nil {
			return nil, err
		}
		c, err := asComplex(args[0], ctx.Span, "c_abs")
		if err != nil {
			return nil, err
		}
		switch c.Mode {
		case value.ComplexModeRat:
			iv, err := num.NewIntervalFromRat(c.Rat.Abs2(), 128).Sqrt()
			if err != nil {
				return nil, runtimeErr("E_RUNTIME_DOMAIN", ctx.Span, err.Error())
			}
			return value.Interval(iv), nil
		case value.ComplexModeIV:
			iv, err := c.IV.Abs()
			if err != nil {
				return nil, runtimeErr("E_RUNTIME_DOMAIN", ctx.Span, err.Error())
			}
			return value.Interval(iv), nil
		default:
			return value.Float(c.Flt.Abs()), nil
		}
	})
	reg("c_arg", func(ctx *value.CallContext, args []value.Value) (value.Value, error) {
		if err := requireArity("c_arg", args, 1, ctx.Span); err != nil {
			return nil, err
		}
		c, err := asComplex(args[0], ctx.Span, "c_arg")
		if err != nil {
			return nil, err
		}
		switch c.Mode {
		case value.ComplexModeRat:
			iv, err := complexRatToIV(c.Rat, 128).Arg()
			if err != nil {
				return nil, runtimeErr("E_RUNTIME_DOMAIN", ctx.Span, err.Error())
			}
			return value.Interval(iv), nil
		case value.ComplexModeIV:
			iv, err := c.IV.Arg()
			if err != nil {
				return nil, runtimeErr("E_RUNTIME_DOMAIN", ctx.Span, err.Error())
			}
			return value.Interval(iv), nil
		default:
			return value.Float(c.Flt.Arg()), nil
		}
	})
	reg("c_exp", func(ctx *value.CallContext, args []value.Value) (value.Value, error) {
		if err := requireArity("c_exp", args, 1, ctx.Span); err != nil {
			return nil, err
		}
		c, err := asComplex(args[0], ctx.Span, "c_exp")
		if err != nil {
			return nil, err
		}
		switch c.Mode {
		case value.ComplexModeRat:
			out, err := complexRatToIV(c.Rat, 128).Exp()
			if err != nil {
				return nil, runtimeErr("E_RUNTIME_DOMAIN", ctx.Span, err.Error())
			}
			return value.ComplexIV(out), nil
		case value.ComplexModeIV:
			out, err := c.IV.Exp()
			if err != nil {
				return nil, runtimeErr("E_RUNTIME_DOMAIN", ctx.Span, err.Error())
			}
			return value.ComplexIV(out), nil
		default:
			return value.ComplexFloat(c.Flt.Exp()), nil
		}
	})
	reg("c_sqrt", func(ctx *value.CallContext, args []value.Value) (value.Value, error) {
		if err := requireArity("c_sqrt", args, 1, ctx.Span); err != nil {
			return nil, err
		}
		c, err := asComplex(args[0], ctx.Span, "c_sqrt")
		if err != nil {
			return nil, err
		}
		switch c.Mode {
		case value.ComplexModeRat:
			out, err := complexRatToIV(c.Rat, 128).Sqrt()
			if err != nil {
				return nil, runtimeErr("E_RUNTIME_DOMAIN", ctx.Span, err.Error())
			}
			return value.ComplexIV(out), nil
		case value.ComplexModeIV:
			out, err := c.IV.Sqrt()
			if err != nil {
				return nil, runtimeErr("E_RUNTIME_DOMAIN", ctx.Span, err.Error())
			}
			return value.ComplexIV(out), nil
		default:
			return value.ComplexFloat(c.Flt.Sqrt()), nil
		}
	})
	reg("iv_atan", func(ctx *value.CallContext, args []value.Value) (value.Value, error) {
		if err := requireArity("iv_atan", args, 1, ctx.Span); err != nil {
			return nil, err
		}
		iv, err := toIntervalExact(args[0], 128)
		if err != nil {
			return nil, runtimeErr("E_TYPE_MISMATCH", ctx.Span, err.Error())
		}
		out, err := num.IVAtan(iv)
		if err != nil {
			return nil, runtimeErr("E_RUNTIME_DOMAIN", ctx.Span, err.Error())
		}
		return value.Interval(out), nil
	})
	reg("iv_atan2", func(ctx *value.CallContext, args []value.Value) (value.Value, error) {
		if err := requireArity("iv_atan2", args, 2, ctx.Span); err != nil {
			return nil, err
		}
		y, err := toIntervalExact(args[0], 128)
		if err != nil {
			return nil, runtimeErr("E_TYPE_MISMATCH", ctx.Span, err.Error())
		}
		x, err := toIntervalExact(args[1], 128)
		if err != nil {
			return nil, runtimeErr("E_TYPE_MISMATCH", ctx.Span, err.Error())
		}
		out, err := num.IVAtan2(y, x)
		if err != nil {
			return nil, runtimeErr("E_RUNTIME_DOMAIN", ctx.Span, err.Error())
		}
		return value.Interval(out), nil
	})
	reg("iv_tanh", func(ctx *value.CallContext, args []value.Value) (value.Value, error) {
		if err := requireArity("iv_tanh", args, 1, ctx.Span); err != nil {
			return nil, err
		}
		iv, err := toIntervalExact(args[0], 128)
		if err != nil {
			return nil, runtimeErr("E_TYPE_MISMATCH", ctx.Span, err.Error())
		}
		out, err := num.IVTanh(iv)
		if err != nil {
			return nil, runtimeErr("E_RUNTIME_DOMAIN", ctx.Span, err.Error())
		}
		return value.Interval(out), nil
	})
}

// ============================================================================
// 2. Dimension-Aware Tensors & Radix-2 FFT (internal/tensor)
// ============================================================================

func chargeTensorAlloc(m *value.Meter, opts Options, shape []int, span diag.Span) error {
	var maxAlloc int64
	if m != nil && m.MaxAllocBytes > 0 {
		maxAlloc = m.MaxAllocBytes
	} else if opts.MaxAllocBytes > 0 {
		maxAlloc = opts.MaxAllocBytes
	} else if opts.Sandbox || (m != nil && m.Sandbox) {
		maxAlloc = DefaultSandboxMaxAllocBytes
	}
	elems := int64(1)
	if len(shape) == 0 {
		elems = 1
	} else {
		for _, d := range shape {
			if d < 0 {
				return nil // let tensor constructor report domain error
			}
			if d == 0 {
				return nil
			}
			if int64(d) > math.MaxInt64/elems {
				if maxAlloc > 0 {
					return runtimeErr("E_OOM", span, fmt.Sprintf("tensor allocation budget exceeded (shape overflow > limit %d bytes)", maxAlloc))
				}
				return nil
			}
			elems *= int64(d)
		}
	}
	if elems > math.MaxInt64/8 {
		if maxAlloc > 0 {
			return runtimeErr("E_OOM", span, fmt.Sprintf("tensor allocation budget exceeded (size overflow > limit %d bytes)", maxAlloc))
		}
		return nil
	}
	bytes := elems * 8
	if m != nil {
		if m.MaxAllocBytes <= 0 && maxAlloc > 0 {
			// Enforce fallback cap without mutating caller's Meter limit.
			if bytes > math.MaxInt64-m.AllocBytes || m.AllocBytes+bytes > maxAlloc {
				return runtimeErr("E_OOM", span, fmt.Sprintf("allocation budget exceeded (%d bytes > limit %d bytes)", bytes, maxAlloc))
			}
			return m.AddAlloc(bytes, span)
		}
		return m.AddAlloc(bytes, span)
	}
	if maxAlloc > 0 && bytes > maxAlloc {
		return runtimeErr("E_OOM", span, fmt.Sprintf("allocation budget exceeded (%d bytes > limit %d bytes)", bytes, maxAlloc))
	}
	return nil
}

func (e *Evaluator) meterForCall(ctx *value.CallContext) *value.Meter {
	if ctx != nil && ctx.Meter != nil {
		return ctx.Meter
	}
	return e.Meter
}

func (e *Evaluator) isSandboxCall(ctx *value.CallContext) bool {
	if e.Opts.Sandbox {
		return true
	}
	if e.Meter != nil && e.Meter.Sandbox {
		return true
	}
	return ctx != nil && ctx.Meter != nil && ctx.Meter.Sandbox
}

func (e *Evaluator) installTensorBuiltins(reg func(string, value.BuiltinFunc)) {
	reg("tensor", func(ctx *value.CallContext, args []value.Value) (value.Value, error) {
		if len(args) < 1 || len(args) > 2 {
			return nil, runtimeErr("E_ARITY", ctx.Span, "tensor() expects 1 or 2 arguments: (data[, shape])")
		}
		if len(args) == 2 {
			shape, err := asIntSlice(args[1], ctx.Span, "tensor")
			if err != nil {
				return nil, err
			}
			if err := chargeTensorAlloc(e.meterForCall(ctx), e.Opts, shape, ctx.Span); err != nil {
				return nil, err
			}
			data, err := asFloatSlice(args[0], ctx.Span, "tensor")
			if err != nil {
				return nil, err
			}
			t, err := tensor.New(shape, data)
			if err != nil {
				return nil, attachSpan(err, ctx.Span)
			}
			return value.Tensor(t), nil
		}
		// Infer shape from nested list (or 1D list).
		shape, data, err := inferNestedFloatList(args[0], ctx.Span)
		if err != nil {
			return nil, err
		}
		if err := chargeTensorAlloc(e.meterForCall(ctx), e.Opts, shape, ctx.Span); err != nil {
			return nil, err
		}
		t, err := tensor.New(shape, data)
		if err != nil {
			return nil, attachSpan(err, ctx.Span)
		}
		return value.Tensor(t), nil
	})
	reg("zeros", func(ctx *value.CallContext, args []value.Value) (value.Value, error) {
		if err := requireArity("zeros", args, 1, ctx.Span); err != nil {
			return nil, err
		}
		shape, err := asIntSlice(args[0], ctx.Span, "zeros")
		if err != nil {
			return nil, err
		}
		if err := chargeTensorAlloc(e.meterForCall(ctx), e.Opts, shape, ctx.Span); err != nil {
			return nil, err
		}
		t, err := tensor.Zeros(shape)
		if err != nil {
			return nil, attachSpan(err, ctx.Span)
		}
		return value.Tensor(t), nil
	})
	reg("ones", func(ctx *value.CallContext, args []value.Value) (value.Value, error) {
		if err := requireArity("ones", args, 1, ctx.Span); err != nil {
			return nil, err
		}
		shape, err := asIntSlice(args[0], ctx.Span, "ones")
		if err != nil {
			return nil, err
		}
		if err := chargeTensorAlloc(e.meterForCall(ctx), e.Opts, shape, ctx.Span); err != nil {
			return nil, err
		}
		t, err := tensor.Ones(shape)
		if err != nil {
			return nil, attachSpan(err, ctx.Span)
		}
		return value.Tensor(t), nil
	})
	reg("eye", func(ctx *value.CallContext, args []value.Value) (value.Value, error) {
		if err := requireArity("eye", args, 1, ctx.Span); err != nil {
			return nil, err
		}
		ni, err := asInt(args[0], ctx.Span, "eye")
		if err != nil {
			return nil, err
		}
		n, err := ni.ToInt64()
		if err != nil || n < 0 {
			return nil, runtimeErr("E_RUNTIME_DOMAIN", ctx.Span, "eye() requires non-negative Int")
		}
		if n > math.MaxInt {
			return nil, runtimeErr("E_OOM", ctx.Span, "eye() dimension overflows platform int")
		}
		if err := chargeTensorAlloc(e.meterForCall(ctx), e.Opts, []int{int(n), int(n)}, ctx.Span); err != nil {
			return nil, err
		}
		t, err := tensor.Eye(int(n))
		if err != nil {
			return nil, attachSpan(err, ctx.Span)
		}
		return value.Tensor(t), nil
	})
	reg("reshape", func(ctx *value.CallContext, args []value.Value) (value.Value, error) {
		if err := requireArity("reshape", args, 2, ctx.Span); err != nil {
			return nil, err
		}
		t, err := asTensor(args[0], ctx.Span, "reshape")
		if err != nil {
			return nil, err
		}
		shape, err := asIntSlice(args[1], ctx.Span, "reshape")
		if err != nil {
			return nil, err
		}
		out, err := t.Reshape(shape...)
		if err != nil {
			return nil, attachSpan(err, ctx.Span)
		}
		return value.Tensor(out), nil
	})
	reg("transpose", func(ctx *value.CallContext, args []value.Value) (value.Value, error) {
		if len(args) < 1 || len(args) > 2 {
			return nil, runtimeErr("E_ARITY", ctx.Span, "transpose() expects 1 or 2 arguments: (t[, axes])")
		}
		t, err := asTensor(args[0], ctx.Span, "transpose")
		if err != nil {
			return nil, err
		}
		var axes []int
		if len(args) == 2 {
			axes, err = asIntSlice(args[1], ctx.Span, "transpose")
			if err != nil {
				return nil, err
			}
		}
		out, err := t.Transpose(axes...)
		if err != nil {
			return nil, attachSpan(err, ctx.Span)
		}
		return value.Tensor(out), nil
	})
	reg("matmul", func(ctx *value.CallContext, args []value.Value) (value.Value, error) {
		if err := requireArity("matmul", args, 2, ctx.Span); err != nil {
			return nil, err
		}
		a, err := asTensor(args[0], ctx.Span, "matmul")
		if err != nil {
			return nil, err
		}
		b, err := asTensor(args[1], ctx.Span, "matmul")
		if err != nil {
			return nil, err
		}
		out, err := tensor.MatMul(a, b)
		if err != nil {
			return nil, attachSpan(err, ctx.Span)
		}
		return value.Tensor(out), nil
	})
	reg("dot", func(ctx *value.CallContext, args []value.Value) (value.Value, error) {
		if err := requireArity("dot", args, 2, ctx.Span); err != nil {
			return nil, err
		}
		a, err := asTensor(args[0], ctx.Span, "dot")
		if err != nil {
			return nil, err
		}
		b, err := asTensor(args[1], ctx.Span, "dot")
		if err != nil {
			return nil, err
		}
		val, d, err := tensor.Dot(a, b)
		if err != nil {
			return nil, attachSpan(err, ctx.Span)
		}
		if d.IsDimensionless() {
			return value.Float(val), nil
		}
		return value.Qty(value.Float(val), d, ""), nil
	})
	reg("einsum", func(ctx *value.CallContext, args []value.Value) (value.Value, error) {
		if len(args) < 2 {
			return nil, runtimeErr("E_ARITY", ctx.Span, "einsum() expects at least 2 arguments: (spec, ...tensors)")
		}
		spec, ok := args[0].(value.StringVal)
		if !ok {
			return nil, runtimeErr("E_TYPE_MISMATCH", ctx.Span, "einsum() arg 1 must be String")
		}
		ops := make([]*tensor.Tensor, len(args)-1)
		for i := 1; i < len(args); i++ {
			t, err := asTensor(args[i], ctx.Span, "einsum")
			if err != nil {
				return nil, err
			}
			ops[i-1] = t
		}
		out, err := tensor.Einsum(spec.V, ops...)
		if err != nil {
			return nil, attachSpan(err, ctx.Span)
		}
		return value.Tensor(out), nil
	})
	reg("t_norm", func(ctx *value.CallContext, args []value.Value) (value.Value, error) {
		if err := requireArity("t_norm", args, 1, ctx.Span); err != nil {
			return nil, err
		}
		t, err := asTensor(args[0], ctx.Span, "t_norm")
		if err != nil {
			return nil, err
		}
		v, err := t.Norm()
		if err != nil {
			return nil, attachSpan(err, ctx.Span)
		}
		return value.Float(v), nil
	})
	reg("t_sum", func(ctx *value.CallContext, args []value.Value) (value.Value, error) {
		if err := requireArity("t_sum", args, 1, ctx.Span); err != nil {
			return nil, err
		}
		t, err := asTensor(args[0], ctx.Span, "t_sum")
		if err != nil {
			return nil, err
		}
		v, err := t.Sum()
		if err != nil {
			return nil, attachSpan(err, ctx.Span)
		}
		return value.Float(v), nil
	})
	reg("t_mean", func(ctx *value.CallContext, args []value.Value) (value.Value, error) {
		if err := requireArity("t_mean", args, 1, ctx.Span); err != nil {
			return nil, err
		}
		t, err := asTensor(args[0], ctx.Span, "t_mean")
		if err != nil {
			return nil, err
		}
		v, err := t.Mean()
		if err != nil {
			return nil, attachSpan(err, ctx.Span)
		}
		return value.Float(v), nil
	})
	reg("fft1d", func(ctx *value.CallContext, args []value.Value) (value.Value, error) {
		if err := requireArity("fft1d", args, 1, ctx.Span); err != nil {
			return nil, err
		}
		in, err := asComplexFloatSlice(args[0], ctx.Span, "fft1d")
		if err != nil {
			return nil, err
		}
		out, err := tensor.FFT1D(in)
		if err != nil {
			return nil, attachSpan(err, ctx.Span)
		}
		return complexFloatSliceToList(out), nil
	})
	reg("ifft1d", func(ctx *value.CallContext, args []value.Value) (value.Value, error) {
		if err := requireArity("ifft1d", args, 1, ctx.Span); err != nil {
			return nil, err
		}
		in, err := asComplexFloatSlice(args[0], ctx.Span, "ifft1d")
		if err != nil {
			return nil, err
		}
		out, err := tensor.IFFT1D(in)
		if err != nil {
			return nil, attachSpan(err, ctx.Span)
		}
		return complexFloatSliceToList(out), nil
	})
	reg("fft2d", func(ctx *value.CallContext, args []value.Value) (value.Value, error) {
		if err := requireArity("fft2d", args, 3, ctx.Span); err != nil {
			return nil, err
		}
		in, err := asComplexFloatSlice(args[0], ctx.Span, "fft2d")
		if err != nil {
			return nil, err
		}
		rows, err := asInt64(args[1], ctx.Span, "fft2d")
		if err != nil {
			return nil, err
		}
		cols, err := asInt64(args[2], ctx.Span, "fft2d")
		if err != nil {
			return nil, err
		}
		out, err := tensor.FFT2D(in, int(rows), int(cols))
		if err != nil {
			return nil, attachSpan(err, ctx.Span)
		}
		return complexFloatSliceToList(out), nil
	})
	reg("ifft2d", func(ctx *value.CallContext, args []value.Value) (value.Value, error) {
		if err := requireArity("ifft2d", args, 3, ctx.Span); err != nil {
			return nil, err
		}
		in, err := asComplexFloatSlice(args[0], ctx.Span, "ifft2d")
		if err != nil {
			return nil, err
		}
		rows, err := asInt64(args[1], ctx.Span, "ifft2d")
		if err != nil {
			return nil, err
		}
		cols, err := asInt64(args[2], ctx.Span, "ifft2d")
		if err != nil {
			return nil, err
		}
		out, err := tensor.IFFT2D(in, int(rows), int(cols))
		if err != nil {
			return nil, attachSpan(err, ctx.Span)
		}
		return complexFloatSliceToList(out), nil
	})
}

// ============================================================================
// 3. Reverse-Mode AD (internal/revad)
// ============================================================================

func (e *Evaluator) installRevADBuiltins(reg func(string, value.BuiltinFunc)) {
	reg("rev_grad", func(ctx *value.CallContext, args []value.Value) (value.Value, error) {
		if err := requireArity("rev_grad", args, 2, ctx.Span); err != nil {
			return nil, err
		}
		fnVal := args[0]
		xs, dims, err := asFloatSliceWithDims(args[1], ctx.Span, "rev_grad")
		if err != nil {
			return nil, err
		}
		invoke := ctx.Invoke
		if invoke == nil {
			invoke = e.Invoke
		}
		tapeID := nextRevADTapeID.Add(1)
		val, grad, _, err := revad.RevGrad(func(tp *revad.Tape, vars []revad.Var) (revad.Var, error) {
			items := make([]value.Value, len(vars))
			for i, v := range vars {
				items[i] = wrapTapeVar(tapeID, tp, v)
			}
			res, callErr := invoke(fnVal, []value.Value{value.List(items)}, ctx.Span)
			if callErr != nil {
				return revad.Var{}, callErr
			}
			return liftToTapeVar(tapeID, tp, res, ctx.Span)
		}, xs, dims)
		if err != nil {
			return nil, attachSpan(err, ctx.Span)
		}
		gradVals := make([]value.Value, len(grad))
		for i, g := range grad {
			gradVals[i] = value.Float(g)
		}
		return value.NewRecordVal("", map[string]value.Value{
			"value":  value.Float(val),
			"grad":   value.List(gradVals),
			"status": value.Status(kernel.StatusChecked),
		}, []string{"value", "grad", "status"}), nil
	})

	reg("rev_jacobian", func(ctx *value.CallContext, args []value.Value) (value.Value, error) {
		if err := requireArity("rev_jacobian", args, 2, ctx.Span); err != nil {
			return nil, err
		}
		fnVal := args[0]
		xs, dims, err := asFloatSliceWithDims(args[1], ctx.Span, "rev_jacobian")
		if err != nil {
			return nil, err
		}
		invoke := ctx.Invoke
		if invoke == nil {
			invoke = e.Invoke
		}
		tapeID := nextRevADTapeID.Add(1)
		vals, jac, err := revad.RevJacobian(func(tp *revad.Tape, vars []revad.Var) ([]revad.Var, error) {
			items := make([]value.Value, len(vars))
			for i, v := range vars {
				items[i] = wrapTapeVar(tapeID, tp, v)
			}
			res, callErr := invoke(fnVal, []value.Value{value.List(items)}, ctx.Span)
			if callErr != nil {
				return nil, callErr
			}
			outList, ok := res.(value.ListVal)
			if !ok {
				return nil, runtimeErr("E_TYPE_MISMATCH", ctx.Span, "rev_jacobian() callback must return List[Var]")
			}
			outs := make([]revad.Var, len(outList.Items))
			for i, it := range outList.Items {
				ov, err := liftToTapeVar(tapeID, tp, it, ctx.Span)
				if err != nil {
					return nil, err
				}
				outs[i] = ov
			}
			return outs, nil
		}, xs, dims)
		if err != nil {
			return nil, attachSpan(err, ctx.Span)
		}
		outVals := make([]value.Value, len(vals))
		for i, v := range vals {
			outVals[i] = value.Float(v)
		}
		jacVals := make([]value.Value, len(jac))
		for i, row := range jac {
			rVals := make([]value.Value, len(row))
			for j, v := range row {
				rVals[j] = value.Float(v)
			}
			jacVals[i] = value.List(rVals)
		}
		return value.NewRecordVal("", map[string]value.Value{
			"values":   value.List(outVals),
			"jacobian": value.List(jacVals),
			"status":   value.Status(kernel.StatusChecked),
		}, []string{"values", "jacobian", "status"}), nil
	})

	reg("rev_hessian", func(ctx *value.CallContext, args []value.Value) (value.Value, error) {
		if err := requireArity("rev_hessian", args, 2, ctx.Span); err != nil {
			return nil, err
		}
		fnVal := args[0]
		xs, dims, err := asFloatSliceWithDims(args[1], ctx.Span, "rev_hessian")
		if err != nil {
			return nil, err
		}
		invoke := ctx.Invoke
		if invoke == nil {
			invoke = e.Invoke
		}
		hess, status, err := revad.RevHessian(func(tp *revad.Tape, vars []revad.Var) (revad.Var, error) {
			tapeID := nextRevADTapeID.Add(1)
			items := make([]value.Value, len(vars))
			for i, v := range vars {
				items[i] = wrapTapeVar(tapeID, tp, v)
			}
			res, callErr := invoke(fnVal, []value.Value{value.List(items)}, ctx.Span)
			if callErr != nil {
				return revad.Var{}, callErr
			}
			return liftToTapeVar(tapeID, tp, res, ctx.Span)
		}, xs, dims)
		if err != nil {
			return nil, attachSpan(err, ctx.Span)
		}
		hVals := make([]value.Value, len(hess))
		for i, row := range hess {
			rVals := make([]value.Value, len(row))
			for j, v := range row {
				rVals[j] = value.Float(v)
			}
			hVals[i] = value.List(rVals)
		}
		st := kernel.StatusChecked
		if status != "" {
			st = kernel.Status(status)
		}
		return value.NewRecordVal("", map[string]value.Value{
			"hessian": value.List(hVals),
			"status":  value.Status(st),
		}, []string{"hessian", "status"}), nil
	})
}

// ============================================================================
// 4. Scientific Plot Export (internal/plot)
// ============================================================================

func (e *Evaluator) installPlotBuiltins(reg func(string, value.BuiltinFunc)) {
	reg("plot_svg", func(ctx *value.CallContext, args []value.Value) (value.Value, error) {
		if e.isSandboxCall(ctx) {
			return nil, runtimeErr("E_SANDBOX_DENIED", ctx.Span, "plot_svg() is denied in sandbox mode (filesystem write disabled)")
		}
		if err := requireArity("plot_svg", args, 2, ctx.Span); err != nil {
			return nil, err
		}
		path, ok := args[0].(value.StringVal)
		if !ok {
			return nil, runtimeErr("E_TYPE_MISMATCH", ctx.Span, "plot_svg() arg 1 (path) must be String")
		}
		svg, ok := args[1].(value.StringVal)
		if !ok {
			return nil, runtimeErr("E_TYPE_MISMATCH", ctx.Span, "plot_svg() arg 2 (svg) must be String")
		}
		if err := plot.WriteFile(path.V, svg.V); err != nil {
			return nil, runtimeErr("E_RUNTIME_DOMAIN", ctx.Span, err.Error())
		}
		return path, nil
	})
	reg("plot_curve_svg", func(ctx *value.CallContext, args []value.Value) (value.Value, error) {
		if err := requireArity("plot_curve_svg", args, 1, ctx.Span); err != nil {
			return nil, err
		}
		specMap, err := asSpecMap(args[0], ctx.Span, "plot_curve_svg")
		if err != nil {
			return nil, err
		}
		var spec plot.CurveSpec
		if v, ok := specMap["title"]; ok {
			spec.Title = value.FormatDisplay(v)
		}
		if v, ok := specMap["x_label"]; ok {
			spec.XLabel = value.FormatDisplay(v)
		}
		if v, ok := specMap["y_label"]; ok {
			spec.YLabel = value.FormatDisplay(v)
		}
		if v, ok := specMap["xs"]; ok {
			spec.XS, err = asFloatSlice(v, ctx.Span, "plot_curve_svg")
			if err != nil {
				return nil, err
			}
		}
		if v, ok := specMap["ys"]; ok {
			spec.YS, err = asFloatSlice(v, ctx.Span, "plot_curve_svg")
			if err != nil {
				return nil, err
			}
		}
		if v, ok := specMap["width"]; ok {
			w, err := asInt64(v, ctx.Span, "plot_curve_svg")
			if err != nil {
				return nil, err
			}
			spec.Width = int(w)
		}
		if v, ok := specMap["height"]; ok {
			h, err := asInt64(v, ctx.Span, "plot_curve_svg")
			if err != nil {
				return nil, err
			}
			spec.Height = int(h)
		}
		svg, err := plot.RenderCurveSVG(spec)
		if err != nil {
			return nil, runtimeErr("E_RUNTIME_DOMAIN", ctx.Span, err.Error())
		}
		return value.String(svg), nil
	})
	reg("plot_heatmap_svg", func(ctx *value.CallContext, args []value.Value) (value.Value, error) {
		if err := requireArity("plot_heatmap_svg", args, 1, ctx.Span); err != nil {
			return nil, err
		}
		specMap, err := asSpecMap(args[0], ctx.Span, "plot_heatmap_svg")
		if err != nil {
			return nil, err
		}
		var spec plot.HeatmapSpec
		if v, ok := specMap["title"]; ok {
			spec.Title = value.FormatDisplay(v)
		}
		if v, ok := specMap["rows"]; ok {
			r, err := asInt64(v, ctx.Span, "plot_heatmap_svg")
			if err != nil {
				return nil, err
			}
			spec.Rows = int(r)
		}
		if v, ok := specMap["cols"]; ok {
			c, err := asInt64(v, ctx.Span, "plot_heatmap_svg")
			if err != nil {
				return nil, err
			}
			spec.Cols = int(c)
		}
		if v, ok := specMap["data"]; ok {
			spec.Data, err = asFloatSlice(v, ctx.Span, "plot_heatmap_svg")
			if err != nil {
				return nil, err
			}
		}
		if v, ok := specMap["palette"]; ok {
			spec.Palette = value.FormatDisplay(v)
		}
		if v, ok := specMap["width"]; ok {
			w, err := asInt64(v, ctx.Span, "plot_heatmap_svg")
			if err != nil {
				return nil, err
			}
			spec.Width = int(w)
		}
		if v, ok := specMap["height"]; ok {
			h, err := asInt64(v, ctx.Span, "plot_heatmap_svg")
			if err != nil {
				return nil, err
			}
			spec.Height = int(h)
		}
		svg, err := plot.RenderHeatmapSVG(spec)
		if err != nil {
			return nil, runtimeErr("E_RUNTIME_DOMAIN", ctx.Span, err.Error())
		}
		return value.String(svg), nil
	})
}

// ============================================================================
// Shared v2 Argument Conversion Helpers
// ============================================================================

func asComplex(v value.Value, span diag.Span, fn string) (value.ComplexVal, error) {
	c, ok := v.(value.ComplexVal)
	if !ok {
		return value.ComplexVal{}, runtimeErr("E_TYPE_MISMATCH", span, fmt.Sprintf("%s() expects Complex, got %s", fn, v.Kind()))
	}
	return c, nil
}

func asTensor(v value.Value, span diag.Span, fn string) (*tensor.Tensor, error) {
	tv, ok := v.(value.TensorVal)
	if !ok || tv.T == nil {
		return nil, runtimeErr("E_TYPE_MISMATCH", span, fmt.Sprintf("%s() expects Tensor, got %s", fn, v.Kind()))
	}
	return tv.T, nil
}

func asFloat64(v value.Value, span diag.Span, fn string) (float64, error) {
	switch x := v.(type) {
	case value.FloatVal:
		return x.V, nil
	case value.IntVal:
		f, _ := new(big.Float).SetInt(x.V.ToBigInt()).Float64()
		return f, nil
	case value.RatVal:
		f, _ := x.V.ToBigRat().Float64()
		return f, nil
	case value.QtyVal:
		return asFloat64(x.Mag, span, fn)
	default:
		return 0, runtimeErr("E_TYPE_MISMATCH", span, fmt.Sprintf("%s() expects numeric value, got %s", fn, v.Kind()))
	}
}

func asInt64(v value.Value, span diag.Span, fn string) (int64, error) {
	iv, err := asInt(v, span, fn)
	if err != nil {
		return 0, err
	}
	n, err := iv.ToInt64()
	if err != nil {
		return 0, runtimeErr("E_RUNTIME_DOMAIN", span, fmt.Sprintf("%s() integer overflows int64", fn))
	}
	return n, nil
}

func asIntSlice(v value.Value, span diag.Span, fn string) ([]int, error) {
	lv, ok := v.(value.ListVal)
	if !ok {
		return nil, runtimeErr("E_TYPE_MISMATCH", span, fmt.Sprintf("%s() expects List[Int], got %s", fn, v.Kind()))
	}
	out := make([]int, len(lv.Items))
	for i, it := range lv.Items {
		n, err := asInt64(it, span, fn)
		if err != nil {
			return nil, err
		}
		out[i] = int(n)
	}
	return out, nil
}

func asFloatSlice(v value.Value, span diag.Span, fn string) ([]float64, error) {
	switch x := v.(type) {
	case value.ListVal:
		out := make([]float64, len(x.Items))
		for i, it := range x.Items {
			f, err := asFloat64(it, span, fn)
			if err != nil {
				return nil, err
			}
			out[i] = f
		}
		return out, nil
	case value.TensorVal:
		if x.T == nil {
			return nil, runtimeErr("E_RUNTIME_DOMAIN", span, fmt.Sprintf("%s() nil tensor", fn))
		}
		out := make([]float64, len(x.T.Data))
		copy(out, x.T.Data)
		return out, nil
	default:
		return nil, runtimeErr("E_TYPE_MISMATCH", span, fmt.Sprintf("%s() expects List of numbers, got %s", fn, v.Kind()))
	}
}

func asFloatSliceWithDims(v value.Value, span diag.Span, fn string) ([]float64, []dim.Vec, error) {
	lv, ok := v.(value.ListVal)
	if !ok {
		return nil, nil, runtimeErr("E_TYPE_MISMATCH", span, fmt.Sprintf("%s() expects List of numbers, got %s", fn, v.Kind()))
	}
	xs := make([]float64, len(lv.Items))
	var dims []dim.Vec
	hasDim := false
	for i, it := range lv.Items {
		if q, ok := it.(value.QtyVal); ok {
			if !hasDim {
				dims = make([]dim.Vec, len(lv.Items))
				hasDim = true
			}
			dims[i] = q.Dim
			f, err := asFloat64(q.Mag, span, fn)
			if err != nil {
				return nil, nil, err
			}
			xs[i] = f
			continue
		}
		f, err := asFloat64(it, span, fn)
		if err != nil {
			return nil, nil, err
		}
		xs[i] = f
	}
	return xs, dims, nil
}

func inferNestedFloatList(v value.Value, span diag.Span) ([]int, []float64, error) {
	lv, ok := v.(value.ListVal)
	if !ok {
		return nil, nil, runtimeErr("E_TYPE_MISMATCH", span, fmt.Sprintf("tensor() expects List, got %s", v.Kind()))
	}
	if len(lv.Items) == 0 {
		return []int{0}, []float64{}, nil
	}
	if _, isList := lv.Items[0].(value.ListVal); !isList {
		data, err := asFloatSlice(lv, span, "tensor")
		if err != nil {
			return nil, nil, err
		}
		return []int{len(data)}, data, nil
	}
	var subShape []int
	var flat []float64
	for i, it := range lv.Items {
		s, d, err := inferNestedFloatList(it, span)
		if err != nil {
			return nil, nil, err
		}
		if i == 0 {
			subShape = s
		} else {
			if len(s) != len(subShape) {
				return nil, nil, runtimeErr("E_SHAPE_MISMATCH", span, "ragged nested list in tensor()")
			}
			for j := range s {
				if s[j] != subShape[j] {
					return nil, nil, runtimeErr("E_SHAPE_MISMATCH", span, "ragged nested list in tensor()")
				}
			}
		}
		flat = append(flat, d...)
	}
	return append([]int{len(lv.Items)}, subShape...), flat, nil
}

func asComplexFloatSlice(v value.Value, span diag.Span, fn string) ([]num.ComplexFloat, error) {
	lv, ok := v.(value.ListVal)
	if !ok {
		return nil, runtimeErr("E_TYPE_MISMATCH", span, fmt.Sprintf("%s() expects List[Complex|Float], got %s", fn, v.Kind()))
	}
	out := make([]num.ComplexFloat, len(lv.Items))
	for i, it := range lv.Items {
		switch x := it.(type) {
		case value.ComplexVal:
			switch x.Mode {
			case value.ComplexModeFloat:
				out[i] = x.Flt
			case value.ComplexModeRat:
				re, _ := x.Rat.Re.ToBigRat().Float64()
				im, _ := x.Rat.Im.ToBigRat().Float64()
				out[i] = num.NewComplexFloat(re, im)
			case value.ComplexModeIV:
				re, _ := x.IV.Re.Midpoint().Float64()
				im, _ := x.IV.Im.Midpoint().Float64()
				out[i] = num.NewComplexFloat(re, im)
			}
		default:
			f, err := asFloat64(it, span, fn)
			if err != nil {
				return nil, err
			}
			out[i] = num.NewComplexFloat(f, 0)
		}
	}
	return out, nil
}

func complexFloatSliceToList(xs []num.ComplexFloat) value.Value {
	out := make([]value.Value, len(xs))
	for i, z := range xs {
		out[i] = value.ComplexFloat(z)
	}
	return value.List(out)
}

func asSpecMap(v value.Value, span diag.Span, fn string) (map[string]value.Value, error) {
	out := make(map[string]value.Value)
	switch x := v.(type) {
	case *value.MapVal:
		for _, ck := range x.Order {
			k := x.Keys[ck]
			val := x.Entries[ck]
			out[value.FormatDisplay(k)] = val
		}
		return out, nil
	case *value.RecordVal:
		for _, k := range x.Order {
			if val, ok := x.Get(k); ok {
				out[k] = val
			}
		}
		return out, nil
	default:
		return nil, runtimeErr("E_TYPE_MISMATCH", span, fmt.Sprintf("%s() expects Map or Record spec, got %s", fn, v.Kind()))
	}
}

func ivToRatPair(iv *num.Interval) [2]string {
	if iv == nil || iv.Lo == nil || iv.Hi == nil {
		return [2]string{"0", "0"}
	}
	lo, _ := iv.Lo.Rat(nil)
	hi, _ := iv.Hi.Rat(nil)
	if lo == nil {
		lo = big.NewRat(0, 1)
	}
	if hi == nil {
		hi = big.NewRat(0, 1)
	}
	return [2]string{lo.RatString(), hi.RatString()}
}

func makeV2CertVal(obl kernel.Obligation) (kernel.Obligation, value.Value) {
	oblCopy := obl
	cert := kernel.FinalizeCertV2("", []kernel.Obligation{oblCopy})
	return oblCopy, value.CertDoc(cert)
}

func ratToFloatSafe(r *big.Rat) float64 {
	if r == nil {
		return 0
	}
	f, _ := r.Float64()
	if math.IsNaN(f) || math.IsInf(f, 0) {
		return 0
	}
	return f
}
