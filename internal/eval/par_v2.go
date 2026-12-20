package eval

import (
	"fmt"
	"math/big"
	"strings"

	"noether/internal/diag"
	"noether/internal/kernel"
	"noether/internal/par"
	"noether/internal/value"
)

type parItemResult struct {
	val    value.Value
	meter  *value.Meter
	obls   []kernel.Obligation
	stdout string
}

func (e *Evaluator) isSandboxPar() bool {
	return e.Opts.Sandbox || (e.Meter != nil && e.Meter.Sandbox)
}

// cloneForParWorker creates an isolated Evaluator clone over a snapshotted read-only
// global environment with its own isolated builtins, Meter, Obligations slice, and stdout buffer.
func (e *Evaluator) cloneForParWorker(snapGlobal *value.Env, buf *strings.Builder, maxSteps int64) *Evaluator {
	stdoutFn := func(s string) {
		buf.WriteString(s)
	}
	w := &Evaluator{
		Opts: Options{
			MaxSteps:         maxSteps,
			MaxDepth:         e.MaxDepth,
			MaxAllocBytes:    e.Opts.MaxAllocBytes,
			MaxStdoutBytes:   e.Opts.MaxStdoutBytes,
			Sandbox:          e.Opts.Sandbox,
			Ctx:              e.Opts.Ctx,
			RuntimeContracts: e.Opts.RuntimeContracts,
			Stdout:           stdoutFn,
		},
		Global:       value.NewEnv(snapGlobal),
		Meter:        value.NewMeter(maxSteps),
		Dims:         e.Dims,
		Types:        e.Types,
		Loaded:       e.Loaded,
		ModuleCache:  nil,
		Graph:        e.Graph,
		MaxDepth:     e.MaxDepth,
		unitScaleMap: e.unitScaleMap,
		Stdout:       stdoutFn,
		parWorkers:   e.parWorkers,
	}
	// Install fresh builtins bound to w (never touching shared e.Meter/Obligations/nextOblID/Stdout).
	w.installBuiltins()
	w.builtins = make(map[string]*value.BuiltinVal, 160)
	for _, name := range w.Global.Names() {
		if v, ok := w.Global.Lookup(name); ok {
			if b, ok := v.(*value.BuiltinVal); ok {
				w.builtins[name] = b
			}
		}
	}
	return w
}

func (e *Evaluator) registerParWorker(w *Evaluator) func() {
	if e.parWorkers == nil || w == nil || w.Meter == nil {
		return func() {}
	}
	e.parWorkers.Store(w.Meter, w)
	return func() {
		e.parWorkers.Delete(w.Meter)
	}
}

func renumberOblID(e *Evaluator, id string) string {
	idx := strings.LastIndexByte(id, '_')
	if idx <= 0 || idx == len(id)-1 {
		return id
	}
	suffix := id[idx+1:]
	for i := 0; i < len(suffix); i++ {
		if suffix[i] < '0' || suffix[i] > '9' {
			return id
		}
	}
	return e.nextID(id[:idx])
}

func (e *Evaluator) mergeParItem(r parItemResult) {
	if e.Meter != nil && r.meter != nil {
		e.Meter.MergeMeter(r.meter)
	}
	if len(r.obls) > 0 {
		for _, o := range r.obls {
			o.ID = renumberOblID(e, o.ID)
			e.Obligations = append(e.Obligations, o)
		}
	}
	if r.stdout != "" && e.Stdout != nil {
		e.Stdout(r.stdout)
	}
}

func checkParFn(fnVal value.Value, span diag.Span, builtinName string) (*value.FnVal, *value.BuiltinVal, error) {
	switch f := fnVal.(type) {
	case *value.FnVal:
		if err := value.CheckParCapture(f, span); err != nil {
			return nil, nil, err
		}
		return f, nil, nil
	case *value.BuiltinVal:
		return nil, f, nil
	default:
		return nil, nil, runtimeErr("E_TYPE_MISMATCH", span, fmt.Sprintf("%s() expects a callable function, got %s", builtinName, fnVal.Kind()))
	}
}

func parseParWorkers(args []value.Value, idx int, span diag.Span, builtinName string) (int, error) {
	if len(args) <= idx {
		return 0, nil
	}
	wi, err := asInt(args[idx], span, builtinName)
	if err != nil {
		return 0, err
	}
	w64, err := wi.ToInt64()
	if err != nil || w64 < 0 {
		return 0, runtimeErr("E_RUNTIME_DOMAIN", span, fmt.Sprintf("%s() workers must be a non-negative integer", builtinName))
	}
	if _, err := par.ResolveWorkers(int(w64)); err != nil {
		return 0, runtimeErr("E_RUNTIME_DOMAIN", span, err.Error())
	}
	return int(w64), nil
}

func snapshotCallable(fn *value.FnVal, bi *value.BuiltinVal) value.Value {
	if fn != nil {
		cp := *fn
		if fn.Closure != nil {
			cp.Closure = fn.Closure.Snapshot()
		}
		return &cp
	}
	return bi
}

func (e *Evaluator) snapshotGlobalForPar() *value.Env {
	if e.Global == nil {
		return value.NewEnv(nil)
	}
	return e.Global.Snapshot()
}

func (e *Evaluator) invokeParSequential(ctx *value.CallContext, fn value.Value, args []value.Value) (value.Value, error) {
	invoke := e.Invoke
	if ctx != nil && ctx.Invoke != nil {
		invoke = ctx.Invoke
	}
	return invoke(fn, args, ctx.Span)
}

func (e *Evaluator) installParBuiltins(reg func(string, value.BuiltinFunc)) {
	reg("par_map", func(ctx *value.CallContext, args []value.Value) (value.Value, error) {
		if len(args) < 2 || len(args) > 3 {
			return nil, runtimeErr("E_ARITY", ctx.Span, "par_map() expects 2 or 3 arguments: (xs, fn[, workers])")
		}
		xs, ok := args[0].(value.ListVal)
		if !ok {
			return nil, runtimeErr("E_TYPE_MISMATCH", ctx.Span, fmt.Sprintf("par_map() arg 1 must be List, got %s", args[0].Kind()))
		}
		fn, bi, err := checkParFn(args[1], ctx.Span, "par_map")
		if err != nil {
			return nil, err
		}
		workers, err := parseParWorkers(args, 2, ctx.Span, "par_map")
		if err != nil {
			return nil, err
		}
		if len(xs.Items) == 0 {
			return value.List(nil), nil
		}
		if e.isSandboxPar() || (ctx != nil && ctx.Meter != nil && ctx.Meter.Sandbox) {
			// Sandbox mode: force 1 worker and share the parent Meter (no step multiplication).
			out := make([]value.Value, len(xs.Items))
			callable := args[1]
			for i, item := range xs.Items {
				val, callErr := e.invokeParSequential(ctx, callable, []value.Value{item})
				if callErr != nil {
					return nil, callErr
				}
				out[i] = val
			}
			return value.List(out), nil
		}
		snapGlobal := e.snapshotGlobalForPar()
		snapFn := snapshotCallable(fn, bi)
		maxSteps := e.Meter.MaxSteps

		results, err := par.Map(xs.Items, par.Config{Workers: workers}, func(idx int, item value.Value) (parItemResult, error) {
			var buf strings.Builder
			w := e.cloneForParWorker(snapGlobal, &buf, maxSteps)
			unreg := e.registerParWorker(w)
			defer unreg()
			val, callErr := w.Invoke(snapFn, []value.Value{item}, ctx.Span)
			return parItemResult{
				val:    val,
				meter:  w.Meter,
				obls:   w.Obligations,
				stdout: buf.String(),
			}, callErr
		})
		if err != nil {
			return nil, err
		}
		out := make([]value.Value, len(results))
		for i, r := range results {
			e.mergeParItem(r)
			out[i] = r.val
		}
		return value.List(out), nil
	})

	reg("par_filter", func(ctx *value.CallContext, args []value.Value) (value.Value, error) {
		if len(args) < 2 || len(args) > 3 {
			return nil, runtimeErr("E_ARITY", ctx.Span, "par_filter() expects 2 or 3 arguments: (xs, fn[, workers])")
		}
		xs, ok := args[0].(value.ListVal)
		if !ok {
			return nil, runtimeErr("E_TYPE_MISMATCH", ctx.Span, fmt.Sprintf("par_filter() arg 1 must be List, got %s", args[0].Kind()))
		}
		fn, bi, err := checkParFn(args[1], ctx.Span, "par_filter")
		if err != nil {
			return nil, err
		}
		workers, err := parseParWorkers(args, 2, ctx.Span, "par_filter")
		if err != nil {
			return nil, err
		}
		if len(xs.Items) == 0 {
			return value.List(nil), nil
		}
		if e.isSandboxPar() || (ctx != nil && ctx.Meter != nil && ctx.Meter.Sandbox) {
			var out []value.Value
			callable := args[1]
			for _, item := range xs.Items {
				val, callErr := e.invokeParSequential(ctx, callable, []value.Value{item})
				if callErr != nil {
					return nil, callErr
				}
				bv, ok := val.(value.BoolVal)
				if !ok {
					return nil, runtimeErr("E_TYPE_MISMATCH", ctx.Span, fmt.Sprintf("par_filter() predicate must return Bool, got %s", val.Kind()))
				}
				if bv.V {
					out = append(out, item)
				}
			}
			return value.List(out), nil
		}
		snapGlobal := e.snapshotGlobalForPar()
		snapFn := snapshotCallable(fn, bi)
		maxSteps := e.Meter.MaxSteps

		results, err := par.Map(xs.Items, par.Config{Workers: workers}, func(idx int, item value.Value) (parItemResult, error) {
			var buf strings.Builder
			w := e.cloneForParWorker(snapGlobal, &buf, maxSteps)
			unreg := e.registerParWorker(w)
			defer unreg()
			val, callErr := w.Invoke(snapFn, []value.Value{item}, ctx.Span)
			if callErr != nil {
				return parItemResult{}, callErr
			}
			bv, ok := val.(value.BoolVal)
			if !ok {
				return parItemResult{}, runtimeErr("E_TYPE_MISMATCH", ctx.Span, fmt.Sprintf("par_filter() predicate must return Bool, got %s", val.Kind()))
			}
			return parItemResult{
				val:    bv,
				meter:  w.Meter,
				obls:   w.Obligations,
				stdout: buf.String(),
			}, nil
		})
		if err != nil {
			return nil, err
		}
		out := make([]value.Value, 0, len(results))
		for i, r := range results {
			e.mergeParItem(r)
			if r.val.(value.BoolVal).V {
				out = append(out, xs.Items[i])
			}
		}
		return value.List(out), nil
	})

	reg("par_reduce", func(ctx *value.CallContext, args []value.Value) (value.Value, error) {
		if len(args) < 3 || len(args) > 4 {
			return nil, runtimeErr("E_ARITY", ctx.Span, "par_reduce() expects 3 or 4 arguments: (xs, init, combine[, workers])")
		}
		xs, ok := args[0].(value.ListVal)
		if !ok {
			return nil, runtimeErr("E_TYPE_MISMATCH", ctx.Span, fmt.Sprintf("par_reduce() arg 1 must be List, got %s", args[0].Kind()))
		}
		initVal := args[1]
		fn, bi, err := checkParFn(args[2], ctx.Span, "par_reduce")
		if err != nil {
			return nil, err
		}
		workers, err := parseParWorkers(args, 3, ctx.Span, "par_reduce")
		if err != nil {
			return nil, err
		}
		if len(xs.Items) == 0 {
			return initVal, nil
		}
		if e.isSandboxPar() || (ctx != nil && ctx.Meter != nil && ctx.Meter.Sandbox) {
			acc := initVal
			callable := args[2]
			for _, item := range xs.Items {
				v, callErr := e.invokeParSequential(ctx, callable, []value.Value{acc, item})
				if callErr != nil {
					return nil, callErr
				}
				acc = v
			}
			return acc, nil
		}
		snapGlobal := e.snapshotGlobalForPar()
		snapFn := snapshotCallable(fn, bi)
		maxSteps := e.Meter.MaxSteps

		res, err := par.Reduce(
			xs.Items,
			parItemResult{val: initVal},
			par.Config{Workers: workers},
			func(idx int, item value.Value) (parItemResult, error) {
				return parItemResult{val: item}, nil
			},
			func(a, b parItemResult) (parItemResult, error) {
				var buf strings.Builder
				w := e.cloneForParWorker(snapGlobal, &buf, maxSteps)
				unreg := e.registerParWorker(w)
				defer unreg()
				v, callErr := w.Invoke(snapFn, []value.Value{a.val, b.val}, ctx.Span)
				if callErr != nil {
					return parItemResult{}, callErr
				}
				mergedMeter := value.NewMeter(maxSteps)
				mergedMeter.MergeMeter(a.meter)
				mergedMeter.MergeMeter(b.meter)
				mergedMeter.MergeMeter(w.Meter)
				obls := make([]kernel.Obligation, 0, len(a.obls)+len(b.obls)+len(w.Obligations))
				obls = append(obls, a.obls...)
				obls = append(obls, b.obls...)
				obls = append(obls, w.Obligations...)
				return parItemResult{
					val:    v,
					meter:  mergedMeter,
					obls:   obls,
					stdout: a.stdout + b.stdout + buf.String(),
				}, nil
			},
		)
		if err != nil {
			return nil, err
		}
		e.mergeParItem(res)
		return res.val, nil
	})

	reg("par_range", func(ctx *value.CallContext, args []value.Value) (value.Value, error) {
		if len(args) < 3 || len(args) > 4 {
			return nil, runtimeErr("E_ARITY", ctx.Span, "par_range() expects 3 or 4 arguments: (lo, hi, fn[, workers])")
		}
		loI, err := asInt(args[0], ctx.Span, "par_range")
		if err != nil {
			return nil, err
		}
		hiI, err := asInt(args[1], ctx.Span, "par_range")
		if err != nil {
			return nil, err
		}
		lo, err := loI.ToInt64()
		if err != nil {
			return nil, runtimeErr("E_RUNTIME_DOMAIN", ctx.Span, "par_range() lo overflows int64")
		}
		hi, err := hiI.ToInt64()
		if err != nil {
			return nil, runtimeErr("E_RUNTIME_DOMAIN", ctx.Span, "par_range() hi overflows int64")
		}
		fn, bi, err := checkParFn(args[2], ctx.Span, "par_range")
		if err != nil {
			return nil, err
		}
		workers, err := parseParWorkers(args, 3, ctx.Span, "par_range")
		if err != nil {
			return nil, err
		}
		length := new(big.Int).Sub(big.NewInt(hi), big.NewInt(lo))
		if length.Sign() <= 0 {
			return value.List(nil), nil
		}
		const maxParRangeElems = 10_000_000
		if length.Cmp(big.NewInt(maxParRangeElems)) > 0 {
			return nil, runtimeErr("E_STEP_LIMIT", ctx.Span, "par_range() exceeds materialization limit")
		}
		count := int(length.Int64())
		if e.isSandboxPar() || (ctx != nil && ctx.Meter != nil && ctx.Meter.Sandbox) {
			m := e.meterForCall(ctx)
			if m != nil && m.MaxSteps > 0 && int64(count) > m.MaxSteps {
				return nil, runtimeErr("E_STEP_LIMIT", ctx.Span, fmt.Sprintf("par_range() length %d exceeds step limit %d", count, m.MaxSteps))
			}
			if err := m.AddAlloc(int64(count)*16, ctx.Span); err != nil {
				return nil, err
			}
			out := make([]value.Value, 0, count)
			callable := args[2]
			for i := 0; i < count; i++ {
				val, callErr := e.invokeParSequential(ctx, callable, []value.Value{value.Int64(lo + int64(i))})
				if callErr != nil {
					return nil, callErr
				}
				out = append(out, val)
			}
			return value.List(out), nil
		}
		snapGlobal := e.snapshotGlobalForPar()
		snapFn := snapshotCallable(fn, bi)
		maxSteps := e.Meter.MaxSteps

		results, err := par.Range(int(lo), int(hi), par.Config{Workers: workers}, func(i int) (parItemResult, error) {
			var buf strings.Builder
			w := e.cloneForParWorker(snapGlobal, &buf, maxSteps)
			unreg := e.registerParWorker(w)
			defer unreg()
			val, callErr := w.Invoke(snapFn, []value.Value{value.Int64(int64(i))}, ctx.Span)
			return parItemResult{
				val:    val,
				meter:  w.Meter,
				obls:   w.Obligations,
				stdout: buf.String(),
			}, callErr
		})
		if err != nil {
			return nil, err
		}
		out := make([]value.Value, len(results))
		for i, r := range results {
			e.mergeParItem(r)
			out[i] = r.val
		}
		return value.List(out), nil
	})
}
