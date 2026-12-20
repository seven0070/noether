package eval

import (
	"fmt"
	"sync"

	"noether/internal/ast"
	"noether/internal/diag"
	"noether/internal/kernel"
	"noether/internal/value"
)

// NewVMDomainBridge constructs decoupled callbacks matching vm.Options
// (DomainCall, DomainNode, DomainArith) so the stack bytecode VM shares
// 100% identical v1/v2 domain builtins, theorem/prove/solve/simulate/mech/quant
// semantics, Complex/Tensor/TapeVar arithmetic, and cert/v2 output with eval.
func NewVMDomainBridge(opts Options) (
	domainCall func(name string, ctx *value.CallContext, args []value.Value) (value.Value, bool, error),
	domainNode func(kind string, node ast.Node, env *value.Env, ctx *value.CallContext, recordObl func(kernel.Obligation)) (value.Value, bool, error),
	domainArith func(op string, args []value.Value, ctx *value.CallContext) (value.Value, bool, error),
) {
	ev := NewEvaluator(opts)
	ev.parWorkers = &sync.Map{}

	// Extract all registered builtins for O(1) lookup by name.
	builtins := make(map[string]*value.BuiltinVal, 160)
	for _, name := range ev.Global.AllNames() {
		if v, ok := ev.Global.Lookup(name); ok {
			if b, ok := v.(*value.BuiltinVal); ok {
				builtins[name] = b
			}
		}
	}
	ev.builtins = builtins

	domainCall = func(name string, ctx *value.CallContext, args []value.Value) (value.Value, bool, error) {
		target := ev
		if ctx != nil && ctx.Meter != nil && ev.parWorkers != nil {
			if w, ok := ev.parWorkers.Load(ctx.Meter); ok {
				target = w.(*Evaluator)
			}
		}
		b, ok := target.builtins[name]
		if !ok {
			return nil, false, nil
		}
		callCtx := ctx
		if callCtx == nil {
			callCtx = &value.CallContext{
				Meter:  target.Meter,
				Invoke: target.Invoke,
			}
		}
		if target != ev {
			// Isolated parallel worker: never mutate shared ev.Meter/Obligations/nextOblID.
			prevMeter := target.Meter
			if callCtx.Meter != nil {
				target.Meter = callCtx.Meter
			}
			res, err := b.Fn(callCtx, args)
			target.Meter = prevMeter
			return res, true, err
		}
		prevMeter := ev.Meter
		if callCtx.Meter != nil {
			ev.Meter = callCtx.Meter
		}
		res, err := b.Fn(callCtx, args)
		ev.Meter = prevMeter
		return res, true, err
	}

	domainNode = func(kind string, node ast.Node, env *value.Env, ctx *value.CallContext, recordObl func(kernel.Obligation)) (value.Value, bool, error) {
		flush := func() {
			if recordObl != nil && len(ev.Obligations) > 0 {
				for _, o := range ev.Obligations {
					recordObl(o)
				}
				ev.Obligations = ev.Obligations[:0]
			}
		}
		if kind == "__flush_obls" || kind == "flush_obls" {
			flush()
			return value.Unit(), true, nil
		}
		if env == nil {
			env = value.NewEnv(ev.Global)
		}
		// Temporarily share VM's meter and capture emitted obligations (including any prior DomainCall obligations).
		prevMeter := ev.Meter
		if ctx != nil && ctx.Meter != nil {
			ev.Meter = ctx.Meter
		}
		defer func() {
			ev.Meter = prevMeter
			flush()
		}()

		switch kind {
		case "reason":
			n, ok := node.(*ast.ReasonExpr)
			if !ok {
				return nil, true, runtimeErr("E_RUNTIME_DOMAIN", diag.Span{}, fmt.Sprintf("vm bridge: expected ReasonExpr, got %T", node))
			}
			v, err := ev.evalReason(n, env)
			return v, true, err
		case "theorem":
			n, ok := node.(*ast.TheoremDecl)
			if !ok {
				return nil, true, runtimeErr("E_RUNTIME_DOMAIN", diag.Span{}, fmt.Sprintf("vm bridge: expected TheoremDecl, got %T", node))
			}
			v, err := ev.evalTheorem(n, env)
			return v, true, err
		case "solve":
			n, ok := node.(*ast.SolveExpr)
			if !ok {
				return nil, true, runtimeErr("E_RUNTIME_DOMAIN", diag.Span{}, fmt.Sprintf("vm bridge: expected SolveExpr, got %T", node))
			}
			v, err := ev.evalSolve(n, env)
			return v, true, err
		case "simulate":
			n, ok := node.(*ast.SimulateExpr)
			if !ok {
				return nil, true, runtimeErr("E_RUNTIME_DOMAIN", diag.Span{}, fmt.Sprintf("vm bridge: expected SimulateExpr, got %T", node))
			}
			v, err := ev.evalSimulate(n, env)
			return v, true, err
		case "mech":
			n, ok := node.(*ast.MechExpr)
			if !ok {
				return nil, true, runtimeErr("E_RUNTIME_DOMAIN", diag.Span{}, fmt.Sprintf("vm bridge: expected MechExpr, got %T", node))
			}
			v, err := ev.evalMech(n, env)
			return v, true, err
		case "quant":
			n, ok := node.(*ast.QuantExpr)
			if !ok {
				return nil, true, runtimeErr("E_RUNTIME_DOMAIN", diag.Span{}, fmt.Sprintf("vm bridge: expected QuantExpr, got %T", node))
			}
			v, err := ev.evalQuant(n, env)
			return v, true, err
		default:
			return nil, false, nil
		}
	}

	domainArith = func(op string, args []value.Value, ctx *value.CallContext) (value.Value, bool, error) {
		var span diag.Span
		if ctx != nil {
			span = ctx.Span
		}
		if len(args) == 1 {
			switch x := args[0].(type) {
			case value.ComplexVal:
				v, err := evalComplexUnary(op, x, span)
				return v, true, err
			case value.TensorVal:
				v, err := evalTensorUnary(op, x, span)
				return v, true, err
			case value.TapeVarVal:
				v, err := evalTapeVarUnary(op, x, span)
				return v, true, err
			}
			return nil, false, nil
		}
		if len(args) == 2 {
			hasExt := false
			for _, a := range args {
				switch a.Kind() {
				case value.KindComplex, value.KindTensor, value.KindTapeVar:
					hasExt = true
				}
			}
			if !hasExt {
				return nil, false, nil
			}
			switch op {
			case "<", "<=", ">", ">=":
				if args[0].Kind() == value.KindTapeVar || args[1].Kind() == value.KindTapeVar {
					v, err := evalTapeVarCmp(op, args[0], args[1], span)
					return v, true, err
				}
				return nil, false, nil
			case "+", "-", "*", "/", "%", "^":
				if args[0].Kind() == value.KindTapeVar || args[1].Kind() == value.KindTapeVar {
					v, err := evalTapeVarArith(op, args[0], args[1], span)
					return v, true, err
				}
				if args[0].Kind() == value.KindTensor || args[1].Kind() == value.KindTensor {
					v, err := evalTensorArith(op, args[0], args[1], span)
					return v, true, err
				}
				if args[0].Kind() == value.KindComplex || args[1].Kind() == value.KindComplex {
					v, err := evalComplexArith(op, args[0], args[1], span)
					return v, true, err
				}
			}
		}
		return nil, false, nil
	}

	return domainCall, domainNode, domainArith
}
