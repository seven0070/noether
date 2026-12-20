package eval

import (
	"fmt"
	"math"
	"math/big"
	"sort"
	"strings"
	"sync"

	"noether/internal/ast"
	"noether/internal/diag"
	"noether/internal/dim"
	"noether/internal/kernel"
	"noether/internal/loader"
	"noether/internal/num"
	"noether/internal/sym"
	"noether/internal/types"
	"noether/internal/value"
)

const (
	// DefaultMaxCallDepth guards against unbounded non-tail recursion.
	DefaultMaxCallDepth = 1024
)

type ctrlKind uint8

const (
	ctrlNone ctrlKind = iota
	ctrlReturn
	ctrlBreak
	ctrlContinue
	ctrlTailCall
)

type flow struct {
	kind     ctrlKind
	val      value.Value
	tailFn   value.Value
	tailArgs []value.Value
	span     diag.Span
}

// TypeDefInfo tracks runtime ADT variant constructors and record metadata.
type TypeDefInfo struct {
	Name     string
	Variants map[string]ast.Variant
	IsRecord bool
}

// Evaluator runs parsed/typechecked Noether programs with metering, TCO, and proof emission.
type Evaluator struct {
	Opts         Options
	Global       *value.Env
	Meter        *value.Meter
	Dims         *dim.Registry
	Obligations  []kernel.Obligation
	Types        map[string]*TypeDefInfo
	Loaded       map[string]bool
	ModuleCache  map[string]*value.Env
	Graph        *loader.Graph
	Depth        int
	MaxDepth     int
	Stdout       func(s string)
	nextOblID    int
	inTailPos    bool
	unitScaleMap map[string]*big.Rat
	builtins     map[string]*value.BuiltinVal
	parWorkers   *sync.Map
}

// NewEvaluator constructs an initialized Evaluator with all builtins and ProofStatus constants.
func NewEvaluator(opts Options) *Evaluator {
	maxSteps := opts.MaxSteps
	if maxSteps <= 0 {
		maxSteps = value.DefaultMaxSteps
	}
	maxDepth := opts.MaxDepth
	if maxDepth <= 0 {
		maxDepth = DefaultMaxCallDepth
	}
	stdout := opts.Stdout
	if stdout == nil {
		stdout = func(s string) {
			fmt.Print(s)
		}
	}
	e := &Evaluator{
		Opts:         opts,
		Global:       value.NewEnv(nil),
		Meter:        value.NewMeter(maxSteps),
		Dims:         dim.NewRegistry(),
		Types:        make(map[string]*TypeDefInfo),
		Loaded:       make(map[string]bool),
		ModuleCache:  make(map[string]*value.Env),
		MaxDepth:     maxDepth,
		unitScaleMap: make(map[string]*big.Rat),
		Stdout:       stdout,
	}
	e.installBuiltins()
	return e
}

func (e *Evaluator) nextID(prefix string) string {
	e.nextOblID++
	return fmt.Sprintf("%s_%d", prefix, e.nextOblID)
}

func (e *Evaluator) recordObligation(o kernel.Obligation) {
	e.Obligations = append(e.Obligations, o)
}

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

func runtimeErrHint(code string, span diag.Span, msg, hint string) error {
	return &diag.RuntimeError{
		Diag: diag.Diagnostic{
			Code:     code,
			Severity: "error",
			Span:     span,
			Message:  msg,
			Hint:     hint,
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

// Run executes a checked program's module graph in topological order.
func Run(prog *types.TypedProgram, opts Options) (*RunResult, error) {
	ev := NewEvaluator(opts)
	if prog != nil {
		ev.Obligations = append(ev.Obligations, prog.Obligations...)
		ev.Graph = prog.Graph
	}
	if prog == nil || prog.Graph == nil {
		return &RunResult{Value: value.Unit(), Obligations: ev.Obligations, Meter: ev.Meter}, nil
	}
	var last value.Value = value.Unit()
	var err error
	for _, path := range prog.Graph.Order {
		mod := prog.Graph.Modules[path]
		if mod == nil || mod.File == nil {
			continue
		}
		last, err = ev.ExecFile(mod.File, ev.Global, false)
		if err != nil {
			return &RunResult{Value: value.Unit(), Obligations: ev.Obligations, Meter: ev.Meter}, err
		}
		ev.Loaded[path] = true
		ev.ModuleCache[path] = ev.Global
	}
	return &RunResult{
		Value:       last,
		Obligations: ev.Obligations,
		Meter:       ev.Meter,
	}, nil
}

// RunTests loads top-level definitions and executes every `test "..." { ... }` declaration.
func RunTests(prog *types.TypedProgram, opts Options) (passed, failed int, err error) {
	ev := NewEvaluator(opts)
	if prog == nil || prog.Graph == nil {
		return 0, 0, nil
	}
	ev.Graph = prog.Graph
	var tests []*ast.TestDecl
	for _, path := range prog.Graph.Order {
		mod := prog.Graph.Modules[path]
		if mod == nil || mod.File == nil {
			continue
		}
		if _, execErr := ev.ExecFile(mod.File, ev.Global, false); execErr != nil {
			return 0, 0, execErr
		}
		for _, item := range mod.File.Items {
			if td, ok := item.(*ast.TestDecl); ok {
				tests = append(tests, td)
			}
		}
	}
	var firstErr error
	for _, td := range tests {
		testEnv := value.NewEnv(ev.Global)
		fl, runErr := ev.evalBlock(td.Body, testEnv, false)
		if runErr != nil {
			failed++
			if firstErr == nil {
				firstErr = fmt.Errorf("test %q failed: %w", td.Name, runErr)
			}
			continue
		}
		if fl.kind == ctrlReturn && fl.val != nil {
			if bv, ok := fl.val.(value.BoolVal); ok && !bv.V {
				failed++
				if firstErr == nil {
					firstErr = fmt.Errorf("test %q returned false", td.Name)
				}
				continue
			}
		}
		passed++
	}
	return passed, failed, firstErr
}

// RunBench executes every `bench "..." { ... }` declaration `runs` times.
func RunBench(prog *types.TypedProgram, opts Options, runs int) error {
	if runs <= 0 {
		runs = 1
	}
	ev := NewEvaluator(opts)
	if prog == nil || prog.Graph == nil {
		return nil
	}
	ev.Graph = prog.Graph
	var benches []*ast.BenchDecl
	for _, path := range prog.Graph.Order {
		mod := prog.Graph.Modules[path]
		if mod == nil || mod.File == nil {
			continue
		}
		if _, execErr := ev.ExecFile(mod.File, ev.Global, false); execErr != nil {
			return execErr
		}
		for _, item := range mod.File.Items {
			if bd, ok := item.(*ast.BenchDecl); ok {
				benches = append(benches, bd)
			}
		}
	}
	for _, bd := range benches {
		for i := 0; i < runs; i++ {
			benv := value.NewEnv(ev.Global)
			if _, err := ev.evalBlock(bd.Body, benv, false); err != nil {
				return fmt.Errorf("bench %q run %d failed: %w", bd.Name, i+1, err)
			}
		}
	}
	return nil
}

// ExecFile executes a parsed AST File within env.
// If runTests is true, TestDecl items are also executed inline.
func (e *Evaluator) ExecFile(f *ast.File, env *value.Env, runTests bool) (value.Value, error) {
	if f == nil {
		return value.Unit(), nil
	}
	// Pre-hoist top-level functions and type definitions for mutual recursion.
	for _, item := range f.Items {
		switch d := item.(type) {
		case *ast.FnDecl:
			e.defineFn(d, env)
		case *ast.TypeDecl:
			e.defineType(d, env)
		case *ast.DimDecl:
			if err := e.execDimDecl(d); err != nil {
				return nil, err
			}
		case *ast.UnitDecl:
			if err := e.execUnitDecl(d); err != nil {
				return nil, err
			}
		}
	}
	var last value.Value = value.Unit()
	for _, item := range f.Items {
		switch d := item.(type) {
		case *ast.ModuleDecl, *ast.ImportDecl, *ast.FnDecl, *ast.TypeDecl, *ast.DimDecl, *ast.UnitDecl:
			continue
		case *ast.TestDecl:
			if runTests {
				if _, err := e.evalBlock(d.Body, value.NewEnv(env), false); err != nil {
					return nil, err
				}
			}
		case *ast.BenchDecl:
			continue
		case *ast.TheoremDecl:
			val, err := e.evalTheorem(d, env)
			if err != nil {
				return nil, err
			}
			last = val
		case ast.Stmt:
			fl, err := e.evalStmt(d, env, false)
			if err != nil {
				return nil, err
			}
			if fl.val != nil {
				last = fl.val
			}
		case ast.Expr:
			v, err := e.evalExpr(d, env, false)
			if err != nil {
				return nil, err
			}
			last = v
		default:
			return nil, runtimeErr("E_RUNTIME_DOMAIN", item.GetSpan(), fmt.Sprintf("unhandled top-level node %T", item))
		}
	}
	return last, nil
}

func (e *Evaluator) defineFn(d *ast.FnDecl, env *value.Env) {
	params := make([]string, len(d.Params))
	for i, p := range d.Params {
		params[i] = p.Name
	}
	fn := &value.FnVal{
		Name:      d.Name,
		Params:    params,
		BlockBody: d.Body,
		Decl:      d,
		Closure:   env,
		Span:      d.Span,
	}
	env.DefineConst(d.Name, fn)
}

func (e *Evaluator) defineType(d *ast.TypeDecl, env *value.Env) {
	info := &TypeDefInfo{
		Name:     d.Name,
		Variants: make(map[string]ast.Variant),
	}
	if _, ok := d.Alias.(*ast.RecordType); ok {
		info.IsRecord = true
	}
	for _, v := range d.Variants {
		info.Variants[v.Name] = v
		typeName := d.Name
		variant := v
		if !variant.IsTuple && !variant.IsRecord && len(variant.TupleTypes) == 0 && len(variant.Fields) == 0 {
			env.DefineConst(variant.Name, &value.ADTVal{
				TypeName: typeName,
				Variant:  variant.Name,
			})
		} else if variant.IsTuple || len(variant.TupleTypes) > 0 {
			arity := len(variant.TupleTypes)
			vname := variant.Name
			env.DefineConst(vname, &value.BuiltinVal{
				Name: vname,
				Fn: func(ctx *value.CallContext, args []value.Value) (value.Value, error) {
					if len(args) != arity {
						return nil, runtimeErr("E_ARITY", ctx.Span, fmt.Sprintf("variant %s expects %d argument(s), got %d", vname, arity, len(args)))
					}
					cp := make([]value.Value, len(args))
					copy(cp, args)
					return &value.ADTVal{
						TypeName: typeName,
						Variant:  vname,
						Fields:   cp,
					}, nil
				},
			})
		}
	}
	e.Types[d.Name] = info
}

func (e *Evaluator) execDimDecl(d *ast.DimDecl) error {
	if d.Dim == nil {
		_, err := e.Dims.DefineCustomBase(d.Name)
		return err
	}
	v, err := e.evalDimExpr(d.Dim)
	if err != nil {
		return &diag.RuntimeError{Diag: diag.Diagnostic{
			Code: "E_DIM_UNKNOWN_UNIT", Severity: "error", Span: d.Span, Message: err.Error(),
		}}
	}
	return e.Dims.DefineDim(d.Name, v)
}

func (e *Evaluator) execUnitDecl(d *ast.UnitDecl) error {
	if d.Def == nil {
		return nil
	}
	u, err := e.evalUnitExpr(d.Def)
	if err != nil {
		return &diag.RuntimeError{Diag: diag.Diagnostic{
			Code: "E_DIM_UNKNOWN_UNIT", Severity: "error", Span: d.Span, Message: err.Error(),
		}}
	}
	u.Name = d.Name
	return e.Dims.DefineUnit(d.Name, u)
}

func (e *Evaluator) evalDimExpr(de ast.DimExpr) (dim.Vec, error) {
	return e.Dims.EvalDimExpr(ast.PrintNode(de))
}

func (e *Evaluator) evalUnitExpr(ue ast.UnitExpr) (dim.Unit, error) {
	return e.Dims.EvalUnitExpr(ast.PrintNode(ue))
}

func (e *Evaluator) evalBlock(b *ast.Block, env *value.Env, tail bool) (flow, error) {
	if b == nil {
		return flow{kind: ctrlNone, val: value.Unit()}, nil
	}
	var last value.Value = value.Unit()
	for i, s := range b.Stmts {
		switch decl := s.(type) {
		case *ast.LetDecl:
			if err := e.Meter.Step(decl.GetSpan()); err != nil {
				return flow{}, err
			}
			v, err := e.evalExpr(decl.Value, env, false)
			if err != nil {
				return flow{}, err
			}
			if _, exists := env.Lookup(decl.Name); exists {
				env = value.NewEnv(env)
			}
			env.DefineLet(decl.Name, v, decl.Mutable)
			last = value.Unit()
			continue
		case *ast.ConstDecl:
			if err := e.Meter.Step(decl.GetSpan()); err != nil {
				return flow{}, err
			}
			v, err := e.evalExpr(decl.Value, env, false)
			if err != nil {
				return flow{}, err
			}
			if _, exists := env.Lookup(decl.Name); exists {
				env = value.NewEnv(env)
			}
			env.DefineConst(decl.Name, v)
			last = value.Unit()
			continue
		}
		isLastTail := tail && b.Tail == nil && i == len(b.Stmts)-1
		fl, err := e.evalStmt(s, env, isLastTail)
		if err != nil {
			return flow{}, err
		}
		if fl.kind != ctrlNone {
			return fl, nil
		}
		if fl.val != nil {
			last = fl.val
		}
	}
	if b.Tail != nil {
		fl, err := e.evalExprFlow(b.Tail, env, tail)
		if err != nil {
			return flow{}, err
		}
		if fl.kind != ctrlNone {
			return fl, nil
		}
		last = fl.val
	}
	return flow{kind: ctrlNone, val: last}, nil
}

func (e *Evaluator) evalStmt(s ast.Stmt, env *value.Env, tail bool) (flow, error) {
	if err := e.Meter.Step(s.GetSpan()); err != nil {
		return flow{}, err
	}
	switch st := s.(type) {
	case *ast.ConstDecl:
		v, err := e.evalExpr(st.Value, env, false)
		if err != nil {
			return flow{}, err
		}
		env.DefineConst(st.Name, v)
		return flow{kind: ctrlNone, val: value.Unit()}, nil

	case *ast.LetDecl:
		v, err := e.evalExpr(st.Value, env, false)
		if err != nil {
			return flow{}, err
		}
		env.DefineLet(st.Name, v, st.Mutable)
		return flow{kind: ctrlNone, val: value.Unit()}, nil

	case *ast.SymDecl:
		var dimVec dim.Vec
		hasDim := false
		if st.Type != nil {
			if nt, ok := st.Type.(*ast.NamedType); ok && nt.Name == "Qty" && (len(nt.Args) == 1 || len(nt.Args) == 2) {
				darg := nt.Args[len(nt.Args)-1]
				raw := ast.PrintNode(darg)
				if dv, err := e.Dims.EvalDimExpr(raw); err == nil {
					dimVec = dv
					hasDim = true
				} else if u, err := e.Dims.EvalUnitExpr(raw); err == nil {
					dimVec = u.Dim
					hasDim = true
				}
			}
		}
		for _, name := range st.Names {
			var denv map[string]dim.Vec
			if hasDim {
				denv = map[string]dim.Vec{name: dimVec}
			}
			env.DefineConst(name, value.SymVal{Expr: sym.Var(name), DimEnv: denv})
		}
		return flow{kind: ctrlNone, val: value.Unit()}, nil

	case *ast.FnDecl:
		e.defineFn(st, env)
		return flow{kind: ctrlNone, val: value.Unit()}, nil

	case *ast.TypeDecl:
		e.defineType(st, env)
		return flow{kind: ctrlNone, val: value.Unit()}, nil

	case *ast.DimDecl:
		if err := e.execDimDecl(st); err != nil {
			return flow{}, err
		}
		return flow{kind: ctrlNone, val: value.Unit()}, nil

	case *ast.UnitDecl:
		if err := e.execUnitDecl(st); err != nil {
			return flow{}, err
		}
		return flow{kind: ctrlNone, val: value.Unit()}, nil

	case *ast.ReturnStmt:
		if st.Value == nil {
			return flow{kind: ctrlReturn, val: value.Unit(), span: st.Span}, nil
		}
		fl, err := e.evalExprFlow(st.Value, env, e.inTailPos)
		if err != nil {
			return flow{}, err
		}
		if fl.kind == ctrlTailCall {
			return fl, nil
		}
		return flow{kind: ctrlReturn, val: fl.val, span: st.Span}, nil

	case *ast.BreakStmt:
		return flow{kind: ctrlBreak, span: st.Span}, nil

	case *ast.ContinueStmt:
		return flow{kind: ctrlContinue, span: st.Span}, nil

	case *ast.WhileStmt:
		for {
			if err := e.Meter.Step(st.Span); err != nil {
				return flow{}, err
			}
			// Check invariants at loop head when runtime contracts enabled
			if e.Opts.RuntimeContracts {
				for _, cl := range st.Clauses {
					if cl.Kind == "invariant" {
						ok, err := e.evalBoolStrict(cl.Expr, env)
						if err != nil {
							return flow{}, err
						}
						if !ok {
							return flow{}, runtimeErr("E_RUNTIME_ASSERT", cl.Span, fmt.Sprintf("loop invariant failed: %s", ast.PrintNode(cl.Expr)))
						}
					}
				}
			}
			cond, err := e.evalBoolStrict(st.Cond, env)
			if err != nil {
				return flow{}, err
			}
			if !cond {
				break
			}
			loopEnv := value.NewEnv(env)
			fl, err := e.evalBlock(st.Body, loopEnv, false)
			if err != nil {
				return flow{}, err
			}
			switch fl.kind {
			case ctrlBreak:
				return flow{kind: ctrlNone, val: value.Unit()}, nil
			case ctrlContinue:
				continue
			case ctrlReturn, ctrlTailCall:
				return fl, nil
			}
		}
		return flow{kind: ctrlNone, val: value.Unit()}, nil

	case *ast.ForStmt:
		if be, ok := st.Iter.(*ast.BinaryExpr); ok && (be.Op == ".." || be.Op == "..=") {
			lv, err := e.evalExpr(be.Left, env, false)
			if err != nil {
				return flow{}, err
			}
			rv, err := e.evalExpr(be.Right, env, false)
			if err != nil {
				return flow{}, err
			}
			li, ok1 := lv.(value.IntVal)
			ri, ok2 := rv.(value.IntVal)
			if !ok1 || !ok2 {
				return flow{}, runtimeErr("E_TYPE_MISMATCH", be.Span, "range bounds must be Int")
			}
			lo, err := li.V.ToInt64()
			if err != nil {
				return flow{}, runtimeErr("E_RUNTIME_DOMAIN", be.Span, "range start overflows int64")
			}
			hi, err := ri.V.ToInt64()
			if err != nil {
				return flow{}, runtimeErr("E_RUNTIME_DOMAIN", be.Span, "range end overflows int64")
			}
			inclusive := be.Op == "..="
			if (inclusive && lo > hi) || (!inclusive && lo >= hi) {
				return flow{kind: ctrlNone, val: value.Unit()}, nil
			}
			cur := lo
			for {
				if err := e.Meter.Step(st.Span); err != nil {
					return flow{}, err
				}
				loopEnv := value.NewEnv(env)
				loopEnv.DefineLet(st.Var, value.Int64(cur), false)
				fl, err := e.evalBlock(st.Body, loopEnv, false)
				if err != nil {
					return flow{}, err
				}
				switch fl.kind {
				case ctrlBreak:
					return flow{kind: ctrlNone, val: value.Unit()}, nil
				case ctrlContinue:
				case ctrlReturn, ctrlTailCall:
					return fl, nil
				}
				if cur == math.MaxInt64 {
					break
				}
				cur++
				if inclusive {
					if cur > hi {
						break
					}
				} else {
					if cur >= hi {
						break
					}
				}
			}
			return flow{kind: ctrlNone, val: value.Unit()}, nil
		}
		iterVal, err := e.evalExpr(st.Iter, env, false)
		if err != nil {
			return flow{}, err
		}
		items, err := toIterable(iterVal, st.Iter.GetSpan())
		if err != nil {
			return flow{}, err
		}
		for _, item := range items {
			if err := e.Meter.Step(st.Span); err != nil {
				return flow{}, err
			}
			loopEnv := value.NewEnv(env)
			loopEnv.DefineLet(st.Var, item, false)
			fl, err := e.evalBlock(st.Body, loopEnv, false)
			if err != nil {
				return flow{}, err
			}
			switch fl.kind {
			case ctrlBreak:
				return flow{kind: ctrlNone, val: value.Unit()}, nil
			case ctrlContinue:
				continue
			case ctrlReturn, ctrlTailCall:
				return fl, nil
			}
		}
		return flow{kind: ctrlNone, val: value.Unit()}, nil

	case *ast.AssignStmt:
		val, err := e.evalExpr(st.Value, env, false)
		if err != nil {
			return flow{}, err
		}
		switch tgt := st.Target.(type) {
		case *ast.IdentExpr:
			if err := env.Assign(tgt.Name, val, st.Span); err != nil {
				return flow{}, err
			}
		default:
			return flow{}, runtimeErr("E_TYPE_MISMATCH", st.Target.GetSpan(), "assignment target must be an identifier")
		}
		return flow{kind: ctrlNone, val: value.Unit()}, nil

	case *ast.ExprStmt:
		fl, err := e.evalExprFlow(st.Expr, env, tail)
		if err != nil {
			return flow{}, err
		}
		if fl.kind != ctrlNone {
			return fl, nil
		}
		if fl.val == nil {
			return flow{kind: ctrlNone, val: value.Unit()}, nil
		}
		return flow{kind: ctrlNone, val: fl.val}, nil

	default:
		value.Exhaustive(s)
		return flow{}, nil
	}
}

func toIterable(v value.Value, span diag.Span) ([]value.Value, error) {
	switch x := v.(type) {
	case value.ListVal:
		return x.Items, nil
	case value.TupleVal:
		return x.Items, nil
	case *value.MapVal:
		out := make([]value.Value, 0, len(x.Order))
		for _, ck := range x.Order {
			out = append(out, x.Keys[ck])
		}
		return out, nil
	case value.StringVal:
		rs := []rune(x.V)
		out := make([]value.Value, len(rs))
		for i, r := range rs {
			out[i] = value.String(string(r))
		}
		return out, nil
	default:
		return nil, runtimeErr("E_TYPE_MISMATCH", span, fmt.Sprintf("value of type %s is not iterable", v.Kind()))
	}
}

func (e *Evaluator) evalBoolStrict(expr ast.Expr, env *value.Env) (bool, error) {
	v, err := e.evalExpr(expr, env, false)
	if err != nil {
		return false, err
	}
	switch b := v.(type) {
	case value.BoolVal:
		return b.V, nil
	case value.IntervalVal:
		return false, runtimeErr("E_INTERVAL_COERCE", expr.GetSpan(), "interval comparison cannot silently coerce to Bool")
	default:
		return false, runtimeErr("E_TYPE_MISMATCH", expr.GetSpan(), fmt.Sprintf("expected Bool, got %s", v.Kind()))
	}
}

// Invoke calls a FnVal or BuiltinVal with tail-call trampoline and recursion depth guard.
func (e *Evaluator) Invoke(fn value.Value, args []value.Value, span diag.Span) (value.Value, error) {
	if e.Depth >= e.MaxDepth {
		return nil, runtimeErr("E_STACK_OVERFLOW", span, fmt.Sprintf("maximum call depth (%d) exceeded", e.MaxDepth))
	}
	e.Depth++
	defer func() { e.Depth-- }()

	curFn := fn
	curArgs := args
	for {
		if err := e.Meter.Step(span); err != nil {
			return nil, err
		}
		switch f := curFn.(type) {
		case *value.BuiltinVal:
			if e.builtins != nil && f.Name != "" {
				if wb, ok := e.builtins[f.Name]; ok {
					f = wb
				}
			}
			ctx := &value.CallContext{
				Span:   span,
				Meter:  e.Meter,
				Invoke: e.Invoke,
			}
			return f.Fn(ctx, curArgs)

		case *value.FnVal:
			if len(curArgs) != len(f.Params) {
				return nil, runtimeErr("E_ARITY", span, fmt.Sprintf("function %s expects %d argument(s), got %d", f.Name, len(f.Params), len(curArgs)))
			}
			callEnv := value.NewEnv(f.Closure)
			for i, pname := range f.Params {
				callEnv.DefineLet(pname, curArgs[i], false)
			}
			// Check requires clauses when runtime contracts enabled
			hasEnsures := false
			if e.Opts.RuntimeContracts {
				if fd, ok := f.Decl.(*ast.FnDecl); ok {
					for _, cl := range fd.Clauses {
						if cl.Kind == "requires" {
							ok, err := e.evalBoolStrict(cl.Expr, callEnv)
							if err != nil {
								return nil, err
							}
							if !ok {
								return nil, runtimeErr("E_RUNTIME_ASSERT", cl.Span, fmt.Sprintf("precondition failed for %s: %s", f.Name, ast.PrintNode(cl.Expr)))
							}
						} else if cl.Kind == "ensures" {
							hasEnsures = true
						}
					}
				}
			}
			allowTail := !hasEnsures
			prevTail := e.inTailPos
			e.inTailPos = allowTail
			var fl flow
			var err error
			if f.BlockBody != nil {
				fl, err = e.evalBlock(f.BlockBody, callEnv, allowTail)
			} else if f.ExprBody != nil {
				fl, err = e.evalExprFlow(f.ExprBody, callEnv, allowTail)
			} else {
				fl = flow{kind: ctrlNone, val: value.Unit()}
			}
			e.inTailPos = prevTail
			if err != nil {
				return nil, err
			}
			if fl.kind == ctrlTailCall {
				// Trampoline! Zero stack growth for tail recursion.
				curFn = fl.tailFn
				curArgs = fl.tailArgs
				span = fl.span
				continue
			}
			res := fl.val
			if res == nil {
				res = value.Unit()
			}
			// Check ensures clauses when runtime contracts enabled
			if e.Opts.RuntimeContracts {
				if fd, ok := f.Decl.(*ast.FnDecl); ok {
					for _, cl := range fd.Clauses {
						if cl.Kind == "ensures" {
							postEnv := value.NewEnv(callEnv)
							postEnv.DefineConst("result", res)
							ok, err := e.evalBoolStrict(cl.Expr, postEnv)
							if err != nil {
								return nil, err
							}
							if !ok {
								return nil, runtimeErr("E_RUNTIME_ASSERT", cl.Span, fmt.Sprintf("postcondition failed for %s: %s", f.Name, ast.PrintNode(cl.Expr)))
							}
						}
					}
				}
			}
			return res, nil

		default:
			return nil, runtimeErr("E_TYPE_MISMATCH", span, fmt.Sprintf("value of type %s is not callable", curFn.Kind()))
		}
	}
}

// Helper for sorting map keys deterministically.
func sortedStrings(m map[string]bool) []string {
	out := make([]string, 0, len(m))
	for k := range m {
		out = append(out, k)
	}
	sort.Strings(out)
	return out
}

func formatRecordStatus(status kernel.Status, rule kernel.Rule, goal string, obl *kernel.Obligation, witness string) *value.RecordVal {
	return value.NewRecordVal("", map[string]value.Value{
		"status":  value.Status(status),
		"rule":    value.String(string(rule)),
		"goal":    value.String(goal),
		"cert":    value.CertObl(obl),
		"witness": value.String(witness),
	}, []string{"status", "rule", "goal", "cert", "witness"})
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
