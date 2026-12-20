package vm

import (
	"context"

	"noether/internal/ast"
	"noether/internal/kernel"
	"noether/internal/types"
	"noether/internal/value"
)

const (
	// DefaultMaxCallDepth guards against unbounded non-tail recursion.
	DefaultMaxCallDepth = 1024
	// DefaultSandboxMaxAllocBytes is the default allocation budget when Sandbox is true (256 MiB).
	DefaultSandboxMaxAllocBytes int64 = 256 << 20
	// DefaultSandboxMaxStdoutBytes is the default stdout output cap when Sandbox is true (1 MiB).
	DefaultSandboxMaxStdoutBytes int64 = 1 << 20
)

// Options configures bytecode VM execution limits, sandbox policy, and I/O hooks.
// Must remain decoupled from internal/eval for differential parity testing.
type Options struct {
	MaxSteps         int64
	MaxDepth         int
	MaxAllocBytes    int64
	MaxStdoutBytes   int64
	Sandbox          bool
	Ctx              context.Context
	RuntimeContracts bool
	Stdout           func(string)
	// DomainCall optionally handles domain/reason/builtin calls shared with tree-walker.
	// Return handled=true when the callback recognized and executed name.
	DomainCall func(name string, ctx *value.CallContext, args []value.Value) (value.Value, bool, error)
	// DomainNode optionally handles AST domain nodes (OpReason, OpTheorem, OpSolve,
	// OpSimulate, OpMech, OpQuant) using a materialized lexical *value.Env.
	// kind is one of: "reason", "theorem", "solve", "simulate", "mech", "quant".
	DomainNode func(kind string, node ast.Node, env *value.Env, ctx *value.CallContext, recordObl func(kernel.Obligation)) (value.Value, bool, error)
	// DomainArith optionally handles binary/unary operations on extension value kinds
	// (such as v2 ComplexVal, TensorVal, TapeVarVal) when decoupled from internal/eval.
	DomainArith func(op string, args []value.Value, ctx *value.CallContext) (value.Value, bool, error)
}

// RunResult matches eval.RunResult for differential parity checks.
type RunResult struct {
	Value       value.Value
	Obligations []kernel.Obligation
	Meter       *value.Meter
}

// Run compiles and executes a typed program on the Noether stack bytecode VM.
func Run(prog *types.TypedProgram, opts Options) (*RunResult, error) {
	cprog, err := Compile(prog, opts)
	if err != nil {
		return &RunResult{
			Value: value.Unit(),
			Meter: value.NewMeter(maxStepsOrDefault(opts.MaxSteps)),
		}, err
	}
	v := NewVM(opts)
	if prog != nil {
		v.Obligations = append(v.Obligations, prog.Obligations...)
	}
	val, runErr := v.ExecProgram(cprog)
	if runErr != nil {
		return &RunResult{
			Value:       value.Unit(),
			Obligations: v.Obligations,
			Meter:       v.Meter,
		}, runErr
	}
	return &RunResult{
		Value:       val,
		Obligations: v.Obligations,
		Meter:       v.Meter,
	}, nil
}

// RunTests loads top-level definitions and executes every `test "..." { ... }` declaration.
func RunTests(prog *types.TypedProgram, opts Options) (passed, failed int, err error) {
	cprog, err := Compile(prog, opts)
	if err != nil {
		return 0, 0, err
	}
	v := NewVM(opts)
	if prog != nil {
		v.Obligations = append(v.Obligations, prog.Obligations...)
	}
	if _, execErr := v.ExecProgram(cprog); execErr != nil {
		return 0, 0, execErr
	}
	return v.ExecTests(cprog)
}

// RunBench executes every `bench "..." { ... }` declaration `runs` times.
func RunBench(prog *types.TypedProgram, opts Options, runs int) error {
	if runs <= 0 {
		runs = 1
	}
	cprog, err := Compile(prog, opts)
	if err != nil {
		return err
	}
	v := NewVM(opts)
	if prog != nil {
		v.Obligations = append(v.Obligations, prog.Obligations...)
	}
	if _, execErr := v.ExecProgram(cprog); execErr != nil {
		return execErr
	}
	return v.ExecBenches(cprog, runs)
}

func maxStepsOrDefault(n int64) int64 {
	if n <= 0 {
		return value.DefaultMaxSteps
	}
	return n
}
