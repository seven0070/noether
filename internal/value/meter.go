package value

import (
	"context"
	"fmt"
	"math"

	"noether/internal/diag"
)

func timeoutErr(ctx context.Context, span diag.Span) error {
	return &diag.RuntimeError{
		Diag: diag.Diagnostic{
			Code:     "E_TIMEOUT",
			Severity: "error",
			Span:     span,
			Message:  fmt.Sprintf("execution timed out or canceled: %v", ctx.Err()),
			Hint:     "increase timeout or simplify the computation",
		},
	}
}

// DefaultMaxSteps is the default execution step budget when MaxSteps <= 0 is not set explicitly.
const DefaultMaxSteps int64 = 10_000_000

// OpKind identifies a fixed-slot operation counter for zero-hashing hot loops.
type OpKind uint8

const (
	OpAdd OpKind = iota
	OpSub
	OpMul
	OpDiv
	OpMod
	OpPow
	OpCmp
	OpCall
	OpIndex
	OpSat
	OpSim
	OpSym
	OpCount
)

// String returns the canonical Meter.Ops key matching eval and vm.
func (op OpKind) String() string {
	switch op {
	case OpAdd:
		return "+"
	case OpSub:
		return "-"
	case OpMul:
		return "*"
	case OpDiv:
		return "/"
	case OpMod:
		return "%"
	case OpPow:
		return "^"
	case OpCmp:
		return "cmp"
	case OpCall:
		return "call"
	case OpIndex:
		return "index"
	case OpSat:
		return "sat"
	case OpSim:
		return "sim"
	case OpSym:
		return "sym"
	default:
		return fmt.Sprintf("op(%d)", int(op))
	}
}

// NewMeter constructs a Meter with the given step limit (0 means unlimited).
func NewMeter(maxSteps int64) *Meter {
	return &Meter{
		MaxSteps: maxSteps,
		Ops:      make(map[string]int64),
	}
}

// Step increments the execution step counter and enforces MaxSteps.
func (m *Meter) Step(span diag.Span) error {
	if m == nil {
		return nil
	}
	if m.Ctx != nil {
		if err := m.Ctx.Err(); err != nil {
			return timeoutErr(m.Ctx, span)
		}
	}
	m.Steps++
	if m.MaxSteps > 0 && m.Steps > m.MaxSteps {
		return &diag.RuntimeError{
			Diag: diag.Diagnostic{
				Code:     "E_STEP_LIMIT",
				Severity: "error",
				Span:     span,
				Message:  fmt.Sprintf("execution step limit exceeded (%d steps)", m.MaxSteps),
				Hint:     "increase budget with --max-steps or reduce iteration/recursion count",
			},
		}
	}
	return nil
}

// AddSteps advances the step counter by n (for native fast-paths accounting).
func (m *Meter) AddSteps(n int64, span diag.Span) error {
	if m == nil {
		return nil
	}
	if m.Ctx != nil {
		if err := m.Ctx.Err(); err != nil {
			return timeoutErr(m.Ctx, span)
		}
	}
	if n <= 0 {
		return nil
	}
	m.Steps += n
	if m.MaxSteps > 0 && m.Steps > m.MaxSteps {
		return &diag.RuntimeError{
			Diag: diag.Diagnostic{
				Code:     "E_STEP_LIMIT",
				Severity: "error",
				Span:     span,
				Message:  fmt.Sprintf("execution step limit exceeded (%d steps)", m.MaxSteps),
				Hint:     "increase budget with --max-steps or reduce iteration/recursion count",
			},
		}
	}
	return nil
}

// AddAlloc records bytes allocated and enforces MaxAllocBytes (> 0) with E_OOM.
func (m *Meter) AddAlloc(bytes int64, span diag.Span) error {
	if m == nil || bytes <= 0 {
		return nil
	}
	if bytes > math.MaxInt64-m.AllocBytes {
		m.AllocBytes = math.MaxInt64
		if m.MaxAllocBytes > 0 {
			return &diag.RuntimeError{
				Diag: diag.Diagnostic{
					Code:     "E_OOM",
					Severity: "error",
					Span:     span,
					Message:  fmt.Sprintf("allocation budget exceeded (overflow > limit %d bytes)", m.MaxAllocBytes),
					Hint:     "reduce tensor/data size or increase allocation budget",
				},
			}
		}
		return nil
	}
	m.AllocBytes += bytes
	if m.MaxAllocBytes > 0 && m.AllocBytes > m.MaxAllocBytes {
		return &diag.RuntimeError{
			Diag: diag.Diagnostic{
				Code:     "E_OOM",
				Severity: "error",
				Span:     span,
				Message:  fmt.Sprintf("allocation budget exceeded (%d bytes > limit %d bytes)", m.AllocBytes, m.MaxAllocBytes),
				Hint:     "reduce tensor/data size or increase allocation budget",
			},
		}
	}
	return nil
}

// CountOp increments a named operation counter (e.g., "cmp", "mul", "div").
func (m *Meter) CountOp(name string) {
	if m == nil {
		return
	}
	if m.Ops == nil {
		m.Ops = make(map[string]int64)
	}
	m.Ops[name]++
}

// CountOpFast increments a fixed-slot operation counter with zero map hashing.
func (m *Meter) CountOpFast(op OpKind) {
	if m == nil || op >= OpCount {
		return
	}
	m.OpCounts[op]++
}

// FlushOps merges fixed-slot OpCounts into Ops and zeroes OpCounts.
func (m *Meter) FlushOps() {
	if m == nil {
		return
	}
	hasAny := false
	for i := OpKind(0); i < OpCount; i++ {
		if m.OpCounts[i] != 0 {
			hasAny = true
			break
		}
	}
	if !hasAny {
		return
	}
	if m.Ops == nil {
		m.Ops = make(map[string]int64, OpCount)
	}
	for i := OpKind(0); i < OpCount; i++ {
		if n := m.OpCounts[i]; n != 0 {
			m.Ops[i.String()] += n
			m.OpCounts[i] = 0
		}
	}
}

// MergeMeter deterministically merges steps, fixed op counters, named Ops, and
// AllocBytes from other into m (used for deterministic par_* worker merging).
func (m *Meter) MergeMeter(other *Meter) {
	if m == nil || other == nil {
		return
	}
	m.Steps += other.Steps
	if other.AllocBytes > math.MaxInt64-m.AllocBytes {
		m.AllocBytes = math.MaxInt64
	} else {
		m.AllocBytes += other.AllocBytes
	}
	for i := OpKind(0); i < OpCount; i++ {
		m.OpCounts[i] += other.OpCounts[i]
	}
	if len(other.Ops) > 0 {
		if m.Ops == nil {
			m.Ops = make(map[string]int64, len(other.Ops))
		}
		for k, v := range other.Ops {
			m.Ops[k] += v
		}
	}
}

// Reset zeroes all counters while preserving MaxSteps and MaxAllocBytes.
func (m *Meter) Reset() {
	if m == nil {
		return
	}
	m.Steps = 0
	m.AllocBytes = 0
	m.OpCounts = [OpCount]int64{}
	if m.Ops != nil {
		clear(m.Ops)
	}
}
