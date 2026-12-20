package value

import (
	"context"

	_ "noether/internal/ast"
	"noether/internal/diag"
	_ "noether/internal/dim"
	_ "noether/internal/kernel"
	_ "noether/internal/num"
	_ "noether/internal/sym"
)

// Kind identifies a runtime Value kind.
type Kind int

const (
	KindUnit Kind = iota
	KindBool
	KindInt
	KindRat
	KindFloat
	KindInterval
	KindQty
	KindDual
	KindSym
	KindString
	KindList
	KindTuple
	KindMap
	KindRecord
	KindADT
	KindFn
	KindBuiltin
	KindCert
	KindStatus
	KindComplex
	KindTensor
	KindTapeVar
)

// Value is the sealed interface implemented by all Noether runtime values.
type Value interface {
	Kind() Kind
	String() string
	isValue()
}

// Meter tracks execution steps, op counts, allocation budgets, and limits.
type Meter struct {
	Steps         int64
	MaxSteps      int64
	Ops           map[string]int64
	OpCounts      [OpCount]int64
	AllocBytes    int64
	MaxAllocBytes int64
	Ctx           context.Context
	Sandbox       bool
}

// CallContext provides span, step metering, and higher-order callback invocation to builtins.
type CallContext struct {
	Span   diag.Span
	Meter  *Meter
	Invoke func(fn Value, args []Value, span diag.Span) (Value, error)
}

// Env represents a lexical scope chain.
type Env struct {
	Parent   *Env
	bindings map[string]Binding
	frozen   bool
}

func NewEnv(parent *Env) *Env { return &Env{Parent: parent, bindings: make(map[string]Binding)} }
