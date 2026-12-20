package eval

import (
	"context"

	"noether/internal/kernel"
	"noether/internal/value"
)

const (
	// DefaultSandboxMaxAllocBytes is the default allocation budget when Sandbox is true (256 MiB).
	DefaultSandboxMaxAllocBytes int64 = 256 << 20
	// DefaultSandboxMaxStdoutBytes is the default stdout output cap when Sandbox is true (1 MiB).
	DefaultSandboxMaxStdoutBytes int64 = 1 << 20
)

// Options configures execution limits, sandbox policy, and runtime contract checks.
type Options struct {
	MaxSteps         int64
	MaxDepth         int
	MaxAllocBytes    int64
	MaxStdoutBytes   int64
	Sandbox          bool
	Ctx              context.Context
	RuntimeContracts bool
	Stdout           func(s string)
}

// RunResult holds execution output, metering stats, and emitted proof obligations.
type RunResult struct {
	Value       value.Value
	Obligations []kernel.Obligation
	Meter       *value.Meter
}
