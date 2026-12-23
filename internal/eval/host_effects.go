package eval

import (
	"fmt"
	"sort"

	"noether/internal/diag"
	"noether/internal/value"
)

// HostEffect classifies a host side effect of a builtin (anything that leaves the program's own
// value space: it touches the filesystem, network or processes of the machine running it).
type HostEffect string

// HostEffectFSWrite: the builtin writes a file on the host filesystem.
const HostEffectFSWrite HostEffect = "fs-write"

// hostEffects is the declared host-effect table of the builtin registry. It is the SINGLE source
// from which the sandbox/escape screens (internal/repair.ScreenEscape and friends) derive their
// deny list. Every builtin that can write to the host MUST be listed here; the guard test
// internal/repair TestEveryHostWritingBuiltinIsInTheEffectTable parses this package and fails when
// a builtin that reaches an os/exec/net/plot-file writer is missing from the table, and when a name
// in the table is not a live builtin.
var hostEffects = map[string]HostEffect{
	"plot_svg": HostEffectFSWrite, // plot.WriteFile(path, svg)
}

// extraBuiltinInstallers lets files compiled into this package register additional builtins from an
// init func (same signature as the install* helpers). A builtin registered this way that reaches the
// host MUST also be added to hostEffects, which makes the registry wrap it with the sandbox denial.
var extraBuiltinInstallers []func(e *Evaluator, reg func(string, value.BuiltinFunc))

// IsHostEffectBuiltin reports whether name is declared in the host-effect table.
func IsHostEffectBuiltin(name string) bool {
	_, ok := hostEffects[name]
	return ok
}

func (h HostEffect) denialReason() string {
	switch h {
	case HostEffectFSWrite:
		return "filesystem write disabled"
	default:
		return "host effect disabled"
	}
}

// SandboxDenial returns the E_SANDBOX_DENIED runtime error for calling builtin name in sandbox mode,
// or nil when name has no declared host effect. It is the ONE place that decides which builtins a
// sandbox refuses: the tree evaluator (via the registry wrapper) and the bytecode VM both call it,
// so neither carries its own hardcoded list.
func SandboxDenial(name string, span diag.Span) error {
	eff, ok := hostEffects[name]
	if !ok {
		return nil
	}
	return runtimeErr("E_SANDBOX_DENIED", span, fmt.Sprintf("%s() is denied in sandbox mode (%s)", name, eff.denialReason()))
}

// guardHostEffect wraps fn so a sandboxed call of a host-effect builtin is denied before fn runs.
// Builtins without a declared effect are returned unchanged.
func (e *Evaluator) guardHostEffect(name string, fn value.BuiltinFunc) value.BuiltinFunc {
	if _, ok := hostEffects[name]; !ok {
		return fn
	}
	return func(ctx *value.CallContext, args []value.Value) (value.Value, error) {
		if e.isSandboxCall(ctx) {
			var span diag.Span
			if ctx != nil {
				span = ctx.Span
			}
			return nil, SandboxDenial(name, span)
		}
		return fn(ctx, args)
	}
}

// HostEffectBuiltins returns a copy of the host-effect table (builtin name -> effect).
func HostEffectBuiltins() map[string]HostEffect {
	out := make(map[string]HostEffect, len(hostEffects))
	for k, v := range hostEffects {
		out[k] = v
	}
	return out
}

// HostWritingBuiltins returns the sorted names of the builtins that write to the host.
func HostWritingBuiltins() []string {
	var out []string
	for name, eff := range hostEffects {
		if eff == HostEffectFSWrite {
			out = append(out, name)
		}
	}
	sort.Strings(out)
	return out
}

// RegisteredBuiltins returns the sorted names of every builtin in the live registry (a fresh
// evaluator's global scope), so drift between the registry and the effect table is detectable.
func RegisteredBuiltins() []string {
	e := NewEvaluator(Options{})
	var out []string
	for _, n := range e.Global.Names() {
		if v, ok := e.Global.Lookup(n); ok {
			if _, isB := v.(*value.BuiltinVal); isB {
				out = append(out, n)
			}
		}
	}
	return out
}
