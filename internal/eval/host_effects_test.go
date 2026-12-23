package eval

import (
	"strings"
	"testing"

	"noether/internal/diag"
	"noether/internal/value"
)

// withProbeBuiltin declares a synthetic host-writing builtin (NOT plot_svg) in the effect table and
// registers it through the same extension point real builtins use. It returns a flag that records
// whether the builtin body ever ran.
func withProbeBuiltin(t *testing.T, name string) *bool {
	t.Helper()
	ran := new(bool)
	hostEffects[name] = HostEffectFSWrite
	extraBuiltinInstallers = append(extraBuiltinInstallers, func(e *Evaluator, reg func(string, value.BuiltinFunc)) {
		reg(name, func(ctx *value.CallContext, args []value.Value) (value.Value, error) {
			*ran = true
			return value.Unit(), nil
		})
	})
	n := len(extraBuiltinInstallers)
	t.Cleanup(func() {
		delete(hostEffects, name)
		extraBuiltinInstallers = extraBuiltinInstallers[:n-1]
	})
	return ran
}

func callBuiltin(t *testing.T, e *Evaluator, name string, meter *value.Meter) error {
	t.Helper()
	v, ok := e.Global.Lookup(name)
	if !ok {
		t.Fatalf("builtin %s not registered", name)
	}
	b := v.(*value.BuiltinVal)
	_, err := b.Fn(&value.CallContext{Span: diag.Span{}, Meter: meter}, []value.Value{value.StringVal{V: "/tmp/never"}})
	return err
}

func TestSandboxDeniesAnyDeclaredHostEffectBuiltin(t *testing.T) {
	ran := withProbeBuiltin(t, "zz_probe_write")

	// sandboxed: denied by the registry wrapper, the body never runs
	e := NewEvaluator(Options{Sandbox: true})
	err := callBuiltin(t, e, "zz_probe_write", e.Meter)
	if err == nil || !strings.Contains(err.Error(), "E_SANDBOX_DENIED") || !strings.Contains(err.Error(), "zz_probe_write()") {
		t.Fatalf("sandboxed call must fail with E_SANDBOX_DENIED naming the builtin, got %v", err)
	}
	if *ran {
		t.Fatal("builtin body executed inside the sandbox")
	}

	// sandbox signalled only through the call's meter (par workers, VM bridge) is also denied
	free := NewEvaluator(Options{})
	m := value.NewMeter(1000)
	m.Sandbox = true
	if err := callBuiltin(t, free, "zz_probe_write", m); err == nil || !strings.Contains(err.Error(), "E_SANDBOX_DENIED") {
		t.Fatalf("meter-sandboxed call must be denied, got %v", err)
	}
	if *ran {
		t.Fatal("builtin body executed under a sandboxed meter")
	}

	// not sandboxed: the builtin really is a live host writer (the denial above is not vacuous)
	if err := callBuiltin(t, free, "zz_probe_write", free.Meter); err != nil || !*ran {
		t.Fatalf("unsandboxed call should run the body: err=%v ran=%v", err, *ran)
	}

	// SandboxDenial is the single decision point shared with the VM
	if SandboxDenial("zz_probe_write", diag.Span{}) == nil || !IsHostEffectBuiltin("zz_probe_write") {
		t.Fatal("SandboxDenial/IsHostEffectBuiltin disagree with the table")
	}
}

func TestSandboxDenialIsDerivedFromTableOnly(t *testing.T) {
	if SandboxDenial("println", diag.Span{}) != nil || SandboxDenial("plot_curve_svg", diag.Span{}) != nil {
		t.Fatal("builtins without a declared host effect must not be denied")
	}
	for name := range HostEffectBuiltins() {
		if err := SandboxDenial(name, diag.Span{}); err == nil || !strings.Contains(err.Error(), "E_SANDBOX_DENIED") {
			t.Errorf("%s is in the table but SandboxDenial does not deny it: %v", name, err)
		}
		e := NewEvaluator(Options{Sandbox: true})
		if err := callBuiltin(t, e, name, e.Meter); err == nil || !strings.Contains(err.Error(), "E_SANDBOX_DENIED") {
			t.Errorf("%s: registry builtin is not wrapped with the denial: %v", name, err)
		}
	}
	// message compatibility for plot_svg
	if err := SandboxDenial("plot_svg", diag.Span{}); err == nil || !strings.Contains(err.Error(), "plot_svg() is denied in sandbox mode (filesystem write disabled)") {
		t.Fatalf("plot_svg denial message changed: %v", err)
	}
}
