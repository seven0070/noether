package vm_test

import (
	"context"
	"os"
	"path/filepath"
	"strings"
	"testing"
	"time"

	"noether/internal/eval"
	"noether/internal/value"
	"noether/internal/vm"
)

func TestVMSandboxCtxTimeoutCancelsInfiniteLoop(t *testing.T) {
	ctx, cancel := context.WithTimeout(context.Background(), 30*time.Millisecond)
	defer cancel()

	src := `
let mut i = 0
while true {
	i = i + 1
}
`
	mustRunErrCode(t, src, vm.Options{
		Sandbox:  true,
		MaxSteps: 100_000_000,
		Ctx:      ctx,
	}, "E_TIMEOUT")
}

func TestVMSandboxBlocksPlotSVG(t *testing.T) {
	tmpSVG := filepath.Join(t.TempDir(), "vm_should_not_exist.svg")
	src := `plot_svg("` + filepath.ToSlash(tmpSVG) + `", "<svg/>")`

	// Blocked even when DomainCall comes from a sandboxed eval bridge.
	dc, dn, da := eval.NewVMDomainBridge(eval.Options{Sandbox: true})
	mustRunErrCode(t, src, vm.Options{
		Sandbox:     true,
		DomainCall:  dc,
		DomainNode:  dn,
		DomainArith: da,
	}, "E_SANDBOX_DENIED")
	if _, statErr := os.Stat(tmpSVG); !os.IsNotExist(statErr) {
		t.Fatalf("VM plot_svg created file %s inside sandbox", tmpSVG)
	}

	// Blocked directly at VM level even if DomainCall does not enforce Sandbox.
	mustRunErrCode(t, src, vm.Options{
		Sandbox: true,
		DomainCall: func(name string, ctx *value.CallContext, args []value.Value) (value.Value, bool, error) {
			return value.Unit(), true, nil
		},
	}, "E_SANDBOX_DENIED")
}

func TestVMSandboxMaxAllocBytesBlocksLargeTensorAndRange(t *testing.T) {
	ctx := context.Background()
	evalOpts := eval.Options{Sandbox: true, Ctx: ctx}
	dc, dn, da := eval.NewVMDomainBridge(evalOpts)
	mustRunErrCode(t, `let a = zeros([10000, 10000])`, vm.Options{
		Sandbox:     true,
		Ctx:         ctx,
		DomainCall:  dc,
		DomainNode:  dn,
		DomainArith: da,
	}, "E_OOM")

	mustRunErrCode(t, `let r = range(0, 100000)`, vm.Options{
		Sandbox:       true,
		MaxAllocBytes: 1024,
	}, "E_OOM")
}

func TestVMSandboxStdoutCap(t *testing.T) {
	var out strings.Builder
	src := `
println("0123456789")
println("0123456789")
println("0123456789")
`
	mustRunErrCode(t, src, vm.Options{
		Sandbox:        true,
		MaxStdoutBytes: 20,
		Stdout:         func(s string) { out.WriteString(s) },
	}, "E_STEP_LIMIT")
	if out.Len() > 20 {
		t.Fatalf("expected stdout capped at 20 bytes, got %d bytes", out.Len())
	}
}

func TestVMSandboxParMapSharesStepBudget(t *testing.T) {
	src := `
fn work(x) {
	let mut s = 0
	for i in 0..10 {
		s = s + x + i
	}
	return s
}
let out = par_map([1, 2, 3, 4, 5, 6, 7, 8], work, 64)
out
`
	dc, dn, da := eval.NewVMDomainBridge(eval.Options{Sandbox: true, MaxSteps: 120})
	mustRunErrCode(t, src, vm.Options{
		Sandbox:     true,
		MaxSteps:    120,
		DomainCall:  dc,
		DomainNode:  dn,
		DomainArith: da,
	}, "E_STEP_LIMIT")

	// Confirm error type is diag.RuntimeError when running with ample budget.
	dc2, dn2, da2 := eval.NewVMDomainBridge(eval.Options{Sandbox: true, MaxSteps: 100_000})
	res := mustRun(t, src, vm.Options{
		Sandbox:     true,
		MaxSteps:    100_000,
		DomainCall:  dc2,
		DomainNode:  dn2,
		DomainArith: da2,
	})
	if res.Meter.Steps <= 120 {
		t.Fatalf("expected shared VM steps > 120, got %d", res.Meter.Steps)
	}
}
