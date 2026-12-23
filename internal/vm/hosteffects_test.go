package vm_test

import (
	"os"
	"path/filepath"
	"strings"
	"testing"

	"noether/internal/eval"
	"noether/internal/value"
	"noether/internal/vm"
)

// The VM's own sandbox check must cover every builtin in the shared host-effect table (not just
// plot_svg), even when the DomainCall bridge would happily execute the call.
func TestVMSandboxDeniesEveryHostEffectBuiltinInTheTable(t *testing.T) {
	names := eval.HostWritingBuiltins()
	if len(names) == 0 {
		t.Fatal("host-effect table is empty")
	}
	for _, name := range names {
		target := filepath.Join(t.TempDir(), "vm_never_"+name)
		src := name + "(\"" + filepath.ToSlash(target) + "\", \"x\")"
		executed := false
		opts := vm.Options{
			Sandbox: true,
			DomainCall: func(n string, ctx *value.CallContext, args []value.Value) (value.Value, bool, error) {
				executed = true
				return value.Unit(), true, nil
			},
		}
		re := mustRunErrCode(t, src, opts, "E_SANDBOX_DENIED")
		if !strings.Contains(re.Diag.Message, name+"() is denied in sandbox mode") {
			t.Errorf("%s: unexpected message %q", name, re.Diag.Message)
		}
		if executed {
			t.Errorf("%s: the call reached the builtin bridge inside the sandbox", name)
		}
		if _, err := os.Stat(target); err == nil {
			t.Errorf("%s wrote to the host", name)
		}
	}
}
