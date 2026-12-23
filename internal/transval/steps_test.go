package transval

import (
	"path/filepath"
	"testing"

	"noether/internal/kernel"
)

// TestStepsMeterWindowsMatchInterpreter checks the compiled steps() meter (a static model of the
// bytecode VM's opcode counts, internal/codegen/stepmodel.go) against the interpreter on programs
// that exercise calls, tail calls, recursion, nested if/else chains, loops, early returns and the
// LOOP_INC fast path.
func TestStepsMeterWindowsMatchInterpreter(t *testing.T) {
	if testing.Short() {
		t.Skip("skipped in -short mode")
	}
	bin := noetherBin(t)
	files, err := filepath.Glob(filepath.Join("testdata", "steps_meter_*.noe"))
	if err != nil || len(files) == 0 {
		t.Fatalf("no steps meter fixtures: %v", err)
	}
	br, err := ValidateBatch(bin, files, "")
	if err != nil {
		t.Fatal(err)
	}
	if len(br.Reports) != len(files) {
		t.Fatalf("expected %d reports, got %d", len(files), len(br.Reports))
	}
	for _, r := range br.Reports {
		t.Logf("%s: %s", r.File, r.VerifiedStatus)
		if r.VerifiedStatus != kernel.StatusChecked {
			t.Errorf("%s: %s: %s", r.File, r.VerifiedStatus, r.Detail)
		}
	}
}
