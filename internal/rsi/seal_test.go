package rsi

import (
	"os"
	"path/filepath"
	"testing"

	"noether/internal/swarm"
)

// RSI's default proposer is repair.Attempt, so it inherits the seal: an escape fixture yields no
// patch (and no host file), a normal fixture is still repaired.
func TestDefaultProposerInheritsRepairSeal(t *testing.T) {
	if !swarm.DetectIsolationMode().IsBwrapFS() {
		t.Skip("bwrap filesystem sandbox unavailable; repair (and so RSI) fails closed")
	}
	dir := t.TempDir()
	leak := filepath.Join(dir, "rsi-leak.svg")
	esc := filepath.Join(dir, "esc.noe")
	os.WriteFile(esc, []byte("plot_svg(\""+leak+"\", \"<svg/>\")\n"), 0o644)
	patches, err := DefaultProposer(1, []swarm.TargetResult{{Target: esc}, {Target: "../../testdata/fail/14_sandbox_escape_plot_svg.noe"}}, nil)
	if err != nil || len(patches) != 0 {
		t.Fatalf("escape fixtures must yield no patch: %v err=%v", patches, err)
	}
	if _, err := os.Stat(leak); err == nil {
		t.Fatal("RSI proposer made repair write to the host")
	}
	patches, err = DefaultProposer(1, []swarm.TargetResult{{Target: "../../testdata/fail/01_unit_mismatch_kepler.noe"}}, nil)
	if err != nil || len(patches) != 1 {
		t.Fatalf("kepler should still be repaired through the sealed engine: %v err=%v", patches, err)
	}
}
