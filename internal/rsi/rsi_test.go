package rsi

import (
	"testing"

	"noether/internal/kernel"
)

func TestRSICyclePromotesVerifiedRepair(t *testing.T) {
	rep := RunCycle(1, []string{
		"../../examples/02_sos_and_quintic_root.noe",
		"../../testdata/fail/01_unit_mismatch_kepler.noe",
	}, 2)
	if rep.PromotedRepairs != 1 || rep.RolledBack != 0 || rep.OverallStatus == kernel.StatusRefuted {
		t.Fatalf("unexpected RSI cycle report: %+v", rep)
	}
}
