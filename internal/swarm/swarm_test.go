package swarm

import (
	"testing"

	"noether/internal/kernel"
)

func TestSwarmParallelVerifyAndRepair(t *testing.T) {
	targets := []string{
		"../../examples/02_sos_and_quintic_root.noe",
		"../../testdata/fail/01_unit_mismatch_kepler.noe",
	}
	rep := Run(targets, 2)
	if rep.TotalTargets != 2 || rep.VerifiedClean != 2 || rep.AutoRepaired != 1 || rep.StillRefuted != 0 {
		t.Fatalf("unexpected swarm report: %+v", rep)
	}
	if rep.OverallStatus == kernel.StatusRefuted {
		t.Fatalf("expected non-refuted swarm status, got %s", rep.OverallStatus)
	}
}
