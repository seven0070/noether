package vade

import (
	"context"
	"os"
	"os/exec"
	"testing"
)

func TestFrontierCompoundingBeamLiveLean(t *testing.T) {
	if testing.Short() || os.Getenv("NOETHER_FAST_TESTS") == "1" {
		t.Skip("skipping live Lean 4 frontier beam test in short/fast mode")
	}
	leanBin, err := exec.LookPath("lean")
	if err != nil {
		t.Skip("lean not installed; skipping live Lean 4 frontier beam test")
	}
	home := t.TempDir()
	tracer := NewAgentTelemetryTracer("noether", "41.0.0", 41)
	rep, err := RunFrontierCompoundingBeam(
		context.Background(),
		home,
		leanBin,
		"../../substrate",
		DefaultFrontierBeamGoals(),
		tracer,
	)
	if err != nil {
		t.Fatalf("RunFrontierCompoundingBeam: %v", err)
	}
	if rep.Tried != 9 || rep.Kept != 3 || rep.Killed != 6 || rep.ChainDepth != 3 {
		t.Fatalf("unexpected frontier beam stats: tried=%d kept=%d killed=%d depth=%d",
			rep.Tried, rep.Kept, rep.Killed, rep.ChainDepth)
	}
	if tracer.SpanCount() < 1 {
		t.Fatalf("expected OTLP telemetry span from frontier beam")
	}
	status := InspectVerifiedLibrary(home)
	if !status.Initialized || status.ModuleCount != 3 || !status.Intact {
		t.Fatalf("unexpected active library after frontier beam: %+v", status)
	}
}
