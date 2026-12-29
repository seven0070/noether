package vade

import (
	"context"
	"os"
	"os/exec"
	"testing"
)

func TestChamberControlTelemetryAndGateFlow(t *testing.T) {
	home := t.TempDir()
	srv, err := NewChamberUIServer(home)
	if err != nil {
		t.Fatalf("NewChamberUIServer: %v", err)
	}
	tracer := NewAgentTelemetryTracer("noether", "41.0.0", 41)
	sp := tracer.StartSpan("", "discover.frontier", map[string]any{"domain": "erdos_straus"})
	sp.End(true, "ok", nil)

	streamed := StreamTracerToChamber(tracer, srv)
	if streamed != 1 {
		t.Fatalf("expected 1 streamed span, got %d", streamed)
	}
	srv.mu.Lock()
	gotSpans := len(srv.spans)
	srv.mu.Unlock()
	if gotSpans != 1 {
		t.Fatalf("expected 1 span in chamber server, got %d", gotSpans)
	}

	// Reject flow must NOT touch $NOETHER_HOME/library/.
	item, err := EnqueueLibraryApproval(srv, LibraryModuleSpec{
		Name:   "RejectedHelper",
		Source: "theorem rejected_ok : (1 : Nat) = 1 := rfl\n",
		Domain: "test",
	})
	if err != nil {
		t.Fatalf("EnqueueLibraryApproval: %v", err)
	}
	if _, err := DecideLibraryApproval(context.Background(), srv, item.ID, "REJECTED", home, LibraryPromoteOptions{}); err != nil {
		t.Fatalf("DecideLibraryApproval REJECTED: %v", err)
	}
	if st := InspectVerifiedLibrary(home); st.Initialized {
		t.Fatal("rejected library proposal must not initialize or modify library")
	}

	// RefreshChamberFromLibrary loads pinned substrate modules even before runtime library init.
	count, err := RefreshChamberFromLibrary(srv, home, "../../substrate")
	if err != nil || count < 10 {
		t.Fatalf("expected pinned substrate modules in graph, got count=%d err=%v", count, err)
	}
}

func TestChamberControlApprovePromotesLiveLean(t *testing.T) {
	if testing.Short() || os.Getenv("NOETHER_FAST_TESTS") == "1" {
		t.Skip("skipping live Lean 4 approval test in short/fast mode")
	}
	leanBin, err := exec.LookPath("lean")
	if err != nil {
		t.Skip("lean not installed; skipping live Lean 4 approval test")
	}
	home := t.TempDir()
	srv, err := NewChamberUIServer(home)
	if err != nil {
		t.Fatalf("NewChamberUIServer: %v", err)
	}
	item, err := EnqueueLibraryApproval(srv, LibraryModuleSpec{
		Name:   "FrontierESMod101",
		Source: FrontierESMod101Source(),
		Domain: "erdos_straus",
	})
	if err != nil {
		t.Fatalf("EnqueueLibraryApproval: %v", err)
	}
	res, err := DecideLibraryApproval(context.Background(), srv, item.ID, "APPROVED", home, LibraryPromoteOptions{
		LeanBin: leanBin,
		LakeDir: "../../substrate",
	})
	if err != nil || res == nil || !res.Promoted {
		t.Fatalf("DecideLibraryApproval APPROVED failed: res=%+v err=%v", res, err)
	}
	srv.mu.Lock()
	found := false
	for _, l := range srv.lemmas {
		if l.Name == "FrontierESMod101" && l.Status == "VERIFIED_LIBRARY" {
			found = true
		}
	}
	srv.mu.Unlock()
	if !found {
		t.Fatal("expected FrontierESMod101 to appear in chamber-ui graph after approval")
	}
}
