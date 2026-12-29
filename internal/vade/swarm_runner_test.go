package vade

import (
	"context"
	"os"
	"os/exec"
	"path/filepath"
	"testing"
)

func TestSwarmDiscoveryConcurrentOfflineAndConflictRetry(t *testing.T) {
	home := t.TempDir()
	outDir := t.TempDir()
	srv, err := NewChamberUIServer(home)
	if err != nil {
		t.Fatalf("NewChamberUIServer: %v", err)
	}
	rep, err := RunSwarmDiscovery(context.Background(), SwarmRunOptions{
		Home:               home,
		OutDir:             outDir,
		Workers:            4,
		ESMinPrime:         137,
		ESCount:            3,
		CollatzMaxK:        5,
		VerifyLean:         false,
		InjectConflictTest: true,
		Chamber:            srv,
	})
	if err != nil {
		t.Fatalf("RunSwarmDiscovery offline: %v", err)
	}
	if rep.MergedItems != rep.TotalItems || rep.FailedItems != 0 || rep.TotalItems != 7 {
		t.Fatalf("expected 7/7 merged, got merged=%d total=%d failed=%d", rep.MergedItems, rep.TotalItems, rep.FailedItems)
	}
	if rep.TotalConflictRetries < 1 {
		t.Fatalf("expected >= 1 conflict retry from InjectConflictTest, got %d", rep.TotalConflictRetries)
	}
	if rep.OpenConjectureCount != 12 || !rep.OpenConjectureHonesty {
		t.Fatalf("expected 12/12 OPEN_UNSOLVED, got %+v", rep)
	}
	if rep.MainBranchHead == "" {
		t.Fatal("expected non-empty main branch head")
	}
	srv.mu.Lock()
	spanCount := len(srv.spans)
	srv.mu.Unlock()
	if spanCount < 8 {
		t.Fatalf("expected >= 8 OTLP spans streamed to chamber-ui (1 root + 7 workers), got %d", spanCount)
	}
	if _, err := os.Stat(filepath.Join(outDir, "swarm-run-report.json")); err != nil {
		t.Fatalf("expected swarm-run-report.json: %v", err)
	}
}

func TestSwarmDiscoveryLiveLeanAndAuditBundle(t *testing.T) {
	if testing.Short() || os.Getenv("NOETHER_FAST_TESTS") == "1" {
		t.Skip("skipping live Lean 4 swarm discovery test in short/fast mode")
	}
	leanBin, err := exec.LookPath("lean")
	if err != nil {
		t.Skip("lean not installed; skipping live Lean 4 swarm discovery test")
	}
	home := t.TempDir()
	outDir := t.TempDir()
	bundlePath := filepath.Join(t.TempDir(), "swarm-audit.tar.gz")
	srv, err := NewChamberUIServer(home)
	if err != nil {
		t.Fatalf("NewChamberUIServer: %v", err)
	}

	rep, err := RunSwarmDiscovery(context.Background(), SwarmRunOptions{
		Home:             home,
		OutDir:           outDir,
		LakeDir:          "../../substrate",
		LeanBin:          leanBin,
		Workers:          2,
		ESMinPrime:       137,
		ESCount:          2,
		CollatzMaxK:      4,
		VerifyLean:       true,
		ExportBundlePath: bundlePath,
		Chamber:          srv,
	})
	if err != nil {
		t.Fatalf("RunSwarmDiscovery live Lean: %v", err)
	}
	if rep.MergedItems != 5 || rep.FailedItems != 0 || rep.NonStandardAxioms != 0 || !rep.OpenConjectureHonesty {
		t.Fatalf("unexpected live swarm report: %+v", rep)
	}
	if rep.ExportedBundleSHA256 == "" {
		t.Fatal("expected exported audit bundle SHA256")
	}

	// Independently audit the bundle after deleting the swarm home.
	if err := os.RemoveAll(home); err != nil {
		t.Fatal(err)
	}
	auditRep, err := AuditBundle(context.Background(), AuditVerifyOptions{
		BundlePath: bundlePath,
		LakeDir:    "../../substrate",
		LeanBin:    leanBin,
		VerifyLean: true,
	})
	if err != nil || !auditRep.Verified || !auditRep.LeanRebuilt || auditRep.NonStandardAxioms != 0 || len(auditRep.ModulesVerified) != 5 {
		t.Fatalf("AuditBundle of swarm bundle failed: err=%v rep=%+v", err, auditRep)
	}
}
