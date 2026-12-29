package vade

import (
	"context"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"
)

func TestExportAndVerifyTheoryBundleDetectsTamper(t *testing.T) {
	if testing.Short() || os.Getenv("NOETHER_FAST_TESTS") == "1" {
		t.Skip("skipping live Lean 4 test in short/fast mode")
	}
	leanBin, err := exec.LookPath("lean")
	if err != nil {
		t.Skip("lean not installed on PATH")
	}

	lib := NewLemmaLibrary()
	LoadPreludeInto(lib)

	dir := t.TempDir()
	theoryPath := filepath.Join(dir, "NoetherCore.lean")
	manifestPath := filepath.Join(dir, "NoetherCore.lean.bundle.json")

	manifest, err := ExportTheoryBundle(context.Background(), lib, leanBin, theoryPath, manifestPath)
	if err != nil {
		t.Fatalf("ExportTheoryBundle failed: %v", err)
	}
	if manifest.TheoremCount < 41 || manifest.TheorySHA256 == "" {
		t.Fatalf("unexpected manifest: count=%d sha=%q", manifest.TheoremCount, manifest.TheorySHA256)
	}

	// Clean zero-trust verification must pass.
	vrep, err := VerifyTheoryBundle(context.Background(), manifestPath, leanBin)
	if err != nil {
		t.Fatalf("VerifyTheoryBundle failed on untampered bundle: %v", err)
	}
	if !vrep.SHA256Match || !vrep.PurityPassed || !vrep.LeanVerified || !vrep.AxiomsClean || vrep.TheoremCount != manifest.TheoremCount {
		t.Fatalf("unexpected verify report: %+v", vrep)
	}

	// Tamper with 1 byte of the theory file; VerifyTheoryBundle MUST reject it!
	raw, err := os.ReadFile(theoryPath)
	if err != nil {
		t.Fatalf("read theory: %v", err)
	}
	if err := os.WriteFile(theoryPath, append(raw, '\n'), 0o644); err != nil {
		t.Fatalf("tamper theory: %v", err)
	}
	if _, err := VerifyTheoryBundle(context.Background(), manifestPath, leanBin); err == nil || !strings.Contains(err.Error(), "SHA-256 mismatch") {
		t.Fatalf("expected SHA-256 mismatch error on tampered theory, got: %v", err)
	}
}
