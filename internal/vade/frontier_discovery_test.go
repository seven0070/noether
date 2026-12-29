package vade

import (
	"context"
	"math"
	"os"
	"os/exec"
	"path/filepath"
	"testing"
)

func TestFrontierDiscoveryTower30MathAndAdversarialNoLean(t *testing.T) {
	ctx := context.Background()
	outDir := t.TempDir()

	tower, err := SynthesizeErdosStraus30PrimeTower(ctx, ErdosStraus30TowerOptions{
		OutDir:     filepath.Join(outDir, "tower"),
		VerifyLean: false,
	})
	if err != nil {
		t.Fatalf("SynthesizeErdosStraus30PrimeTower failed: %v", err)
	}
	if tower.TotalPrimes != 30 || len(tower.Mod3Primes) != 20 || len(tower.Mod1Primes) != 10 {
		t.Fatalf("expected 30 primes (20 mod-3 + 10 mod-1), got total=%d mod3=%d mod1=%d",
			tower.TotalPrimes, len(tower.Mod3Primes), len(tower.Mod1Primes))
	}
	if tower.ModulusDigits != 57 {
		t.Fatalf("expected 57-digit modulus, got %d (%s)", tower.ModulusDigits, tower.TotalModulusStr)
	}
	if tower.Density <= 0.9995 || math.Abs(tower.Density-0.99953764) > 1e-6 {
		t.Fatalf("expected Density ~ 0.99953764 (> 0.9995), got %.8f", tower.Density)
	}
	if math.Abs(tower.HardReductionVsMordellPct-93.526964) > 0.01 {
		t.Fatalf("expected HardReductionVsMordellPct ~ 93.527%%, got %.6f%%", tower.HardReductionVsMordellPct)
	}
	if math.Abs(tower.HardReductionVsV32Pct-52.979498) > 0.01 {
		t.Fatalf("expected HardReductionVsV32Pct ~ 52.98%%, got %.6f%%", tower.HardReductionVsV32Pct)
	}
	if tower.ConjectureStatus != "OPEN_UNSOLVED" {
		t.Fatalf("expected ConjectureStatus=OPEN_UNSOLVED, got %q", tower.ConjectureStatus)
	}
	if _, err := os.Stat(tower.LeanModulePath); err != nil {
		t.Fatalf("expected generated Lean module at %q: %v", tower.LeanModulePath, err)
	}

	rep, err := RunFrontierDiscoverySession(ctx, FrontierDiscoveryOptions{
		Seed:           42,
		MaxRuns:        12,
		MaxWallSeconds: 60,
		VerifyLean:     false,
		OutDir:         filepath.Join(outDir, "session"),
	})
	if err != nil {
		t.Fatalf("RunFrontierDiscoverySession(VerifyLean=false) failed: %v", err)
	}
	if rep.Runs != 12 {
		t.Fatalf("expected Runs=12, got %d", rep.Runs)
	}
	if rep.FalsePromotions != 0 {
		t.Fatalf("expected FalsePromotions=0, got %d", rep.FalsePromotions)
	}
	if rep.AdversarialBlocked < 2 {
		t.Fatalf("expected AdversarialBlocked >= 2, got %d", rep.AdversarialBlocked)
	}
	if rep.Verdicts[string(DiscoveryVerdictCertified)] < 1 {
		t.Fatalf("expected CERTIFIED >= 1 in non-Lean mode, got verdicts=%v", rep.Verdicts)
	}
	if !rep.ReplayAllOK {
		t.Fatalf("expected ReplayAllOK=true on certified run %q", rep.ReplayRunID)
	}
	if rep.LedgerMerkleRoot == "" {
		t.Fatal("expected non-empty LedgerMerkleRoot")
	}
	if !rep.OpenConjectureHonesty {
		t.Fatal("expected OpenConjectureHonesty == true")
	}
	if len(rep.OpenConjectureStatuses) != 12 {
		t.Fatalf("expected 12 open conjectures, got %d", len(rep.OpenConjectureStatuses))
	}
	for k, v := range rep.OpenConjectureStatuses {
		if v != "OPEN_UNSOLVED" {
			t.Fatalf("OpenConjectureStatuses[%q] = %q, want OPEN_UNSOLVED", k, v)
		}
	}
	if _, err := os.Stat(rep.ReportPath); err != nil {
		t.Fatalf("expected report json at %q: %v", rep.ReportPath, err)
	}
	if _, err := os.Stat(rep.SummaryPath); err != nil {
		t.Fatalf("expected summary txt at %q: %v", rep.SummaryPath, err)
	}
}

func TestFrontierDiscoverySessionLiveLean(t *testing.T) {
	if testing.Short() || os.Getenv("NOETHER_FAST_TESTS") == "1" {
		t.Skip("skipping live Lean 4 test in short/fast mode")
	}
	leanBin, err := exec.LookPath("lean")
	if err != nil {
		t.Skipf("lean binary not in PATH, skipping live Lean frontier discovery test: %v", err)
	}

	lakeDir := ""
	if wd, werr := os.Getwd(); werr == nil {
		cand := filepath.Join(wd, "..", "..", "substrate")
		if info, serr := os.Stat(cand); serr == nil && info.IsDir() {
			lakeDir = cand
		}
	}

	ctx := context.Background()
	outDir := t.TempDir()
	rep, err := RunFrontierDiscoverySession(ctx, FrontierDiscoveryOptions{
		Seed:           42,
		MaxRuns:        12,
		MaxWallSeconds: 120,
		VerifyLean:     true,
		OutDir:         outDir,
		LeanBin:        leanBin,
		LakeDir:        lakeDir,
	})
	if err != nil {
		t.Fatalf("RunFrontierDiscoverySession(VerifyLean=true) failed: %v", err)
	}
	if rep.Tower30 == nil || !rep.Tower30.LeanVerified || !rep.Tower30.SoundnessGatePassed {
		t.Fatalf("expected Tower30 LeanVerified & SoundnessGatePassed, got %+v", rep.Tower30)
	}
	if rep.FalsePromotions != 0 {
		t.Fatalf("expected FalsePromotions=0, got %d", rep.FalsePromotions)
	}
	if rep.AdversarialBlocked < 1 {
		t.Fatalf("expected AdversarialBlocked >= 1, got %d", rep.AdversarialBlocked)
	}
	if rep.Verdicts[string(DiscoveryVerdictProved)] < 2 {
		t.Fatalf("expected Verdicts[PROVED] >= 2, got %v", rep.Verdicts)
	}
	if rep.Verdicts[string(DiscoveryVerdictUnknown)] != 0 {
		t.Fatalf("expected Verdicts[UNKNOWN] == 0 in live Lean session, got %v", rep.Verdicts)
	}
	if !rep.ReplayAllOK {
		t.Fatalf("expected ReplayAllOK == true (run=%q)", rep.ReplayRunID)
	}
	if !rep.AllSoundnessGatesPassed {
		t.Fatalf("expected AllSoundnessGatesPassed == true, got report=%+v", rep)
	}
	if !rep.OpenConjectureHonesty || len(rep.OpenConjectureStatuses) != 12 {
		t.Fatalf("expected OpenConjectureHonesty == true with 12 conjectures, got %t (%d)",
			rep.OpenConjectureHonesty, len(rep.OpenConjectureStatuses))
	}
	for k, v := range rep.OpenConjectureStatuses {
		if v != "OPEN_UNSOLVED" {
			t.Fatalf("OpenConjectureStatuses[%q] = %q, want OPEN_UNSOLVED", k, v)
		}
	}
}
