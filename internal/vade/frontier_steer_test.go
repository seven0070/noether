package vade

import (
	"context"
	"encoding/json"
	"math"
	"os"
	"path/filepath"
	"strings"
	"testing"
)

func TestFrontierSteerExtendedErdosStrausLiveLean(t *testing.T) {
	leanBin := findLeanBinary(t)
	outDir := t.TempDir()

	rep, err := ComputeExtendedErdosStraus(context.Background(), FrontierSteerOptions{
		OutDir:     outDir,
		LeanBin:    leanBin,
		LakeDir:    filepath.Join("..", "..", "substrate"),
		VerifyLean: true,
	})
	if err != nil {
		t.Fatalf("ComputeExtendedErdosStraus failed: %v", err)
	}
	if rep.BaseModulus != 840 {
		t.Fatalf("BaseModulus = %d, want 840", rep.BaseModulus)
	}
	if rep.ExtendedModulus != 4037880 {
		t.Fatalf("ExtendedModulus = %d, want 4037880", rep.ExtendedModulus)
	}
	if rep.CoveredCount != 4024056 || rep.UncoveredCount != 13824 {
		t.Fatalf("covered/uncovered = %d/%d, want 4024056/13824", rep.CoveredCount, rep.UncoveredCount)
	}
	wantDensity := 4024056.0 / 4037880.0
	if math.Abs(rep.Density-wantDensity) > 1e-12 {
		t.Fatalf("Density = %.12f, want %.12f", rep.Density, wantDensity)
	}
	if rep.DensityGain <= 0 {
		t.Fatalf("DensityGain = %.8f, want > 0", rep.DensityGain)
	}
	wantRed := (1.0 - (13824.0/4037880.0)/(6.0/840.0)) * 100.0
	if math.Abs(rep.HardReductionPct-wantRed) > 1e-9 {
		t.Fatalf("HardReductionPct = %.6f, want %.6f", rep.HardReductionPct, wantRed)
	}
	if !rep.LeanVerified {
		t.Fatal("expected LeanVerified == true")
	}
	if !rep.SoundnessGatePassed {
		t.Fatal("expected SoundnessGatePassed == true")
	}
	if rep.ConjectureStatus != "OPEN_UNSOLVED" {
		t.Fatalf("ConjectureStatus = %q, want OPEN_UNSOLVED", rep.ConjectureStatus)
	}
	if _, err := os.Stat(rep.LeanModulePath); err != nil {
		t.Fatalf("missing Lean module %q: %v", rep.LeanModulePath, err)
	}
}

func TestFrontierSteerCollatzBits13LiveLean(t *testing.T) {
	leanBin := findLeanBinary(t)
	outDir := t.TempDir()

	rep, err := fsSynthesizeCollatzTerrasExtended(context.Background(), FrontierSteerOptions{
		OutDir:      outDir,
		LeanBin:     leanBin,
		LakeDir:     filepath.Join("..", "..", "substrate"),
		CollatzBits: 13,
		VerifyLean:  true,
	})
	if err != nil {
		t.Fatalf("fsSynthesizeCollatzTerrasExtended(13) failed: %v", err)
	}
	if rep.Bits != 13 || rep.Modulus != 8192 || rep.TotalClasses != 8192 {
		t.Fatalf("unexpected bits/modulus/total: %d/%d/%d", rep.Bits, rep.Modulus, rep.TotalClasses)
	}
	if rep.ContractingCount != 7825 || rep.RemainingHardCount != 367 {
		t.Fatalf("contracting/hard = %d/%d, want 7825/367", rep.ContractingCount, rep.RemainingHardCount)
	}
	if rep.Density <= 0.95 {
		t.Fatalf("expected density > 0.95, got %.6f", rep.Density)
	}
	if rep.Density <= 960.0/1024.0 {
		t.Fatalf("expected density %.6f > bits=10 baseline %.6f", rep.Density, 960.0/1024.0)
	}
	if !rep.LeanVerified || !rep.SoundnessGatePassed {
		t.Fatalf("expected LeanVerified & SoundnessGatePassed, got lean=%v gate=%v", rep.LeanVerified, rep.SoundnessGatePassed)
	}
	if rep.ConjectureStatus != "OPEN_UNSOLVED" {
		t.Fatalf("ConjectureStatus = %q, want OPEN_UNSOLVED", rep.ConjectureStatus)
	}
}

func TestFrontierSteerCampaignLiveLean(t *testing.T) {
	leanBin := findLeanBinary(t)
	outDir := t.TempDir()
	subjectRoot := filepath.Join("..", "..")
	lakeDir := filepath.Join(subjectRoot, "substrate")

	rep, err := RunGoalSteeredFrontierCampaign(context.Background(), FrontierSteerOptions{
		SubjectRoot: subjectRoot,
		OutDir:      outDir,
		LeanBin:     leanBin,
		LakeDir:     lakeDir,
		CollatzBits: 13,
		VerifyLean:  true,
	})
	if err != nil {
		t.Fatalf("RunGoalSteeredFrontierCampaign failed: %v", err)
	}
	if !rep.GrowOriginalUntouched {
		t.Fatal("expected GrowOriginalUntouched == true")
	}
	if !rep.AllSoundnessGatesPassed {
		t.Fatal("expected AllSoundnessGatesPassed == true")
	}
	if !rep.OpenConjectureHonesty {
		t.Fatal("expected OpenConjectureHonesty == true")
	}
	if rep.OpenConjectureStatuses["erdos_straus"] != "OPEN_UNSOLVED" || rep.OpenConjectureStatuses["collatz"] != "OPEN_UNSOLVED" {
		t.Fatalf("unexpected open conjecture statuses: %v", rep.OpenConjectureStatuses)
	}
	if rep.ErdosStrausBase == nil || rep.ErdosStrausBase.CoveredCount != 834 {
		t.Fatalf("unexpected ErdosStrausBase: %+v", rep.ErdosStrausBase)
	}
	if rep.ErdosStrausExtended == nil || rep.ErdosStrausExtended.CoveredCount != 4024056 {
		t.Fatalf("unexpected ErdosStrausExtended: %+v", rep.ErdosStrausExtended)
	}
	if rep.CollatzExtended == nil || rep.CollatzExtended.ContractingCount != 7825 {
		t.Fatalf("unexpected CollatzExtended: %+v", rep.CollatzExtended)
	}
	if _, err := os.Stat(rep.GrowDashboardPath); err != nil {
		t.Fatalf("missing grow_dashboard.html at %q: %v", rep.GrowDashboardPath, err)
	}
	if _, err := os.Stat(rep.GrowStatePath); err != nil {
		t.Fatalf("missing grow_state.json at %q: %v", rep.GrowStatePath, err)
	}
	if len(rep.ManifestSHA256) != 64 {
		t.Fatalf("expected 64-char hex ManifestSHA256, got %q", rep.ManifestSHA256)
	}
	mfBytes, err := os.ReadFile(rep.ManifestPath)
	if err != nil {
		t.Fatalf("read manifest: %v", err)
	}
	var parsed FrontierSteerReport
	if err := json.Unmarshal(mfBytes, &parsed); err != nil {
		t.Fatalf("unmarshal manifest: %v", err)
	}
	if parsed.ManifestSHA256 != rep.ManifestSHA256 {
		t.Fatalf("manifest SHA mismatch: %q != %q", parsed.ManifestSHA256, rep.ManifestSHA256)
	}
	mdBytes, err := os.ReadFile(rep.ReportMDPath)
	if err != nil {
		t.Fatalf("read report md: %v", err)
	}
	if !strings.Contains(string(mdBytes), "OPEN_UNSOLVED") {
		t.Fatal("expected report markdown to contain OPEN_UNSOLVED")
	}
	if rep.GrowMetamorphoses < 1 {
		t.Fatalf("expected at least 1 real-wall Grow metamorphosis, got %d (form=%s)", rep.GrowMetamorphoses, rep.GrowFinalForm)
	}
}
