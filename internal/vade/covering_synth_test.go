package vade

import (
	"context"
	"encoding/json"
	"os"
	"path/filepath"
	"reflect"
	"strings"
	"testing"
)

func TestCoveringSynthErdosStraus840LiveLean(t *testing.T) {
	leanBin := findLeanBinary(t)
	outDir := t.TempDir()

	rep, err := SynthesizeErdosStrausCovering(context.Background(), CoveringSynthOptions{
		ErdosStrausModulus: 840,
		VerifyLean:         true,
		OutDir:             outDir,
		LeanBin:            leanBin,
		LakeDir:            filepath.Join("..", "..", "substrate"),
	})
	if err != nil {
		t.Fatalf("SynthesizeErdosStrausCovering(840) failed: %v", err)
	}

	if rep.Modulus != 840 || rep.TotalClasses != 840 {
		t.Fatalf("unexpected modulus/total: %d/%d", rep.Modulus, rep.TotalClasses)
	}
	if rep.CoveredCount != 834 {
		t.Fatalf("CoveredCount = %d, want 834", rep.CoveredCount)
	}
	wantUncovered := []int{1, 121, 169, 289, 361, 529}
	if !reflect.DeepEqual(rep.UncoveredResidues, wantUncovered) {
		t.Fatalf("UncoveredResidues = %v, want %v", rep.UncoveredResidues, wantUncovered)
	}
	if rep.Density < 0.9928 || rep.Density > 0.9929 {
		t.Fatalf("Density = %.6f, want ~0.992857", rep.Density)
	}
	if len(rep.Identities) == 0 {
		t.Fatal("expected non-empty Identities")
	}
	for _, id := range rep.Identities {
		if !id.SymbolicVerified {
			t.Fatalf("identity %+v not symbolically verified", id)
		}
		if id.CoversCount <= 0 {
			t.Fatalf("identity %+v covers 0 classes", id)
		}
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
		t.Fatalf("expected Lean module at %q: %v", rep.LeanModulePath, err)
	}
}

func TestCoveringSynthCollatzTerras1024LiveLean(t *testing.T) {
	leanBin := findLeanBinary(t)
	outDir := t.TempDir()

	rep, err := SynthesizeCollatzTerrasCovering(context.Background(), CoveringSynthOptions{
		CollatzBits: 10,
		VerifyLean:  true,
		OutDir:      outDir,
		LeanBin:     leanBin,
		LakeDir:     filepath.Join("..", "..", "substrate"),
	})
	if err != nil {
		t.Fatalf("SynthesizeCollatzTerrasCovering(bits=10) failed: %v", err)
	}

	if rep.Bits != 10 || rep.Modulus != 1024 || rep.TotalClasses != 1024 {
		t.Fatalf("unexpected bits/modulus/total: %d/%d/%d", rep.Bits, rep.Modulus, rep.TotalClasses)
	}
	if rep.ContractingCount != 960 {
		t.Fatalf("ContractingCount = %d, want 960", rep.ContractingCount)
	}
	if rep.RemainingHardCount != 64 {
		t.Fatalf("RemainingHardCount = %d, want 64", rep.RemainingHardCount)
	}
	if rep.MaxDepth != 10 {
		t.Fatalf("MaxDepth = %d, want 10", rep.MaxDepth)
	}
	if rep.BaselineBits8Density != 237.0/256.0 {
		t.Fatalf("BaselineBits8Density = %.8f, want %.8f", rep.BaselineBits8Density, 237.0/256.0)
	}
	if rep.Density <= rep.BaselineBits8Density || rep.DensityGain <= 0 {
		t.Fatalf("expected bits=10 density (%.6f) to strictly beat bits=8 baseline (%.6f), gain=%.6f",
			rep.Density, rep.BaselineBits8Density, rep.DensityGain)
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
		t.Fatalf("expected Lean module at %q: %v", rep.LeanModulePath, err)
	}
}

func TestCoveringSynthCampaignLiveLean(t *testing.T) {
	leanBin := findLeanBinary(t)
	outDir := t.TempDir()

	rep, err := RunCoveringResearchCampaign(context.Background(), CoveringSynthOptions{
		Target:             "all",
		ErdosStrausModulus: 840,
		CollatzBits:        10,
		VerifyLean:         true,
		OutDir:             outDir,
		LeanBin:            leanBin,
		LakeDir:            filepath.Join("..", "..", "substrate"),
	})
	if err != nil {
		t.Fatalf("RunCoveringResearchCampaign failed: %v", err)
	}

	if rep.ToolchainID == "" {
		t.Fatal("expected non-empty ToolchainID")
	}
	if !rep.AllSoundnessGatesPassed {
		t.Fatal("expected AllSoundnessGatesPassed == true")
	}
	if !rep.OpenConjectureHonesty {
		t.Fatal("expected OpenConjectureHonesty == true")
	}
	if rep.ErdosStraus == nil || rep.Collatz == nil {
		t.Fatalf("expected both ErdosStraus and Collatz reports, got es=%v col=%v", rep.ErdosStraus, rep.Collatz)
	}
	if len(rep.ManifestSHA256) != 64 {
		t.Fatalf("expected 64-char hex ManifestSHA256, got %q", rep.ManifestSHA256)
	}
	manifestBytes, err := os.ReadFile(rep.ManifestPath)
	if err != nil {
		t.Fatalf("read covering_manifest.json: %v", err)
	}
	var parsed CoveringCampaignReport
	if err := json.Unmarshal(manifestBytes, &parsed); err != nil {
		t.Fatalf("unmarshal covering_manifest.json: %v", err)
	}
	if parsed.ManifestSHA256 != rep.ManifestSHA256 {
		t.Fatalf("manifest SHA mismatch: %q != %q", parsed.ManifestSHA256, rep.ManifestSHA256)
	}
	mdBytes, err := os.ReadFile(rep.ReportMDPath)
	if err != nil {
		t.Fatalf("read covering_report.md: %v", err)
	}
	if !strings.Contains(string(mdBytes), "OPEN_UNSOLVED") {
		t.Fatal("expected covering_report.md to contain OPEN_UNSOLVED")
	}
}

func TestCoveringSynthValidationErrors(t *testing.T) {
	if _, err := SynthesizeErdosStrausCovering(context.Background(), CoveringSynthOptions{ErdosStrausModulus: 1}); err == nil {
		t.Fatal("expected error for ErdosStrausModulus=1")
	}
	if _, err := SynthesizeCollatzTerrasCovering(context.Background(), CoveringSynthOptions{CollatzBits: 13}); err == nil {
		t.Fatal("expected error for CollatzBits=13")
	}
	if _, err := RunCoveringResearchCampaign(context.Background(), CoveringSynthOptions{Target: "invalid"}); err == nil {
		t.Fatal("expected error for invalid target")
	}
}
