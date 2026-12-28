package vade

import (
	"context"
	"encoding/json"
	"math"
	"math/big"
	"os"
	"path/filepath"
	"strings"
	"testing"
)

func TestPrimeTowerValidation(t *testing.T) {
	cases := []struct {
		name   string
		primes []int
	}{
		{"composite", []int{15}},
		{"mod4_eq1", []int{13}},
		{"divides_840", []int{7}},
		{"duplicate", []int{11, 19, 11}},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			_, err := SynthesizeErdosStrausPrimeTower(context.Background(), PrimeTowerOptions{
				OutDir:     t.TempDir(),
				Primes:     tc.primes,
				VerifyLean: false,
			})
			if err == nil {
				t.Fatalf("expected validation error for %s (%v), got nil", tc.name, tc.primes)
			}
		})
	}
}

func TestPrimeTowerErdosStrausLiveLean(t *testing.T) {
	leanBin := findLeanBinary(t)
	outDir := t.TempDir()

	rep, err := SynthesizeErdosStrausPrimeTower(context.Background(), PrimeTowerOptions{
		OutDir:     outDir,
		LeanBin:    leanBin,
		LakeDir:    filepath.Join("..", "..", "substrate"),
		VerifyLean: true,
	})
	if err != nil {
		t.Fatalf("SynthesizeErdosStrausPrimeTower failed: %v", err)
	}
	if rep.BaseModulus != 840 {
		t.Fatalf("BaseModulus = %d, want 840", rep.BaseModulus)
	}
	if len(rep.Primes) != 8 || len(rep.PrimeDetails) != 8 {
		t.Fatalf("expected 8 default primes, got primes=%d details=%d", len(rep.Primes), len(rep.PrimeDetails))
	}

	wantMod := big.NewInt(840)
	for _, p := range []int{11, 19, 23, 31, 47, 59, 71, 79} {
		wantMod.Mul(wantMod, big.NewInt(int64(p)))
	}
	if rep.TotalModulusStr != wantMod.String() {
		t.Fatalf("TotalModulusStr = %s, want %s", rep.TotalModulusStr, wantMod.String())
	}
	if rep.Density <= 0.998 {
		t.Fatalf("Density = %.8f, want > 0.998", rep.Density)
	}
	if rep.HardReductionVsMordellPct <= 74.0 {
		t.Fatalf("HardReductionVsMordellPct = %.4f, want > 74.0", rep.HardReductionVsMordellPct)
	}
	if rep.HardReductionVsV29Pct <= 46.0 {
		t.Fatalf("HardReductionVsV29Pct = %.4f, want > 46.0", rep.HardReductionVsV29Pct)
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

func TestPrimeTowerCollatzBits15LiveLean(t *testing.T) {
	leanBin := findLeanBinary(t)
	outDir := t.TempDir()

	rep, err := ptSynthesizeCollatzTerrasTower(context.Background(), PrimeTowerOptions{
		OutDir:      outDir,
		LeanBin:     leanBin,
		LakeDir:     filepath.Join("..", "..", "substrate"),
		CollatzBits: 15,
		VerifyLean:  true,
	})
	if err != nil {
		t.Fatalf("ptSynthesizeCollatzTerrasTower(15) failed: %v", err)
	}
	if rep.Bits != 15 || rep.Modulus != 32768 || rep.TotalClasses != 32768 {
		t.Fatalf("unexpected bits/modulus/total: %d/%d/%d", rep.Bits, rep.Modulus, rep.TotalClasses)
	}
	if rep.ContractingCount != 31473 || rep.RemainingHardCount != 1295 {
		t.Fatalf("contracting/hard = %d/%d, want 31473/1295", rep.ContractingCount, rep.RemainingHardCount)
	}
	if rep.Density <= 0.96 {
		t.Fatalf("expected density > 0.96, got %.6f", rep.Density)
	}
	if !rep.LeanVerified || !rep.SoundnessGatePassed {
		t.Fatalf("expected LeanVerified & SoundnessGatePassed, got lean=%v gate=%v", rep.LeanVerified, rep.SoundnessGatePassed)
	}
	if rep.ConjectureStatus != "OPEN_UNSOLVED" {
		t.Fatalf("ConjectureStatus = %q, want OPEN_UNSOLVED", rep.ConjectureStatus)
	}
}

func TestPrimeTowerMultiFrontierCampaignLiveLean(t *testing.T) {
	leanBin := findLeanBinary(t)
	outDir := t.TempDir()
	subjectRoot := filepath.Join("..", "..")
	lakeDir := filepath.Join(subjectRoot, "substrate")

	rep, err := RunMultiFrontierTowerCampaign(context.Background(), PrimeTowerOptions{
		SubjectRoot: subjectRoot,
		OutDir:      outDir,
		LeanBin:     leanBin,
		LakeDir:     lakeDir,
		CollatzBits: 15,
		VerifyLean:  true,
	})
	if err != nil {
		t.Fatalf("RunMultiFrontierTowerCampaign failed: %v", err)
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
	if !rep.BealSubstrateVerified || !rep.OddPerfectSubstrateVerified || !rep.BrocardSubstrateVerified {
		t.Fatalf("expected all 3 substrate frontiers verified: beal=%v odd_perfect=%v brocard=%v",
			rep.BealSubstrateVerified, rep.OddPerfectSubstrateVerified, rep.BrocardSubstrateVerified)
	}
	for _, k := range []string{"erdos_straus", "collatz", "beal", "odd_perfect", "brocard"} {
		if rep.OpenConjectureStatuses[k] != "OPEN_UNSOLVED" {
			t.Fatalf("OpenConjectureStatuses[%q] = %q, want OPEN_UNSOLVED", k, rep.OpenConjectureStatuses[k])
		}
	}
	if rep.ErdosStrausTower == nil || rep.ErdosStrausTower.Density <= 0.998 {
		t.Fatalf("unexpected ErdosStrausTower: %+v", rep.ErdosStrausTower)
	}
	if rep.CollatzBits15 == nil || rep.CollatzBits15.ContractingCount != 31473 || rep.CollatzBits15.Modulus != 32768 {
		t.Fatalf("unexpected CollatzBits15: %+v", rep.CollatzBits15)
	}
	wantColRed := ((367.0/8192.0 - 1295.0/32768.0) / (367.0 / 8192.0)) * 100.0
	if math.Abs(rep.CollatzHardReductionVsBits13Pct-wantColRed) > 1e-9 {
		t.Fatalf("CollatzHardReductionVsBits13Pct = %.6f, want %.6f", rep.CollatzHardReductionVsBits13Pct, wantColRed)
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
	var parsed MultiFrontierTowerReport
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
