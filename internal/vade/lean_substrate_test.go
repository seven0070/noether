package vade

import (
	"context"
	"os"
	"path/filepath"
	"strings"
	"testing"
)

func TestLeanSubstrateProbeCoreMode(t *testing.T) {
	leanBin := findLeanBinary(t)
	ctx := context.Background()

	rep1, err := ProbeLeanSubstrate(ctx, leanBin, "")
	if err != nil {
		t.Fatalf("ProbeLeanSubstrate(core) failed: %v", err)
	}
	if rep1.LeanBin == "" {
		t.Fatal("expected non-empty LeanBin")
	}
	if !strings.Contains(rep1.LeanVersion, "4.") {
		t.Fatalf("expected Lean 4 version string, got %q", rep1.LeanVersion)
	}
	if rep1.ToolchainID == "" || !strings.HasPrefix(rep1.ToolchainID, "lean4-core-") {
		t.Fatalf("expected lean4-core-* ToolchainID, got %q", rep1.ToolchainID)
	}
	if rep1.Pin.HasMathlib {
		t.Fatal("expected HasMathlib == false in pure core mode")
	}
	if rep1.PreludeDeclCount != len(NoetherPrelude()) || rep1.PreludeDeclCount == 0 {
		t.Fatalf("unexpected PreludeDeclCount=%d (want %d)", rep1.PreludeDeclCount, len(NoetherPrelude()))
	}
	if rep1.OpenFrontierCount != len(OpenFrontierRegistry()) || rep1.OpenFrontierCount == 0 {
		t.Fatalf("unexpected OpenFrontierCount=%d (want %d)", rep1.OpenFrontierCount, len(OpenFrontierRegistry()))
	}
	if rep1.SymbolicEngineCount != len(SymbolicEngineNames()) || rep1.SymbolicEngineCount == 0 {
		t.Fatalf("unexpected SymbolicEngineCount=%d (want %d)", rep1.SymbolicEngineCount, len(SymbolicEngineNames()))
	}
	if rep1.AuditedAt == "" {
		t.Fatal("expected non-empty AuditedAt")
	}

	// Deterministic ToolchainID across repeated probes.
	rep2, err := ProbeLeanSubstrate(ctx, leanBin, "")
	if err != nil {
		t.Fatalf("second ProbeLeanSubstrate(core) failed: %v", err)
	}
	if rep1.ToolchainID != rep2.ToolchainID {
		t.Fatalf("ToolchainID not deterministic: %q != %q", rep1.ToolchainID, rep2.ToolchainID)
	}

	wantDomains := []string{
		"real_complex_analysis",
		"number_theory",
		"algebra_geometry",
		"ergodic_measure",
		"combinatorics_graphs",
		"adt_containers",
	}
	if len(rep1.DomainCoverage) != len(wantDomains) {
		t.Fatalf("expected %d domains, got %d", len(wantDomains), len(rep1.DomainCoverage))
	}
	byDomain := make(map[string]DomainCoverage, len(rep1.DomainCoverage))
	for i, dc := range rep1.DomainCoverage {
		if dc.Domain != wantDomains[i] {
			t.Fatalf("domain[%d]=%q, want %q", i, dc.Domain, wantDomains[i])
		}
		byDomain[dc.Domain] = dc
	}
	if byDomain["adt_containers"].Status != "covered_core" {
		t.Fatalf("expected adt_containers status=covered_core, got %q", byDomain["adt_containers"].Status)
	}
	if byDomain["ergodic_measure"].Status != "missing" {
		t.Fatalf("expected ergodic_measure status=missing in core mode, got %q", byDomain["ergodic_measure"].Status)
	}
	if len(byDomain["real_complex_analysis"].MissingGaps) == 0 {
		t.Fatal("expected non-empty MissingGaps for real_complex_analysis in core mode")
	}
}

func TestLeanSubstrateParseLakeManifestMathlib(t *testing.T) {
	t.Run("positive_v1_1_0", func(t *testing.T) {
		manifest := []byte(`{
  "version": "1.1.0",
  "packagesDir": ".lake/packages",
  "packages": [
    {
      "url": "https://github.com/leanprover-community/batteries",
      "type": "git",
      "rev": "1111111111111111111111111111111111111111",
      "name": "batteries"
    },
    {
      "url": "https://github.com/leanprover-community/mathlib4",
      "type": "git",
      "rev": "abcdef0123456789abcdef0123456789abcdef01",
      "name": "mathlib"
    }
  ]
}`)
		rev, url, found, err := ParseLakeManifestMathlib(manifest)
		if err != nil {
			t.Fatalf("unexpected error: %v", err)
		}
		if !found {
			t.Fatal("expected found == true")
		}
		if rev != "abcdef0123456789abcdef0123456789abcdef01" {
			t.Fatalf("unexpected rev %q", rev)
		}
		if url != "https://github.com/leanprover-community/mathlib4" {
			t.Fatalf("unexpected url %q", url)
		}
	})

	t.Run("positive_numeric_version", func(t *testing.T) {
		manifest := []byte(`{
  "version": 7,
  "packages": [
    {"name": "Mathlib", "rev": "deadbeef", "url": "https://example.org/mathlib4.git"}
  ]
}`)
		rev, url, found, err := ParseLakeManifestMathlib(manifest)
		if err != nil || !found || rev != "deadbeef" || url != "https://example.org/mathlib4.git" {
			t.Fatalf("got rev=%q url=%q found=%t err=%v", rev, url, found, err)
		}
	})

	t.Run("negative_no_mathlib", func(t *testing.T) {
		manifest := []byte(`{"version": "1.1.0", "packages": [{"name": "batteries", "rev": "1234", "url": "https://example.org/b"}]}`)
		rev, url, found, err := ParseLakeManifestMathlib(manifest)
		if err != nil {
			t.Fatalf("unexpected error: %v", err)
		}
		if found || rev != "" || url != "" {
			t.Fatalf("expected not found, got rev=%q url=%q found=%t", rev, url, found)
		}
	})

	t.Run("negative_empty_payload", func(t *testing.T) {
		if _, _, _, err := ParseLakeManifestMathlib(nil); err == nil {
			t.Fatal("expected error on empty payload")
		}
	})

	t.Run("negative_invalid_json", func(t *testing.T) {
		if _, _, _, err := ParseLakeManifestMathlib([]byte(`{not json`)); err == nil {
			t.Fatal("expected error on malformed JSON")
		}
	})
}

func TestLeanSubstrateSimulatedMathlibProject(t *testing.T) {
	leanBin := findLeanBinary(t)
	ctx := context.Background()

	coreRep, err := ProbeLeanSubstrate(ctx, leanBin, "")
	if err != nil {
		t.Fatalf("core probe failed: %v", err)
	}

	lakeDir := t.TempDir()
	tcContent := "leanprover/lean4:v4.37.1\n"
	if err := os.WriteFile(filepath.Join(lakeDir, "lean-toolchain"), []byte(tcContent), 0o644); err != nil {
		t.Fatalf("write lean-toolchain: %v", err)
	}
	manifestContent := `{
  "version": "1.1.0",
  "packagesDir": ".lake/packages",
  "packages": [
    {
      "name": "mathlib",
      "rev": "99887766554433221100ffeeddccbbaa99887766",
      "url": "https://github.com/leanprover-community/mathlib4"
    }
  ]
}`
	if err := os.WriteFile(filepath.Join(lakeDir, "lake-manifest.json"), []byte(manifestContent), 0o644); err != nil {
		t.Fatalf("write lake-manifest.json: %v", err)
	}

	mathRep1, err := ProbeLeanSubstrate(ctx, leanBin, lakeDir)
	if err != nil {
		t.Fatalf("ProbeLeanSubstrate(mathlib) failed: %v", err)
	}
	if !mathRep1.Pin.HasMathlib {
		t.Fatal("expected Pin.HasMathlib == true")
	}
	if mathRep1.Pin.LeanToolchain != "leanprover/lean4:v4.37.1" {
		t.Fatalf("unexpected LeanToolchain=%q", mathRep1.Pin.LeanToolchain)
	}
	if mathRep1.Pin.MathlibRev != "99887766554433221100ffeeddccbbaa99887766" {
		t.Fatalf("unexpected MathlibRev=%q", mathRep1.Pin.MathlibRev)
	}
	if mathRep1.Pin.MathlibURL != "https://github.com/leanprover-community/mathlib4" {
		t.Fatalf("unexpected MathlibURL=%q", mathRep1.Pin.MathlibURL)
	}
	if !strings.HasPrefix(mathRep1.ToolchainID, "lean4-mathlib-") {
		t.Fatalf("expected lean4-mathlib-* ToolchainID, got %q", mathRep1.ToolchainID)
	}
	if mathRep1.ToolchainID == coreRep.ToolchainID {
		t.Fatalf("mathlib ToolchainID %q must differ from core ToolchainID %q", mathRep1.ToolchainID, coreRep.ToolchainID)
	}

	mathRep2, err := ProbeLeanSubstrate(ctx, leanBin, lakeDir)
	if err != nil {
		t.Fatalf("second ProbeLeanSubstrate(mathlib) failed: %v", err)
	}
	if mathRep1.ToolchainID != mathRep2.ToolchainID {
		t.Fatalf("mathlib ToolchainID not deterministic: %q != %q", mathRep1.ToolchainID, mathRep2.ToolchainID)
	}

	// Audit with a populated LemmaLibrary and compare Mathlib vs core coverage.
	lib := NewLemmaLibrary()
	if err := lib.Add(VerifiedLemma{
		Name:      "test_nt_even",
		Statement: "∀ n : Nat, (2 * n) % 2 = 0",
		Domain:    "number_theory",
		ProofBody: "omega",
	}); err != nil {
		t.Fatalf("lib.Add: %v", err)
	}
	covMath := AuditLibraryCoverage(mathRep1, lib)
	if mathRep1.LibraryDeclCount != 1 {
		t.Fatalf("expected LibraryDeclCount=1, got %d", mathRep1.LibraryDeclCount)
	}
	covCore := AuditLibraryCoverage(coreRep, lib)

	mathMap := make(map[string]DomainCoverage, len(covMath))
	for _, dc := range covMath {
		mathMap[dc.Domain] = dc
	}
	coreMap := make(map[string]DomainCoverage, len(covCore))
	for _, dc := range covCore {
		coreMap[dc.Domain] = dc
	}

	if mathMap["ergodic_measure"].Status != "covered_mathlib" {
		t.Fatalf("expected ergodic_measure status=covered_mathlib with Mathlib, got %q", mathMap["ergodic_measure"].Status)
	}
	if len(mathMap["ergodic_measure"].AvailableViaMathlib) == 0 {
		t.Fatal("expected non-empty AvailableViaMathlib for ergodic_measure")
	}
	if len(mathMap["real_complex_analysis"].MissingGaps) >= len(coreMap["real_complex_analysis"].MissingGaps) {
		t.Fatalf("expected fewer real_complex_analysis gaps with Mathlib (%d) than core (%d)",
			len(mathMap["real_complex_analysis"].MissingGaps), len(coreMap["real_complex_analysis"].MissingGaps))
	}
	foundLibTag := false
	for _, item := range mathMap["number_theory"].AvailableViaCore {
		if item == "library:1_lemmas" {
			foundLibTag = true
		}
	}
	if !foundLibTag {
		t.Fatalf("expected library:1_lemmas in number_theory AvailableViaCore, got %v", mathMap["number_theory"].AvailableViaCore)
	}
}
