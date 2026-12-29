package vade

import (
	"context"
	"encoding/json"
	"os"
	"path/filepath"
	"strings"
	"testing"
)

func TestSubstrateDeclarationIndexAndDeterministicManifest(t *testing.T) {
	lakeDir := filepath.Join("..", "..", "substrate")
	if _, err := os.Stat(lakeDir); err != nil {
		t.Fatalf("expected substrate directory at %q: %v", lakeDir, err)
	}

	idx1, err := BuildDeclarationIndex(lakeDir)
	if err != nil {
		t.Fatalf("BuildDeclarationIndex(1) failed: %v", err)
	}
	idx2, err := BuildDeclarationIndex(lakeDir)
	if err != nil {
		t.Fatalf("BuildDeclarationIndex(2) failed: %v", err)
	}

	if idx1.ManifestHash == "" {
		t.Fatal("expected non-empty ManifestHash")
	}
	if idx1.ManifestHash != idx2.ManifestHash {
		t.Fatalf("ManifestHash not deterministic: %q != %q", idx1.ManifestHash, idx2.ManifestHash)
	}
	if idx1.ModuleCount < 5 {
		t.Fatalf("expected ModuleCount >= 5, got %d", idx1.ModuleCount)
	}
	if idx1.DeclCount < 15 {
		t.Fatalf("expected DeclCount >= 15, got %d", idx1.DeclCount)
	}
	if len(idx1.Modules) != idx1.ModuleCount {
		t.Fatalf("Modules len=%d != ModuleCount=%d", len(idx1.Modules), idx1.ModuleCount)
	}
	if len(idx1.Declarations) != idx1.DeclCount {
		t.Fatalf("Declarations len=%d != DeclCount=%d", len(idx1.Declarations), idx1.DeclCount)
	}

	nonEmptyDeps := 0
	for _, imps := range idx1.Dependencies {
		if len(imps) > 0 {
			nonEmptyDeps++
		}
	}
	if nonEmptyDeps == 0 {
		t.Fatalf("expected non-empty module Dependencies, got %+v", idx1.Dependencies)
	}

	for _, d := range idx1.Declarations {
		if d.Name == "" || d.Kind == "" || d.Module == "" || d.RelPath == "" || d.Line <= 0 || d.ContentHash == "" {
			t.Fatalf("malformed SubstrateDecl: %+v", d)
		}
	}
}

func TestVerifySubstrateSmokeLiveLean(t *testing.T) {
	leanBin := findLeanBinary(t)
	lakeDir := filepath.Join("..", "..", "substrate")
	manifestOut := filepath.Join(t.TempDir(), "library_manifest.json")

	rep, err := VerifySubstrateSmoke(context.Background(), leanBin, lakeDir, manifestOut)
	if err != nil {
		t.Fatalf("VerifySubstrateSmoke failed: %v", err)
	}
	if !rep.LakeBuildPassed {
		t.Fatal("expected LakeBuildPassed == true")
	}
	if !rep.SmokePassed {
		t.Fatal("expected SmokePassed == true")
	}
	if !rep.NoSorryClean {
		t.Fatal("expected NoSorryClean == true")
	}
	if len(rep.SmokeChecks) < 6 {
		t.Fatalf("expected len(SmokeChecks) >= 6, got %d (%+v)", len(rep.SmokeChecks), rep.SmokeChecks)
	}
	for _, sc := range rep.SmokeChecks {
		if !sc.Passed {
			t.Fatalf("smoke check failed for %s: %s", sc.Symbol, sc.Error)
		}
		if sc.Symbol == "" {
			t.Fatalf("empty symbol in SmokeAxiomCheck: %+v", sc)
		}
	}
	if rep.ManifestHash == "" {
		t.Fatal("expected non-empty ManifestHash")
	}
	if rep.ManifestPath != manifestOut {
		t.Fatalf("ManifestPath=%q, want %q", rep.ManifestPath, manifestOut)
	}

	raw, err := os.ReadFile(manifestOut)
	if err != nil {
		t.Fatalf("read written manifest %q: %v", manifestOut, err)
	}
	var mf LibraryManifest
	if err := json.Unmarshal(raw, &mf); err != nil {
		t.Fatalf("unmarshal library_manifest.json: %v", err)
	}
	if mf.ManifestHash != rep.ManifestHash {
		t.Fatalf("manifest hash mismatch: file=%q report=%q", mf.ManifestHash, rep.ManifestHash)
	}
	if mf.MathlibPin.LakeDir != "" || mf.MathlibPin.LeanPath != "" {
		t.Fatalf("expected reproducible manifest without volatile LakeDir/LeanPath, got %+v", mf.MathlibPin)
	}
	if mf.ModuleCount < 5 || mf.DeclCount < 15 || len(mf.SmokeChecks) < 6 {
		t.Fatalf("unexpected manifest counts: modules=%d decls=%d smoke=%d", mf.ModuleCount, mf.DeclCount, len(mf.SmokeChecks))
	}
}

func TestSubstrateIndexRejectsSorry(t *testing.T) {
	dir := t.TempDir()
	if err := os.WriteFile(filepath.Join(dir, "lean-toolchain"), []byte("leanprover/lean4:v4.37.1\n"), 0o644); err != nil {
		t.Fatalf("write lean-toolchain: %v", err)
	}
	badSrc := "namespace Bad\ntheorem broken : 1 = 2 := by\n  " + "sor" + "ry\nend Bad\n"
	if err := os.WriteFile(filepath.Join(dir, "Bad.lean"), []byte(badSrc), 0o644); err != nil {
		t.Fatalf("write Bad.lean: %v", err)
	}

	if _, err := BuildDeclarationIndex(dir); err == nil {
		t.Fatal("expected BuildDeclarationIndex to reject forbidden token")
	} else if !strings.Contains(err.Error(), "forbidden token") {
		t.Fatalf("expected forbidden token error, got: %v", err)
	}
}

func TestSubstrateParseSmokeAxiomOutputMultilineAndWarnings(t *testing.T) {
	goodOut := strings.Join([]string{
		"'NoetherSubstrate.smoke_a' does not depend on any axioms",
		"'NoetherSubstrate.smoke_b' depends on axioms: [propext,",
		" Classical.choice,",
		" Quot.sound]",
	}, "\n")
	checks, err := siParseSmokeAxiomOutput(goodOut)
	if err != nil {
		t.Fatalf("siParseSmokeAxiomOutput(goodOut) failed: %v", err)
	}
	if len(checks) != 2 || !checks[0].Passed || !checks[1].Passed {
		t.Fatalf("unexpected checks: %+v", checks)
	}
	if len(checks[0].Axioms) != 0 || len(checks[1].Axioms) != 3 {
		t.Fatalf("unexpected axioms parsed: %+v", checks)
	}

	warnOut := "warning: unused variable `x`\n'NoetherSubstrate.smoke_a' does not depend on any axioms\n"
	if _, err := siParseSmokeAxiomOutput(warnOut); err == nil {
		t.Fatal("expected siParseSmokeAxiomOutput to reject warnings")
	}

	badAxOut := "'NoetherSubstrate.smoke_bad' depends on axioms: [propext, " + "sor" + "ryAx]\n"
	if _, err := siParseSmokeAxiomOutput(badAxOut); err == nil {
		t.Fatal("expected siParseSmokeAxiomOutput to reject non-standard axiom")
	}
}

func TestSubstrateIndexSieveAndResiduePilot(t *testing.T) {
	lakeDir := filepath.Join("..", "..", "substrate")

	idx1, err := BuildDeclarationIndex(lakeDir)
	if err != nil {
		t.Fatalf("BuildDeclarationIndex(1) failed: %v", err)
	}
	idx2, err := BuildDeclarationIndex(lakeDir)
	if err != nil {
		t.Fatalf("BuildDeclarationIndex(2) failed: %v", err)
	}
	if idx1.ManifestHash == "" || idx1.ManifestHash != idx2.ManifestHash {
		t.Fatalf("ManifestHash not reproducible: %q vs %q", idx1.ManifestHash, idx2.ManifestHash)
	}

	foundModule := false
	for _, m := range idx1.Modules {
		if m.Module == "NoetherSubstrate.SieveAndResidue" {
			foundModule = true
			break
		}
	}
	if !foundModule {
		t.Fatalf("expected module NoetherSubstrate.SieveAndResidue in %v", idx1.Modules)
	}

	wantDecls := map[string]bool{
		"NoetherSubstrate.SieveAndResidue.collatzStep":                    false,
		"NoetherSubstrate.SieveAndResidue.terrasStep":                     false,
		"NoetherSubstrate.SieveAndResidue.terras_even_lt":                 false,
		"NoetherSubstrate.SieveAndResidue.terras_mod4_eq1_two_step_lt":    false,
		"NoetherSubstrate.SieveAndResidue.collatz_odd_even_next":          false,
		"NoetherSubstrate.SieveAndResidue.erdos_straus_even_identity":     false,
		"NoetherSubstrate.SieveAndResidue.erdos_straus_mod4_eq3_identity": false,
		"NoetherSubstrate.SieveAndResidue.erdos_straus_mod3_eq2_identity": false,
		"NoetherSubstrate.SieveAndResidue.sq_mod4_zero_or_one":            false,
		"NoetherSubstrate.SieveAndResidue.sq_mod3_zero_or_one":            false,
		"NoetherSubstrate.SieveAndResidue.sum_two_sq_not_mod4_eq3":        false,
		"NoetherSubstrate.SieveAndResidue.covering_mod6_complete":         false,
	}
	for _, d := range idx1.Declarations {
		if _, ok := wantDecls[d.Name]; ok {
			wantDecls[d.Name] = true
		}
	}
	for name, seen := range wantDecls {
		if !seen {
			t.Errorf("expected declaration %q to be indexed", name)
		}
	}

	leanBin := findLeanBinary(t)
	out1 := filepath.Join(t.TempDir(), "manifest1.json")
	out2 := filepath.Join(t.TempDir(), "manifest2.json")

	rep1, err := VerifySubstrateSmoke(context.Background(), leanBin, lakeDir, out1)
	if err != nil {
		t.Fatalf("VerifySubstrateSmoke(1) failed: %v", err)
	}
	rep2, err := VerifySubstrateSmoke(context.Background(), leanBin, lakeDir, out2)
	if err != nil {
		t.Fatalf("VerifySubstrateSmoke(2) failed: %v", err)
	}
	if !rep1.LakeBuildPassed || !rep1.SmokePassed || !rep1.NoSorryClean {
		t.Fatalf("unexpected smoke report state: %+v", rep1)
	}
	if len(rep1.SmokeChecks) < 9 {
		t.Fatalf("expected expanded SmokeChecks >= 9, got %d", len(rep1.SmokeChecks))
	}
	if rep1.ManifestHash != idx1.ManifestHash || rep1.ManifestHash != rep2.ManifestHash {
		t.Fatalf("ManifestHash mismatch across index and smoke runs: idx=%q rep1=%q rep2=%q",
			idx1.ManifestHash, rep1.ManifestHash, rep2.ManifestHash)
	}

	wantSmoke := map[string]bool{
		"NoetherSubstrate.Smoke.smoke_sieve_terras_mod4":           false,
		"NoetherSubstrate.Smoke.smoke_sieve_sum_two_sq_mod4":       false,
		"NoetherSubstrate.Smoke.smoke_sieve_erdos_straus_mod4_eq3": false,
	}
	for _, sc := range rep1.SmokeChecks {
		if !sc.Passed {
			t.Fatalf("smoke check failed: %+v", sc)
		}
		if _, ok := wantSmoke[sc.Symbol]; ok {
			wantSmoke[sc.Symbol] = true
		}
	}
	for sym, seen := range wantSmoke {
		if !seen {
			t.Errorf("expected smoke check %q to be verified", sym)
		}
	}

	raw1, err := os.ReadFile(out1)
	if err != nil {
		t.Fatalf("read manifest1: %v", err)
	}
	raw2, err := os.ReadFile(out2)
	if err != nil {
		t.Fatalf("read manifest2: %v", err)
	}
	if string(raw1) != string(raw2) {
		t.Fatalf("written library_manifest.json is not byte-for-byte reproducible")
	}

	t.Logf("substrate index verified: modules=%d decls=%d smoke=%d manifest_hash=%s",
		idx1.ModuleCount, idx1.DeclCount, len(rep1.SmokeChecks), rep1.ManifestHash)
}

func TestSubstrateIndexMordellErdosStraus(t *testing.T) {
	lakeDir := filepath.Join("..", "..", "substrate")

	idx1, err := BuildDeclarationIndex(lakeDir)
	if err != nil {
		t.Fatalf("BuildDeclarationIndex(1) failed: %v", err)
	}
	idx2, err := BuildDeclarationIndex(lakeDir)
	if err != nil {
		t.Fatalf("BuildDeclarationIndex(2) failed: %v", err)
	}
	if idx1.ManifestHash == "" || idx1.ManifestHash != idx2.ManifestHash {
		t.Fatalf("ManifestHash not reproducible: %q vs %q", idx1.ManifestHash, idx2.ManifestHash)
	}

	foundModule := false
	for _, m := range idx1.Modules {
		if m.Module == "NoetherSubstrate.MordellErdosStraus" {
			foundModule = true
			break
		}
	}
	if !foundModule {
		t.Fatalf("expected module NoetherSubstrate.MordellErdosStraus in %v", idx1.Modules)
	}

	wantDecls := map[string]bool{
		"NoetherSubstrate.MordellErdosStraus.ErdosStraus":                     false,
		"NoetherSubstrate.MordellErdosStraus.es_mul":                          false,
		"NoetherSubstrate.MordellErdosStraus.es_mod2_0":                       false,
		"NoetherSubstrate.MordellErdosStraus.es_mod3_0":                       false,
		"NoetherSubstrate.MordellErdosStraus.es_mod3_2":                       false,
		"NoetherSubstrate.MordellErdosStraus.es_mod4_3":                       false,
		"NoetherSubstrate.MordellErdosStraus.es_mod8_5":                       false,
		"NoetherSubstrate.MordellErdosStraus.es_mod5_0":                       false,
		"NoetherSubstrate.MordellErdosStraus.es_mod20_17":                     false,
		"NoetherSubstrate.MordellErdosStraus.es_mod40_33":                     false,
		"NoetherSubstrate.MordellErdosStraus.es_mod7_0":                       false,
		"NoetherSubstrate.MordellErdosStraus.es_mod84_73":                     false,
		"NoetherSubstrate.MordellErdosStraus.es_mod56_41":                     false,
		"NoetherSubstrate.MordellErdosStraus.es_mod168_145":                   false,
		"NoetherSubstrate.MordellErdosStraus.mordell_erdos_straus_834_of_840": false,
	}
	for _, d := range idx1.Declarations {
		if _, ok := wantDecls[d.Name]; ok {
			wantDecls[d.Name] = true
		}
	}
	for name, seen := range wantDecls {
		if !seen {
			t.Errorf("expected declaration %q to be indexed", name)
		}
	}

	leanBin := findLeanBinary(t)
	out1 := filepath.Join(t.TempDir(), "manifest1.json")
	out2 := filepath.Join(t.TempDir(), "manifest2.json")

	rep1, err := VerifySubstrateSmoke(context.Background(), leanBin, lakeDir, out1)
	if err != nil {
		t.Fatalf("VerifySubstrateSmoke(1) failed: %v", err)
	}
	rep2, err := VerifySubstrateSmoke(context.Background(), leanBin, lakeDir, out2)
	if err != nil {
		t.Fatalf("VerifySubstrateSmoke(2) failed: %v", err)
	}
	if !rep1.LakeBuildPassed || !rep1.SmokePassed || !rep1.NoSorryClean {
		t.Fatalf("unexpected smoke report state: %+v", rep1)
	}
	if len(rep1.SmokeChecks) < 10 {
		t.Fatalf("expected expanded SmokeChecks >= 10, got %d", len(rep1.SmokeChecks))
	}
	if rep1.ManifestHash != idx1.ManifestHash || rep1.ManifestHash != rep2.ManifestHash {
		t.Fatalf("ManifestHash mismatch across index and smoke runs: idx=%q rep1=%q rep2=%q",
			idx1.ManifestHash, rep1.ManifestHash, rep2.ManifestHash)
	}

	foundSmoke := false
	for _, sc := range rep1.SmokeChecks {
		if !sc.Passed {
			t.Fatalf("smoke check failed: %+v", sc)
		}
		if sc.Symbol == "NoetherSubstrate.Smoke.smoke_mordell_erdos_straus_834" {
			foundSmoke = true
		}
	}
	if !foundSmoke {
		t.Errorf("expected smoke check %q to be verified", "NoetherSubstrate.Smoke.smoke_mordell_erdos_straus_834")
	}

	raw1, err := os.ReadFile(out1)
	if err != nil {
		t.Fatalf("read manifest1: %v", err)
	}
	raw2, err := os.ReadFile(out2)
	if err != nil {
		t.Fatalf("read manifest2: %v", err)
	}
	if string(raw1) != string(raw2) {
		t.Fatalf("written library_manifest.json is not byte-for-byte reproducible")
	}

	t.Logf("mordell substrate index verified: modules=%d decls=%d smoke=%d manifest_hash=%s",
		idx1.ModuleCount, idx1.DeclCount, len(rep1.SmokeChecks), rep1.ManifestHash)
}

func TestSubstrateIndexMordellExtended(t *testing.T) {
	lakeDir := filepath.Join("..", "..", "substrate")

	idx1, err := BuildDeclarationIndex(lakeDir)
	if err != nil {
		t.Fatalf("BuildDeclarationIndex(1) failed: %v", err)
	}
	idx2, err := BuildDeclarationIndex(lakeDir)
	if err != nil {
		t.Fatalf("BuildDeclarationIndex(2) failed: %v", err)
	}
	if idx1.ManifestHash == "" || idx1.ManifestHash != idx2.ManifestHash {
		t.Fatalf("ManifestHash not reproducible: %q vs %q", idx1.ManifestHash, idx2.ManifestHash)
	}

	foundModule := false
	for _, m := range idx1.Modules {
		if m.Module == "NoetherSubstrate.MordellExtended" {
			foundModule = true
			break
		}
	}
	if !foundModule {
		t.Fatalf("expected module NoetherSubstrate.MordellExtended in %v", idx1.Modules)
	}

	wantDecls := map[string]bool{
		"NoetherSubstrate.MordellExtended.erdos_straus_mul":               false,
		"NoetherSubstrate.MordellExtended.erdos_straus_mordell_family":    false,
		"NoetherSubstrate.MordellExtended.es_mod11_0":                     false,
		"NoetherSubstrate.MordellExtended.es_mod11_8":                     false,
		"NoetherSubstrate.MordellExtended.es_mod11_10":                    false,
		"NoetherSubstrate.MordellExtended.es_mod19_0":                     false,
		"NoetherSubstrate.MordellExtended.es_mod19_14":                    false,
		"NoetherSubstrate.MordellExtended.es_mod19_18":                    false,
		"NoetherSubstrate.MordellExtended.es_mod23_0":                     false,
		"NoetherSubstrate.MordellExtended.es_mod23_17":                    false,
		"NoetherSubstrate.MordellExtended.es_mod23_20":                    false,
		"NoetherSubstrate.MordellExtended.es_mod23_21":                    false,
		"NoetherSubstrate.MordellExtended.es_mod23_22":                    false,
		"NoetherSubstrate.MordellExtended.mordell_extended_density_count": false,
		"NoetherSubstrate.MordellExtended.mordell_extended_covered":       false,
	}
	for _, d := range idx1.Declarations {
		if _, ok := wantDecls[d.Name]; ok {
			wantDecls[d.Name] = true
		}
	}
	for name, seen := range wantDecls {
		if !seen {
			t.Errorf("expected declaration %q to be indexed", name)
		}
	}

	leanBin := findLeanBinary(t)
	out1 := filepath.Join(t.TempDir(), "manifest1.json")
	out2 := filepath.Join(t.TempDir(), "manifest2.json")

	rep1, err := VerifySubstrateSmoke(context.Background(), leanBin, lakeDir, out1)
	if err != nil {
		t.Fatalf("VerifySubstrateSmoke(1) failed: %v", err)
	}
	rep2, err := VerifySubstrateSmoke(context.Background(), leanBin, lakeDir, out2)
	if err != nil {
		t.Fatalf("VerifySubstrateSmoke(2) failed: %v", err)
	}
	if !rep1.LakeBuildPassed || !rep1.SmokePassed || !rep1.NoSorryClean {
		t.Fatalf("unexpected smoke report state: %+v", rep1)
	}
	if len(rep1.SmokeChecks) < 12 {
		t.Fatalf("expected expanded SmokeChecks >= 12, got %d", len(rep1.SmokeChecks))
	}
	if rep1.ManifestHash != idx1.ManifestHash || rep1.ManifestHash != rep2.ManifestHash {
		t.Fatalf("ManifestHash mismatch across index and smoke runs: idx=%q rep1=%q rep2=%q",
			idx1.ManifestHash, rep1.ManifestHash, rep2.ManifestHash)
	}

	wantSmoke := map[string]bool{
		"NoetherSubstrate.Smoke.smoke_mordell_family_p11":       false,
		"NoetherSubstrate.Smoke.smoke_mordell_extended_4037880": false,
	}
	for _, sc := range rep1.SmokeChecks {
		if !sc.Passed {
			t.Fatalf("smoke check failed: %+v", sc)
		}
		if _, ok := wantSmoke[sc.Symbol]; ok {
			wantSmoke[sc.Symbol] = true
		}
	}
	for sym, seen := range wantSmoke {
		if !seen {
			t.Errorf("expected smoke check %q to be verified", sym)
		}
	}

	raw1, err := os.ReadFile(out1)
	if err != nil {
		t.Fatalf("read manifest1: %v", err)
	}
	raw2, err := os.ReadFile(out2)
	if err != nil {
		t.Fatalf("read manifest2: %v", err)
	}
	if string(raw1) != string(raw2) {
		t.Fatalf("written library_manifest.json is not byte-for-byte reproducible")
	}

	t.Logf("mordell extended substrate index verified: modules=%d decls=%d smoke=%d manifest_hash=%s",
		idx1.ModuleCount, idx1.DeclCount, len(rep1.SmokeChecks), rep1.ManifestHash)
}

func TestSubstrateIndexBealAndOddPerfect(t *testing.T) {
	lakeDir := filepath.Join("..", "..", "substrate")

	idx1, err := BuildDeclarationIndex(lakeDir)
	if err != nil {
		t.Fatalf("BuildDeclarationIndex(1) failed: %v", err)
	}
	idx2, err := BuildDeclarationIndex(lakeDir)
	if err != nil {
		t.Fatalf("BuildDeclarationIndex(2) failed: %v", err)
	}
	if idx1.ManifestHash == "" || idx1.ManifestHash != idx2.ManifestHash {
		t.Fatalf("ManifestHash not reproducible: %q vs %q", idx1.ManifestHash, idx2.ManifestHash)
	}

	foundModule := false
	for _, m := range idx1.Modules {
		if m.Module == "NoetherSubstrate.BealAndOddPerfect" {
			foundModule = true
			break
		}
	}
	if !foundModule {
		t.Fatalf("expected module NoetherSubstrate.BealAndOddPerfect in %v", idx1.Modules)
	}

	wantDecls := map[string]bool{
		"NoetherSubstrate.BealAndOddPerfect.cube_mod9_cases":                   false,
		"NoetherSubstrate.BealAndOddPerfect.beal_cube_mod9_forces_div3":        false,
		"NoetherSubstrate.BealAndOddPerfect.beal_general_cube_multiple_mod9":   false,
		"NoetherSubstrate.BealAndOddPerfect.fourth_pow_mod16_cases":            false,
		"NoetherSubstrate.BealAndOddPerfect.beal_fourth_pow_mod16_forces_even": false,
		"NoetherSubstrate.BealAndOddPerfect.fourth_pow_mod5_cases":             false,
		"NoetherSubstrate.BealAndOddPerfect.beal_fourth_pow_mod5_forces_div5":  false,
		"NoetherSubstrate.BealAndOddPerfect.geomSum":                           false,
		"NoetherSubstrate.BealAndOddPerfect.geomSum_odd_even_exp_odd":          false,
		"NoetherSubstrate.BealAndOddPerfect.geomSum_mod4_eq3_odd_exp_div4":     false,
		"NoetherSubstrate.BealAndOddPerfect.geomSum_mod4_eq1_odd_exp_mod4_eq2": false,
		"NoetherSubstrate.BealAndOddPerfect.fact":                              false,
		"NoetherSubstrate.BealAndOddPerfect.fact_div_by_10_ge5":                false,
		"NoetherSubstrate.BealAndOddPerfect.brocard_ge5_last_digit":            false,
		"NoetherSubstrate.BealAndOddPerfect.fact_div_by_24_ge4":                false,
		"NoetherSubstrate.BealAndOddPerfect.brocard_ge4_sq_mod24":              false,
	}
	for _, d := range idx1.Declarations {
		if _, ok := wantDecls[d.Name]; ok {
			wantDecls[d.Name] = true
		}
	}
	for name, seen := range wantDecls {
		if !seen {
			t.Errorf("expected declaration %q to be indexed", name)
		}
	}

	leanBin := findLeanBinary(t)
	out1 := filepath.Join(t.TempDir(), "manifest1.json")
	out2 := filepath.Join(t.TempDir(), "manifest2.json")

	rep1, err := VerifySubstrateSmoke(context.Background(), leanBin, lakeDir, out1)
	if err != nil {
		t.Fatalf("VerifySubstrateSmoke(1) failed: %v", err)
	}
	rep2, err := VerifySubstrateSmoke(context.Background(), leanBin, lakeDir, out2)
	if err != nil {
		t.Fatalf("VerifySubstrateSmoke(2) failed: %v", err)
	}
	if !rep1.LakeBuildPassed || !rep1.SmokePassed || !rep1.NoSorryClean {
		t.Fatalf("unexpected smoke report state: %+v", rep1)
	}
	if len(rep1.SmokeChecks) < 15 {
		t.Fatalf("expected expanded SmokeChecks >= 15, got %d", len(rep1.SmokeChecks))
	}
	if rep1.ManifestHash != idx1.ManifestHash || rep1.ManifestHash != rep2.ManifestHash {
		t.Fatalf("ManifestHash mismatch across index and smoke runs: idx=%q rep1=%q rep2=%q",
			idx1.ManifestHash, rep1.ManifestHash, rep2.ManifestHash)
	}

	wantSmoke := map[string]bool{
		"NoetherSubstrate.Smoke.smoke_beal_cube_multiple_mod9": false,
		"NoetherSubstrate.Smoke.smoke_odd_perfect_euler_mod4":  false,
		"NoetherSubstrate.Smoke.smoke_brocard_ge5_last_digit":  false,
	}
	for _, sc := range rep1.SmokeChecks {
		if !sc.Passed {
			t.Fatalf("smoke check failed: %+v", sc)
		}
		if _, ok := wantSmoke[sc.Symbol]; ok {
			wantSmoke[sc.Symbol] = true
		}
	}
	for sym, seen := range wantSmoke {
		if !seen {
			t.Errorf("expected smoke check %q to be verified", sym)
		}
	}

	raw1, err := os.ReadFile(out1)
	if err != nil {
		t.Fatalf("read manifest1: %v", err)
	}
	raw2, err := os.ReadFile(out2)
	if err != nil {
		t.Fatalf("read manifest2: %v", err)
	}
	if string(raw1) != string(raw2) {
		t.Fatalf("written library_manifest.json is not byte-for-byte reproducible")
	}

	t.Logf("beal & odd perfect substrate index verified: modules=%d decls=%d smoke=%d manifest_hash=%s",
		idx1.ModuleCount, idx1.DeclCount, len(rep1.SmokeChecks), rep1.ManifestHash)
}

func TestSubstrateIndexPrimeGapAndGoldbach(t *testing.T) {
	lakeDir := filepath.Join("..", "..", "substrate")

	idx1, err := BuildDeclarationIndex(lakeDir)
	if err != nil {
		t.Fatalf("BuildDeclarationIndex(1) failed: %v", err)
	}
	idx2, err := BuildDeclarationIndex(lakeDir)
	if err != nil {
		t.Fatalf("BuildDeclarationIndex(2) failed: %v", err)
	}
	if idx1.ManifestHash == "" || idx1.ManifestHash != idx2.ManifestHash {
		t.Fatalf("ManifestHash not reproducible: %q vs %q", idx1.ManifestHash, idx2.ManifestHash)
	}

	foundModule := false
	for _, m := range idx1.Modules {
		if m.Module == "NoetherSubstrate.PrimeGapAndGoldbach" {
			foundModule = true
			break
		}
	}
	if !foundModule {
		t.Fatalf("expected module NoetherSubstrate.PrimeGapAndGoldbach in %v", idx1.Modules)
	}

	wantDecls := map[string]bool{
		"NoetherSubstrate.PrimeGapAndGoldbach.IsPrime":                      false,
		"NoetherSubstrate.PrimeGapAndGoldbach.prime_ge5_mod6":               false,
		"NoetherSubstrate.PrimeGapAndGoldbach.twin_prime_ge5_mid_div6":      false,
		"NoetherSubstrate.PrimeGapAndGoldbach.goldbach_mod6_classification": false,
		"NoetherSubstrate.PrimeGapAndGoldbach.goldbach_even_sum_ge10":       false,
		"NoetherSubstrate.PrimeGapAndGoldbach.legendre_interval_width":      false,
		"NoetherSubstrate.PrimeGapAndGoldbach.legendre_interval_odd_exists": false,
		"NoetherSubstrate.PrimeGapAndGoldbach.sophie_germain_ge5_mod6":      false,
	}
	for _, d := range idx1.Declarations {
		if _, ok := wantDecls[d.Name]; ok {
			wantDecls[d.Name] = true
		}
	}
	for name, seen := range wantDecls {
		if !seen {
			t.Errorf("expected declaration %q to be indexed", name)
		}
	}

	leanBin := findLeanBinary(t)
	out1 := filepath.Join(t.TempDir(), "manifest1.json")
	out2 := filepath.Join(t.TempDir(), "manifest2.json")

	rep1, err := VerifySubstrateSmoke(context.Background(), leanBin, lakeDir, out1)
	if err != nil {
		t.Fatalf("VerifySubstrateSmoke(1) failed: %v", err)
	}
	rep2, err := VerifySubstrateSmoke(context.Background(), leanBin, lakeDir, out2)
	if err != nil {
		t.Fatalf("VerifySubstrateSmoke(2) failed: %v", err)
	}
	if !rep1.LakeBuildPassed || !rep1.SmokePassed || !rep1.NoSorryClean {
		t.Fatalf("unexpected smoke report state: %+v", rep1)
	}
	if len(rep1.SmokeChecks) < 18 {
		t.Fatalf("expected expanded SmokeChecks >= 18, got %d", len(rep1.SmokeChecks))
	}
	if rep1.ManifestHash != idx1.ManifestHash || rep1.ManifestHash != rep2.ManifestHash {
		t.Fatalf("ManifestHash mismatch across index and smoke runs: idx=%q rep1=%q rep2=%q",
			idx1.ManifestHash, rep1.ManifestHash, rep2.ManifestHash)
	}

	wantSmoke := map[string]bool{
		"NoetherSubstrate.Smoke.smoke_twin_prime_mid_div6": false,
		"NoetherSubstrate.Smoke.smoke_goldbach_mod6":       false,
		"NoetherSubstrate.Smoke.smoke_sophie_germain_mod6": false,
	}
	for _, sc := range rep1.SmokeChecks {
		if !sc.Passed {
			t.Fatalf("smoke check failed: %+v", sc)
		}
		if _, ok := wantSmoke[sc.Symbol]; ok {
			wantSmoke[sc.Symbol] = true
		}
	}
	for sym, seen := range wantSmoke {
		if !seen {
			t.Errorf("expected smoke check %q to be verified", sym)
		}
	}

	raw1, err := os.ReadFile(out1)
	if err != nil {
		t.Fatalf("read manifest1: %v", err)
	}
	raw2, err := os.ReadFile(out2)
	if err != nil {
		t.Fatalf("read manifest2: %v", err)
	}
	if string(raw1) != string(raw2) {
		t.Fatalf("written library_manifest.json is not byte-for-byte reproducible")
	}

	t.Logf("prime gap & goldbach substrate index verified: modules=%d decls=%d smoke=%d manifest_hash=%s",
		idx1.ModuleCount, idx1.DeclCount, len(rep1.SmokeChecks), rep1.ManifestHash)
}

func TestSubstrateIndexFermatAndMersenne(t *testing.T) {
	lakeDir := filepath.Join("..", "..", "substrate")

	idx1, err := BuildDeclarationIndex(lakeDir)
	if err != nil {
		t.Fatalf("BuildDeclarationIndex(1) failed: %v", err)
	}
	idx2, err := BuildDeclarationIndex(lakeDir)
	if err != nil {
		t.Fatalf("BuildDeclarationIndex(2) failed: %v", err)
	}
	if idx1.ManifestHash == "" || idx1.ManifestHash != idx2.ManifestHash {
		t.Fatalf("ManifestHash not reproducible: %q vs %q", idx1.ManifestHash, idx2.ManifestHash)
	}

	foundModule := false
	for _, m := range idx1.Modules {
		if m.Module == "NoetherSubstrate.FermatAndMersenne" {
			foundModule = true
			break
		}
	}
	if !foundModule {
		t.Fatalf("expected module NoetherSubstrate.FermatAndMersenne in %v", idx1.Modules)
	}

	wantDecls := map[string]bool{
		"NoetherSubstrate.FermatAndMersenne.fermat":                               false,
		"NoetherSubstrate.FermatAndMersenne.mersenne":                             false,
		"NoetherSubstrate.FermatAndMersenne.fermat_odd":                           false,
		"NoetherSubstrate.FermatAndMersenne.fermat_ge_three":                      false,
		"NoetherSubstrate.FermatAndMersenne.fermat_recurrence":                    false,
		"NoetherSubstrate.FermatAndMersenne.fermat_mod3_eq2":                      false,
		"NoetherSubstrate.FermatAndMersenne.fermat_5_euler_factor":                false,
		"NoetherSubstrate.FermatAndMersenne.mersenne_odd":                         false,
		"NoetherSubstrate.FermatAndMersenne.mersenne_mod8_eq7":                    false,
		"NoetherSubstrate.FermatAndMersenne.mersenne_div_mul":                     false,
		"NoetherSubstrate.FermatAndMersenne.mersenne_prime_exp_composite_witness": false,
	}
	for _, d := range idx1.Declarations {
		if _, ok := wantDecls[d.Name]; ok {
			wantDecls[d.Name] = true
		}
	}
	for name, seen := range wantDecls {
		if !seen {
			t.Errorf("expected declaration %q to be indexed", name)
		}
	}

	leanBin := findLeanBinary(t)
	out1 := filepath.Join(t.TempDir(), "manifest1.json")
	out2 := filepath.Join(t.TempDir(), "manifest2.json")

	rep1, err := VerifySubstrateSmoke(context.Background(), leanBin, lakeDir, out1)
	if err != nil {
		t.Fatalf("VerifySubstrateSmoke(1) failed: %v", err)
	}
	rep2, err := VerifySubstrateSmoke(context.Background(), leanBin, lakeDir, out2)
	if err != nil {
		t.Fatalf("VerifySubstrateSmoke(2) failed: %v", err)
	}
	if !rep1.LakeBuildPassed || !rep1.SmokePassed || !rep1.NoSorryClean {
		t.Fatalf("unexpected smoke report state: %+v", rep1)
	}
	if len(rep1.SmokeChecks) < 21 {
		t.Fatalf("expected expanded SmokeChecks >= 21, got %d", len(rep1.SmokeChecks))
	}
	if rep1.ManifestHash != idx1.ManifestHash || rep1.ManifestHash != rep2.ManifestHash {
		t.Fatalf("ManifestHash mismatch across index and smoke runs: idx=%q rep1=%q rep2=%q",
			idx1.ManifestHash, rep1.ManifestHash, rep2.ManifestHash)
	}

	wantSmoke := map[string]bool{
		"NoetherSubstrate.Smoke.smoke_fermat_5_euler":   false,
		"NoetherSubstrate.Smoke.smoke_fermat_mod3":      false,
		"NoetherSubstrate.Smoke.smoke_mersenne_div_mul": false,
	}
	for _, sc := range rep1.SmokeChecks {
		if !sc.Passed {
			t.Fatalf("smoke check failed: %+v", sc)
		}
		if _, ok := wantSmoke[sc.Symbol]; ok {
			wantSmoke[sc.Symbol] = true
		}
	}
	for sym, seen := range wantSmoke {
		if !seen {
			t.Errorf("expected smoke check %q to be verified", sym)
		}
	}

	raw1, err := os.ReadFile(out1)
	if err != nil {
		t.Fatalf("read manifest1: %v", err)
	}
	raw2, err := os.ReadFile(out2)
	if err != nil {
		t.Fatalf("read manifest2: %v", err)
	}
	if string(raw1) != string(raw2) {
		t.Fatalf("written library_manifest.json is not byte-for-byte reproducible")
	}

	t.Logf("fermat & mersenne substrate index verified: modules=%d decls=%d smoke=%d manifest_hash=%s",
		idx1.ModuleCount, idx1.DeclCount, len(rep1.SmokeChecks), rep1.ManifestHash)
}

func TestSubstrateIndexBunyakovskySq1(t *testing.T) {
	lakeDir := filepath.Join("..", "..", "substrate")

	idx1, err := BuildDeclarationIndex(lakeDir)
	if err != nil {
		t.Fatalf("BuildDeclarationIndex(1) failed: %v", err)
	}
	idx2, err := BuildDeclarationIndex(lakeDir)
	if err != nil {
		t.Fatalf("BuildDeclarationIndex(2) failed: %v", err)
	}
	if idx1.ManifestHash == "" || idx1.ManifestHash != idx2.ManifestHash {
		t.Fatalf("ManifestHash not reproducible: %q vs %q", idx1.ManifestHash, idx2.ManifestHash)
	}

	foundModule := false
	for _, m := range idx1.Modules {
		if m.Module == "NoetherSubstrate.BunyakovskySq1" {
			foundModule = true
			break
		}
	}
	if !foundModule {
		t.Fatalf("expected module NoetherSubstrate.BunyakovskySq1 in %v", idx1.Modules)
	}

	wantDecls := map[string]bool{
		"NoetherSubstrate.BunyakovskySq1.sqPlusOne":                    false,
		"NoetherSubstrate.BunyakovskySq1.sq_plus_one_never_div3":       false,
		"NoetherSubstrate.BunyakovskySq1.sq_plus_one_never_div4":       false,
		"NoetherSubstrate.BunyakovskySq1.sq_plus_one_never_div7":       false,
		"NoetherSubstrate.BunyakovskySq1.sq_plus_one_never_div11":      false,
		"NoetherSubstrate.BunyakovskySq1.sq_plus_one_mod5_div":         false,
		"NoetherSubstrate.BunyakovskySq1.sq_plus_one_mod13_div":        false,
		"NoetherSubstrate.BunyakovskySq1.sq_plus_one_even_mod4_eq1":    false,
		"NoetherSubstrate.BunyakovskySq1.sq_plus_one_odd_div2":         false,
		"NoetherSubstrate.BunyakovskySq1.sq_plus_one_prime_ge5_even":   false,
		"NoetherSubstrate.BunyakovskySq1.sq_plus_one_prime_ge17_mod10": false,
	}
	for _, d := range idx1.Declarations {
		if _, ok := wantDecls[d.Name]; ok {
			wantDecls[d.Name] = true
		}
	}
	for name, seen := range wantDecls {
		if !seen {
			t.Errorf("expected declaration %q to be indexed", name)
		}
	}

	leanBin := findLeanBinary(t)
	out1 := filepath.Join(t.TempDir(), "manifest1.json")
	out2 := filepath.Join(t.TempDir(), "manifest2.json")

	rep1, err := VerifySubstrateSmoke(context.Background(), leanBin, lakeDir, out1)
	if err != nil {
		t.Fatalf("VerifySubstrateSmoke(1) failed: %v", err)
	}
	rep2, err := VerifySubstrateSmoke(context.Background(), leanBin, lakeDir, out2)
	if err != nil {
		t.Fatalf("VerifySubstrateSmoke(2) failed: %v", err)
	}
	if !rep1.LakeBuildPassed || !rep1.SmokePassed || !rep1.NoSorryClean {
		t.Fatalf("unexpected smoke report state: %+v", rep1)
	}
	if len(rep1.SmokeChecks) < 24 {
		t.Fatalf("expected expanded SmokeChecks >= 24, got %d", len(rep1.SmokeChecks))
	}
	if rep1.ManifestHash != idx1.ManifestHash || rep1.ManifestHash != rep2.ManifestHash {
		t.Fatalf("ManifestHash mismatch across index and smoke runs: idx=%q rep1=%q rep2=%q",
			idx1.ManifestHash, rep1.ManifestHash, rep2.ManifestHash)
	}

	wantSmoke := map[string]bool{
		"NoetherSubstrate.Smoke.smoke_bunya_never_div_3_7_11": false,
		"NoetherSubstrate.Smoke.smoke_bunya_mod5_div":         false,
		"NoetherSubstrate.Smoke.smoke_bunya_prime_ge17_mod10": false,
	}
	for _, sc := range rep1.SmokeChecks {
		if !sc.Passed {
			t.Fatalf("smoke check failed: %+v", sc)
		}
		if _, ok := wantSmoke[sc.Symbol]; ok {
			wantSmoke[sc.Symbol] = true
		}
	}
	for sym, seen := range wantSmoke {
		if !seen {
			t.Errorf("expected smoke check %q to be verified", sym)
		}
	}

	raw1, err := os.ReadFile(out1)
	if err != nil {
		t.Fatalf("read manifest1: %v", err)
	}
	raw2, err := os.ReadFile(out2)
	if err != nil {
		t.Fatalf("read manifest2: %v", err)
	}
	if string(raw1) != string(raw2) {
		t.Fatalf("written library_manifest.json is not byte-for-byte reproducible")
	}

	t.Logf("bunyakovsky sq+1 substrate index verified: modules=%d decls=%d smoke=%d manifest_hash=%s",
		idx1.ModuleCount, idx1.DeclCount, len(rep1.SmokeChecks), rep1.ManifestHash)
}

func TestSubstrateIndexMordellMod1(t *testing.T) {
	lakeDir := filepath.Join("..", "..", "substrate")

	idx1, err := BuildDeclarationIndex(lakeDir)
	if err != nil {
		t.Fatalf("BuildDeclarationIndex(1) failed: %v", err)
	}
	idx2, err := BuildDeclarationIndex(lakeDir)
	if err != nil {
		t.Fatalf("BuildDeclarationIndex(2) failed: %v", err)
	}
	if idx1.ManifestHash == "" || idx1.ManifestHash != idx2.ManifestHash {
		t.Fatalf("ManifestHash not reproducible: %q vs %q", idx1.ManifestHash, idx2.ManifestHash)
	}

	foundModule := false
	for _, m := range idx1.Modules {
		if m.Module == "NoetherSubstrate.MordellMod1" {
			foundModule = true
			break
		}
	}
	if !foundModule {
		t.Fatalf("expected module NoetherSubstrate.MordellMod1 in %v", idx1.Modules)
	}

	wantDecls := map[string]bool{
		"NoetherSubstrate.MordellMod1.erdos_straus_mordell_mod1_family": false,
		"NoetherSubstrate.MordellMod1.es_mod13_0":                       false,
		"NoetherSubstrate.MordellMod1.es_mod13_8":                       false,
		"NoetherSubstrate.MordellMod1.es_mod13_11":                      false,
		"NoetherSubstrate.MordellMod1.es_mod29_0":                       false,
		"NoetherSubstrate.MordellMod1.es_mod29_18":                      false,
		"NoetherSubstrate.MordellMod1.es_mod29_27":                      false,
		"NoetherSubstrate.MordellMod1.es_mod37_0":                       false,
		"NoetherSubstrate.MordellMod1.es_mod37_23":                      false,
		"NoetherSubstrate.MordellMod1.es_mod37_35":                      false,
		"NoetherSubstrate.MordellMod1.es_mod53_0":                       false,
		"NoetherSubstrate.MordellMod1.es_mod53_33":                      false,
		"NoetherSubstrate.MordellMod1.es_mod53_45":                      false,
		"NoetherSubstrate.MordellMod1.es_mod53_48":                      false,
		"NoetherSubstrate.MordellMod1.es_mod53_51":                      false,
		"NoetherSubstrate.MordellMod1.es_mod61_0":                       false,
		"NoetherSubstrate.MordellMod1.es_mod61_38":                      false,
		"NoetherSubstrate.MordellMod1.es_mod61_59":                      false,
		"NoetherSubstrate.MordellMod1.es_mod73_0":                       false,
		"NoetherSubstrate.MordellMod1.es_mod73_62":                      false,
		"NoetherSubstrate.MordellMod1.es_mod73_68":                      false,
	}
	for _, d := range idx1.Declarations {
		if _, ok := wantDecls[d.Name]; ok {
			wantDecls[d.Name] = true
		}
	}
	for name, seen := range wantDecls {
		if !seen {
			t.Errorf("expected declaration %q to be indexed", name)
		}
	}

	leanBin := findLeanBinary(t)
	out1 := filepath.Join(t.TempDir(), "manifest1.json")
	out2 := filepath.Join(t.TempDir(), "manifest2.json")

	rep1, err := VerifySubstrateSmoke(context.Background(), leanBin, lakeDir, out1)
	if err != nil {
		t.Fatalf("VerifySubstrateSmoke(1) failed: %v", err)
	}
	rep2, err := VerifySubstrateSmoke(context.Background(), leanBin, lakeDir, out2)
	if err != nil {
		t.Fatalf("VerifySubstrateSmoke(2) failed: %v", err)
	}
	if !rep1.LakeBuildPassed || !rep1.SmokePassed || !rep1.NoSorryClean {
		t.Fatalf("unexpected smoke report state: %+v", rep1)
	}
	if len(rep1.SmokeChecks) < 27 {
		t.Fatalf("expected expanded SmokeChecks >= 27, got %d", len(rep1.SmokeChecks))
	}
	if rep1.ManifestHash != idx1.ManifestHash || rep1.ManifestHash != rep2.ManifestHash {
		t.Fatalf("ManifestHash mismatch across index and smoke runs: idx=%q rep1=%q rep2=%q",
			idx1.ManifestHash, rep1.ManifestHash, rep2.ManifestHash)
	}

	wantSmoke := map[string]bool{
		"NoetherSubstrate.Smoke.smoke_mordell_mod1_p13": false,
		"NoetherSubstrate.Smoke.smoke_mordell_mod1_p53": false,
		"NoetherSubstrate.Smoke.smoke_mordell_mod1_p73": false,
	}
	for _, sc := range rep1.SmokeChecks {
		if !sc.Passed {
			t.Fatalf("smoke check failed: %+v", sc)
		}
		if _, ok := wantSmoke[sc.Symbol]; ok {
			wantSmoke[sc.Symbol] = true
		}
	}
	for sym, seen := range wantSmoke {
		if !seen {
			t.Errorf("expected smoke check %q to be verified", sym)
		}
	}

	raw1, err := os.ReadFile(out1)
	if err != nil {
		t.Fatalf("read manifest1: %v", err)
	}
	raw2, err := os.ReadFile(out2)
	if err != nil {
		t.Fatalf("read manifest2: %v", err)
	}
	if string(raw1) != string(raw2) {
		t.Fatalf("written library_manifest.json is not byte-for-byte reproducible")
	}

	t.Logf("mordell mod1 substrate index verified: modules=%d decls=%d smoke=%d manifest_hash=%s",
		idx1.ModuleCount, idx1.DeclCount, len(rep1.SmokeChecks), rep1.ManifestHash)
}
