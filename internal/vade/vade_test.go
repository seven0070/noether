package vade

import (
	"bytes"
	"context"
	"encoding/json"
	"os"
	"path/filepath"
	"strings"
	"testing"
)

func TestLedgerHashChainAndTamperDetection(t *testing.T) {
	dir := t.TempDir()
	artPath := filepath.Join(dir, "sample.txt")
	if err := os.WriteFile(artPath, []byte("verified-proof-bytes\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	artHash, err := HashFile(artPath)
	if err != nil {
		t.Fatal(err)
	}

	ledgerPath := filepath.Join(dir, "ledger.jsonl")
	l, err := OpenLedger(ledgerPath)
	if err != nil {
		t.Fatal(err)
	}
	if _, err := l.Append(LedgerEntry{
		Kind:            "exact_value",
		Family:          "test_fam",
		Shift:           1,
		ExactValue:      9,
		EpistemicStatus: "PROVED",
		VerifiedByTCB:   true,
		Artifacts:       map[string]string{"sample.txt": artHash},
	}); err != nil {
		t.Fatal(err)
	}
	if _, err := l.Append(LedgerEntry{
		Kind:            "conjecture_mined",
		Family:          "test_fam",
		Formula:         "4*c + 5",
		EpistemicStatus: "BOUNDED",
		VerifiedByTCB:   true,
	}); err != nil {
		t.Fatal(err)
	}

	rep, err := AuditLedger(ledgerPath, AuditOptions{BaseDir: dir})
	if err != nil {
		t.Fatal(err)
	}
	if !rep.Valid || !rep.HashChainOK || rep.EntriesChecked != 2 || rep.ArtifactsChecked != 1 {
		t.Fatalf("expected valid audit report, got %+v", rep)
	}

	// Tamper with artifact -> audit MUST fail.
	if err := os.WriteFile(artPath, []byte("corrupted-proof-bytes\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	rep2, err := AuditLedger(ledgerPath, AuditOptions{BaseDir: dir})
	if err != nil {
		t.Fatal(err)
	}
	if rep2.Valid || len(rep2.Errors) == 0 {
		t.Fatalf("expected tampered artifact to fail audit, got %+v", rep2)
	}
	// Restore artifact, tamper with ledger entry text -> hash chain MUST fail.
	_ = os.WriteFile(artPath, []byte("verified-proof-bytes\n"), 0o644)
	raw, _ := os.ReadFile(ledgerPath)
	tampered := strings.Replace(string(raw), `"exact_value":9`, `"exact_value":8`, 1)
	_ = os.WriteFile(ledgerPath, []byte(tampered), 0o644)
	rep3, err := AuditLedger(ledgerPath, AuditOptions{BaseDir: dir})
	if err != nil {
		t.Fatal(err)
	}
	if rep3.Valid || rep3.HashChainOK {
		t.Fatalf("expected tampered ledger hash chain to fail, got %+v", rep3)
	}
}

func TestMinerAndFailureMemoryRepair(t *testing.T) {
	dir := t.TempDir()
	mem, err := OpenFailureMemory(filepath.Join(dir, "memory.json"))
	if err != nil {
		t.Fatal(err)
	}
	// Shifted 3-color Weak Schur: c=0 is 24 (exception!), c>=1 is 13*c+22.
	data := map[int]int{0: 24, 1: 35, 2: 48, 3: 61, 4: 74}
	conj, refuted := MineLinearFormula("wr3_shift", data, mem, 4)
	if conj == nil {
		t.Fatal("expected mined linear conjecture")
	}
	if conj.Slope != 13 || conj.Intercept != 22 || conj.MinShift != 1 {
		t.Fatalf("got %+v, want 13*c+22 for c>=1", conj)
	}
	if len(refuted) != 1 || refuted[0].Shift != 0 || refuted[0].Actual != 24 || refuted[0].Predicted != 22 {
		t.Fatalf("expected c=0 boundary counterexample, got %+v", refuted)
	}
	if err := mem.Record(refuted[0]); err != nil {
		t.Fatal(err)
	}
	// Re-proposing 13c+22 for c>=0 MUST be caught immediately by FailureMemory!
	bad := Conjecture{Family: "wr3_shift", Slope: 13, Intercept: 22, MinShift: 0}
	if cx := mem.ContradictedBy(bad); cx == nil || cx.Shift != 0 {
		t.Fatalf("expected FailureMemory to block c>=0 formula, got %+v", cx)
	}
	// Re-proposing 13c+22 for c>=1 is NOT contradicted.
	if cx := mem.ContradictedBy(*conj); cx != nil {
		t.Fatalf("unexpected contradiction for repaired c>=1 formula: %+v", cx)
	}
}

func TestGreedyAndAffineIntervalExtraction(t *testing.T) {
	// 1. Ordinary R_3(x+y+c=z) = 13c+14 for c>=0 (Schaal 1995)
	ordSpec := LiftSpec{
		Family:    FamilySpec{Name: "r3_shift_ord", Colors: 3, A: 1, B: 1, D: 1, Distinct: false},
		Slope:     13,
		Intercept: 14,
		MinShift:  0,
	}
	ivsOrd, ok := DiscoverAffineIntervals(ordSpec)
	if !ok {
		t.Fatal("failed to auto-extract affine intervals for ordinary 13c+14")
	}
	if len(ivsOrd) != 7 {
		t.Fatalf("expected 7 palindromic intervals for 13c+14, got %d: %+v", len(ivsOrd), ivsOrd)
	}

	// 2. Weak (distinct) WR_3(x+y+c=z) = 13c+22 for c>=1 (Boza et al. 2019)
	weakSpec := LiftSpec{
		Family:    FamilySpec{Name: "wr3_shift", Colors: 3, A: 1, B: 1, D: 1, Distinct: true},
		Slope:     13,
		Intercept: 22,
		MinShift:  1,
	}
	ivsWeak, ok := DiscoverAffineIntervals(weakSpec)
	if !ok {
		t.Fatal("failed to auto-extract affine intervals for distinct 13c+22")
	}
	if len(ivsWeak) != 7 {
		t.Fatalf("expected 7 palindromic intervals for 13c+22, got %d: %+v", len(ivsWeak), ivsWeak)
	}
}

func TestRunCampaignBuiltinEndToEnd(t *testing.T) {
	dir := t.TempDir()
	spec := CampaignSpec{
		Name:       "builtin_2color_shifted_schur",
		Backend:    "builtin", // pure Go CDCL v3 — zero external binaries required!
		TimeoutSec: 15,
		Families: []FamilySpec{
			{
				Name:             "r2_shift_ord",
				Colors:           2,
				A:                1,
				B:                1,
				D:                1,
				Distinct:         false,
				StartShift:       0,
				EndShift:         4,
				MaxN:             60,
				LiteratureStatus: "published-formalized",
			},
		},
		SeededConjectures: []Conjecture{
			{
				ID:          "bad_seed_4c_plus_3",
				Family:      "r2_shift_ord",
				FormulaType: "linear",
				Slope:       4,
				Intercept:   3,
				MinShift:    0,
			},
		},
	}

	var logBuf bytes.Buffer
	sum, err := RunCampaign(context.Background(), spec, dir, &logBuf)
	if err != nil {
		t.Fatalf("RunCampaign failed: %v\nLog:\n%s", err, logBuf.String())
	}
	// Ordinary 2-color R_2(x+y+c=z) = 4c + 5 -> 5, 9, 13, 17, 21.
	want := map[int]int{0: 5, 1: 9, 2: 13, 3: 17, 4: 21}
	got := sum.Results["r2_shift_ord"]
	for c, w := range want {
		if got[c] != w {
			t.Fatalf("shift c=%d: got %d, want %d (all=%v)", c, got[c], w, got)
		}
	}
	if sum.ConjecturesRefuted < 1 {
		t.Fatalf("expected seeded bad conjecture to be refuted, got %+v", sum)
	}
	if len(sum.ConjecturesMined) != 1 || sum.ConjecturesMined[0].Slope != 4 || sum.ConjecturesMined[0].Intercept != 5 {
		t.Fatalf("expected mined law 4*c+5, got %+v", sum.ConjecturesMined)
	}

	// Independently audit ledger hash chain + every stored DRAT proof via frozen TCB!
	rep, err := AuditLedger(sum.LedgerPath, AuditOptions{
		BaseDir:   dir,
		CheckDRAT: true,
	})
	if err != nil {
		t.Fatal(err)
	}
	if !rep.Valid || rep.DRATChecked != 5 {
		t.Fatalf("expected valid ledger with 5 TCB-checked DRAT proofs, got %+v", rep)
	}
}

func TestVerifyLeanPurityRejectsCheating(t *testing.T) {
	dir := t.TempDir()
	clean := filepath.Join(dir, "clean.lean")
	_ = os.WriteFile(clean, []byte("/- zero sorry, zero native_decide -/\n-- no sorry here\ntheorem ok : 1 + 1 = 2 := rfl\n"), 0o644)
	if err := VerifyLeanPurity(clean); err != nil {
		t.Fatalf("expected clean file to pass, got %v", err)
	}

	badSorry := filepath.Join(dir, "bad_sorry.lean")
	_ = os.WriteFile(badSorry, []byte("theorem cheat : False := by sorry\n"), 0o644)
	if err := VerifyLeanPurity(badSorry); err == nil {
		t.Fatal("expected sorry to be rejected")
	}

	badNative := filepath.Join(dir, "bad_native.lean")
	_ = os.WriteFile(badNative, []byte("theorem cheat : true = true := by native_decide\n"), 0o644)
	if err := VerifyLeanPurity(badNative); err == nil {
		t.Fatal("expected native_decide to be rejected")
	}

	nestedClean := filepath.Join(dir, "nested_clean.lean")
	_ = os.WriteFile(nestedClean, []byte("/- outer /- sorry -/ still comment -/\ntheorem ok : 1 + 1 = 2 := rfl\n"), 0o644)
	if err := VerifyLeanPurity(nestedClean); err != nil {
		t.Fatalf("expected nested comment file to pass, got %v", err)
	}

	rejectCases := map[string]string{
		"line_block_bypass.lean": "-- /-\nsorry\n-/",
		"bad_sorryax.lean":       "theorem cheat : False := sorryAx\n",
		"bad_admit.lean":         "theorem cheat : False := by admit\n",
		"bad_axiom.lean":         "axiom bad : False\n",
		"unclosed_block.lean":    "/- unclosed\ntheorem ok : True := trivial\n",
	}
	for name, content := range rejectCases {
		p := filepath.Join(dir, name)
		_ = os.WriteFile(p, []byte(content), 0o644)
		if err := VerifyLeanPurity(p); err == nil {
			t.Fatalf("expected %s to be rejected by VerifyLeanPurity", name)
		}
	}
}

func TestRunAlgebraTasksAndCertAudit(t *testing.T) {
	dir := t.TempDir()
	spec := CampaignSpec{
		Name:    "algebra_multi_domain_test",
		Backend: "builtin",
		AlgebraTasks: []AlgebraTask{
			{
				Name: "binomial_cube",
				Kind: "poly_eq",
				LHS:  "(x + y)^3",
				RHS:  "x^3 + 3*x^2*y + 3*x*y^2 + y^3",
			},
			{
				Name: "freshman_dream_false",
				Kind: "poly_eq",
				LHS:  "(x + y)^3",
				RHS:  "x^3 + y^3",
			},
			{
				Name:       "quartic_sos_bound",
				Kind:       "sos",
				Poly:       "x^4 - 2*x^2 + 3",
				LowerBound: "2",
				Vars:       []string{"x"},
				SOSTerms: []SOSTermSpec{
					{Coeff: "1", Poly: "x^2 - 1"},
				},
			},
			{
				Name:       "hallucinated_sos_rejected",
				Kind:       "sos",
				Poly:       "x^2 - 1",
				LowerBound: "0",
				Vars:       []string{"x"},
				SOSTerms: []SOSTermSpec{
					{Coeff: "1", Poly: "x"},
				},
			},
		},
	}

	var logBuf bytes.Buffer
	sum, err := RunCampaign(context.Background(), spec, dir, &logBuf)
	if err != nil {
		t.Fatalf("RunCampaign algebra failed: %v\n%s", err, logBuf.String())
	}
	if sum.AlgebraChecked != 4 || sum.AlgebraProved != 2 || sum.AlgebraRefuted != 1 {
		t.Fatalf("unexpected algebra summary counts: checked=%d proved=%d refuted=%d outcomes=%+v",
			sum.AlgebraChecked, sum.AlgebraProved, sum.AlgebraRefuted, sum.AlgebraOutcomes)
	}
	if sum.AlgebraOutcomes[3].EpistemicStatus != "UNKNOWN" || sum.AlgebraOutcomes[3].VerifiedByTCB {
		t.Fatalf("hallucinated SOS MUST NOT pass TCB: %+v", sum.AlgebraOutcomes[3])
	}

	rep, err := AuditLedger(sum.LedgerPath, AuditOptions{BaseDir: dir, CheckDRAT: true})
	if err != nil {
		t.Fatal(err)
	}
	if !rep.Valid || rep.CertsChecked != 3 {
		t.Fatalf("expected valid ledger with 3 kernel-verified certs, got %+v", rep)
	}

	// Tamper with a .cert.json -> AuditLedger MUST catch both digest & kernel failure.
	certFile := filepath.Join(dir, "algebra", "binomial_cube.cert.json")
	raw, err := os.ReadFile(certFile)
	if err != nil {
		t.Fatal(err)
	}
	_ = os.WriteFile(certFile, bytes.Replace(raw, []byte("x^3"), []byte("x^4"), 1), 0o644)
	repBad, err := AuditLedger(sum.LedgerPath, AuditOptions{BaseDir: dir})
	if err != nil {
		t.Fatal(err)
	}
	if repBad.Valid || len(repBad.Errors) == 0 {
		t.Fatalf("expected tampered .cert.json to fail audit, got %+v", repBad)
	}
}

func TestCPSLRATProofTermBuilder(t *testing.T) {
	// Trivial UNSAT CNF:
	// c1: (1 2)
	// c2: (-1 2)
	// c3: (1 -2)
	// c4: (-1 -2)
	// LRAT derivation:
	// c5: (2)    hints: 1 2
	// c6: (-2)   hints: 3 4
	// c7: ()     hints: 5 6
	allMeta := map[int]lratClauseMeta{
		1: {lits: []int{1, 2}, origRef: "o1"},
		2: {lits: []int{-1, 2}, origRef: "o2"},
		3: {lits: []int{1, -2}, origRef: "o3"},
		4: {lits: []int{-1, -2}, origRef: "o4"},
	}
	isDerived := map[int]bool{}

	c5, err := buildCPSProofTerm([]int{2}, []int{1, 2}, allMeta, isDerived)
	if err != nil || c5 == "" {
		t.Fatalf("expected valid CPS term for lemma 5, got err=%v term=%q", err, c5)
	}
	allMeta[5] = lratClauseMeta{lits: []int{2}}
	isDerived[5] = true

	c6, err := buildCPSProofTerm([]int{-2}, []int{3, 4}, allMeta, isDerived)
	if err != nil || c6 == "" {
		t.Fatalf("expected valid CPS term for lemma 6, got err=%v term=%q", err, c6)
	}
	allMeta[6] = lratClauseMeta{lits: []int{-2}}
	isDerived[6] = true

	c7, err := buildCPSProofTerm(nil, []int{5, 6}, allMeta, isDerived)
	if err != nil || c7 == "" {
		t.Fatalf("expected valid CPS term for empty clause lemma 7, got err=%v term=%q", err, c7)
	}
	// Must be pure constructive lambda/let term with zero Classical/tactics!
	for _, forbidden := range []string{"by ", "decide", "sorry", "Classical"} {
		if strings.Contains(c5+c6+c7, forbidden) {
			t.Fatalf("CPS term contains forbidden %q: %s | %s | %s", forbidden, c5, c6, c7)
		}
	}
}

func TestTruthSinkAndFlashbackSaveRestoreTamper(t *testing.T) {
	dir := t.TempDir()
	l, err := OpenLedger(filepath.Join(dir, "ledger.jsonl"))
	if err != nil {
		t.Fatal(err)
	}
	if _, err := l.Append(LedgerEntry{
		Kind:            "exact_value",
		Family:          "fam_a",
		Shift:           0,
		ExactValue:      5,
		EpistemicStatus: "PROVED",
		VerifiedByTCB:   true,
	}); err != nil {
		t.Fatal(err)
	}

	// Save Flashback #1 (1 entry, 0 counterexamples).
	fb1, err := SaveFlashback(dir, "initial")
	if err != nil {
		t.Fatal(err)
	}
	if fb1.LedgerEntries != 1 {
		t.Fatalf("expected 1 ledger entry in fb1, got %+v", fb1)
	}

	// Mutate workspace: add entry #2 + FailureMemory counterexample.
	if _, err := l.Append(LedgerEntry{
		Kind:            "exact_value",
		Family:          "fam_a",
		Shift:           1,
		ExactValue:      9,
		EpistemicStatus: "PROVED",
		VerifiedByTCB:   true,
	}); err != nil {
		t.Fatal(err)
	}
	mem, err := OpenFailureMemory(filepath.Join(dir, "memory.json"))
	if err != nil {
		t.Fatal(err)
	}
	_ = mem.Record(Counterexample{Family: "fam_a", FormulaDesc: "2*c + 5", Shift: 1, Predicted: 7, Actual: 9, Reason: "refuted"})

	sink, err := BuildTruthSink(dir, 16)
	if err != nil {
		t.Fatal(err)
	}
	if sink.LedgerEntries != 2 || len(sink.RefutedCounterexamples) != 1 || !strings.Contains(sink.PromptBlock, "2*c + 5") {
		t.Fatalf("unexpected truth sink: %+v", sink)
	}

	// Restore Flashback #1 -> back to 1 entry and memory.json removed!
	if _, err := RestoreFlashback(dir, fb1.ID); err != nil {
		t.Fatal(err)
	}
	sink2, err := BuildTruthSink(dir, 16)
	if err != nil {
		t.Fatal(err)
	}
	if sink2.LedgerEntries != 1 || len(sink2.RefutedCounterexamples) != 0 {
		t.Fatalf("expected restored workspace to have 1 entry and 0 cx, got %+v", sink2)
	}

	// Tamper with snapshot file -> RestoreFlashback MUST reject!
	snapLedger := filepath.Join(dir, ".flashbacks", fb1.ID, "ledger.jsonl")
	raw, _ := os.ReadFile(snapLedger)
	_ = os.WriteFile(snapLedger, append(raw, ' '), 0o644)
	if _, err := RestoreFlashback(dir, fb1.ID); err == nil {
		t.Fatal("expected tampered flashback snapshot to fail restore")
	}
}

func TestProofLifeEnergyConservationAndMutation(t *testing.T) {
	dir := t.TempDir()
	spec := EvolveSpec{
		Name:                 "proof_life_2color_unit",
		Seed:                 7,
		Backend:              "builtin",
		TotalEnergyMs:        30000,
		InitialEnergyMs:      6000,
		MaxOrganisms:         4,
		MaxShiftsPerOrganism: 4,
		TimeoutSec:           10,
		MaxN:                 60,
		SeedFamilies: []FamilySpec{
			{Name: "r2_seed", Colors: 2, A: 1, B: 1, D: 1, ShiftStep: 1, Distinct: false},
		},
	}

	var logBuf bytes.Buffer
	sum, err := RunEvolution(context.Background(), spec, dir, &logBuf)
	if err != nil {
		t.Fatalf("RunEvolution failed: %v\nLog:\n%s", err, logBuf.String())
	}
	if sum.TotalOrganisms < 2 {
		t.Fatalf("expected Proof-Life to mutate and spawn offspring, got %d organisms\nLog:\n%s", sum.TotalOrganisms, logBuf.String())
	}
	if len(sum.MinedLaws) == 0 {
		t.Fatalf("expected at least 1 mined linear law, got none\nLog:\n%s", logBuf.String())
	}
	// Strict Energy Conservation Law: TotalSpent + Reserve == TotalEnergy (since graduated/extinct recycle leftover energy).
	if sum.TotalSpentMs+sum.ReserveEnergyMs != sum.TotalEnergyMs {
		t.Fatalf("energy conservation violated: spent=%d + reserve=%d != total=%d",
			sum.TotalSpentMs, sum.ReserveEnergyMs, sum.TotalEnergyMs)
	}

	// genomes.json must exist and be tracked cleanly by Flashbacks + ledger audit MUST pass!
	if _, err := os.Stat(sum.GenomesPath); err != nil {
		t.Fatalf("missing genomes.json: %v", err)
	}
	fb, err := SaveFlashback(dir, "post_evolve")
	if err != nil {
		t.Fatalf("SaveFlashback after evolve failed: %v", err)
	}
	if _, ok := fb.FileHashes["genomes.json"]; !ok {
		t.Fatalf("expected flashback to track genomes.json: %+v", fb.FileHashes)
	}
	rep, err := AuditLedger(sum.LedgerPath, AuditOptions{BaseDir: dir, CheckDRAT: true})
	if err != nil || !rep.Valid || rep.DRATChecked == 0 {
		t.Fatalf("expected valid Proof-Life ledger audit, got rep=%+v err=%v", rep, err)
	}
}

func TestRadoFamilySymBreak(t *testing.T) {
	ctx := context.Background()

	runRado := func(backend string, fam FamilySpec) (*RunSummary, []LedgerEntry) {
		dir := t.TempDir()
		spec := CampaignSpec{
			Name:       fam.Name + "_symbreak_test",
			Backend:    backend,
			TimeoutSec: 15,
			Families:   []FamilySpec{fam},
		}
		var logBuf bytes.Buffer
		sum, err := RunCampaign(ctx, spec, dir, &logBuf)
		if err != nil {
			t.Fatalf("%s (symBreak=%v) failed: %v\nLog:\n%s", fam.Name, fam.SymBreak, err, logBuf.String())
		}
		entries, err := LoadLedger(sum.LedgerPath)
		if err != nil {
			t.Fatalf("LoadLedger %s (symBreak=%v): %v", fam.Name, fam.SymBreak, err)
		}
		rep, err := AuditLedger(sum.LedgerPath, AuditOptions{BaseDir: dir, CheckDRAT: true})
		if err != nil || !rep.Valid {
			t.Fatalf("AuditLedger %s (symBreak=%v) failed: rep=%+v err=%v", fam.Name, fam.SymBreak, rep, err)
		}
		return sum, entries
	}

	assertColoringSymBreak := func(t *testing.T, sum *RunSummary, entry LedgerEntry, wantSym bool) {
		t.Helper()
		var colRel string
		for rel := range entry.Artifacts {
			if strings.HasSuffix(rel, ".coloring.json") {
				colRel = rel
				break
			}
		}
		if colRel == "" {
			t.Fatalf("missing coloring JSON artifact in %+v", entry.Artifacts)
		}
		colBytes, err := os.ReadFile(filepath.Join(sum.OutDir, colRel))
		if err != nil {
			t.Fatalf("read coloring JSON: %v", err)
		}
		var colMeta map[string]any
		if err := json.Unmarshal(colBytes, &colMeta); err != nil {
			t.Fatalf("unmarshal coloring JSON: %v", err)
		}
		if wantSym {
			if sb, ok := colMeta["sym_break"].(bool); !ok || !sb {
				t.Fatalf("expected sym_break=true in coloring JSON, got %v", colMeta)
			}
			if pm, ok := colMeta["proof_mode"].(string); !ok || pm != "sym_broken_rgs" {
				t.Fatalf("expected proof_mode=sym_broken_rgs in coloring JSON, got %v", colMeta)
			}
		} else {
			if _, exists := colMeta["sym_break"]; exists {
				t.Fatalf("raw coloring JSON unexpectedly contains sym_break: %s", string(colBytes))
			}
		}
	}

	// 1. 3-color Schur S(3) = 14 (a=1, b=1, d=1, shift=0, distinct=false, colors=3, max_n=16).
	schurSpec := FamilySpec{
		Name: "schur3", Colors: 3, A: 1, B: 1, D: 1, Distinct: false, Shifts: []int{0}, MaxN: 16,
	}
	schurRawSpec := schurSpec
	schurSymSpec := schurSpec
	schurSymSpec.SymBreak = true

	rawSchur, rawSchurEntries := runRado("builtin", schurRawSpec)
	symSchur, symSchurEntries := runRado("builtin", schurSymSpec)
	if rawSchur.Results["schur3"][0] != 14 || symSchur.Results["schur3"][0] != 14 {
		t.Fatalf("Schur3 mismatch: raw=%d sym=%d want=14", rawSchur.Results["schur3"][0], symSchur.Results["schur3"][0])
	}
	if len(rawSchurEntries) != 1 || len(symSchurEntries) != 1 {
		t.Fatalf("expected 1 ledger entry each, got raw=%d sym=%d", len(rawSchurEntries), len(symSchurEntries))
	}
	if !rawSchurEntries[0].VerifiedByTCB || rawSchurEntries[0].EpistemicStatus != "PROVED" {
		t.Fatalf("raw Schur3 entry not PROVED+TCB: %+v", rawSchurEntries[0])
	}
	if strings.Contains(rawSchurEntries[0].Detail, "sym-broken") {
		t.Fatalf("raw Schur3 Detail unexpectedly contains 'sym-broken': %q", rawSchurEntries[0].Detail)
	}
	if !symSchurEntries[0].VerifiedByTCB || symSchurEntries[0].EpistemicStatus != "PROVED" {
		t.Fatalf("sym-broken Schur3 entry not PROVED+TCB: %+v", symSchurEntries[0])
	}
	if !strings.Contains(symSchurEntries[0].Detail, "sym-broken") {
		t.Fatalf("sym-broken Schur3 Detail missing 'sym-broken': %q", symSchurEntries[0].Detail)
	}
	assertColoringSymBreak(t, rawSchur, rawSchurEntries[0], false)
	assertColoringSymBreak(t, symSchur, symSchurEntries[0], true)
	t.Logf("S(3)=14 elapsed: raw=%dms | sym-broken=%dms", rawSchur.ElapsedMs, symSchur.ElapsedMs)

	// 2. Distinct 3-color Rado x + 2y + 1 = z (a=1, b=2, d=1, shift=1, distinct=true, colors=3, max_n=25).
	// Odd->0, Even->1 avoids x+2y+1=z over all N, so max_n=25 verifies the BOUNDED provenance path.
	x2y1Spec := FamilySpec{
		Name: "rado_x_2y_1_z", Colors: 3, A: 1, B: 2, D: 1, Distinct: true, Shifts: []int{1}, MaxN: 25,
	}
	x2y1RawSpec := x2y1Spec
	x2y1SymSpec := x2y1Spec
	x2y1SymSpec.SymBreak = true

	rawX2Y1, rawX2Y1Entries := runRado("adaptive", x2y1RawSpec)
	symX2Y1, symX2Y1Entries := runRado("adaptive", x2y1SymSpec)
	if rawX2Y1Entries[0].Kind != "bounded" || symX2Y1Entries[0].Kind != "bounded" {
		t.Fatalf("expected bounded entries for x+2y+1=z@25, got raw=%+v sym=%+v", rawX2Y1Entries[0], symX2Y1Entries[0])
	}
	if strings.Contains(rawX2Y1Entries[0].Detail, "sym-broken") {
		t.Fatalf("raw bounded Detail unexpectedly contains 'sym-broken': %q", rawX2Y1Entries[0].Detail)
	}
	if !strings.Contains(symX2Y1Entries[0].Detail, "sym-broken") {
		t.Fatalf("sym-broken bounded Detail missing 'sym-broken': %q", symX2Y1Entries[0].Detail)
	}
	t.Logf("Distinct 3-color x+2y+1=z (max_n=25 BOUNDED) elapsed: raw=%dms | sym-broken=%dms", rawX2Y1.ElapsedMs, symX2Y1.ElapsedMs)

	// 3. Distinct 3-color Rado x + 2y = 2z (exact = 24 <= max_n=25), checking saved coloring JSON provenance.
	x2y2zSpec := FamilySpec{
		Name: "rado_x_2y_2z", Colors: 3, A: 1, B: 2, D: 2, Distinct: true, Shifts: []int{0}, MaxN: 25,
	}
	x2y2zRawSpec := x2y2zSpec
	x2y2zSymSpec := x2y2zSpec
	x2y2zSymSpec.SymBreak = true

	rawX2Y2Z, rawX2Y2ZEntries := runRado("adaptive", x2y2zRawSpec)
	symX2Y2Z, symX2Y2ZEntries := runRado("adaptive", x2y2zSymSpec)
	if rawX2Y2Z.Results["rado_x_2y_2z"][0] != 24 || symX2Y2Z.Results["rado_x_2y_2z"][0] != 24 {
		t.Fatalf("x+2y=2z mismatch: raw=%d sym=%d want=24", rawX2Y2Z.Results["rado_x_2y_2z"][0], symX2Y2Z.Results["rado_x_2y_2z"][0])
	}
	if !symX2Y2ZEntries[0].VerifiedByTCB || symX2Y2ZEntries[0].EpistemicStatus != "PROVED" || !strings.Contains(symX2Y2ZEntries[0].Detail, "sym-broken") {
		t.Fatalf("unexpected sym-broken x+2y=2z entry: %+v", symX2Y2ZEntries[0])
	}
	assertColoringSymBreak(t, rawX2Y2Z, rawX2Y2ZEntries[0], false)
	assertColoringSymBreak(t, symX2Y2Z, symX2Y2ZEntries[0], true)
	t.Logf("Distinct 3-color x+2y=2z (exact=24) elapsed: raw=%dms | sym-broken=%dms", rawX2Y2Z.ElapsedMs, symX2Y2Z.ElapsedMs)

	// 4. 3-color Rado x + 3y = 6z (ordinary=81, distinct=162; fast < 1s).
	for _, tc := range []struct {
		name     string
		distinct bool
		want     int
	}{
		{name: "rado_x_3y_6z_ord", distinct: false, want: 81},
		{name: "rado_x_3y_6z_dist", distinct: true, want: 162},
	} {
		base := FamilySpec{
			Name: tc.name, Colors: 3, A: 1, B: 3, D: 6, Distinct: tc.distinct, Shifts: []int{0}, MaxN: 180,
		}
		rawS, symS := base, base
		symS.SymBreak = true
		rSum, _ := runRado("adaptive", rawS)
		sSum, sEntries := runRado("adaptive", symS)
		if rSum.Results[tc.name][0] != tc.want || sSum.Results[tc.name][0] != tc.want {
			t.Fatalf("%s mismatch: raw=%d sym=%d want=%d", tc.name, rSum.Results[tc.name][0], sSum.Results[tc.name][0], tc.want)
		}
		if !sEntries[0].VerifiedByTCB || sEntries[0].EpistemicStatus != "PROVED" || !strings.Contains(sEntries[0].Detail, "sym-broken") {
			t.Fatalf("unexpected %s sym-broken entry: %+v", tc.name, sEntries[0])
		}
		assertColoringSymBreak(t, sSum, sEntries[0], true)
		t.Logf("3-color %s (distinct=%v, exact=%d) elapsed: raw=%dms | sym-broken=%dms",
			tc.name, tc.distinct, tc.want, rSum.ElapsedMs, sSum.ElapsedMs)
	}
}

func TestVADESymRace(t *testing.T) {
	ctx := context.Background()

	runRado := func(backend string, fam FamilySpec) (*RunSummary, []LedgerEntry) {
		t.Helper()
		dir := t.TempDir()
		spec := CampaignSpec{
			Name:       fam.Name + "_symrace_test",
			Backend:    backend,
			TimeoutSec: 30,
			Families:   []FamilySpec{fam},
		}
		var logBuf bytes.Buffer
		sum, err := RunCampaign(ctx, spec, dir, &logBuf)
		if err != nil {
			t.Fatalf("%s (symRace=%v) failed: %v\nLog:\n%s", fam.Name, fam.SymRace, err, logBuf.String())
		}
		entries, err := LoadLedger(sum.LedgerPath)
		if err != nil {
			t.Fatalf("LoadLedger %s: %v", fam.Name, err)
		}
		rep, err := AuditLedger(sum.LedgerPath, AuditOptions{BaseDir: dir, CheckDRAT: true})
		if err != nil || !rep.Valid {
			t.Fatalf("AuditLedger %s failed: rep=%+v err=%v", fam.Name, rep, err)
		}
		return sum, entries
	}

	assertRadoBranchProvenance := func(t *testing.T, sum *RunSummary, entry LedgerEntry) {
		t.Helper()
		var colRel string
		for rel := range entry.Artifacts {
			if strings.HasSuffix(rel, ".coloring.json") {
				colRel = rel
				break
			}
		}
		if colRel == "" {
			t.Fatalf("missing coloring JSON artifact in %+v", entry.Artifacts)
		}
		colBytes, err := os.ReadFile(filepath.Join(sum.OutDir, colRel))
		if err != nil {
			t.Fatalf("read coloring JSON: %v", err)
		}
		var colMeta map[string]any
		if err := json.Unmarshal(colBytes, &colMeta); err != nil {
			t.Fatalf("unmarshal coloring JSON: %v", err)
		}
		_, hasSymBreakKey := colMeta["sym_break"]
		if strings.Contains(entry.Detail, "sym-broken (sat=true,") {
			if sb, ok := colMeta["sym_break"].(bool); !ok || !sb {
				t.Fatalf("Detail reports sat=true but coloring JSON missing sym_break=true: %v | detail=%q", colMeta, entry.Detail)
			}
			if pm, ok := colMeta["proof_mode"].(string); !ok || pm != "sym_broken_rgs" {
				t.Fatalf("Detail reports sat=true but coloring JSON missing proof_mode=sym_broken_rgs: %v", colMeta)
			}
		} else {
			if hasSymBreakKey {
				t.Fatalf("Detail did not report sat=true (%q), but coloring JSON has sym_break: %s", entry.Detail, string(colBytes))
			}
		}
	}

	// 1. S(3) = 14 (builtin, SymRace=true).
	schurSum, schurEntries := runRado("builtin", FamilySpec{
		Name: "schur3_race", Colors: 3, A: 1, B: 1, D: 1, Distinct: false, Shifts: []int{0}, MaxN: 16, SymRace: true,
	})
	if schurSum.Results["schur3_race"][0] != 14 {
		t.Fatalf("S(3) SymRace got %d, want 14", schurSum.Results["schur3_race"][0])
	}
	if len(schurEntries) != 1 || !schurEntries[0].VerifiedByTCB || schurEntries[0].EpistemicStatus != "PROVED" {
		t.Fatalf("unexpected S(3) SymRace ledger entry: %+v", schurEntries)
	}
	assertRadoBranchProvenance(t, schurSum, schurEntries[0])
	t.Logf("S(3)=14 SymRace elapsed=%dms | detail=%s", schurSum.ElapsedMs, schurEntries[0].Detail)

	// 2. Distinct x + 2y = 2z (exact=24, adaptive, SymRace=true).
	x2y2zSum, x2y2zEntries := runRado("adaptive", FamilySpec{
		Name: "rado_x_2y_2z_race", Colors: 3, A: 1, B: 2, D: 2, Distinct: true, Shifts: []int{0}, MaxN: 25, SymRace: true,
	})
	if x2y2zSum.Results["rado_x_2y_2z_race"][0] != 24 {
		t.Fatalf("x+2y=2z SymRace got %d, want 24", x2y2zSum.Results["rado_x_2y_2z_race"][0])
	}
	if len(x2y2zEntries) != 1 || !x2y2zEntries[0].VerifiedByTCB || x2y2zEntries[0].EpistemicStatus != "PROVED" {
		t.Fatalf("unexpected x+2y=2z SymRace ledger entry: %+v", x2y2zEntries)
	}
	assertRadoBranchProvenance(t, x2y2zSum, x2y2zEntries[0])
	t.Logf("Distinct x+2y=2z=24 SymRace elapsed=%dms | detail=%s", x2y2zSum.ElapsedMs, x2y2zEntries[0].Detail)

	// 3. Distinct x + 3y = 6z (exact=162, adaptive): static SymBreak regressed here; verify SymRace recovers/beats raw.
	x3y6zRaw, rawEntries := runRado("adaptive", FamilySpec{
		Name: "rado_x_3y_6z_dist_raw", Colors: 3, A: 1, B: 3, D: 6, Distinct: true, Shifts: []int{0}, MaxN: 180,
	})
	x3y6zSym, _ := runRado("adaptive", FamilySpec{
		Name: "rado_x_3y_6z_dist_sym", Colors: 3, A: 1, B: 3, D: 6, Distinct: true, Shifts: []int{0}, MaxN: 180, SymBreak: true,
	})
	x3y6zRace, raceEntries := runRado("adaptive", FamilySpec{
		Name: "rado_x_3y_6z_dist_race", Colors: 3, A: 1, B: 3, D: 6, Distinct: true, Shifts: []int{0}, MaxN: 180, SymRace: true,
	})
	if x3y6zRaw.Results["rado_x_3y_6z_dist_raw"][0] != 162 || x3y6zSym.Results["rado_x_3y_6z_dist_sym"][0] != 162 || x3y6zRace.Results["rado_x_3y_6z_dist_race"][0] != 162 {
		t.Fatalf("x+3y=6z mismatch: raw=%d sym=%d race=%d want=162",
			x3y6zRaw.Results["rado_x_3y_6z_dist_raw"][0], x3y6zSym.Results["rado_x_3y_6z_dist_sym"][0], x3y6zRace.Results["rado_x_3y_6z_dist_race"][0])
	}
	if len(raceEntries) != 1 || !raceEntries[0].VerifiedByTCB || raceEntries[0].EpistemicStatus != "PROVED" {
		t.Fatalf("unexpected x+3y=6z SymRace entry: %+v", raceEntries)
	}
	if strings.Contains(rawEntries[0].Detail, "sym-broken") {
		t.Fatalf("raw x+3y=6z unexpectedly stamped sym-broken: %q", rawEntries[0].Detail)
	}
	assertRadoBranchProvenance(t, x3y6zRace, raceEntries[0])
	t.Logf("Distinct x+3y=6z=162 elapsed: raw=%dms | sym=%dms | race=%dms | race_detail=%s",
		x3y6zRaw.ElapsedMs, x3y6zSym.ElapsedMs, x3y6zRace.ElapsedMs, raceEntries[0].Detail)

	// 4. R(3,4) = 9 (graph_ramsey, SymRace=true, adaptive) via RunCampaign + AuditLedger.
	r34Dir := t.TempDir()
	var r34Log bytes.Buffer
	r34Sum, err := RunCampaign(ctx, CampaignSpec{
		Name:         "r34_symrace_test",
		Backend:      "adaptive",
		AdaptiveTier: true,
		TimeoutSec:   30,
		CombinatorialTasks: []CombinatorialTask{
			{Name: "r34_race", Kind: "graph_ramsey", R: 3, S: 4, MaxN: 12, SymRace: true},
		},
	}, r34Dir, &r34Log)
	if err != nil {
		t.Fatalf("R(3,4) SymRace RunCampaign failed: %v\n%s", err, r34Log.String())
	}
	if len(r34Sum.CombinatorialOutcomes) != 1 {
		t.Fatalf("expected 1 combinatorial outcome, got %+v", r34Sum.CombinatorialOutcomes)
	}
	r34Out := r34Sum.CombinatorialOutcomes[0]
	if r34Out.ExactValue != 9 || r34Out.EpistemicStatus != "PROVED" || !r34Out.VerifiedByTCB {
		t.Fatalf("expected R(3,4)=9 PROVED+TCB, got %+v", r34Out)
	}
	r34Rep, err := AuditLedger(r34Sum.LedgerPath, AuditOptions{BaseDir: r34Dir, CheckDRAT: true})
	if err != nil || !r34Rep.Valid {
		t.Fatalf("R(3,4) SymRace AuditLedger failed: rep=%+v err=%v", r34Rep, err)
	}
	t.Logf("R(3,4)=9 SymRace elapsed=%dms | detail=%s", r34Out.ElapsedMs, r34Out.Detail)

	// 5. Negative guards: Colors==1 (Rado & vdW) and asymmetric vdW (Ks: [3, 4]) with SymRace=true NEVER stamp sym-broken.
	c1Sum, c1Entries := runRado("builtin", FamilySpec{
		Name: "rado_1color_race", Colors: 1, A: 1, B: 1, D: 1, Distinct: false, Shifts: []int{0}, MaxN: 5, SymRace: true,
	})
	if c1Sum.Results["rado_1color_race"][0] != 2 {
		t.Fatalf("1-color Schur got %d, want 2", c1Sum.Results["rado_1color_race"][0])
	}
	if strings.Contains(c1Entries[0].Detail, "sym-broken") {
		t.Fatalf("1-color Rado with SymRace=true stamped sym-broken: %q", c1Entries[0].Detail)
	}
	assertRadoBranchProvenance(t, c1Sum, c1Entries[0])

	guardDir := t.TempDir()
	var guardLog bytes.Buffer
	guardSum, err := RunCampaign(ctx, CampaignSpec{
		Name:       "symrace_negative_guards",
		Backend:    "builtin",
		TimeoutSec: 30,
		CombinatorialTasks: []CombinatorialTask{
			{Name: "vdw_1color_race", Kind: "vdw", Colors: 1, K: 3, MaxN: 5, SymRace: true},
			{Name: "vdw_asym_34_race", Kind: "vdw", Ks: []int{3, 4}, MaxN: 25, SymRace: true},
		},
	}, guardDir, &guardLog)
	if err != nil {
		t.Fatalf("negative guard RunCampaign failed: %v\n%s", err, guardLog.String())
	}
	if len(guardSum.CombinatorialOutcomes) != 2 {
		t.Fatalf("expected 2 outcomes, got %+v", guardSum.CombinatorialOutcomes)
	}
	for _, out := range guardSum.CombinatorialOutcomes {
		if out.EpistemicStatus != "PROVED" || !out.VerifiedByTCB {
			t.Fatalf("negative guard task %s not PROVED+TCB: %+v", out.Name, out)
		}
		if strings.Contains(out.Detail, "sym-broken") {
			t.Fatalf("task %s with SymRace=true must NEVER stamp sym-broken: %q", out.Name, out.Detail)
		}
	}
	if guardSum.CombinatorialOutcomes[0].ExactValue != 3 {
		t.Fatalf("W(3;1) got %d, want 3", guardSum.CombinatorialOutcomes[0].ExactValue)
	}
	if guardSum.CombinatorialOutcomes[1].ExactValue != 18 {
		t.Fatalf("W(3,4) got %d, want 18", guardSum.CombinatorialOutcomes[1].ExactValue)
	}
	guardRep, err := AuditLedger(guardSum.LedgerPath, AuditOptions{BaseDir: guardDir, CheckDRAT: true})
	if err != nil || guardRep == nil || !guardRep.Valid {
		t.Fatalf("negative guard AuditLedger failed: rep=%+v err=%v", guardRep, err)
	}
}

func TestRaceGovernorAndFallback(t *testing.T) {
	gov := NewRaceGovernor(2)
	if gov.Cap() != 2 || gov.InUse() != 0 {
		t.Fatalf("unexpected initial governor state: cap=%d inUse=%d", gov.Cap(), gov.InUse())
	}
	if !gov.TryAcquire() || !gov.TryAcquire() {
		t.Fatalf("expected first 2 TryAcquire calls to succeed")
	}
	if gov.InUse() != 2 {
		t.Fatalf("expected InUse=2, got %d", gov.InUse())
	}
	if gov.TryAcquire() {
		t.Fatalf("expected 3rd TryAcquire to fail when saturated")
	}
	gov.Release()
	if gov.InUse() != 1 {
		t.Fatalf("expected InUse=1 after Release, got %d", gov.InUse())
	}
	gov.Release()
	gov.Release() // extra Release must be a safe no-op
	if gov.InUse() != 0 {
		t.Fatalf("expected InUse=0 after extra Release, got %d", gov.InUse())
	}

	// Verify saturated defaultRaceGov falls back cleanly to single primary branch (no deadlock/race).
	prev := SetRaceGovernorSlots(1)
	t.Cleanup(func() { SetRaceGovernorSlots(prev) })
	if !defaultRaceGov.TryAcquire() {
		t.Fatalf("expected to saturate single-slot defaultRaceGov")
	}
	defer defaultRaceGov.Release()

	dir := t.TempDir()
	var logBuf bytes.Buffer
	sum, err := RunCampaign(context.Background(), CampaignSpec{
		Name:       "governor_saturated_fallback",
		Backend:    "builtin",
		TimeoutSec: 15,
		Families: []FamilySpec{
			{Name: "schur3_sat_gov", Colors: 3, A: 1, B: 1, D: 1, Distinct: false, Shifts: []int{0}, MaxN: 16, SymRace: true, SymBreak: true},
		},
	}, dir, &logBuf)
	if err != nil {
		t.Fatalf("saturated SymRace fallback failed: %v\n%s", err, logBuf.String())
	}
	if sum.Results["schur3_sat_gov"][0] != 14 {
		t.Fatalf("expected S(3)=14 on saturated fallback, got %d", sum.Results["schur3_sat_gov"][0])
	}
	rep, err := AuditLedger(sum.LedgerPath, AuditOptions{BaseDir: dir, CheckDRAT: true})
	if err != nil || !rep.Valid {
		t.Fatalf("saturated fallback AuditLedger failed: rep=%+v err=%v", rep, err)
	}
}
