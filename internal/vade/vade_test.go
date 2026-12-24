package vade

import (
	"bytes"
	"context"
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
}
