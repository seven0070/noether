package vade

import (
	"context"
	"strings"
	"testing"
)

func TestMembraneCanonicalDigestAndErrorFingerprint(t *testing.T) {
	d1, c1 := CanonicalBodyDigest("intro n\nomega")
	d2, c2 := CanonicalBodyDigest("  intro   n  -- try 1\n\n  omega /- block -/\n")
	if d1 != d2 || c1 != c2 {
		t.Fatalf("expected cosmetic variants to share digest:\n1: %s (%q)\n2: %s (%q)", d1, c1, d2, c2)
	}
	d3, _ := CanonicalBodyDigest("intro n\nsimp")
	if d1 == d3 {
		t.Fatalf("expected distinct tactics to produce different digests")
	}

	fp1 := NormalizeLeanErrorFingerprint("lean failed: /tmp/noether-123/foo.lean:4:2: error: omega could not prove the goal")
	fp2 := NormalizeLeanErrorFingerprint("lean failed: /tmp/noether-999/bar.lean:18:6: error: omega could not prove the goal")
	fp3 := NormalizeLeanErrorFingerprint("lean failed: <stdin>:3:2: error: omega could not prove the goal")
	fp4 := NormalizeLeanErrorFingerprint("lean failed: <stdin>:12:4: error: omega could not prove the goal")
	if fp1 != fp2 || fp1 != fp3 || fp3 != fp4 {
		t.Fatalf("expected identical error fingerprints across paths/stdin/lines:\n1: %q\n2: %q\n3: %q\n4: %q", fp1, fp2, fp3, fp4)
	}
}

func TestMembraneBlocksCosmeticRepeatsAndTripsStagnationBreaker(t *testing.T) {
	leanBin := findLeanBinary(t)
	ctx := context.Background()
	outDir := t.TempDir()
	lib := NewLemmaLibrary()

	// Fail-first mutation test: stubborn proposer repeats the same failing tactic with cosmetic tweaks.
	var sawPivot bool
	proposerCalls := 0
	stubborn := scriptedProposer{fn: func(_ context.Context, _ LeanConjecture, _ []VerifiedLemma, attempt int, prevErr string) (string, error) {
		proposerCalls++
		if strings.Contains(prevErr, "[MEMBRANE PIVOT]") {
			sawPivot = true
		}
		switch attempt {
		case 1:
			return "rfl", nil
		case 2:
			return "  rfl  -- cosmetic retry", nil
		default:
			return "rfl\n\n", nil
		}
	}}

	out, err := ProveConjectureLoop(ctx, LeanConjecture{
		Name:               "mem_stubborn_repeat",
		Statement:          "∀ a b : Nat, a + b = b + a",
		Domain:             "algebra",
		MaxAttempts:        6,
		SkipCounterexample: true,
	}, lib, stubborn, leanBin, outDir)
	if err != nil {
		t.Fatalf("ProveConjectureLoop errored: %v", err)
	}
	if out.EpistemicStatus != "UNKNOWN" {
		t.Fatalf("expected UNKNOWN, got %+v", out)
	}
	if !out.StoppedEarly || out.StopReason != "stagnant_repeat_body" {
		t.Fatalf("expected early stagnation break on repeated body, got StoppedEarly=%v StopReason=%q", out.StoppedEarly, out.StopReason)
	}
	if out.BlockedRepeats != 2 {
		t.Fatalf("expected 2 blocked duplicate attempts (0ms skipped Lean), got %d", out.BlockedRepeats)
	}
	if out.Attempts != 3 || proposerCalls != 3 {
		t.Fatalf("expected loop to stop at attempt 3 of 6, got attempts=%d proposerCalls=%d", out.Attempts, proposerCalls)
	}
	if !sawPivot {
		t.Fatal("expected proposer to receive [MEMBRANE PIVOT] directive before breaker tripped")
	}
}

func TestMembraneDetectsSameLeanErrorAcrossDifferentBodies(t *testing.T) {
	leanBin := findLeanBinary(t)
	ctx := context.Background()
	outDir := t.TempDir()
	lib := NewLemmaLibrary()

	// Distinct bodies that all fail with the exact same underlying Lean error (`rfl` fails on `a + b = b + a`).
	bodies := []string{
		"intro a b\nrfl",
		"intro a b\ntry simp only []\nrfl",
		"intro a b\ntry decide\nrfl",
		"intro a b\ntry assumption\nrfl",
		"intro a b\nomega", // Should never be reached because attempts 1..3 already tripped error stagnation.
	}
	var sawPivot bool
	p := scriptedProposer{fn: func(_ context.Context, _ LeanConjecture, _ []VerifiedLemma, attempt int, prevErr string) (string, error) {
		if strings.Contains(prevErr, "[MEMBRANE PIVOT]") {
			sawPivot = true
		}
		if attempt-1 < len(bodies) {
			return bodies[attempt-1], nil
		}
		return "rfl", nil
	}}

	out, err := ProveConjectureLoop(ctx, LeanConjecture{
		Name:               "mem_same_err_stagnation",
		Statement:          "∀ a b : Nat, a + b = b + a",
		Domain:             "algebra",
		MaxAttempts:        5,
		SkipCounterexample: true,
	}, lib, p, leanBin, outDir)
	if err != nil {
		t.Fatalf("ProveConjectureLoop errored: %v", err)
	}
	if !out.StoppedEarly || out.StopReason != "stagnant_repeat_error" {
		t.Fatalf("expected stagnant_repeat_error early stop, got StoppedEarly=%v StopReason=%q LastError=%q", out.StoppedEarly, out.StopReason, out.LastError)
	}
	if out.Attempts != 3 {
		t.Fatalf("expected early stop at attempt 3 of 5, got %d", out.Attempts)
	}
	if !sawPivot {
		t.Fatal("expected [MEMBRANE PIVOT] on repeated Lean error fingerprint")
	}
}

func TestMembraneAbsorbsValidClosedHaveSubclaimsAndRejectsBadOnes(t *testing.T) {
	leanBin := findLeanBinary(t)
	ctx := context.Background()
	outDir := t.TempDir()
	lib := NewLemmaLibrary()

	var sawAbsorbedBanner bool
	var absorbedName string

	proposer := scriptedProposer{fn: func(_ context.Context, conj LeanConjecture, prior []VerifiedLemma, attempt int, prevErr string) (string, error) {
		if attempt == 1 {
			// Attempt 1 fails overall on the final `rfl`, BUT contains:
			//  - one valid closed universal helper `h_even_sq` (MUST BE ABSORBED)
			//  - one false helper `h_bogus` (MUST BE REJECTED by Lean pore)
			//  - one local-only `have h_local` (MUST BE REJECTED by quantifier filter)
			return strings.Join([]string{
				"intro n m",
				"have h_even_sq : ∀ k : Nat, (2 * k) * (2 * k) % 4 = 0 := by",
				"  intro k",
				"  rw [Nat.mul_mul_mul_comm]",
				"  omega",
				"have h_bogus : ∀ k : Nat, k = k + 1 := by",
				"  intro k",
				"  omega",
				"have h_local : n = n := by rfl",
				"rfl",
			}, "\n"), nil
		}
		if strings.Contains(prevErr, "[MEMBRANE ABSORBED]") {
			sawAbsorbedBanner = true
		}
		for _, l := range prior {
			if strings.HasPrefix(l.Name, conj.Name+"_abs_") {
				absorbedName = l.Name
			}
		}
		if absorbedName == "" {
			t.Errorf("expected absorbed helper lemma in prior on attempt 2, got %+v", prior)
			return "rfl", nil
		}
		return "intro n m\nhave h := " + absorbedName + " n\nomega", nil
	}}

	out, err := ProveConjectureLoop(ctx, LeanConjecture{
		Name:               "mem_absorb_main",
		Statement:          "∀ n m : Nat, ((2 * n) * (2 * n) + 2 * m) % 2 = 0",
		Domain:             "number_theory",
		MaxAttempts:        4,
		SkipCounterexample: true,
	}, lib, proposer, leanBin, outDir)
	if err != nil {
		t.Fatalf("ProveConjectureLoop errored: %v", err)
	}
	if out.EpistemicStatus != "PROVED" || !out.VerifiedByLean {
		t.Fatalf("expected PROVED on attempt 2 using absorbed helper, got %+v", out)
	}
	if !sawAbsorbedBanner {
		t.Fatal("expected attempt 2 to receive [MEMBRANE ABSORBED] notification")
	}
	if len(out.AbsorbedLemmas) != 1 || out.AbsorbedLemmas[0] != "mem_absorb_main_abs_h_even_sq" {
		t.Fatalf("expected exactly mem_absorb_main_abs_h_even_sq absorbed, got %v", out.AbsorbedLemmas)
	}
	if lib.Has("mem_absorb_main_abs_h_bogus") || lib.Has("mem_absorb_main_abs_h_local") {
		t.Fatalf("membrane leaked invalid/local helper into library: %v", lib.Names())
	}
	if !lib.Has("mem_absorb_main_abs_h_even_sq") || !lib.Has("mem_absorb_main") {
		t.Fatalf("expected both absorbed helper and main theorem in library, got %v", lib.Names())
	}
	usedAbsorbed := false
	for _, u := range out.UsedLemmas {
		if u == "mem_absorb_main_abs_h_even_sq" {
			usedAbsorbed = true
		}
	}
	if !usedAbsorbed {
		t.Fatalf("expected main proof UsedLemmas to include absorbed helper, got %v", out.UsedLemmas)
	}
}

func TestMembraneSharedAcrossTreeSearchBranches(t *testing.T) {
	leanBin := findLeanBinary(t)
	ctx := context.Background()
	outDir := t.TempDir()
	lib := NewLemmaLibrary()

	// Branch 0 tries "rfl" and fails.
	// Branch 1 tries "rfl" on its attempt 1 (blocked in 0ms by shared membrane!), receives [MEMBRANE PIVOT],
	// then switches to "omega" on attempt 2 and proves.
	p := scriptedProposer{fn: func(_ context.Context, _ LeanConjecture, _ []VerifiedLemma, attempt int, prevErr string) (string, error) {
		if strings.Contains(prevErr, "[MEMBRANE PIVOT]") {
			return "omega", nil
		}
		return "rfl", nil
	}}

	out, err := ProveWithTreeSearch(ctx, LeanConjecture{
		Name:               "mem_tree_shared",
		Statement:          "∀ a b : Nat, a + b = b + a",
		Domain:             "algebra",
		SkipCounterexample: true,
	}, lib, p, nil, leanBin, outDir, TreeSearchOptions{
		Branches:          2,
		AttemptsPerBranch: 2,
	})
	if err != nil {
		t.Fatalf("ProveWithTreeSearch errored: %v", err)
	}
	if out.EpistemicStatus != "PROVED" || !out.VerifiedByLean {
		t.Fatalf("expected PROVED via shared-membrane pivot, got %+v", out)
	}
	if out.BlockedRepeats < 1 {
		t.Fatalf("expected cross-branch duplicate 'rfl' to be blocked in 0ms, got BlockedRepeats=%d", out.BlockedRepeats)
	}
}

func TestMembraneImmediateEscalationOnPivot(t *testing.T) {
	leanBin := findLeanBinary(t)
	ctx := context.Background()
	outDir := t.TempDir()
	lib := NewLemmaLibrary()
	mem := NewStrategyMemory()

	// Primary stubbornly repeats "rfl"; EscalateAfterAttempt is 4,
	// yet Membrane pivot on attempt 2 forces immediate escalation on attempt 3!
	primary := scriptedProposer{fn: func(_ context.Context, _ LeanConjecture, _ []VerifiedLemma, _ int, _ string) (string, error) {
		return "rfl", nil
	}}
	escalated := scriptedProposer{fn: func(_ context.Context, _ LeanConjecture, _ []VerifiedLemma, _ int, _ string) (string, error) {
		return "omega", nil
	}}

	ep := NewEscalatingProposer(mem, primary, escalated, 4)
	out, err := ProveConjectureLoop(ctx, LeanConjecture{
		Name:               "mem_fast_escalate",
		Statement:          "∀ a b : Nat, a + b = b + a",
		Domain:             "algebra",
		MaxAttempts:        6,
		SkipCounterexample: true,
	}, lib, ep, leanBin, outDir)
	if err != nil {
		t.Fatalf("ProveConjectureLoop errored: %v", err)
	}
	if out.EpistemicStatus != "PROVED" || !out.VerifiedByLean {
		t.Fatalf("expected PROVED via early pivot escalation, got %+v", out)
	}
	st := ep.Stats()
	if st.PrimaryCalls != 2 || st.EscalatedCalls != 1 {
		t.Fatalf("expected early pivot escalation (Primary=2, Escalated=1 instead of Primary=4), got %+v", st)
	}
}

func TestDiscoveryLoopStopsEarlyOnStagnantDuplicateRounds(t *testing.T) {
	leanBin := findLeanBinary(t)
	lib := NewLemmaLibrary()
	LoadPreludeInto(lib)
	gen := &duplicateStubGenerator{}

	rep, err := RunDiscoveryLoop(
		context.Background(),
		DiscoveryConfig{
			Domain:             "mixed",
			Rounds:             6,
			CandidatesPerRound: 4,
			MaxAttempts:        2,
			Batch: BatchConfig{
				Workers: 1,
				LeanBin: leanBin,
				OutDir:  t.TempDir(),
			},
		},
		lib,
		gen,
		OfflineTacticProposer{},
		nil,
	)
	if err != nil {
		t.Fatalf("RunDiscoveryLoop failed: %v", err)
	}
	if !rep.StoppedEarly || rep.StopReason != "stagnant_duplicate_rounds" {
		t.Fatalf("expected early stop on stagnant duplicate rounds, got StoppedEarly=%v StopReason=%q", rep.StoppedEarly, rep.StopReason)
	}
	// Round 1 proves 1 novel theorem; Round 2 & Round 3 both have 0 novel candidates -> breaks at round 3 of 6.
	if rep.RoundsCompleted != 3 || gen.calls != 3 {
		t.Fatalf("expected discovery to break at round 3 of 6, got rounds=%d gen.calls=%d", rep.RoundsCompleted, gen.calls)
	}
}
