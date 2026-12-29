package vade

import (
	"context"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"
	"time"
)

func cdTestLeanBin(t *testing.T) string {
	t.Helper()
	if testing.Short() || os.Getenv("NOETHER_FAST_TESTS") == "1" {
		t.Skip("skipping live Lean 4 test in short/fast mode")
	}
	leanBin, err := exec.LookPath("lean")
	if err != nil {
		t.Skip("lean binary not found in PATH")
	}
	return leanBin
}

func cdValidEvenPredicate() ConceptCandidate {
	return ConceptCandidate{
		ID:         "cand-even-pred",
		Name:       "isEvenNat",
		Kind:       ConceptKindPredicate,
		Params:     []ConceptParam{{Name: "n", Type: "Nat"}},
		ReturnType: "Prop",
		Body:       "n % 2 = 0",
		Examples: []ConceptExample{
			{ID: "ex-0", Expr: "isEvenNat 4", ProofHint: "unfold isEvenNat; decide"},
			{ID: "ex-1", Expr: "isEvenNat 0", ProofHint: "unfold isEvenNat; decide"},
		},
		NonExamples: []ConceptExample{
			{ID: "nex-0", Expr: "isEvenNat 3", ProofHint: "unfold isEvenNat; decide"},
			{ID: "nex-1", Expr: "¬ (isEvenNat 7)", ProofHint: "unfold isEvenNat; decide"},
		},
		CharLemmas: []ConceptCharLemma{
			{
				Name:      "isEvenNat_add",
				Statement: "∀ a b : Nat, isEvenNat a → isEvenNat b → isEvenNat (a + b)",
				ProofBody: "intro a b ha hb\nunfold isEvenNat at *\nomega",
			},
		},
		Notes: "Parity predicate on Nat",
	}
}

func cdValidNatPotential() ConceptCandidate {
	return ConceptCandidate{
		ID:         "cand-nat-pot",
		Name:       "triStep",
		Kind:       ConceptKindPotential,
		Params:     []ConceptParam{{Name: "n", Type: "Nat"}},
		ReturnType: "Nat",
		Body:       "n * (n + 1)",
		Examples: []ConceptExample{
			{ID: "ex-0", Expr: "triStep 0 = 0", ProofHint: "rfl", ExpectedValue: "0"},
			{ID: "ex-1", Expr: "triStep 2 = 6", ProofHint: "rfl", ExpectedValue: "6"},
			{ID: "ex-2", Expr: "triStep 3 = 12", ProofHint: "rfl", ExpectedValue: "12"},
		},
		CharLemmas: []ConceptCharLemma{
			{
				Name:      "triStep_even",
				Statement: "∀ n : Nat, triStep n % 2 = 0",
				ProofBody: "intro n\nunfold triStep\ninduction n with\n| zero => rfl\n| succ k ih =>\n  have h : (k + 1) * (k + 1 + 1) = k * (k + 1) + 2 * (k + 1) := by\n    have h1 : (k + 1) * (k + 1 + 1) = (k + 1) * k + (k + 1) * 2 := Nat.mul_add (k + 1) k 2\n    have h2 : (k + 1) * k = k * (k + 1) := Nat.mul_comm (k + 1) k\n    have h3 : (k + 1) * 2 = 2 * (k + 1) := Nat.mul_comm (k + 1) 2\n    omega\n  omega",
			},
		},
		Notes: "Double triangular potential n*(n+1)",
	}
}

func TestConceptDSL_ValidPredicateAndPotential(t *testing.T) {
	leanBin := cdTestLeanBin(t)
	opts := ConceptVerifyOptions{
		LeanBin: leanBin,
		Timeout: 30 * time.Second,
	}
	ctx := context.Background()

	t.Run("nontrivial_prop_predicate", func(t *testing.T) {
		cand := cdValidEvenPredicate()
		if code, err := ValidateConceptSyntax(cand); err != nil {
			t.Fatalf("ValidateConceptSyntax failed (%s): %v", code, err)
		}
		mod, err := RenderConceptLeanModule(cand, true)
		if err != nil {
			t.Fatalf("RenderConceptLeanModule failed: %v", err)
		}
		if !strings.Contains(mod, "namespace NoetherConcept_isEvenNat") ||
			!strings.Contains(mod, "#print axioms NoetherConcept_isEvenNat.isEvenNat") ||
			!strings.Contains(mod, "#print axioms NoetherConcept_isEvenNat.isEvenNat_add") {
			t.Fatalf("unexpected module output:\n%s", mod)
		}

		elab, err := VerifyConceptElaboration(ctx, cand, opts)
		if err != nil {
			t.Fatalf("VerifyConceptElaboration error: %v", err)
		}
		if !elab.Passed || !elab.SoundnessPassed {
			t.Fatalf("expected elaboration pass, got passed=%t soundness=%t reason=%q output=%q",
				elab.Passed, elab.SoundnessPassed, elab.RejectReason, elab.LeanOutput)
		}

		filt, err := VerifyConceptExamplesAndTriviality(ctx, cand, opts)
		if err != nil {
			t.Fatalf("VerifyConceptExamplesAndTriviality error: %v", err)
		}
		if !filt.Passed {
			t.Fatalf("expected filter pass, got code=%s reason=%q", filt.RejectCode, filt.RejectReason)
		}
		if filt.VerifiedExamples != 2 || filt.VerifiedNonExamples != 2 || filt.VerifiedCharLemmas != 1 {
			t.Fatalf("unexpected filter counts: %+v", filt)
		}
	})

	t.Run("nontrivial_nat_potential", func(t *testing.T) {
		cand := cdValidNatPotential()
		elab, err := VerifyConceptElaboration(ctx, cand, opts)
		if err != nil {
			t.Fatalf("VerifyConceptElaboration error: %v", err)
		}
		if !elab.Passed || !elab.SoundnessPassed {
			t.Fatalf("expected elaboration pass, got reason=%q output=%q", elab.RejectReason, elab.LeanOutput)
		}

		filt, err := VerifyConceptExamplesAndTriviality(ctx, cand, opts)
		if err != nil {
			t.Fatalf("VerifyConceptExamplesAndTriviality error: %v", err)
		}
		if !filt.Passed {
			t.Fatalf("expected filter pass, got code=%s reason=%q", filt.RejectCode, filt.RejectReason)
		}
		if filt.VerifiedExamples != 3 || filt.DistinctOutputs != 3 || filt.VerifiedCharLemmas != 1 {
			t.Fatalf("unexpected filter counts: %+v", filt)
		}
	})
}

func TestConceptDSL_Rejections(t *testing.T) {
	leanBin := cdTestLeanBin(t)
	opts := ConceptVerifyOptions{
		LeanBin: leanBin,
		Timeout: 30 * time.Second,
	}
	ctx := context.Background()

	t.Run("axiom_smuggling", func(t *testing.T) {
		cand := cdValidEvenPredicate()
		cand.Body = "n % 2 = 0\naxiom cheat : False"
		code, err := ValidateConceptSyntax(cand)
		if err == nil || code != ConceptRejectForbiddenToken {
			t.Fatalf("expected %s, got code=%q err=%v", ConceptRejectForbiddenToken, code, err)
		}
		elab, err := VerifyConceptElaboration(ctx, cand, opts)
		if err != nil {
			t.Fatalf("unexpected infra error: %v", err)
		}
		if elab.Passed || !strings.Contains(elab.RejectReason, ConceptRejectForbiddenToken) {
			t.Fatalf("expected elaboration rejection with %s, got %+v", ConceptRejectForbiddenToken, elab)
		}
	})

	t.Run("sorry_smuggling", func(t *testing.T) {
		cand := cdValidEvenPredicate()
		cand.CharLemmas[0].ProofBody = "sorry"
		code, err := ValidateConceptSyntax(cand)
		if err == nil || code != ConceptRejectForbiddenToken {
			t.Fatalf("expected %s, got code=%q err=%v", ConceptRejectForbiddenToken, code, err)
		}
	})

	t.Run("partial_nonterminating", func(t *testing.T) {
		cand := cdValidNatPotential()
		cand.Body = "let rec loop (k : Nat) : Nat := loop k\npartial loop n"
		code, err := ValidateConceptSyntax(cand)
		if err == nil || code != ConceptRejectForbiddenToken {
			t.Fatalf("expected %s, got code=%q err=%v", ConceptRejectForbiddenToken, code, err)
		}
	})

	t.Run("ill_typed_def", func(t *testing.T) {
		cand := ConceptCandidate{
			ID:         "cand-ill-typed",
			Name:       "badTypeFn",
			Kind:       ConceptKindPotential,
			Params:     []ConceptParam{{Name: "n", Type: "Nat"}},
			ReturnType: "Nat",
			Body:       "n = 0", // Prop instead of Nat
		}
		if code, err := ValidateConceptSyntax(cand); err != nil {
			t.Fatalf("syntax should pass before elab, got code=%s err=%v", code, err)
		}
		elab, err := VerifyConceptElaboration(ctx, cand, opts)
		if err != nil {
			t.Fatalf("unexpected infra error: %v", err)
		}
		if elab.Passed || !strings.Contains(elab.RejectReason, ConceptRejectElab) {
			t.Fatalf("expected %s rejection, got %+v", ConceptRejectElab, elab)
		}
	})

	t.Run("always_true_trivial_predicate", func(t *testing.T) {
		cand := ConceptCandidate{
			ID:         "cand-trivial-true",
			Name:       "alwaysTruePred",
			Kind:       ConceptKindPredicate,
			Params:     []ConceptParam{{Name: "n", Type: "Nat"}},
			ReturnType: "Prop",
			Body:       "n = n",
			Examples: []ConceptExample{
				{ID: "ex-0", Expr: "alwaysTruePred 0", ProofHint: "rfl"},
			},
			NonExamples: []ConceptExample{
				{ID: "nex-0", Expr: "alwaysTruePred 1", ProofHint: "decide"},
			},
		}
		filt, err := VerifyConceptExamplesAndTriviality(ctx, cand, opts)
		if err != nil {
			t.Fatalf("unexpected infra error: %v", err)
		}
		if filt.Passed || filt.RejectCode != ConceptRejectTrivial {
			t.Fatalf("expected %s rejection, got %+v", ConceptRejectTrivial, filt)
		}
	})

	t.Run("constant_trivial_function", func(t *testing.T) {
		cand := ConceptCandidate{
			ID:         "cand-const-fn",
			Name:       "constZeroFn",
			Kind:       ConceptKindPotential,
			Params:     []ConceptParam{{Name: "n", Type: "Nat"}},
			ReturnType: "Nat",
			Body:       "n - n",
			Examples: []ConceptExample{
				{ID: "ex-0", Expr: "constZeroFn 0 = 0", ProofHint: "rfl", ExpectedValue: "0"},
				{ID: "ex-1", Expr: "constZeroFn 5 = 0", ProofHint: "rfl", ExpectedValue: "0"},
			},
		}
		filt, err := VerifyConceptExamplesAndTriviality(ctx, cand, opts)
		if err != nil {
			t.Fatalf("unexpected infra error: %v", err)
		}
		if filt.Passed || filt.RejectCode != ConceptRejectTrivial || filt.DistinctOutputs != 1 {
			t.Fatalf("expected %s with 1 distinct output, got %+v", ConceptRejectTrivial, filt)
		}
	})

	t.Run("inconsistent_char_lemma", func(t *testing.T) {
		cand := cdValidEvenPredicate()
		cand.CharLemmas = []ConceptCharLemma{
			{
				Name:      "isEvenNat_false_claim",
				Statement: "∀ n : Nat, isEvenNat n",
				ProofBody: "intro n\nunfold isEvenNat\nomega",
			},
		}
		filt, err := VerifyConceptExamplesAndTriviality(ctx, cand, opts)
		if err != nil {
			t.Fatalf("unexpected infra error: %v", err)
		}
		if filt.Passed || filt.RejectCode != ConceptRejectInconsistent {
			t.Fatalf("expected %s rejection, got %+v", ConceptRejectInconsistent, filt)
		}
	})
}

func TestConceptDSL_NoveltyAlphaNormalization(t *testing.T) {
	base := cdValidEvenPredicate()

	if score := ScoreConceptNovelty(base, nil); score != 1.0 {
		t.Fatalf("expected 1.0 novelty against empty existing list, got %v", score)
	}

	alphaDup := ConceptCandidate{
		ID:         "cand-even-dup",
		Name:       "evenAlias",
		Kind:       ConceptKindPredicate,
		Params:     []ConceptParam{{Name: "k", Type: "Nat"}},
		ReturnType: "Prop",
		Body:       "k % 2 = 0",
	}
	if score := ScoreConceptNovelty(alphaDup, []ConceptCandidate{base}); score != 0.0 {
		t.Fatalf("expected 0.0 novelty for alpha-renamed duplicate, got %v", score)
	}

	distinct := cdValidNatPotential()
	if score := ScoreConceptNovelty(distinct, []ConceptCandidate{base}); score <= 0.5 {
		t.Fatalf("expected high novelty for distinct concept, got %v", score)
	}
}

func TestConceptDSL_RegistryChainAndTamper(t *testing.T) {
	dir := t.TempDir()
	regPath := filepath.Join(dir, "concept_registry.jsonl")

	// Empty snapshot hash before any promotion.
	h0, err := ConceptRegistrySnapshotHash(regPath)
	if err != nil {
		t.Fatalf("ConceptRegistrySnapshotHash(empty) error: %v", err)
	}
	if h0 != "EMPTY" {
		t.Fatalf("expected EMPTY snapshot hash, got %q", h0)
	}

	reg, err := OpenConceptRegistry(regPath)
	if err != nil {
		t.Fatalf("OpenConceptRegistry error: %v", err)
	}
	// Opening without appending must not touch disk.
	h0AfterOpen, err := ConceptRegistrySnapshotHash(regPath)
	if err != nil || h0AfterOpen != "EMPTY" {
		t.Fatalf("expected EMPTY snapshot hash after open without append, got %q (err=%v)", h0AfterOpen, err)
	}

	e1, err := reg.AppendPromoted(cdValidEvenPredicate(), 1.5, 1.0)
	if err != nil {
		t.Fatalf("AppendPromoted #1 error: %v", err)
	}
	if e1.Seq != 1 || e1.PrevHash != genesisHash || e1.EntryHash == "" {
		t.Fatalf("unexpected entry #1: %+v", e1)
	}

	h1, err := ConceptRegistrySnapshotHash(regPath)
	if err != nil || h1 == "EMPTY" || h1 == "" {
		t.Fatalf("expected valid SHA-256 snapshot hash after append #1, got %q (err=%v)", h1, err)
	}

	// Stability check when no writes occur.
	h1Again, err := ConceptRegistrySnapshotHash(regPath)
	if err != nil || h1Again != h1 {
		t.Fatalf("expected stable snapshot hash %q, got %q (err=%v)", h1, h1Again, err)
	}

	e2, err := reg.AppendPromoted(cdValidNatPotential(), 2.0, 0.9)
	if err != nil {
		t.Fatalf("AppendPromoted #2 error: %v", err)
	}
	if e2.Seq != 2 || e2.PrevHash != e1.EntryHash || e2.EntryHash == "" {
		t.Fatalf("unexpected entry #2: %+v", e2)
	}

	h2, err := ConceptRegistrySnapshotHash(regPath)
	if err != nil || h2 == h1 {
		t.Fatalf("expected snapshot hash to change after append #2: h1=%q h2=%q err=%v", h1, h2, err)
	}

	if got := len(reg.Entries()); got != 2 {
		t.Fatalf("expected 2 entries, got %d", got)
	}

	valid, count, err := VerifyConceptRegistryChain(regPath)
	if err != nil || !valid || count != 2 {
		t.Fatalf("VerifyConceptRegistryChain expected (true, 2, nil), got (%t, %d, %v)", valid, count, err)
	}

	// Re-open should succeed on valid chain.
	reopened, err := OpenConceptRegistry(regPath)
	if err != nil || len(reopened.Entries()) != 2 {
		t.Fatalf("reopen failed: err=%v count=%d", err, len(reopened.Entries()))
	}

	// Tamper with the registry file and verify detection.
	raw, err := os.ReadFile(regPath)
	if err != nil {
		t.Fatalf("read registry failed: %v", err)
	}
	tampered := strings.Replace(string(raw), "isEvenNat", "isOddNatX", 1)
	if tampered == string(raw) {
		t.Fatalf("failed to mutate registry bytes for tamper test")
	}
	if err := os.WriteFile(regPath, []byte(tampered), 0o644); err != nil {
		t.Fatalf("write tampered registry failed: %v", err)
	}

	valid, count, err = VerifyConceptRegistryChain(regPath)
	if err != nil {
		t.Fatalf("VerifyConceptRegistryChain(tampered) unexpected err: %v", err)
	}
	if valid || count != 2 {
		t.Fatalf("expected tamper detection (false, 2), got (%t, %d)", valid, count)
	}
	if _, err := OpenConceptRegistry(regPath); err == nil {
		t.Fatalf("expected OpenConceptRegistry to reject tampered registry")
	}
}
