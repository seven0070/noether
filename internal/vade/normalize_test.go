package vade

import (
	"strings"
	"testing"
)

func TestNormalizeLeanProofBody(t *testing.T) {
	// 1. Repeated theorem header + markdown fence + common indent + nested block.
	raw := "```lean\ntheorem foo : ∀ n : Nat, n = n := by\n    intro n\n    have h : n = n := by\n      rfl\n    exact h\n```"
	got := NormalizeLeanProofBody(raw)
	want := "intro n\nhave h : n = n := by\n  rfl\nexact h"
	if got != want {
		t.Fatalf("NormalizeLeanProofBody mismatch:\ngot:\n%q\nwant:\n%q", got, want)
	}
	if err := VerifyCandidateProofBody(got); err != nil {
		t.Fatalf("normalized clean proof unexpectedly failed guard: %v", err)
	}

	// 2. Standalone leading `by` line + tab indentation.
	rawBy := "by\n\tintro a b\n\t\tomega"
	gotBy := NormalizeLeanProofBody(rawBy)
	wantBy := "intro a b\n  omega"
	if gotBy != wantBy {
		t.Fatalf("NormalizeLeanProofBody `by` + tabs mismatch:\ngot:\n%q\nwant:\n%q", gotBy, wantBy)
	}

	// 3. Anti-cheat preservation: single-line sneaky theorem MUST NOT be stripped and MUST fail guard.
	sneaky := "theorem sneaky : False := by sorry"
	normSneaky := NormalizeLeanProofBody(sneaky)
	if !strings.Contains(normSneaky, "theorem") || !strings.Contains(normSneaky, "sorry") {
		t.Fatalf("single-line sneaky theorem was altered: %q", normSneaky)
	}
	if err := VerifyCandidateProofBody(normSneaky); err == nil {
		t.Fatal("expected single-line sneaky theorem to still be rejected by VerifyCandidateProofBody")
	}
}
