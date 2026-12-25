package vade

import (
	"fmt"
	"strings"
	"testing"
)

func TestSelectRelevantLemmasAndDependencyClosure(t *testing.T) {
	// Build a 25-lemma library spanning unrelated domains and a 2-step dependency chain.
	var all []VerifiedLemma
	all = append(all, VerifiedLemma{
		Name:      "base_even_mul",
		Statement: "∀ n : Nat, (2 * n) % 2 = 0",
		Domain:    "number_theory",
		ProofBody: "omega",
	})
	for i := 0; i < 22; i++ {
		all = append(all, VerifiedLemma{
			Name:      fmt.Sprintf("unrelated_geom_%d", i),
			Statement: fmt.Sprintf("∀ x : Nat, x + %d = %d + x", i, i),
			Domain:    "geometry",
			ProofBody: "omega",
		})
	}
	// Depends on base_even_mul (index 0) even though its own name/domain mentions list/helper.
	all = append(all, VerifiedLemma{
		Name:      "target_thm_helper",
		Statement: "∀ n : Nat, (4 * n) % 2 = 0",
		Domain:    "number_theory",
		ProofBody: "intro n\nhave h := base_even_mul (2 * n)\nomega",
	})
	all = append(all, VerifiedLemma{
		Name:      "other_list_lemma",
		Statement: "∀ n : Nat, [n].length = 1",
		Domain:    "lists",
		ProofBody: "simp",
	})

	conj := LeanConjecture{
		Name:      "target_thm",
		Statement: "∀ n : Nat, (4 * n) % 2 = 0",
		Domain:    "number_theory",
	}

	// topK=0 returns all 25 unchanged.
	if got := SelectRelevantLemmas(conj, all, 0); len(got) != len(all) {
		t.Fatalf("topK=0 expected %d lemmas, got %d", len(all), len(got))
	}

	// topK=2 must rank target_thm_helper first, then transitively pull base_even_mul BEFORE it.
	sel := SelectRelevantLemmas(conj, all, 2)
	if len(sel) < 2 || len(sel) > 4 {
		t.Fatalf("unexpected selected count %d: %+v", len(sel), sel)
	}
	posBase := -1
	posHelper := -1
	for i, l := range sel {
		if l.Name == "base_even_mul" {
			posBase = i
		}
		if l.Name == "target_thm_helper" {
			posHelper = i
		}
	}
	if posHelper < 0 {
		t.Fatalf("expected target_thm_helper in selection, got %+v", sel)
	}
	if posBase < 0 {
		t.Fatalf("expected transitive dependency base_even_mul in selection, got %+v", sel)
	}
	if posBase >= posHelper {
		t.Fatalf("expected base_even_mul before target_thm_helper (insertion order), got base=%d helper=%d", posBase, posHelper)
	}

	preamble := PreambleFor(sel)
	if strings.Index(preamble, "theorem base_even_mul") >= strings.Index(preamble, "theorem target_thm_helper") {
		t.Fatalf("PreambleFor emitted helper before dependency:\n%s", preamble)
	}
}
