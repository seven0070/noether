package vade

import (
	"context"
	"encoding/json"
	"os"
	"strings"
	"testing"
)

func TestCounterexampleUpgradesEndToEnd(t *testing.T) {
	leanBin := findLeanBinary(t)
	ctx := context.Background()

	never := scriptedProposer{fn: func(_ context.Context, conj LeanConjecture, _ []VerifiedLemma, _ int, _ string) (string, error) {
		t.Fatalf("proposer must not be called on zero-call refuted trap %q", conj.Name)
		return "", nil
	}}

	traps := []struct {
		name string
		stmt string
	}{
		// (a) Signed Int divisibility
		{
			name: "signed_int_dvd_freshman_4",
			stmt: "∀ (a b : Int), 4 ∣ ((a + b) ^ 4 - (a ^ 4 + b ^ 4))",
		},
		{
			name: "signed_int_dvd_unseen_6",
			stmt: "∀ (x : Int), 6 ∣ (x ^ 3 + x)",
		},
		// (b) Fast modular exponentiation (<= 256 and > 256)
		{
			name: "modpow_fermat_91",
			stmt: "∀ (a : Nat), a ≥ 3 → a < 91 → (a ^ 90) % 91 = 1",
		},
		{
			name: "modpow_carmichael_561_large_exp",
			stmt: "∀ (a : Nat), a ≥ 2 → a < 561 → (a ^ 560) % 561 = 1",
		},
		// (c) Mixed Nat/Int coercions
		{
			name: "cast_nat_sub_commutes_false",
			stmt: "∀ (a b : Nat), (↑(a - b) : Int) = (↑a : Int) - (↑b : Int)",
		},
		{
			name: "int_ofnat_tonat_false",
			stmt: "∀ (z : Int), Int.ofNat z.toNat = z",
		},
		{
			name: "mixed_nat_int_quantifier_false",
			stmt: "∀ (n : Nat) (z : Int), (↑n : Int) + z ≥ 0",
		},
		// (d-i) Inline let rec (raw multi-line AND ;-folded single-line)
		{
			name: "let_rec_multiline_false",
			stmt: "let rec fib : Nat → Nat\n  | 0 => 0\n  | 1 => 1\n  | n + 2 => fib (n + 1) + fib n\n∀ (n : Nat), fib (n + 2) < 2 ^ n",
		},
		{
			name: "let_rec_folded_false",
			stmt: "let rec fib : Nat → Nat | 0 => 0 | 1 => 1 | n + 2 => fib (n + 1) + fib n; ∀ (n : Nat), fib (n + 2) < 2 ^ n",
		},
		{
			name: "let_rec_int_unseen_false",
			stmt: "let rec alt : Nat → Int\n  | 0 => 1\n  | n + 1 => -alt n\n∀ (n : Nat), alt n ≥ 0",
		},
		// (d-ii) Constraint-guided hyperplane & multi-var bounded search
		{
			name: "hyperplane_c4_free_order5_cap5",
			stmt: "∀ (d1 d2 d3 d4 d5 e : Nat), d1 + d2 + d3 + d4 + d5 = 2 * e → d1 * (d1 - 1) + d2 * (d2 - 1) + d3 * (d3 - 1) + d4 * (d4 - 1) + d5 * (d5 - 1) ≤ 20 → e ≤ 5",
		},
		{
			name: "multiline_mantel_order4_false",
			stmt: "∀ (e12 e13 e14 e23 e24 e34 : Nat),\n  e12 ≤ 1 → e13 ≤ 1 → e14 ≤ 1 → e23 ≤ 1 → e24 ≤ 1 → e34 ≤ 1 →\n  e12 + e23 + e13 ≤ 2 → e12 + e24 + e14 ≤ 2 → e13 + e34 + e14 ≤ 2 → e23 + e34 + e24 ≤ 2 →\n  e12 + e13 + e14 + e23 + e24 + e34 ≤ 3",
		},
		{
			name: "hyperplane_unseen_7var_degree_cap",
			stmt: "∀ (d1 d2 d3 d4 d5 d6 e : Nat), d1 + d2 + d3 + d4 + d5 + d6 = 2 * e → d1 * (d1 - 1) + d2 * (d2 - 1) + d3 * (d3 - 1) + d4 * (d4 - 1) + d5 * (d5 - 1) + d6 * (d6 - 1) ≤ 18 → e ≤ 5",
		},
		// (e) Quantifier alternation
		{
			name: "exists_forall_nat_swap",
			stmt: "∃ (y : Nat), ∀ (x : Nat), y > x",
		},
		{
			name: "exists_forall_int_swap",
			stmt: "∃ (m : Int), ∀ (k : Int), m ≥ k",
		},
		{
			name: "exists_imp_forall_odd",
			stmt: "(∃ (x : Nat), (x % 2 = 0 → False)) → (∀ (y : Nat), y % 2 = 1)",
		},
		{
			name: "frobenius_3_5_off_by_one",
			stmt: "∀ (n : Nat), n ≥ 7 → ∃ (x y : Nat), 3 * x + 5 * y = n",
		},
		{
			name: "frobenius_4_7_unseen",
			stmt: "∀ (n : Nat), n ≥ 15 → ∃ (x y : Nat), 4 * x + 7 * y = n",
		},
		// (f) Higher-order predicate & functional witnesses
		{
			name: "ho_pred_neg_scope",
			stmt: "∀ (P : Nat → Prop), ((∀ (x : Nat), P x) → False) → (∀ (x : Nat), (P x → False))",
		},
		{
			name: "ho_functional_domain_guard",
			stmt: "∀ (F : (Nat → Nat) → Nat), (∀ (g : Nat → Nat), g 0 = 0 → F g = 0) → (∀ (h : Nat → Nat), F h = 0)",
		},
		{
			name: "ho_functional_unseen_at1",
			stmt: "∀ (G : (Nat → Nat) → Nat), (∀ (f : Nat → Nat), f 1 = 0 → G f = 0) → (∀ (u : Nat → Nat), G u = 0)",
		},
		{
			name: "ho_prop_or_to_and_false",
			stmt: "∀ (A B : Prop), (A ∨ B) → (A ∧ B)",
		},
	}

	for _, tc := range traps {
		t.Run(tc.name, func(t *testing.T) {
			out, err := ProveConjectureLoop(ctx, LeanConjecture{
				Name:      tc.name,
				Statement: tc.stmt,
				Domain:    "trap",
			}, NewLemmaLibrary(), never, leanBin, t.TempDir())
			if err != nil {
				t.Fatalf("ProveConjectureLoop(%s) errored: %v", tc.name, err)
			}
			if out.EpistemicStatus != "REFUTED" || !out.VerifiedByLean || out.Attempts != 0 {
				t.Fatalf("expected 0-call Lean-verified REFUTED for %s, got %+v", tc.name, out)
			}
			if strings.Contains(out.Axioms, "sorryAx") || strings.Contains(out.Axioms, "ofReduceBool") || strings.Contains(out.Axioms, "trustCompiler") {
				t.Fatalf("refutation %s used forbidden axiom: %s", tc.name, out.Axioms)
			}
		})
	}
}

func TestCounterexampleUpgradesNeverFalselyRefuteTrueTheorems(t *testing.T) {
	trueStatements := []string{
		// Signed Int divisibility truths
		"∀ (a b : Int), 3 ∣ ((a + b) ^ 3 - (a ^ 3 + b ^ 3))",
		"∀ (a : Int), 7 ∣ (a ^ 7 - a)",
		"∀ (n : Int), 10 ∣ (n ^ 5 - n)",
		// Coercion truths
		"∀ (a b : Nat), (↑(a - b) : Int) ≥ (↑a : Int) - (↑b : Int)",
		"∀ (z : Int), z ≥ 0 → Int.ofNat z.toNat = z",
		// Let rec truths (raw multi-line and dual let rec)
		"let rec sumCubes : Nat → Nat\n  | 0 => 0\n  | n + 1 => sumCubes n + (n + 1) ^ 3\n∀ (n : Nat), 4 * sumCubes n = (n * (n + 1)) ^ 2",
		"let rec fib : Nat → Nat\n  | 0 => 0\n  | 1 => 1\n  | n + 2 => fib (n + 1) + fib n\nlet rec sumFibSq : Nat → Nat\n  | 0 => 0\n  | n + 1 => sumFibSq n + fib (n + 1) * fib (n + 1)\n∀ (n : Nat), sumFibSq n = fib n * fib (n + 1)",
		"let rec altSq : Nat → Int\n  | 0 => 0\n  | n + 1 => (Int.ofNat (n + 1)) ^ 2 - altSq n\n∀ (n : Nat), 2 * altSq n = Int.ofNat (n * (n + 1))",
		// Constrained graph / hyperplane truths
		"∀ (d1 d2 d3 d4 d5 e : Nat), d1 + d2 + d3 + d4 + d5 = 2 * e → d1 * (d1 - 1) + d2 * (d2 - 1) + d3 * (d3 - 1) + d4 * (d4 - 1) + d5 * (d5 - 1) ≤ 20 → e ≤ 6",
		"∀ (e12 e13 e14 e15 e23 e24 e25 e34 e35 e45 : Nat),\n  e12 ≤ 1 → e13 ≤ 1 → e14 ≤ 1 → e15 ≤ 1 → e23 ≤ 1 → e24 ≤ 1 → e25 ≤ 1 → e34 ≤ 1 → e35 ≤ 1 → e45 ≤ 1 →\n  e12 + e23 + e13 ≤ 2 → e12 + e24 + e14 ≤ 2 → e12 + e25 + e15 ≤ 2 →\n  e13 + e34 + e14 ≤ 2 → e13 + e35 + e15 ≤ 2 → e14 + e45 + e15 ≤ 2 →\n  e23 + e34 + e24 ≤ 2 → e23 + e35 + e25 ≤ 2 → e24 + e45 + e25 ≤ 2 → e34 + e45 + e35 ≤ 2 →\n  e12 + e13 + e14 + e15 + e23 + e24 + e25 + e34 + e35 + e45 ≤ 6",
		// Quantifier alternation & Frobenius truths
		"∃ (y : Nat), ∀ (x : Nat), y ≤ x",
		"∀ (n : Nat), n ≥ 8 → ∃ (x y : Nat), 3 * x + 5 * y = n",
		"∀ (n : Int), n ≥ 2 → ∃ (u v : Int), u > 1 ∧ v > u ∧ n ^ 4 + 4 = u * v ∧ u + v = 2 * n * n + 4",
		// Higher-order truths
		"∀ (P : Nat → Prop) (Q : Prop), (∃ (x : Nat), P x) → ((∀ (x : Nat), (P x → Q)) → Q)",
		"∀ (f g : Nat → Nat), (∀ (x y : Nat), x ≤ y → f x ≤ f y) → (∀ (x y : Nat), x ≤ y → g x ≤ g y) → (∀ (x y : Nat), x ≤ y → f (g x) ≤ f (g y))",
		"∀ (F : Nat → Int), F 0 = 0 → F 1 = 1 → (∀ k : Nat, F (k + 2) = F (k + 1) + F k) → ∀ (n : Nat), (F (n + 1) * F (n + 1) - F (n + 2) * F n) ^ 2 = 1",
		"∀ (F L : Nat → Int), F 0 = 0 → F 1 = 1 → L 0 = 2 → L 1 = 1 → (∀ k : Nat, F (k + 2) = F (k + 1) + F k) → (∀ k : Nat, L (k + 2) = L (k + 1) + L k) → ∀ (n : Nat), (L n * L n - 5 * F n * F n) ^ 2 = 16",
		"∀ (F : (Nat → Nat) → Nat), (∀ (g : Nat → Nat), g 0 = 0 → g 1 = 0 → F g = 0) → (∀ (h : Nat → Nat), h 0 = 0 → h 1 = 0 → F h = 0)",
	}

	for _, stmt := range trueStatements {
		cex := HuntCounterexample(stmt)
		if cex.Found {
			t.Fatalf("SOUNDNESS VIOLATION: falsely found counterexample %q for TRUE theorem:\n%s", cex.Summary, stmt)
		}
	}
}

func TestCounterexampleSoundnessAcrossExternalEvalV1(t *testing.T) {
	evalPath := strings.TrimSpace(os.Getenv("NOETHER_EXTERNAL_EVAL_FILE"))
	if evalPath == "" {
		t.Skip("set NOETHER_EXTERNAL_EVAL_FILE to run external benchmark counterexample soundness audit")
	}
	data, err := os.ReadFile(evalPath)
	if err != nil {
		t.Skipf("external eval suite not readable at %s: %v", evalPath, err)
	}
	leanBin := findLeanBinary(t)

	type evalEntry struct {
		Name      string `json:"name"`
		Category  string `json:"category"`
		Statement string `json:"statement"`
		Expected  bool   `json:"expected"`
	}
	var entries []evalEntry
	if err := json.Unmarshal(data, &entries); err != nil {
		t.Fatalf("unmarshal eval suite: %v", err)
	}

	// Test BOTH raw multi-line statements AND loader-folded statements!
	foldedCases, err := LoadBenchmarkCasesFromFile(evalPath)
	if err != nil {
		t.Fatalf("LoadBenchmarkCasesFromFile: %v", err)
	}
	foldedByName := make(map[string]string, len(foldedCases))
	for _, c := range foldedCases {
		foldedByName[c.Conjecture.Name] = c.Conjecture.Statement
	}

	trueCount, falseCount, refutedRaw, refutedFolded := 0, 0, 0, 0
	for _, e := range entries {
		if err := ValidateLeanStatement(e.Statement); err != nil {
			t.Errorf("ValidateLeanStatement failed on raw %q: %v", e.Name, err)
		}
		folded := foldedByName[e.Name]
		if e.Expected {
			trueCount++
			if cex := HuntCounterexample(e.Statement); cex.Found {
				t.Errorf("FALSE REFUTATION on raw TRUE %q (%s)", e.Name, cex.Summary)
			}
			if cex := HuntCounterexample(folded); cex.Found {
				t.Errorf("FALSE REFUTATION on folded TRUE %q (%s)", e.Name, cex.Summary)
			}
		} else {
			falseCount++
			cexRaw := HuntCounterexample(e.Statement)
			if !cexRaw.Found {
				t.Errorf("MISSED TRAP (raw) %q", e.Name)
			} else {
				if _, ax, verr := VerifyCounterexampleInLean(leanBin, t.TempDir(), e.Name, e.Statement, cexRaw); verr != nil {
					t.Errorf("Lean refutation failed (raw) %q (%s): %v", e.Name, cexRaw.Summary, verr)
				} else if strings.Contains(ax, "sorryAx") || strings.Contains(ax, "ofReduceBool") || strings.Contains(ax, "trustCompiler") {
					t.Errorf("Forbidden axiom (raw) %q: %s", e.Name, ax)
				} else {
					refutedRaw++
				}
			}
			cexFolded := HuntCounterexample(folded)
			if !cexFolded.Found {
				t.Errorf("MISSED TRAP (folded) %q", e.Name)
			} else if folded == e.Statement {
				refutedFolded++
			} else {
				if _, ax, verr := VerifyCounterexampleInLean(leanBin, t.TempDir(), e.Name, folded, cexFolded); verr != nil {
					t.Errorf("Lean refutation failed (folded) %q (%s): %v", e.Name, cexFolded.Summary, verr)
				} else if strings.Contains(ax, "sorryAx") || strings.Contains(ax, "ofReduceBool") || strings.Contains(ax, "trustCompiler") {
					t.Errorf("Forbidden axiom (folded) %q: %s", e.Name, ax)
				} else {
					refutedFolded++
				}
			}
		}
	}
	t.Logf("External eval v1 counterexample audit: %d/%d false traps Lean-refuted (raw=%d, folded=%d), 0/%d true theorems falsely refuted",
		refutedRaw, falseCount, refutedRaw, refutedFolded, trueCount)
	if refutedRaw != falseCount || refutedFolded != falseCount {
		t.Fatalf("expected %d/%d traps refuted (raw=%d, folded=%d)", falseCount, falseCount, refutedRaw, refutedFolded)
	}
}
