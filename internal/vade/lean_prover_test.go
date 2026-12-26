package vade

import (
	"context"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"
)

func TestLeanProverAntiCheatingGuards(t *testing.T) {
	// 1. ValidateLeanIdent
	validIdents := []string{"even_square_mod4", "_helper1", "A", "lemma_2_b"}
	for _, id := range validIdents {
		if err := ValidateLeanIdent(id); err != nil {
			t.Errorf("ValidateLeanIdent(%q) unexpected error: %v", id, err)
		}
	}
	badIdents := []string{
		"",
		"foo : True := by sorry",
		"a.b",
		"1abc",
		"«foo»",
		"foo\n",
		"foo bar",
	}
	for _, id := range badIdents {
		if err := ValidateLeanIdent(id); err == nil {
			t.Errorf("ValidateLeanIdent(%q) expected error, got nil", id)
		}
	}

	// 2. StripLeanComments
	nested := "intro n /- outer /- inner sorry -/ still comment -/ ; omega"
	strippedNested, err := StripLeanComments(nested)
	if err != nil {
		t.Fatalf("StripLeanComments nested failed: %v", err)
	}
	if strings.Contains(strippedNested, "sorry") {
		t.Fatalf("nested comment leaked sorry: %q", strippedNested)
	}
	if !strings.Contains(strippedNested, "intro n") || !strings.Contains(strippedNested, "omega") {
		t.Fatalf("nested comment stripped surrounding code: %q", strippedNested)
	}

	withStr := `have s := "-- \"still string\""; omega -- real comment sorry`
	strippedStr, err := StripLeanComments(withStr)
	if err != nil {
		t.Fatalf("StripLeanComments string failed: %v", err)
	}
	if !strings.Contains(strippedStr, "omega") {
		t.Fatalf("string literal '--' prematurely started line comment: %q", strippedStr)
	}
	if strings.Contains(strippedStr, "sorry") {
		t.Fatalf("trailing line comment was not stripped: %q", strippedStr)
	}

	bypass := "-- /-\nsorry\n-/"
	strippedBypass, err := StripLeanComments(bypass)
	if err != nil {
		t.Fatalf("StripLeanComments bypass test failed: %v", err)
	}
	if !strings.Contains(strippedBypass, "sorry") {
		t.Fatalf("expected `-- /-\\nsorry\\n-/` to expose `sorry`, got %q", strippedBypass)
	}

	rejectLex := []string{
		"/- unclosed comment",
		"/- nested /- only one close -/",
		`have s := "unclosed string`,
		"have «x» := 1",
	}
	for _, src := range rejectLex {
		if out, err := StripLeanComments(src); err == nil {
			t.Errorf("StripLeanComments(%q) expected error, got %q", src, out)
		}
	}

	// 3. ValidateLeanStatement (single-line and safe multi-line propositions)
	validStmts := []string{
		"∀ n : Nat, (2 * n) * (2 * n) % 4 = 0",
		"∀ (a b : Nat),\n  a ≤ b →\n  a + 1 ≤ b + 1",
		"let rec fib : Nat → Nat\n  | 0 => 0\n  | 1 => 1\n  | n + 2 => fib (n + 1) + fib n\n∀ (n : Nat), fib 0 = 0",
		"let rec fib : Nat → Nat\r\n  | 0 => 0\r\n  | n + 1 => fib n + 1\r\n∀ (n : Nat), fib n = n",
		"∀ (a b : Int), let s := a + b; s = b + a",
		"∀ (a b : Int), let s : Int := a + b; let d : Int := a - b; s + d = 2 * a",
		"∀ (a b : Int), let add := fun x y : Int => x + y; add a b = add b a",
		"∀ (a : Int), let f (x : Int) : Int := x + 1; f a = a + 1",
		"∀ (a : Int), let x := a + 1 in x > a",
		"∀ (a : Int), let x := (let y := a; y + 1); x = a + 1",
		"∀ (a b : Int),\n  let s := a + b\n  let p := a * b\n  s * s - 2 * p = a * a + b * b",
		"let c : Int := 2; ∀ (x : Int), c * x = x + x",
	}
	for _, stmt := range validStmts {
		if err := ValidateLeanStatement(stmt); err != nil {
			t.Errorf("ValidateLeanStatement(%q) rejected valid statement: %v", stmt, err)
		}
	}
	badStmts := []string{
		"",
		"   ",
		"1 = 1\r2 = 2",
		"1 = 1\x00",
		"1 = 1\v2 = 2",
		"(1 = 1",
		"1 = 1)",
		"([1] = [1)",
		"True := by sorry",
		"True := by trivial",
		"∀ x : Nat, x = x := by rfl",
		"let := 1; True",
		"let rec := 1; True",
		"let a.b := 1; True",
		"let x := by trivial; x",
		"let x : True := by decide; x",
		"let x := 1; x = 1 := 2",
		"let x := (1 := 2); x = 1",
		"let x := 1",
		"let x := 1;",
		"let x := ; x = 1",
		"let x := 1; def y := 2; x = y",
		"let x := 1; theorem y : True := trivial; True",
		"let x := 1; axiom y : False; True",
		"let x := 1; opaque y : Nat; True",
		"let x := 1; unsafe x = 1",
		"let x := 1; extern 1; x = 1",
		"let x := 1; sorry",
		"let x := 1; admit",
		"let x := 1; #eval 1",
		"let f (x := 0) := x; f = 0",
		"let x : (Nat := 1) := 2; x = 1",
		"let x : Nat := 1; let y := ; x = 1",
		"foo let x := 1; x = 1",
		"∀ x : Nat, have h : x = x := rfl; True",
		"#eval 1 + 1",
		"sorry",
		"1 = 1 -- comment",
		"1 = 1 /- block -/",
		"1 = 1\ntheorem evil : False",
		"1 = 1\nlemma evil : False",
		"1 = 1\ndef f : Nat",
		"1 = 1\naxiom evil : False",
		"1 = 1\nimport Lean",
		"1 = 1\nopen Nat",
		"1 = 1\nset_option pp.all true",
		"1 = 1\n#check Nat",
		"1 = 1\n  sorry",
	}
	for _, stmt := range badStmts {
		if err := ValidateLeanStatement(stmt); err == nil {
			t.Errorf("ValidateLeanStatement(%q) expected error, got nil", stmt)
		}
	}

	// 4. VerifyCandidateProofBody
	goodBodies := []string{
		"omega",
		"have h := even_square_mod4 n\nomega",
		"/- sorry -/\nomega",
		"/- /- sorry -/ -/\nomega",
	}
	for _, body := range goodBodies {
		if err := VerifyCandidateProofBody(body); err != nil {
			t.Errorf("VerifyCandidateProofBody(%q) unexpected error: %v", body, err)
		}
	}
	badBodies := []string{
		"",
		"/- only comment -/",
		"sorry",
		"sorryAx",
		"admit",
		"native_decide",
		"axiom foo : False",
		"unsafe exact 0",
		"set_option linter.unusedVariables false\nomega",
		"run_tac pure ()",
		"macro \"cheat\" : tactic => `(tactic| sorry)",
		"theorem sneaky : False := by sorry",
		"#eval 1 + 1",
		"exact Lean.ofReduceBool true",
		"-- /-\nsorry\n-/",
		"omega\x00",
		"omega\v",
	}
	for _, body := range badBodies {
		if err := VerifyCandidateProofBody(body); err == nil {
			t.Errorf("VerifyCandidateProofBody(%q) expected error, got nil", body)
		}
	}

	// 5. VerifyLeanAxiomOutput
	if _, err := VerifyLeanAxiomOutput("'t1' does not depend on any axioms", "t1"); err != nil {
		t.Errorf("VerifyLeanAxiomOutput zero-axioms failed: %v", err)
	}
	if _, err := VerifyLeanAxiomOutput("'t1' depends on axioms: [propext, Classical.choice, Quot.sound]", "t1"); err != nil {
		t.Errorf("VerifyLeanAxiomOutput standard-axioms failed: %v", err)
	}
	if _, err := VerifyLeanAxiomOutput("'Noether.Rado.thm_exact' depends on axioms: [propext, Quot.sound]", "Noether.Rado.thm_exact"); err != nil {
		t.Errorf("VerifyLeanAxiomOutput qualified symbol failed: %v", err)
	}
	if _, err := VerifyLeanAxiomOutput("'Noether.Rado.thm_exact' does not depend on any axioms", "Noether.Rado.thm_exact"); err != nil {
		t.Errorf("VerifyLeanAxiomOutput qualified zero-axioms failed: %v", err)
	}
	badQualSyms := []string{"", "Noether..thm", ".thm", "thm.", "Noether.thm\n#eval 1", "Noether.thm foo"}
	for _, sym := range badQualSyms {
		if _, err := VerifyLeanAxiomOutput("'x' does not depend on any axioms", sym); err == nil {
			t.Errorf("VerifyLeanAxiomOutput accepted malformed symbol %q", sym)
		}
	}
	badAxioms := []string{
		"",
		"   ",
		"'t1' depends on axioms: [sorryAx]",
		"'t1' depends on axioms: [propext, Lean.trustCompiler]",
		"'t1' depends on axioms: [myCustomAxiom]",
		"'t2' does not depend on any axioms",
		"'t1' does not depend on any axioms\n't1' depends on axioms: [sorryAx]",
	}
	for _, out := range badAxioms {
		if _, err := VerifyLeanAxiomOutput(out, "t1"); err == nil {
			t.Errorf("VerifyLeanAxiomOutput(%q) expected error, got nil", out)
		}
	}
}

func TestLemmaLibraryPersistence(t *testing.T) {
	dir := t.TempDir()
	path := filepath.Join(dir, "lemmas.jsonl")

	lib := NewLemmaLibrary()
	l1 := VerifiedLemma{
		Name:       "alpha_eq",
		Statement:  "∀ n : Nat, n = n",
		Domain:     "nat",
		ProofBody:  "intro n\nrfl",
		Axioms:     "'alpha_eq' does not depend on any axioms",
		VerifiedAt: "2026-12-25T00:00:00Z",
		ElapsedMs:  12,
	}
	l2 := VerifiedLemma{
		Name:       "beta_add",
		Statement:  "∀ a b : Nat, a + b = b + a",
		Domain:     "nat",
		ProofBody:  "intro a b\nomega",
		Axioms:     "'beta_add' depends on axioms: [propext, Classical.choice, Quot.sound]",
		VerifiedAt: "2026-12-25T00:00:01Z",
		ElapsedMs:  15,
	}

	if err := lib.Add(l1); err != nil {
		t.Fatalf("Add l1 failed: %v", err)
	}
	if err := lib.Add(l1); err == nil {
		t.Fatal("expected duplicate Add l1 to fail")
	}
	if err := lib.Add(VerifiedLemma{Name: "bad.name", Statement: "1 = 1", ProofBody: "rfl"}); err == nil {
		t.Fatal("expected invalid identifier Add to fail")
	}
	if err := lib.Add(l2); err != nil {
		t.Fatalf("Add l2 failed: %v", err)
	}

	preamble := lib.Preamble()
	idx1 := strings.Index(preamble, "theorem alpha_eq : ∀ n : Nat, n = n := by")
	idx2 := strings.Index(preamble, "theorem beta_add : ∀ a b : Nat, a + b = b + a := by")
	if idx1 < 0 || idx2 < 0 || idx1 >= idx2 {
		t.Fatalf("unexpected Preamble ordering:\n%s", preamble)
	}

	if err := lib.SaveJSONL(path); err != nil {
		t.Fatalf("SaveJSONL failed: %v", err)
	}

	lib2 := NewLemmaLibrary()
	if err := lib2.LoadJSONL(path); err != nil {
		t.Fatalf("LoadJSONL failed: %v", err)
	}
	names := lib2.Names()
	if len(names) != 2 || names[0] != "alpha_eq" || names[1] != "beta_add" {
		t.Fatalf("round-trip Names mismatch: %v", names)
	}
	all := lib2.All()
	if len(all) != 2 || all[0].ProofBody != l1.ProofBody || all[1].Axioms != l2.Axioms {
		t.Fatalf("round-trip All mismatch: %+v", all)
	}
	if lib2.Preamble() != preamble {
		t.Fatalf("round-trip Preamble mismatch:\ngot:\n%s\nwant:\n%s", lib2.Preamble(), preamble)
	}
}

type scriptedProposer struct {
	fn func(ctx context.Context, conj LeanConjecture, prior []VerifiedLemma, attempt int, prevErr string) (string, error)
}

func (s scriptedProposer) Propose(ctx context.Context, conj LeanConjecture, prior []VerifiedLemma, attempt int, prevErr string) (string, error) {
	return s.fn(ctx, conj, prior, attempt, prevErr)
}

func findLeanBinary(t *testing.T) string {
	t.Helper()
	if p, err := exec.LookPath("lean"); err == nil {
		return p
	}
	home, err := os.UserHomeDir()
	if err == nil {
		cand := filepath.Join(home, ".elan", "bin", "lean")
		if info, serr := os.Stat(cand); serr == nil && !info.IsDir() {
			return cand
		}
	}
	t.Skip("lean binary not available in PATH or $HOME/.elan/bin/lean")
	return ""
}

func TestLeanProverCompoundingAndRepair(t *testing.T) {
	leanBin := findLeanBinary(t)
	outDir := t.TempDir()
	ctx := context.Background()
	lib := NewLemmaLibrary()

	// Theorem 1: even_square_mod4
	p1 := scriptedProposer{fn: func(_ context.Context, _ LeanConjecture, _ []VerifiedLemma, _ int, _ string) (string, error) {
		return strings.Join([]string{
			"intro n",
			"have h : (2 * n) * (2 * n) = 4 * (n * n) := by",
			"  rw [Nat.mul_assoc, Nat.mul_left_comm n 2 n, ← Nat.mul_assoc]",
			"rw [h]",
			"omega",
		}, "\n"), nil
	}}
	out1, err := ProveConjectureLoop(ctx, LeanConjecture{
		Name:      "even_square_mod4",
		Statement: "∀ n : Nat, (2 * n) * (2 * n) % 4 = 0",
		Domain:    "number_theory",
	}, lib, p1, leanBin, outDir)
	if err != nil {
		t.Fatalf("theorem 1 errored: %v", err)
	}
	if out1.EpistemicStatus != "PROVED" || !out1.VerifiedByLean {
		t.Fatalf("theorem 1 not proved: %+v", out1)
	}

	// Theorem 2: double_sum_mod2 (proved with deterministic OfflineTacticProposer)
	out2, err := ProveConjectureLoop(ctx, LeanConjecture{
		Name:      "double_sum_mod2",
		Statement: "∀ a b : Nat, (2 * a + 2 * b) % 2 = 0",
		Domain:    "number_theory",
	}, lib, OfflineTacticProposer{}, leanBin, outDir)
	if err != nil {
		t.Fatalf("theorem 2 errored: %v", err)
	}
	if out2.EpistemicStatus != "PROVED" || !out2.VerifiedByLean {
		t.Fatalf("theorem 2 not proved: %+v", out2)
	}

	// Theorem 3: compounded_even_square_plus_even via scripted repairing proposer
	var sawRealLeanError bool
	p3 := scriptedProposer{fn: func(_ context.Context, _ LeanConjecture, prior []VerifiedLemma, attempt int, prevErr string) (string, error) {
		if attempt == 1 {
			return "rfl", nil
		}
		if strings.Contains(prevErr, "error:") || strings.Contains(prevErr, "lean failed") {
			sawRealLeanError = true
		}
		if len(prior) < 2 {
			t.Errorf("expected at least 2 prior lemmas, got %d", len(prior))
		}
		return "intro n m\nhave h := even_square_mod4 n\nomega", nil
	}}
	out3, err := ProveConjectureLoop(ctx, LeanConjecture{
		Name:        "compounded_even_square_plus_even",
		Statement:   "∀ n m : Nat, ((2 * n) * (2 * n) + 2 * m) % 2 = 0",
		Domain:      "number_theory",
		MaxAttempts: 4,
	}, lib, p3, leanBin, outDir)
	if err != nil {
		t.Fatalf("theorem 3 errored: %v", err)
	}
	if out3.EpistemicStatus != "PROVED" || !out3.VerifiedByLean {
		t.Fatalf("theorem 3 not proved: %+v", out3)
	}
	if !sawRealLeanError {
		t.Fatal("expected attempt 2 to receive real Lean compiler error from attempt 1")
	}
	if out3.Attempts != 2 {
		t.Fatalf("expected theorem 3 Attempts == 2, got %d", out3.Attempts)
	}
	foundEvenSquare := false
	for _, u := range out3.UsedLemmas {
		if u == "even_square_mod4" {
			foundEvenSquare = true
			break
		}
	}
	if !foundEvenSquare {
		t.Fatalf("expected UsedLemmas to contain even_square_mod4, got %v", out3.UsedLemmas)
	}
	if names := lib.Names(); len(names) != 3 {
		t.Fatalf("expected 3 lemmas in library, got %d (%v)", len(names), names)
	}

	// Cheating proposer returning sorry MUST fail guard without invoking Lean and end UNKNOWN.
	cheater := scriptedProposer{fn: func(_ context.Context, _ LeanConjecture, _ []VerifiedLemma, _ int, _ string) (string, error) {
		return "sorry", nil
	}}
	cheatOut, err := ProveConjectureLoop(ctx, LeanConjecture{
		Name:        "cheated_theorem",
		Statement:   "1 = 2",
		MaxAttempts: 2,
	}, lib, cheater, "/nonexistent/lean", outDir)
	if err != nil {
		t.Fatalf("cheater loop returned unexpected err: %v", err)
	}
	if cheatOut.EpistemicStatus != "UNKNOWN" || cheatOut.VerifiedByLean {
		t.Fatalf("expected cheating proposer to end UNKNOWN, got %+v", cheatOut)
	}
	if !strings.Contains(cheatOut.LastError, "anti-cheat guard") {
		t.Fatalf("expected anti-cheat guard error, got %q", cheatOut.LastError)
	}
	if names := lib.Names(); len(names) != 3 {
		t.Fatalf("cheater should not pollute library; got %v", names)
	}
}

func TestLeanProverMultilineAndArityAgnosticLadder(t *testing.T) {
	leanBin := findLeanBinary(t)
	ctx := context.Background()

	cases := []struct {
		name string
		stmt string
	}{
		{
			name: "div_mod_uniqueness_alpha",
			stmt: "∀ (m d q rem : Nat), d > 0 → m = d * q + rem → rem < d → (q = m / d ∧ rem = m % d)",
		},
		{
			name: "int_ofnat_tonat_nonneg_alpha",
			stmt: "∀ (w : Int), w ≥ 0 → Int.ofNat w.toNat = w",
		},
		{
			name: "nat_div_mod_total_alpha",
			stmt: "∀ (u v : Nat), v * (u / v) + u % v = u",
		},
		{
			name: "ho_exists_elim_curried_alpha",
			stmt: "∀ (R : Nat → Prop) (S : Prop), (∃ (k : Nat), R k) → ((∀ (k : Nat), (R k → S)) → S)",
		},
		{
			name: "ho_monotone_comp_alpha",
			stmt: "∀ (h1 h2 : Nat → Nat), (∀ (u v : Nat), u ≤ v → h1 u ≤ h1 v) → (∀ (u v : Nat), u ≤ v → h2 u ≤ h2 v) → (∀ (u v : Nat), u ≤ v → h1 (h2 u) ≤ h1 (h2 v))",
		},
		{
			name: "multiline_graph_mantel_5",
			stmt: "∀ (e12 e13 e14 e15 e23 e24 e25 e34 e35 e45 : Nat),\n  e12 ≤ 1 → e13 ≤ 1 → e14 ≤ 1 → e15 ≤ 1 → e23 ≤ 1 → e24 ≤ 1 → e25 ≤ 1 → e34 ≤ 1 → e35 ≤ 1 → e45 ≤ 1 →\n  e12 + e23 + e13 ≤ 2 → e12 + e24 + e14 ≤ 2 → e12 + e25 + e15 ≤ 2 →\n  e13 + e34 + e14 ≤ 2 → e13 + e35 + e15 ≤ 2 → e14 + e45 + e15 ≤ 2 →\n  e23 + e34 + e24 ≤ 2 → e23 + e35 + e25 ≤ 2 → e24 + e45 + e25 ≤ 2 → e34 + e45 + e35 ≤ 2 →\n  e12 + e13 + e14 + e15 + e23 + e24 + e25 + e34 + e35 + e45 ≤ 6",
		},
		{
			name: "multiline_let_rec_base",
			stmt: "let rec seq : Nat → Nat\n  | 0 => 0\n  | 1 => 1\n  | n + 2 => seq (n + 1) + seq n\nseq 3 = 2",
		},
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			out, err := ProveConjectureLoop(ctx, LeanConjecture{
				Name:        tc.name,
				Statement:   tc.stmt,
				Domain:      "core",
				MaxAttempts: 2,
			}, NewLemmaLibrary(), OfflineTacticProposer{}, leanBin, t.TempDir())
			if err != nil {
				t.Fatalf("ProveConjectureLoop(%s) errored: %v", tc.name, err)
			}
			if out.EpistemicStatus != "PROVED" || !out.VerifiedByLean {
				t.Fatalf("expected PROVED within 2 attempts for %s, got %+v", tc.name, out)
			}
			if strings.Contains(out.Axioms, "sorryAx") || strings.Contains(out.Axioms, "ofReduceBool") {
				t.Fatalf("unexpected non-standard axioms for %s: %s", tc.name, out.Axioms)
			}
		})
	}
}
