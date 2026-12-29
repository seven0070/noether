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

func TestVerifyLeanAxiomOutputMultiline(t *testing.T) {
	longSym := "comp_babylonian_heron_sqrt2_exact_rational_termination_refuted"
	wantLong := "'" + longSym + "' depends on axioms: [propext, Classical.choice, Quot.sound]"

	validCases := []struct {
		name string
		sym  string
		out  string
		want string
	}{
		{
			name: "wrapped_after_commas_long_symbol",
			sym:  longSym,
			out:  "'" + longSym + "' depends on axioms: [propext,\n Classical.choice,\n Quot.sound]",
			want: wantLong,
		},
		{
			name: "wrapped_with_crlf_and_trailing_newline",
			sym:  longSym,
			out:  "'" + longSym + "' depends on axioms: [propext,\r\n  Classical.choice,\r\n  Quot.sound]\r\n",
			want: wantLong,
		},
		{
			name: "wrapped_after_colon_before_bracket",
			sym:  longSym,
			out:  "'" + longSym + "' depends on axioms:\n [propext, Classical.choice, Quot.sound]",
			want: wantLong,
		},
		{
			name: "wrapped_after_colon_and_inside_brackets",
			sym:  longSym,
			out:  "'" + longSym + "' depends on axioms:\n\t[\n  propext,\n  Classical.choice,\n  Quot.sound\n]",
			want: wantLong,
		},
		{
			name: "wrapped_before_comma",
			sym:  "t1",
			out:  "'t1' depends on axioms: [propext\n , Quot.sound]",
			want: "'t1' depends on axioms: [propext, Quot.sound]",
		},
		{
			name: "qualified_symbol_wrapped",
			sym:  "Noether.Rado.thm_exact",
			out:  "'Noether.Rado.thm_exact' depends on axioms: [propext,\n Quot.sound]",
			want: "'Noether.Rado.thm_exact' depends on axioms: [propext, Quot.sound]",
		},
		{
			name: "single_line_zero_axioms_trailing_newline",
			sym:  "t1",
			out:  "'t1' does not depend on any axioms\n",
			want: "'t1' does not depend on any axioms",
		},
		{
			name: "single_line_normalizes_comma_spacing",
			sym:  "t1",
			out:  "'t1' depends on axioms: [propext,Quot.sound]",
			want: "'t1' depends on axioms: [propext, Quot.sound]",
		},
	}
	for _, tc := range validCases {
		t.Run("valid/"+tc.name, func(t *testing.T) {
			got, err := VerifyLeanAxiomOutput(tc.out, tc.sym)
			if err != nil {
				t.Fatalf("VerifyLeanAxiomOutput rejected valid input:\n%s\nerr: %v", tc.out, err)
			}
			if got != tc.want {
				t.Fatalf("VerifyLeanAxiomOutput got %q, want %q", got, tc.want)
			}
		})
	}

	invalidCases := []struct {
		name string
		sym  string
		out  string
	}{
		{
			name: "wrapped_with_sorryAx",
			sym:  longSym,
			out:  "'" + longSym + "' depends on axioms: [propext,\n sorryAx,\n Quot.sound]",
		},
		{
			name: "wrapped_with_ofReduceBool",
			sym:  "t1",
			out:  "'t1' depends on axioms: [propext,\n Lean.ofReduceBool]",
		},
		{
			name: "wrapped_with_trustCompiler",
			sym:  "t1",
			out:  "'t1' depends on axioms: [propext,\n Classical.choice,\n Lean.trustCompiler]",
		},
		{
			name: "wrapped_with_custom_axiom",
			sym:  "t1",
			out:  "'t1' depends on axioms: [propext,\n myCustomAxiom]",
		},
		{
			name: "extra_line_after_closing_bracket",
			sym:  longSym,
			out:  "'" + longSym + "' depends on axioms: [propext,\n Classical.choice,\n Quot.sound]\n't1' does not depend on any axioms",
		},
		{
			name: "trailing_text_after_closing_bracket",
			sym:  "t1",
			out:  "'t1' depends on axioms: [propext,\n Quot.sound] extra",
		},
		{
			name: "info_line_after_closing_bracket",
			sym:  "t1",
			out:  "'t1' depends on axioms: [propext]\ninfo: extra",
		},
		{
			name: "warning_line_before_sym",
			sym:  longSym,
			out:  "warning: unused variable\n'" + longSym + "' depends on axioms: [propext,\n Classical.choice,\n Quot.sound]",
		},
		{
			name: "error_line_before_zero_axioms",
			sym:  "t1",
			out:  "error: failed\n't1' does not depend on any axioms",
		},
		{
			name: "text_before_sym_same_line",
			sym:  "t1",
			out:  "info: 't1' depends on axioms: [propext]",
		},
		{
			name: "second_statement_with_brackets",
			sym:  "t1",
			out:  "'t1' depends on axioms: [propext]\n't1' depends on axioms: [Quot.sound]",
		},
		{
			name: "newline_inside_zero_axioms_phrase",
			sym:  "t1",
			out:  "'t1' does not\ndepend on any axioms",
		},
		{
			name: "newline_inside_depends_phrase",
			sym:  "t1",
			out:  "'t1' depends on\naxioms: [propext]",
		},
		{
			name: "newline_before_depends",
			sym:  "t1",
			out:  "'t1'\ndepends on axioms: [propext]",
		},
		{
			name: "missing_space_or_newline_after_colon",
			sym:  "t1",
			out:  "'t1' depends on axioms:[propext]",
		},
		{
			name: "empty_brackets",
			sym:  "t1",
			out:  "'t1' depends on axioms: []",
		},
		{
			name: "whitespace_only_brackets",
			sym:  "t1",
			out:  "'t1' depends on axioms: [\n  \t\n]",
		},
		{
			name: "trailing_comma_inline",
			sym:  "t1",
			out:  "'t1' depends on axioms: [propext,]",
		},
		{
			name: "trailing_comma_multiline",
			sym:  "t1",
			out:  "'t1' depends on axioms: [propext,\n Classical.choice,\n]",
		},
		{
			name: "leading_comma",
			sym:  "t1",
			out:  "'t1' depends on axioms: [, propext]",
		},
		{
			name: "double_comma",
			sym:  "t1",
			out:  "'t1' depends on axioms: [propext,, Quot.sound]",
		},
		{
			name: "missing_closing_bracket",
			sym:  "t1",
			out:  "'t1' depends on axioms: [propext,\n Classical.choice",
		},
		{
			name: "missing_opening_bracket",
			sym:  "t1",
			out:  "'t1' depends on axioms: propext, Quot.sound]",
		},
		{
			name: "only_opening_bracket",
			sym:  "t1",
			out:  "'t1' depends on axioms: [",
		},
		{
			name: "nested_brackets",
			sym:  "t1",
			out:  "'t1' depends on axioms: [[propext]]",
		},
		{
			name: "missing_comma_across_lines",
			sym:  "t1",
			out:  "'t1' depends on axioms: [propext\n Classical.choice]",
		},
		{
			name: "newline_inside_axiom_name",
			sym:  "t1",
			out:  "'t1' depends on axioms: [Classical.\nchoice]",
		},
		{
			name: "bare_cr_control_char",
			sym:  "t1",
			out:  "'t1' depends on axioms: [propext,\r Classical.choice]",
		},
		{
			name: "null_byte_control_char",
			sym:  "t1",
			out:  "'t1' depends on axioms: [propext]\x00",
		},
		{
			name: "non_breaking_space_inside_list",
			sym:  "t1",
			out:  "'t1' depends on axioms: [propext,\u00a0Quot.sound]",
		},
		{
			name: "wrong_symbol_wrapped",
			sym:  "t1",
			out:  "'t2' depends on axioms: [propext,\n Quot.sound]",
		},
		{
			name: "comment_inside_wrapped_list",
			sym:  "t1",
			out:  "'t1' depends on axioms: [propext, -- ok\n Quot.sound]",
		},
	}
	for _, tc := range invalidCases {
		t.Run("invalid/"+tc.name, func(t *testing.T) {
			if got, err := VerifyLeanAxiomOutput(tc.out, tc.sym); err == nil {
				t.Fatalf("VerifyLeanAxiomOutput unexpectedly accepted %q as %q", tc.out, got)
			}
		})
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
	if testing.Short() || os.Getenv("NOETHER_FAST_TESTS") == "1" {
		t.Skip("skipping live Lean 4 test in short/fast mode")
	}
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

func TestHoistedDeclsAndByWitnessGuards(t *testing.T) {
	// SplitStatementLeadingDecls leaves plain statements untouched.
	plain := "∀ n : Nat, n = n"
	if decls, body := SplitStatementLeadingDecls(plain); len(decls) != 0 || body != plain {
		t.Fatalf("expected (nil, plain), got (%v, %q)", decls, body)
	}

	validStmts := []string{
		"inductive Tree where\n  | leaf : Int → Tree\n  | node : Tree → Tree → Tree\n  deriving Repr, DecidableEq, BEq\n∀ (t : Tree), t = t",
		"inductive A where\n  | a0 : A\ninductive B where\n  | b0 : A → B\n∀ (b : B), b = b",
		"structure Quat where\n  w : Int\n  x : Int\n  deriving Repr, DecidableEq\n∀ (q : Quat), q.w = q.w",
		"∀ (x : Fin 4), (⟨(x.val + 1) % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4).val < 4",
		"∀ (x : Fin 5), (if h : x.val < 4 then (⟨x.val + 1, by omega⟩ : Fin 5) else ⟨4, by decide⟩).val < 5",
		"∀ (G : Fin 3 → Fin 3 → Bool), G ⟨0, by decide⟩ ⟨1, by decide⟩ = G ⟨0, by decide⟩ ⟨1, by decide⟩",
	}
	for _, stmt := range validStmts {
		if err := ValidateLeanStatement(stmt); err != nil {
			t.Errorf("ValidateLeanStatement rejected valid statement:\n%s\nerr: %v", stmt, err)
		}
	}

	// Adversarial rejections for hoisted decls and `by` witnesses.
	badStmts := []string{
		// Only declarations, no body.
		"inductive OnlyDecl where\n  | c : OnlyDecl",
		// Empty inductive / structure.
		"inductive EmptyInd where\n  deriving Repr\nTrue",
		"structure EmptyStr where\n  deriving Repr\nTrue",
		// Mid-statement inductive / structure.
		"∀ n : Nat, n = n\ninductive LateInd where\n  | c : LateInd",
		"let x := 1; structure LateStr where\n  a : Nat\nTrue",
		// Forbidden deriving classes.
		"inductive BadDer where\n  | c : Nat → BadDer\n  deriving Inhabited\nTrue",
		"inductive BadDer2 where\n  | c : Nat → BadDer2\n  deriving Repr, Nonempty\nTrue",
		// Smuggling inside inductive / structure declarations.
		"structure BadDefault where\n  x : Nat := 0\nTrue",
		"structure BadProofField where\n  h : True := by trivial\nTrue",
		"structure BadExtends extends Nat where\n  x : Nat\nTrue",
		"inductive BadAxiom where\n  | c : Nat → BadAxiom\n  axiom evil : False\nTrue",
		"inductive BadUnsafe where\n  | c : unsafe Nat → BadUnsafe\nTrue",
		"inductive BadPartial where\n  | c : partial Nat → BadPartial\nTrue",
		"inductive BadImpl where\n  | c : implemented_by Nat → BadImpl\nTrue",
		"inductive BadExtern where\n  | c : extern Nat → BadExtern\nTrue",
		"inductive BadOpaque where\n  | c : opaque Nat → BadOpaque\nTrue",
		"inductive BadDef where\n  | c : Nat → BadDef\n  def f : Nat\nTrue",
		"inductive BadThm where\n  | c : Nat → BadThm\n  theorem evil : False\nTrue",
		"inductive BadInst where\n  | c : Nat → BadInst\n  instance : Repr BadInst\nTrue",
		"inductive BadClass where\n  | c : Nat → BadClass\n  class Foo\nTrue",
		"inductive BadEx where\n  | c : Nat → BadEx\n  example : True\nTrue",
		"inductive BadBy where\n  | c : (⟨0, by decide⟩ : Fin 1) → BadBy\nTrue",
		"inductive BadSorry where\n  | c : sorry → BadSorry\nTrue",
		"inductive BadAdmit where\n  | c : admit → BadAdmit\nTrue",
		"inductive BadNative where\n  | c : native_decide → BadNative\nTrue",
		"inductive BadEval where\n  | c : Nat → BadEval\n  #eval 1\nTrue",
		"inductive BadCheck where\n  | c : Nat → BadCheck\n  #check Nat\nTrue",
		"inductive BadQual.Name where\n  | c : Nat → BadQual.Name\nTrue",
		"inductive BadCtor where\n  | sub.c : BadCtor\nTrue",
		// Trailing line after deriving (with and without blank line).
		"inductive AfterDer where\n  | a : AfterDer\n  deriving Repr\n  | b : AfterDer\nTrue",
		"inductive AfterDerBlank where\n  | a : AfterDerBlank\n  deriving Repr\n\n  | b : AfterDerBlank\nTrue",
		// Global attributes and modifier/module keywords in hoisted declarations / body.
		"structure BadAttr where\n  x : Nat\n  @[simp] y : Nat\nTrue",
		"inductive BadAttrInd where\n  | @[simp] c : BadAttrInd\nTrue",
		"structure BadPriv where\n  private x : Nat\nTrue",
		"structure BadProt where\n  protected x : Nat\nTrue",
		"structure BadBodyExtends where\n  x : Nat\n  extends Nat\nTrue",
		"inductive BadMutual where\n  | c : mutual Nat → BadMutual\nTrue",
		"inductive BadUniv where\n  | c : universe Nat → BadUniv\nTrue",
		"inductive BadUnivs where\n  | c : universes Nat → BadUnivs\nTrue",
		"mutual\n∀ n : Nat, n = n",
		// Disallowed `by` forms.
		"∀ (x : Fin 3), x = ⟨0, by sorry⟩",
		"∀ (x : Fin 3), x = ⟨0, by admit⟩",
		"∀ (x : Fin 3), x = ⟨0, by native_decide⟩",
		"∀ (x : Fin 3), x = ⟨0, by simp⟩",
		"∀ (x : Fin 3), x = ⟨0, by grind⟩",
		"∀ (x : Fin 3), x = ⟨0, by decide; exact rfl⟩",
		"∀ (x : Fin 3), x = ⟨0, by omega := 1⟩",
		"∀ (x : Fin 3), x = ⟨0, by decide, 1⟩",
		"∀ (x : Fin 3), Nat.mod_lt x.val (by decide; exact x.pos) = Nat.mod_lt x.val (by decide)",
		"let x : 1 = 1 := (by decide); x = x",
		"let x : True := by omega; x",
		"∀ (x : Fin 3), x = (by decide)",
		"∀ (x : Fin 3), x = 0, by decide⟩",
		"∀ (x : Fin 3), x = ⟨0, by decide)",
	}
	for _, stmt := range badStmts {
		if err := ValidateLeanStatement(stmt); err == nil {
			t.Errorf("ValidateLeanStatement unexpectedly ACCEPTED adversarial statement:\n%s", stmt)
		}
	}
}

func TestHoistedDeclsLeanCollisionIsolation(t *testing.T) {
	leanBin := findLeanBinary(t)
	dir := t.TempDir()

	stmt1 := "inductive Tree where\n  | leaf : Int → Tree\n  | node : Tree → Tree → Tree\n  deriving Repr, DecidableEq\nlet rec leaves : Tree → Nat\n  | .leaf _ => 1\n  | .node l r => leaves l + leaves r\n∀ (t : Tree), 1 ≤ leaves t"
	stmt2 := "inductive Tree where\n  | empty : Tree\n  | branch : Tree → Tree → Tree\nlet rec size : Tree → Nat\n  | .empty => 0\n  | .branch l r => 1 + size l + size r\n∀ (t : Tree), size t = size t"
	stmtRef := "inductive Tree where\n  | leaf : Int → Tree\n  | node : Tree → Tree → Tree\nlet rec leaves : Tree → Nat\n  | .leaf _ => 1\n  | .node l r => leaves l + leaves r\n∀ (t : Tree), leaves t = 0"

	for _, s := range []string{stmt1, stmt2, stmtRef} {
		if err := ValidateLeanStatement(s); err != nil {
			t.Fatalf("ValidateLeanStatement failed: %v", err)
		}
	}

	proof1 := "intro t\ninduction t with\n| leaf _ => exact Nat.le_refl 1\n| node l r ihl ihr =>\n  change 1 ≤ tree_one__stmt.leaves l + tree_one__stmt.leaves r\n  omega"
	proof2 := "intro t\nrfl"
	proofRef := "intro h\nhave h1 := h (.leaf 0)\nchange tree_refuted__stmt.leaves (.leaf 0) = 0 at h1\nsimp [tree_refuted__stmt.leaves] at h1"

	src := RenderTheoremWithHoistedDecls("tree_one", stmt1, proof1, false) + "\n" +
		RenderTheoremWithHoistedDecls("tree_two", stmt2, proof2, false) + "\n" +
		RenderTheoremWithHoistedDecls("tree_refuted", stmtRef, proofRef, true)

	p := filepath.Join(dir, "colliding_trees.lean")
	if err := os.WriteFile(p, []byte(src), 0o644); err != nil {
		t.Fatalf("write lean file: %v", err)
	}
	if err := VerifyLeanPurity(p); err != nil {
		t.Fatalf("VerifyLeanPurity failed: %v", err)
	}
	for _, sym := range []string{"tree_one", "tree_two", "tree_refuted"} {
		axLine, err := RunLeanCheck(leanBin, p, sym)
		if err != nil {
			t.Fatalf("RunLeanCheck(%s) failed: %v", sym, err)
		}
		if strings.Contains(axLine, "sorryAx") || strings.Contains(axLine, "ofReduceBool") || strings.Contains(axLine, "trustCompiler") {
			t.Fatalf("unexpected axioms for %s: %s", sym, axLine)
		}
	}
}
