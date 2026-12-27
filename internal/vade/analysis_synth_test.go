package vade

import (
	"fmt"
	"os"
	"path/filepath"
	"strings"
	"testing"
)

func anTestVerifyLiveLean(t *testing.T, leanBin, thmName, stmt, proofBody string) {
	t.Helper()
	if err := VerifyCandidateProofBody(proofBody); err != nil {
		t.Fatalf("anti-cheat failed for %s: %v\n%s", thmName, err, proofBody)
	}
	decls, body := SplitStatementLeadingDecls(stmt)
	var sb strings.Builder
	for _, d := range decls {
		sb.WriteString(d)
		sb.WriteString("\n\n")
	}
	fmt.Fprintf(&sb, "theorem %s : %s := by\n%s\n", thmName, body, proofBody)

	leanPath := filepath.Join(t.TempDir(), thmName+".lean")
	if err := os.WriteFile(leanPath, []byte(sb.String()), 0o600); err != nil {
		t.Fatalf("write lean file: %v", err)
	}
	out, err := RunLeanCheck(leanBin, leanPath, thmName)
	if err != nil {
		t.Fatalf("RunLeanCheck failed for %s: %v\n--- LEAN FILE ---\n%s\n--- OUTPUT ---\n%s", thmName, err, sb.String(), out)
	}
	axioms, err := VerifyLeanAxiomOutput(out, thmName)
	if err != nil {
		t.Fatalf("VerifyLeanAxiomOutput failed for %s: %v\noutput:\n%s", thmName, err, out)
	}
	for _, bad := range []string{"sorryAx", "ofReduceBool", "trustCompiler"} {
		if strings.Contains(axioms, bad) || strings.Contains(out, bad) {
			t.Fatalf("forbidden axiom %q in %s: %s", bad, thmName, axioms)
		}
	}
}

func TestAnalysisSynthLiveLeanProvedTheorems(t *testing.T) {
	leanBin := findLeanBinary(t)

	cases := []struct {
		name string
		stmt string
	}{
		// ====================================================================
		// Frontier 1: Constructive ε-N / ε-δ Limits, Continuity & Cauchy (Rat)
		// ====================================================================
		{
			name: "an_lim_harmonic_bracket",
			stmt: "∀ ε : Rat, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → -ε < 1 / ((n : Rat) + 1) - 0 ∧ 1 / ((n : Rat) + 1) - 0 < ε",
		},
		{
			name: "an_lim_harmonic_abs_let",
			stmt: "let absR (q : Rat) : Rat := if q < 0 then -q else q; ∀ ε : Rat, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → absR (1 / ((n : Rat) + 1)) < ε",
		},
		{
			name: "an_lim_param_decay",
			stmt: "∀ (c a b : Rat), 0 < a → ∀ ε : Rat, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → -ε < c / (a * (n : Rat) + b) ∧ c / (a * (n : Rat) + b) < ε",
		},
		{
			name: "an_lim_affine_ratio_concrete",
			stmt: "∀ ε : Rat, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → -ε < (2 * (n : Rat) + 3) / (5 * (n : Rat) + 1) - 2 / 5 ∧ (2 * (n : Rat) + 3) / (5 * (n : Rat) + 1) - 2 / 5 < ε",
		},
		{
			name: "an_lim_affine_ratio_param",
			stmt: "∀ (a b c d : Rat), 0 < c → ∀ ε : Rat, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → -ε < (a * (n : Rat) + b) / (c * (n : Rat) + d) - a / c ∧ (a * (n : Rat) + b) / (c * (n : Rat) + d) - a / c < ε",
		},
		{
			name: "an_lim_inv_square",
			stmt: "∀ ε : Rat, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → -ε < 1 / (((n : Rat) + 1) ^ 2) ∧ 1 / (((n : Rat) + 1) ^ 2) < ε",
		},
		{
			name: "an_lim_uniqueness",
			stmt: "∀ (f : Nat → Rat) (L1 L2 : Rat), (∀ ε : Rat, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → -ε < f n - L1 ∧ f n - L1 < ε) → (∀ ε : Rat, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → -ε < f n - L2 ∧ f n - L2 < ε) → L1 = L2",
		},
		{
			name: "an_lim_sum_law",
			stmt: "∀ (f g : Nat → Rat) (L1 L2 : Rat), (∀ ε : Rat, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → -ε < f n - L1 ∧ f n - L1 < ε) → (∀ ε : Rat, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → -ε < g n - L2 ∧ g n - L2 < ε) → ∀ ε : Rat, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → -ε < (f n + g n) - (L1 + L2) ∧ (f n + g n) - (L1 + L2) < ε",
		},
		{
			name: "an_lim_scalar_law",
			stmt: "∀ (f : Nat → Rat) (c L : Rat), (∀ ε : Rat, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → -ε < f n - L ∧ f n - L < ε) → ∀ ε : Rat, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → -ε < (c * f n) - (c * L) ∧ (c * f n) - (c * L) < ε",
		},
		{
			name: "an_lim_squeeze",
			stmt: "∀ (f g h : Nat → Rat) (L : Rat), (∀ n : Nat, f n ≤ g n ∧ g n ≤ h n) → (∀ ε : Rat, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → -ε < f n - L ∧ f n - L < ε) → (∀ ε : Rat, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → -ε < h n - L ∧ h n - L < ε) → ∀ ε : Rat, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → -ε < g n - L ∧ g n - L < ε",
		},
		{
			name: "an_lim_convergent_cauchy",
			stmt: "∀ (f : Nat → Rat) (L : Rat), (∀ ε : Rat, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → -ε < f n - L ∧ f n - L < ε) → ∀ ε : Rat, 0 < ε → ∃ N : Nat, ∀ m n : Nat, N ≤ m → N ≤ n → -ε < f m - f n ∧ f m - f n < ε",
		},
		{
			name: "an_lipschitz_uniform_cont",
			stmt: "let absR (q : Rat) : Rat := if q < 0 then -q else q; ∀ (f : Rat → Rat) (K : Rat), 0 ≤ K → (∀ x y : Rat, absR (f x - f y) ≤ K * absR (x - y)) → ∀ ε : Rat, 0 < ε → ∃ δ : Rat, 0 < δ ∧ ∀ x y : Rat, absR (x - y) < δ → absR (f x - f y) < ε",
		},
		{
			name: "an_poly_cont_quadratic",
			stmt: "∀ (x0 ε : Rat), 0 < ε → ∃ δ : Rat, 0 < δ ∧ ∀ x : Rat, -δ < x - x0 ∧ x - x0 < δ → -ε < (x ^ 2 + 2 * x) - (x0 ^ 2 + 2 * x0) ∧ (x ^ 2 + 2 * x) - (x0 ^ 2 + 2 * x0) < ε",
		},
		{
			name: "an_poly_cont_cubic",
			stmt: "∀ (x0 ε : Rat), 0 < ε → ∃ δ : Rat, 0 < δ ∧ ∀ x : Rat, -δ < x - x0 ∧ x - x0 < δ → -ε < x ^ 3 - x0 ^ 3 ∧ x ^ 3 - x0 ^ 3 < ε",
		},
		{
			name: "an_banach_fixed_point_unique",
			stmt: "let absR (q : Rat) : Rat := if q < 0 then -q else q; ∀ (f : Rat → Rat) (q x y : Rat), 0 ≤ q → q < 1 → (∀ u v : Rat, absR (f u - f v) ≤ q * absR (u - v)) → f x = x → f y = y → x = y",
		},
		{
			name: "an_lipschitz_rat_abs_bracket",
			stmt: "∀ (f : Rat → Rat) (K : Rat), 0 ≤ K → (∀ x y : Rat, Rat.abs (f x - f y) ≤ K * Rat.abs (x - y)) → ∀ ε : Rat, 0 < ε → ∃ δ : Rat, 0 < δ ∧ ∀ x y : Rat, -δ < x - y ∧ x - y < δ → -ε < f x - f y ∧ f x - f y < ε",
		},
		{
			name: "an_banach_rat_abs",
			stmt: "∀ (f : Rat → Rat) (q x y : Rat), 0 ≤ q → q < 1 → (∀ u v : Rat, Rat.abs (f u - f v) ≤ q * Rat.abs (u - v)) → f x = x → f y = y → x = y",
		},
		{
			name: "an_lim_harmonic_rat_abs",
			stmt: "∀ ε : Rat, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → Rat.abs (1 / ((n : Rat) + 1) - 0) < ε",
		},

		// ====================================================================
		// Frontier 2: Exact ε-δ Algebraic Derivatives & Convexity over Rat
		// ====================================================================
		{
			name: "an_deriv_affine",
			stmt: "∀ (a b x ε : Rat), 0 < ε → ∃ δ : Rat, 0 < δ ∧ ∀ h : Rat, h ≠ 0 → -δ < h ∧ h < δ → -ε < ((a * (x + h) + b) - (a * x + b)) / h - a ∧ ((a * (x + h) + b) - (a * x + b)) / h - a < ε",
		},
		{
			name: "an_deriv_quadratic",
			stmt: "∀ (x ε : Rat), 0 < ε → ∃ δ : Rat, 0 < δ ∧ ∀ h : Rat, h ≠ 0 → -δ < h ∧ h < δ → -ε < ((x + h) ^ 2 - x ^ 2) / h - 2 * x ∧ ((x + h) ^ 2 - x ^ 2) / h - 2 * x < ε",
		},
		{
			name: "an_deriv_cubic",
			stmt: "∀ (x ε : Rat), 0 < ε → ∃ δ : Rat, 0 < δ ∧ ∀ h : Rat, h ≠ 0 → -δ < h ∧ h < δ → -ε < ((x + h) ^ 3 - x ^ 3) / h - 3 * x ^ 2 ∧ ((x + h) ^ 3 - x ^ 3) / h - 3 * x ^ 2 < ε",
		},
		{
			name: "an_deriv_quartic_poly",
			stmt: "∀ (x ε : Rat), 0 < ε → ∃ δ : Rat, 0 < δ ∧ ∀ h : Rat, h ≠ 0 → -δ < h ∧ h < δ → -ε < (((x + h) ^ 4 - 2 * (x + h)) - (x ^ 4 - 2 * x)) / h - (4 * x ^ 3 - 2) ∧ (((x + h) ^ 4 - 2 * (x + h)) - (x ^ 4 - 2 * x)) / h - (4 * x ^ 3 - 2) < ε",
		},
		{
			name: "an_deriv_linearity",
			stmt: "∀ (f g : Rat → Rat) (x c L1 L2 : Rat), (∀ ε : Rat, 0 < ε → ∃ δ : Rat, 0 < δ ∧ ∀ h : Rat, h ≠ 0 → -δ < h ∧ h < δ → -ε < (f (x + h) - f x) / h - L1 ∧ (f (x + h) - f x) / h - L1 < ε) → (∀ ε : Rat, 0 < ε → ∃ δ : Rat, 0 < δ ∧ ∀ h : Rat, h ≠ 0 → -δ < h ∧ h < δ → -ε < (g (x + h) - g x) / h - L2 ∧ (g (x + h) - g x) / h - L2 < ε) → ∀ ε : Rat, 0 < ε → ∃ δ : Rat, 0 < δ ∧ ∀ h : Rat, h ≠ 0 → -δ < h ∧ h < δ → -ε < ((c * f (x + h) + g (x + h)) - (c * f x + g x)) / h - (c * L1 + L2) ∧ ((c * f (x + h) + g (x + h)) - (c * f x + g x)) / h - (c * L1 + L2) < ε",
		},
		{
			name: "an_convex_strict_midpoint_quad",
			stmt: "∀ (x y : Rat), x ≠ y → ((x + y) / 2) ^ 2 < (x ^ 2 + y ^ 2) / 2",
		},
		{
			name: "an_convex_strict_midpoint_quartic",
			stmt: "∀ (x y : Rat), x ≠ y → ((x + y) / 2) ^ 4 < (x ^ 4 + y ^ 4) / 2",
		},
		{
			name: "an_convex_t_quadratic",
			stmt: "∀ (x y t : Rat), 0 ≤ t → t ≤ 1 → (t * x + (1 - t) * y) ^ 2 ≤ t * x ^ 2 + (1 - t) * y ^ 2",
		},

		// ====================================================================
		// Frontier 3: Exact Complex Q(i) & Gaussian Z[i] Algebra
		// ====================================================================
		{
			name: "an_complex_brahmagupta_int",
			stmt: "∀ (a b c d : Int), (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) = (a * c - b * d) ^ 2 + (a * d + b * c) ^ 2",
		},
		{
			name: "an_complex_brahmagupta_rat",
			stmt: "∀ (a b c d : Rat), (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) = (a * c - b * d) ^ 2 + (a * d + b * c) ^ 2",
		},
		{
			name: "an_complex_conj_hom_tuple",
			stmt: "∀ (a b c d : Rat), (a * c - b * d, -(a * d + b * c)) = (a * c - (-b) * (-d), a * (-d) + (-b) * c)",
		},
		{
			name: "an_complex_polarization",
			stmt: "∀ (a b c d : Rat), ((a + c) ^ 2 + (b + d) ^ 2) + ((a - c) ^ 2 + (b - d) ^ 2) = 2 * ((a ^ 2 + b ^ 2) + (c ^ 2 + d ^ 2))",
		},
		{
			name: "an_complex_cauchy_schwarz",
			stmt: "∀ (a b c d : Rat), (a * c + b * d) ^ 2 ≤ (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2)",
		},
		{
			name: "an_complex_reciprocal_or",
			stmt: "∀ (a b : Rat), a ≠ 0 ∨ b ≠ 0 → a * (a / (a ^ 2 + b ^ 2)) - b * (-b / (a ^ 2 + b ^ 2)) = 1 ∧ a * (-b / (a ^ 2 + b ^ 2)) + b * (a / (a ^ 2 + b ^ 2)) = 0",
		},
		{
			name: "an_complex_struct_norm_mul",
			stmt: "structure ComplexQ where\n  re : Rat\n  im : Rat\n\nlet cmul (z w : ComplexQ) : ComplexQ := ⟨z.re * w.re - z.im * w.im, z.re * w.im + z.im * w.re⟩; let cnorm (z : ComplexQ) : Rat := z.re ^ 2 + z.im ^ 2; ∀ (z w : ComplexQ), cnorm (cmul z w) = cnorm z * cnorm w",
		},

		// ====================================================================
		// Frontier 4: Exact BitVec w Hardware & Modular Bitwise Algebra
		// ====================================================================
		{
			name: "an_bv_xor_involution_poly",
			stmt: "∀ (w : Nat) (x y : BitVec w), x ^^^ y ^^^ y = x",
		},
		{
			name: "an_bv_demorgan_and_poly",
			stmt: "∀ (w : Nat) (x y : BitVec w), ~~~(x &&& y) = ~~~x ||| ~~~y",
		},
		{
			name: "an_bv_demorgan_or_64",
			stmt: "∀ (x y : BitVec 64), ~~~(x ||| y) = ~~~x &&& ~~~y",
		},
		{
			name: "an_bv_double_not_poly",
			stmt: "∀ (w : Nat) (x : BitVec w), ~~~(~~~x) = x",
		},
		{
			name: "an_bv_mask_idempotent_32",
			stmt: "∀ (x m : BitVec 32), (x &&& m) &&& m = x &&& m",
		},
		{
			name: "an_bv_shift_add_poly",
			stmt: "∀ (w : Nat) (x : BitVec w) (a b : Nat), (x <<< a) <<< b = x <<< (a + b)",
		},
		{
			name: "an_bv_twos_comp_neg_poly",
			stmt: "∀ (w : Nat) (x : BitVec w), -x = ~~~x + 1#w",
		},
		{
			name: "an_bv_add_not_neg_one_poly",
			stmt: "∀ (w : Nat) (x : BitVec w), x + (~~~x) = -1#w",
		},
		{
			name: "an_bv_adder_xor_and_poly",
			stmt: "∀ (w : Nat) (x y : BitVec w), x + y = (x ^^^ y) + ((x &&& y) <<< 1)",
		},
		{
			name: "an_bv_adder_or_and_16",
			stmt: "∀ (x y : BitVec 16), x + y = (x ||| y) + (x &&& y)",
		},
		{
			name: "an_bv_xor_swap_32",
			stmt: "∀ (x y : BitVec 32), (let x1 := x ^^^ y; let y1 := x1 ^^^ y; let x2 := x1 ^^^ y1; x2 = y ∧ y1 = x)",
		},
		{
			name: "an_bv_ring_distrib_8",
			stmt: "∀ (x y z : BitVec 8), x * (y + z) = x * y + x * z",
		},

		// ====================================================================
		// Binder-Hygiene Stress Tests (colliding user variable names)
		// ====================================================================
		{
			name: "an_hygiene_bv_colliding_i_hi",
			stmt: "∀ (w : Nat) (i hi : BitVec w), i ^^^ hi ^^^ hi = i",
		},
		{
			name: "an_hygiene_deriv_colliding_names",
			stmt: "∀ (anDelta hdiff : Rat), 0 < hdiff → ∃ d : Rat, 0 < d ∧ ∀ h : Rat, h ≠ 0 → -d < h ∧ h < d → -hdiff < ((anDelta + h) ^ 2 - anDelta ^ 2) / h - 2 * anDelta ∧ ((anDelta + h) ^ 2 - anDelta ^ 2) / h - 2 * anDelta < hdiff",
		},
	}

	if len(cases) < 30 {
		t.Fatalf("expected 30+ live proved theorems, got %d", len(cases))
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			proofBody, ok := SynthesizeAnalysisProof(tc.stmt)
			if !ok {
				t.Fatalf("expected SynthesizeAnalysisProof to prove %s\nstmt: %s", tc.name, tc.stmt)
			}
			anTestVerifyLiveLean(t, leanBin, tc.name, tc.stmt, proofBody)
		})
	}
}

func TestAnalysisSynthRejectsFalseAndUnsafeClaims(t *testing.T) {
	rejects := []struct {
		name string
		stmt string
	}{
		// Frontier 1 false limits & contractions
		{
			name: "false_harmonic_to_one",
			stmt: "∀ ε : Rat, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → -ε < 1 / ((n : Rat) + 1) - 1 ∧ 1 / ((n : Rat) + 1) - 1 < ε",
		},
		{
			name: "false_divergent_linear_seq",
			stmt: "∀ ε : Rat, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → -ε < ((n : Rat) + 1) ∧ ((n : Rat) + 1) < ε",
		},
		{
			name: "false_wrong_affine_ratio_limit",
			stmt: "∀ ε : Rat, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → -ε < (2 * (n : Rat) + 3) / (5 * (n : Rat) + 1) - 3 / 5 ∧ (2 * (n : Rat) + 3) / (5 * (n : Rat) + 1) - 3 / 5 < ε",
		},
		{
			name: "false_sum_limit_wrong_rhs",
			stmt: "∀ (f g : Nat → Rat) (L1 L2 : Rat), (∀ ε : Rat, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → -ε < f n - L1 ∧ f n - L1 < ε) → (∀ ε : Rat, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → -ε < g n - L2 ∧ g n - L2 < ε) → ∀ ε : Rat, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → -ε < (f n + g n) - (L1 - L2) ∧ (f n + g n) - (L1 - L2) < ε",
		},
		{
			name: "false_banach_non_strict_q_le_1",
			stmt: "let absR (q : Rat) : Rat := if q < 0 then -q else q; ∀ (f : Rat → Rat) (q x y : Rat), 0 ≤ q → q ≤ 1 → (∀ u v : Rat, absR (f u - f v) ≤ q * absR (u - v)) → f x = x → f y = y → x = y",
		},
		{
			name: "false_lipschitz_negative_K_missing_hyp",
			stmt: "let absR (q : Rat) : Rat := if q < 0 then -q else q; ∀ (f : Rat → Rat) (K : Rat), (∀ x y : Rat, absR (f x - f y) ≤ K * absR (x - y)) → ∀ ε : Rat, 0 < ε → ∃ δ : Rat, 0 < δ ∧ ∀ x y : Rat, absR (x - y) < δ → absR (f x - f y) < ε",
		},

		// Frontier 2 false derivatives & concavity
		{
			name: "false_deriv_x2_wrong_slope",
			stmt: "∀ (x ε : Rat), 0 < ε → ∃ δ : Rat, 0 < δ ∧ ∀ h : Rat, h ≠ 0 → -δ < h ∧ h < δ → -ε < ((x + h) ^ 2 - x ^ 2) / h - x ∧ ((x + h) ^ 2 - x ^ 2) / h - x < ε",
		},
		{
			name: "false_deriv_x3_wrong_slope",
			stmt: "∀ (x ε : Rat), 0 < ε → ∃ δ : Rat, 0 < δ ∧ ∀ h : Rat, h ≠ 0 → -δ < h ∧ h < δ → -ε < ((x + h) ^ 3 - x ^ 3) / h - 2 * x ^ 2 ∧ ((x + h) ^ 3 - x ^ 3) / h - 2 * x ^ 2 < ε",
		},
		{
			name: "false_strict_convex_without_ne",
			stmt: "∀ (x y : Rat), ((x + y) / 2) ^ 2 < (x ^ 2 + y ^ 2) / 2",
		},
		{
			name: "false_concave_neg_x2",
			stmt: "∀ (x y : Rat), x ≠ y → -(((x + y) / 2) ^ 2) < -(x ^ 2 + y ^ 2) / 2",
		},

		// Frontier 3 false complex claims
		{
			name: "false_brahmagupta_wrong_sign",
			stmt: "∀ (a b c d : Int), (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) = (a * c + b * d) ^ 2 + (a * d + b * c) ^ 2",
		},
		{
			name: "false_complex_recip_missing_nonzero",
			stmt: "∀ (a b : Rat), a * (a / (a ^ 2 + b ^ 2)) - b * (-b / (a ^ 2 + b ^ 2)) = 1",
		},

		// Frontier 4 false / overflow BitVec claims
		{
			name: "false_bv_overflow_lt_add_one",
			stmt: "∀ (x : BitVec 8), x < x + 1#8",
		},
		{
			name: "false_bv_xor_eq_add",
			stmt: "∀ (w : Nat) (x y : BitVec w), x ^^^ y = x + y",
		},
		{
			name: "false_bv_add_eq_or",
			stmt: "∀ (x y : BitVec 32), x + y = x ||| y",
		},
		{
			name: "false_bv_shift_roundtrip",
			stmt: "∀ (x : BitVec 16), (x <<< 1) >>> 1 = x",
		},
		{
			name: "false_bv_sub_comm",
			stmt: "∀ (w : Nat) (x y : BitVec w), x - y = y - x",
		},
	}

	if len(rejects) < 15 {
		t.Fatalf("expected 15+ false/unsafe rejections, got %d", len(rejects))
	}

	for _, tc := range rejects {
		t.Run(tc.name, func(t *testing.T) {
			if body, ok := SynthesizeAnalysisProof(tc.stmt); ok {
				t.Fatalf("MUST reject false/unsafe claim %s, but synthesized:\n%s", tc.name, body)
			}
		})
	}
}
