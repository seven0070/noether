package vade

import (
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"
)

func acxRequireLean(t *testing.T) string {
	t.Helper()
	if testing.Short() || os.Getenv("NOETHER_FAST_TESTS") == "1" {
		t.Skip("skipping live Lean 4 test in short/fast mode")
	}
	leanBin, err := exec.LookPath("lean")
	if err != nil {
		if home, herr := os.UserHomeDir(); herr == nil {
			cand := filepath.Join(home, ".elan", "bin", "lean")
			if st, serr := os.Stat(cand); serr == nil && !st.IsDir() {
				return cand
			}
		}
		t.Skip("lean binary not installed")
	}
	return leanBin
}

func TestAnalysisAndBitVecCounterexampleLiveLeanRefutations(t *testing.T) {
	leanBin := acxRequireLean(t)
	tmpDir := t.TempDir()

	cases := []struct {
		name string
		stmt string
	}{
		// --- Domain 1: Analysis (epsilon-N limits, continuity, derivatives, contractions) ---
		{
			name: "seq_diverging_n_to_0",
			stmt: "∀ ε : Rat, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → -ε < (n : Rat) - 0 ∧ (n : Rat) - 0 < ε",
		},
		{
			name: "seq_oscillating_neg1_pow_to_0",
			stmt: "∀ ε : Rat, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → -ε < (-1 : Rat) ^ n - 0 ∧ (-1 : Rat) ^ n - 0 < ε",
		},
		{
			name: "seq_oscillating_neg1_pow_to_1",
			stmt: "∀ ε : Rat, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → -ε < (-1 : Rat) ^ n - 1 ∧ (-1 : Rat) ^ n - 1 < ε",
		},
		{
			name: "seq_wrong_limit_inv_n_plus_1",
			stmt: "∀ ε : Rat, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → -ε < 1 / ((n : Rat) + 1) - 1 ∧ 1 / ((n : Rat) + 1) - 1 < ε",
		},
		{
			name: "seq_wrong_limit_rational_ratio",
			stmt: "∀ ε : Rat, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → -ε < (2 * (n : Rat) + 1) / ((n : Rat) + 1) - 1 ∧ (2 * (n : Rat) + 1) / ((n : Rat) + 1) - 1 < ε",
		},
		{
			name: "non_uniform_cont_x_sq",
			stmt: "∀ ε : Rat, 0 < ε → ∃ δ : Rat, 0 < δ ∧ ∀ x y : Rat, -δ < x - y ∧ x - y < δ → -ε < x ^ 2 - y ^ 2 ∧ x ^ 2 - y ^ 2 < ε",
		},
		{
			name: "deriv_wrong_coeff_x_sq",
			stmt: "∀ x : Rat, ∀ ε : Rat, 0 < ε → ∃ δ : Rat, 0 < δ ∧ ∀ h : Rat, h ≠ 0 → -δ < h ∧ h < δ → -ε < ((x + h) ^ 2 - x ^ 2) / h - (2 * x + 1) ∧ ((x + h) ^ 2 - x ^ 2) / h - (2 * x + 1) < ε",
		},
		{
			name: "contraction_q1_non_unique",
			stmt: "let absR := fun (u : Rat) => if 0 ≤ u then u else -u; ∀ (f : Rat → Rat), (∀ x y : Rat, absR (f x - f y) ≤ 1 * absR (x - y)) → ∀ x y : Rat, f x = x → f y = y → x = y",
		},
		{
			name: "seq_missing_eps_pos_guard",
			stmt: "∀ ε : Rat, ∃ N : Nat, ∀ n : Nat, N ≤ n → -ε < 1 / ((n : Rat) + 1) ∧ 1 / ((n : Rat) + 1) < ε",
		},

		// --- Domain 2: Complex / Gaussian Q(i) & Z[i] Traps ---
		{
			name: "gaussian_false_norm_additivity_int",
			stmt: "∀ a b c d : Int, (a + c) ^ 2 + (b + d) ^ 2 = (a ^ 2 + b ^ 2) + (c ^ 2 + d ^ 2)",
		},
		{
			name: "complex_false_norm_additivity_rat",
			stmt: "∀ a b c d : Rat, (a + c) ^ 2 + (b + d) ^ 2 = (a ^ 2 + b ^ 2) + (c ^ 2 + d ^ 2)",
		},
		{
			name: "complex_pair_false_norm_additivity",
			stmt: "∀ z w : Rat × Rat, (z.1 + w.1) ^ 2 + (z.2 + w.2) ^ 2 = (z.1 ^ 2 + z.2 ^ 2) + (w.1 ^ 2 + w.2 ^ 2)",
		},
		{
			name: "complex_unguarded_inv_div_zero",
			stmt: "∀ a b : Rat, a * (a / (a ^ 2 + b ^ 2)) - b * (-b / (a ^ 2 + b ^ 2)) = 1",
		},
		{
			name: "complex_false_conj_product",
			stmt: "∀ a b c d : Rat, (a * c - b * d, -(a * d + b * c)) = (a * c + b * d, a * d - b * c)",
		},
		{
			name: "gaussian_false_norm_sum_le",
			stmt: "∀ a b c d : Int, (a + c) ^ 2 + (b + d) ^ 2 ≤ (a ^ 2 + b ^ 2) + (c ^ 2 + d ^ 2)",
		},

		// --- Domain 3: BitVec w Hardware & Modular Bitwise Traps ---
		{
			name: "bv8_unsigned_overflow_add1",
			stmt: "∀ x : BitVec 8, x < x + BitVec.ofNat 8 1",
		},
		{
			name: "bv16_unsigned_overflow_add",
			stmt: "∀ x y : BitVec 16, x ≤ x + y",
		},
		{
			name: "bv16_xor_eq_add",
			stmt: "∀ x y : BitVec 16, x ^^^ y = x + y",
		},
		{
			name: "bv32_or_eq_add",
			stmt: "∀ x y : BitVec 32, x ||| y = x + y",
		},
		{
			name: "bv_poly_xor_eq_add",
			stmt: "∀ (w : Nat) (x y : BitVec w), x ^^^ y = x + y",
		},
		{
			name: "bv_poly_impl_or_eq_add",
			stmt: "∀ {w : Nat} (x y : BitVec w), x ||| y = x + y",
		},
		{
			name: "bv8_shift_roundtrip_false",
			stmt: "∀ x : BitVec 8, (x <<< 1) >>> 1 = x",
		},
		{
			name: "bv8_signed_vs_unsigned_lt",
			stmt: "∀ x y : BitVec 8, x.ult y = x.slt y",
		},
		{
			name: "bv_poly_non_distributive_add_and",
			stmt: "∀ (w : Nat) (x y z : BitVec w), (x + y) &&& z = (x &&& z) + (y &&& z)",
		},
	}

	if len(cases) < 20 {
		t.Fatalf("expected at least 20 live Lean-verified traps, got %d", len(cases))
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			cex := HuntAnalysisAndBitVecCounterexample(tc.stmt)
			if !cex.Found {
				t.Fatalf("expected counterexample for %s, got %+v", tc.name, cex)
			}
			_, axLine, err := VerifyCounterexampleInLean(leanBin, tmpDir, tc.name, tc.stmt, cex)
			if err != nil {
				t.Fatalf("Lean 4 failed to verify counterexample (%s): %v", cex.Summary, err)
			}
			if strings.Contains(axLine, "sorryAx") || strings.Contains(axLine, "ofReduceBool") || strings.Contains(axLine, "trustCompiler") {
				t.Fatalf("unsafe axiom in %s: %s", tc.name, axLine)
			}
		})
	}
}

func TestAnalysisAndBitVecCounterexampleNeverRefutesTrue(t *testing.T) {
	trues := []struct {
		name string
		stmt string
	}{
		// --- True Analysis Theorems ---
		{
			name: "true_limit_inv_n_plus_1",
			stmt: "∀ ε : Rat, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → -ε < 1 / ((n : Rat) + 1) - 0 ∧ 1 / ((n : Rat) + 1) - 0 < ε",
		},
		{
			name: "true_limit_3_over_2n_plus_1",
			stmt: "∀ ε : Rat, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → -ε < 3 / (2 * (n : Rat) + 1) - 0 ∧ 3 / (2 * (n : Rat) + 1) - 0 < ε",
		},
		{
			name: "true_limit_2n_plus_1_over_n_plus_1",
			stmt: "∀ ε : Rat, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → -ε < (2 * (n : Rat) + 1) / ((n : Rat) + 1) - 2 ∧ (2 * (n : Rat) + 1) / ((n : Rat) + 1) - 2 < ε",
		},
		{
			name: "true_limit_const_5",
			stmt: "∀ ε : Rat, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → -ε < (5 : Rat) - 5 ∧ (5 : Rat) - 5 < ε",
		},
		{
			name: "true_uniform_cont_linear",
			stmt: "∀ ε : Rat, 0 < ε → ∃ δ : Rat, 0 < δ ∧ ∀ x y : Rat, -δ < x - y ∧ x - y < δ → -ε < (2 * x + 3) - (2 * y + 3) ∧ (2 * x + 3) - (2 * y + 3) < ε",
		},
		{
			name: "true_deriv_linear_3x_plus_5",
			stmt: "∀ x : Rat, ∀ ε : Rat, 0 < ε → ∃ δ : Rat, 0 < δ ∧ ∀ h : Rat, h ≠ 0 → -δ < h ∧ h < δ → -ε < ((3 * (x + h) + 5) - (3 * x + 5)) / h - 3 ∧ ((3 * (x + h) + 5) - (3 * x + 5)) / h - 3 < ε",
		},
		{
			name: "true_deriv_x_sq",
			stmt: "∀ x : Rat, ∀ ε : Rat, 0 < ε → ∃ δ : Rat, 0 < δ ∧ ∀ h : Rat, h ≠ 0 → -δ < h ∧ h < δ → -ε < ((x + h) ^ 2 - x ^ 2) / h - 2 * x ∧ ((x + h) ^ 2 - x ^ 2) / h - 2 * x < ε",
		},
		{
			name: "true_contraction_half_unique",
			stmt: "let absR := fun (u : Rat) => if 0 ≤ u then u else -u; ∀ (f : Rat → Rat), (∀ x y : Rat, absR (f x - f y) ≤ (1 / 2) * absR (x - y)) → ∀ x y : Rat, f x = x → f y = y → x = y",
		},

		// --- True Complex / Gaussian Laws ---
		{
			name: "true_brahmagupta_fibonacci_int",
			stmt: "∀ a b c d : Int, (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) = (a * c - b * d) ^ 2 + (a * d + b * c) ^ 2",
		},
		{
			name: "true_brahmagupta_fibonacci_rat",
			stmt: "∀ a b c d : Rat, (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) = (a * c - b * d) ^ 2 + (a * d + b * c) ^ 2",
		},
		{
			name: "true_complex_conj_product",
			stmt: "∀ a b c d : Rat, (a * c - b * d, -(a * d + b * c)) = (a * c - (-b) * (-d), a * (-d) + (-b) * c)",
		},
		{
			name: "true_complex_polarization",
			stmt: "∀ a b c d : Rat, ((a + c) ^ 2 + (b + d) ^ 2) + ((a - c) ^ 2 + (b - d) ^ 2) = 2 * ((a ^ 2 + b ^ 2) + (c ^ 2 + d ^ 2))",
		},
		{
			name: "true_complex_cauchy_schwarz",
			stmt: "∀ a b c d : Rat, (a * c + b * d) ^ 2 ≤ (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2)",
		},
		{
			name: "true_complex_guarded_inv",
			stmt: "∀ a b : Rat, a ^ 2 + b ^ 2 ≠ 0 → a * (a / (a ^ 2 + b ^ 2)) - b * (-b / (a ^ 2 + b ^ 2)) = 1",
		},

		// --- True BitVec Laws ---
		{
			name: "true_bv_xor_involution",
			stmt: "∀ (w : Nat) (x y : BitVec w), (x ^^^ y) ^^^ y = x",
		},
		{
			name: "true_bv_demorgan_and",
			stmt: "∀ (w : Nat) (x y : BitVec w), ~~~(x &&& y) = ~~~x ||| ~~~y",
		},
		{
			name: "true_bv_twos_complement",
			stmt: "∀ (w : Nat) (x : BitVec w), -x = ~~~x + 1#w",
		},
		{
			name: "true_bv_add_or_and",
			stmt: "∀ (w : Nat) (x y : BitVec w), x + y = (x ||| y) + (x &&& y)",
		},
		{
			name: "true_bv_mask_idempotent",
			stmt: "∀ (w : Nat) (x m : BitVec w), (x &&& m) &&& m = x &&& m",
		},

		// --- Non-analysis / non-BitVec statement ---
		{
			name: "true_nat_add_zero",
			stmt: "∀ n : Nat, n + 0 = n",
		},
	}

	if len(trues) < 15 {
		t.Fatalf("expected at least 15 true theorems, got %d", len(trues))
	}

	for _, tc := range trues {
		t.Run(tc.name, func(t *testing.T) {
			cex := HuntAnalysisAndBitVecCounterexample(tc.stmt)
			if cex.Found {
				t.Fatalf("falsely reported counterexample for true theorem %s: %+v", tc.name, cex)
			}
		})
	}
}
