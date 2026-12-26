package vade

import (
	"strings"
	"testing"
	"time"
)

func TestCounterexampleStair37AllClassesAndLeanVerification(t *testing.T) {
	leanBin := findLeanBinary(t)

	// 11 classes whose statements pass current ValidateLeanStatement (verified end-to-end in Lean 4).
	liveTraps := []struct {
		name string
		stmt string
	}{
		{
			name: "s37_qho_bool_endomorphism_involution",
			stmt: "∀ (f : Bool → Bool) (b : Bool), f (f b) = b",
		},
		{
			name: "s37_qho_bool_endomorphism_const_id",
			stmt: "∀ (f : Bool → Bool) (b : Bool), f b = b",
		},
		{
			name: "s37_qho_knaster_tarski_missing_monotone",
			stmt: "∀ (f : Nat → Nat) (B : Nat), B ≥ 1 → (∀ (x : Nat), x ≤ B → f x ≤ B) → ∃ (z : Nat), z ≤ B ∧ f z = z",
		},
		{
			name: "s37_qho_discrete_ivt_exact_zero_jump",
			stmt: "∀ (g : Nat → Int) (N : Nat), g 0 < 0 → 0 < g (N + 1) → ∃ (k : Nat), k ≤ N + 1 ∧ g k = 0",
		},
		{
			name: "s37_qho_skolem_bounded_shift_escape",
			stmt: "∀ (R : Nat → Nat → Prop), (∀ (x : Nat), ∃ (y : Nat), R x y) → ∃ (s : Nat), ∀ (x : Nat), R x (x + s) ∨ R x s",
		},
		{
			name: "s37_nt_carmichael561_multi_base_primality",
			stmt: "∀ (m : Nat), m > 1 → m % 2 = 1 → ((2 ^ 80) ^ 7) % m = 1 → ((5 ^ 80) ^ 7) % m = 1 → ((7 ^ 80) ^ 7) % m = 1 → ∀ (d : Nat), d ∣ m → (d = 1 ∨ d = m)",
		},
		{
			name: "s37_nt_carmichael1105_multi_base_primality",
			stmt: "∀ (m : Nat), m > 1 → m % 2 = 1 → (2 ^ 1104) % m = 1 → (3 ^ 1104) % m = 1 → ∀ (d : Nat), d ∣ m → (d = 1 ∨ d = m)",
		},
		{
			name: "s37_comb_turan_k4free_order6_cap11",
			stmt: "∀ (e12 e13 e14 e15 e16 e23 e24 e25 e26 e34 e35 e36 e45 e46 e56 : Nat),\n  e12 ≤ 1 → e13 ≤ 1 → e14 ≤ 1 → e15 ≤ 1 → e16 ≤ 1 →\n  e23 ≤ 1 → e24 ≤ 1 → e25 ≤ 1 → e26 ≤ 1 → e34 ≤ 1 →\n  e35 ≤ 1 → e36 ≤ 1 → e45 ≤ 1 → e46 ≤ 1 → e56 ≤ 1 →\n  e12 + e13 + e14 + e23 + e24 + e34 ≤ 5 →\n  e12 + e13 + e15 + e23 + e25 + e35 ≤ 5 →\n  e12 + e13 + e16 + e23 + e26 + e36 ≤ 5 →\n  e12 + e14 + e15 + e24 + e25 + e45 ≤ 5 →\n  e12 + e14 + e16 + e24 + e26 + e46 ≤ 5 →\n  e12 + e15 + e16 + e25 + e26 + e56 ≤ 5 →\n  e13 + e14 + e15 + e34 + e35 + e45 ≤ 5 →\n  e13 + e14 + e16 + e34 + e36 + e46 ≤ 5 →\n  e13 + e15 + e16 + e35 + e36 + e56 ≤ 5 →\n  e14 + e15 + e16 + e45 + e46 + e56 ≤ 5 →\n  e23 + e24 + e25 + e34 + e35 + e45 ≤ 5 →\n  e23 + e24 + e26 + e34 + e36 + e46 ≤ 5 →\n  e23 + e25 + e26 + e35 + e36 + e56 ≤ 5 →\n  e24 + e25 + e26 + e45 + e46 + e56 ≤ 5 →\n  e34 + e35 + e36 + e45 + e46 + e56 ≤ 5 →\n  e12 + e13 + e14 + e15 + e16 + e23 + e24 + e25 + e26 + e34 + e35 + e36 + e45 + e46 + e56 ≤ 11",
		},
		{
			name: "s37_comb_turan_k3free_order4_cap3",
			stmt: "∀ (x1 x2 x3 x4 x5 x6 : Nat), x1 ≤ 1 → x2 ≤ 1 → x3 ≤ 1 → x4 ≤ 1 → x5 ≤ 1 → x6 ≤ 1 → x1 + x2 + x4 ≤ 2 → x1 + x3 + x5 ≤ 2 → x2 + x3 + x6 ≤ 2 → x4 + x5 + x6 ≤ 2 → x1 + x2 + x3 + x4 + x5 + x6 ≤ 3",
		},
		{
			name: "s37_comp_aurifeuillean_n1_prime_unit",
			stmt: "∀ (n : Nat), n ≥ 1 → ∃ (a b : Nat), a > 1 ∧ b > 1 ∧ n ^ 4 + n ^ 2 + 1 = a * b",
		},
		{
			name: "s37_alg_group_exponent3_h3",
			stmt: "∀ (G : Type) (mul : G → G → G) (e : G) (inv : G → G), (∀ a b c : G, mul (mul a b) c = mul a (mul b c)) → (∀ a : G, mul e a = a ∧ mul a e = a) → (∀ a : G, mul (inv a) a = e ∧ mul a (inv a) = e) → (∀ g : G, mul g (mul g g) = e) → ∀ (a b : G), mul a b = mul b a",
		},
		{
			name: "s37_mat2_zero_product_domain",
			stmt: "∀ (a11 a12 a21 a22 b11 b12 b21 b22 : Int),\n  a11 * b11 + a12 * b21 = 0 →\n  a11 * b12 + a12 * b22 = 0 →\n  a21 * b11 + a22 * b21 = 0 →\n  a21 * b12 + a22 * b22 = 0 →\n  ((a11 = 0 ∧ a12 = 0 ∧ a21 = 0 ∧ a22 = 0) ∨ (b11 = 0 ∧ b12 = 0 ∧ b21 = 0 ∧ b22 = 0))",
		},
		{
			name: "s37_list_foldl_neg_foldr_sub",
			stmt: "∀ (xs : List Int), xs.foldl (fun a b => a - b) 0 = - (xs.foldr (fun a b => a - b) 0)",
		},
		{
			name: "s37_list_zip_map_fst_truncation",
			stmt: "∀ (α β : Type) (xs : List α) (ys : List β), (List.zip xs ys).map Prod.fst = xs",
		},
		{
			name: "s37_list_zip_map_snd_truncation",
			stmt: "∀ (α β : Type) (xs : List α) (ys : List β), (xs.zip ys).map Prod.snd = ys",
		},
	}

	for _, tc := range liveTraps {
		t.Run(tc.name, func(t *testing.T) {
			start := time.Now()
			cex := HuntCounterexample(tc.stmt)
			elapsed := time.Since(start)
			if elapsed > 2*time.Second {
				t.Fatalf("HuntCounterexample(%q) took too long: %v", tc.name, elapsed)
			}
			if !cex.Found {
				t.Fatalf("HuntCounterexample(%q) failed to find counterexample: %+v", tc.name, cex)
			}
			_, axLine, err := VerifyCounterexampleInLean(leanBin, t.TempDir(), tc.name, tc.stmt, cex)
			if err != nil {
				t.Fatalf("VerifyCounterexampleInLean(%q) failed: %v\nsummary=%s\ntactics=%v", tc.name, err, cex.Summary, cex.CustomTactics)
			}
			if strings.Contains(axLine, "sorryAx") || strings.Contains(axLine, "ofReduceBool") || strings.Contains(axLine, "trustCompiler") {
				t.Fatalf("disallowed axiom in refutation %q: %s", tc.name, axLine)
			}
			t.Logf("REFUTED %s in %v (%s) | %s", tc.name, elapsed.Round(time.Millisecond), cex.Summary, axLine)
		})
	}
}

func TestCounterexampleStair37LocalLetMatrixTraps(t *testing.T) {
	leanBin := findLeanBinary(t)
	letTraps := []struct {
		name string
		stmt string
	}{
		{
			name: "s37_mat2_let_binomial_noncomm",
			stmt: "∀ (a11 a12 a21 a22 b11 b12 b21 b22 : Int),\n  let s11 := a11 + b11; let s12 := a12 + b12; let s21 := a21 + b21; let s22 := a22 + b22\n  (s11 * s11 + s12 * s21 = (a11 * a11 + a12 * a21) + 2 * (a11 * b11 + a12 * b21) + (b11 * b11 + b12 * b21)) ∧\n  (s21 * s12 + s22 * s22 = (a21 * a12 + a22 * a22) + 2 * (a21 * b12 + a22 * b22) + (b21 * b12 + b22 * b22))",
		},
		{
			name: "s37_mat3_let_trace_noncyclic",
			stmt: "∀ (a11 a12 a13 a21 a22 a23 a31 a32 a33 b11 b12 b13 b21 b22 b23 b31 b32 b33 c11 c12 c13 c21 c22 c23 c31 c32 c33 : Int),\n  let ab11 := a11 * b11 + a12 * b21 + a13 * b31\n  let ab12 := a11 * b12 + a12 * b22 + a13 * b32\n  let ab13 := a11 * b13 + a12 * b23 + a13 * b33\n  let ab21 := a21 * b11 + a22 * b21 + a23 * b31\n  let ab22 := a21 * b12 + a22 * b22 + a23 * b32\n  let ab23 := a21 * b13 + a22 * b23 + a23 * b33\n  let ab31 := a31 * b11 + a32 * b21 + a33 * b31\n  let ab32 := a31 * b12 + a32 * b22 + a33 * b32\n  let ab33 := a31 * b13 + a32 * b23 + a33 * b33\n  let ac11 := a11 * c11 + a12 * c21 + a13 * c31\n  let ac12 := a11 * c12 + a12 * c22 + a13 * c32\n  let ac13 := a11 * c13 + a12 * c23 + a13 * c33\n  let ac21 := a21 * c11 + a22 * c21 + a23 * c31\n  let ac22 := a21 * c12 + a22 * c22 + a23 * c32\n  let ac23 := a21 * c13 + a22 * c23 + a23 * c33\n  let ac31 := a31 * c11 + a32 * c21 + a33 * c31\n  let ac32 := a31 * c12 + a32 * c22 + a33 * c32\n  let ac33 := a31 * c13 + a32 * c23 + a33 * c33\n  (ab11 * c11 + ab12 * c21 + ab13 * c31) + (ab21 * c12 + ab22 * c22 + ab23 * c32) + (ab31 * c13 + ab32 * c23 + ab33 * c33) =\n  (ac11 * b11 + ac12 * b21 + ac13 * b31) + (ac21 * b12 + ac22 * b22 + ac23 * b32) + (ac31 * b13 + ac32 * b23 + ac33 * b33)",
		},
	}

	for _, tc := range letTraps {
		t.Run(tc.name, func(t *testing.T) {
			cex := HuntCounterexample(tc.stmt)
			if !cex.Found {
				t.Fatalf("HuntCounterexample(%q) failed to refute: %+v", tc.name, cex)
			}
			if !cex.IsSigned || len(cex.CustomTactics) == 0 {
				t.Fatalf("expected signed witness with CustomTactics for %q, got %+v", tc.name, cex)
			}
			_, axLine, err := VerifyCounterexampleInLean(leanBin, t.TempDir(), tc.name, tc.stmt, cex)
			if err != nil {
				t.Fatalf("VerifyCounterexampleInLean(%q) failed: %v\nsummary=%s", tc.name, err, cex.Summary)
			}
			if strings.Contains(axLine, "sorryAx") || strings.Contains(axLine, "ofReduceBool") || strings.Contains(axLine, "trustCompiler") {
				t.Fatalf("disallowed axiom in %q: %s", tc.name, axLine)
			}
			t.Logf("REFUTED %s (%s) | %s", tc.name, cex.Summary, axLine)
		})
	}
}

func TestCounterexampleStair37NeverFalselyRefutesTrueTheorems(t *testing.T) {
	trueCases := []string{
		// True QHO theorems
		"∀ (L R : Nat → Nat), (∀ (x y : Nat), L x ≤ y ↔ x ≤ R y) → ((∀ (a b : Nat), a ≤ b → L a ≤ L b) ∧ (∀ (x : Nat), x ≤ R (L x)))",
		"∀ (α β : Type) (s : α → β) (r : β → α), (∀ (x : α), r (s x) = x) → ((∀ (x1 x2 : α), s x1 = s x2 → x1 = x2) ∧ (∀ (a : α), ∃ (b : β), r b = a) ∧ (∀ (b : β), s (r (s (r b))) = s (r b)))",
		"∀ (a m : Int), m ≥ 2 → ∃ (q r : Int), a = m * q + r ∧ 2 * r ≤ m ∧ -m < 2 * r",
		"∀ (f : Nat → Nat) (B : Nat), (∀ (x y : Nat), x ≤ y → f x ≤ f y) → (∀ (x : Nat), x ≤ B → f x ≤ B) → ∃ (z : Nat), z ≤ B ∧ f z = z",
		"∀ (f : Bool → Bool) (b : Bool), f (f (f b)) = f b",
		"∀ (f : Nat → Bool) (n : Nat), ∃ (i j : Nat), n ≤ i ∧ i < j ∧ j ≤ n + 2 ∧ f i = f j",
		"∀ (g : Nat → Int) (N : Nat), g 0 ≤ 0 → 0 < g (N + 1) → ∃ (k : Nat), k ≤ N ∧ g k ≤ 0 ∧ 0 < g (k + 1)",
		"∀ (α : Type) (φ : α → (α → Prop)), ¬ (∀ (P : α → Prop), ∃ (a : α), ∀ (x : α), φ a x ↔ P x)",
		// True Turan K4-free order 6 bound (must terminate quickly with Found=false!)
		"∀ (e12 e13 e14 e15 e16 e23 e24 e25 e26 e34 e35 e36 e45 e46 e56 : Nat),\n  e12 ≤ 1 → e13 ≤ 1 → e14 ≤ 1 → e15 ≤ 1 → e16 ≤ 1 →\n  e23 ≤ 1 → e24 ≤ 1 → e25 ≤ 1 → e26 ≤ 1 → e34 ≤ 1 →\n  e35 ≤ 1 → e36 ≤ 1 → e45 ≤ 1 → e46 ≤ 1 → e56 ≤ 1 →\n  e12 + e13 + e14 + e23 + e24 + e34 ≤ 5 →\n  e12 + e13 + e15 + e23 + e25 + e35 ≤ 5 →\n  e12 + e13 + e16 + e23 + e26 + e36 ≤ 5 →\n  e12 + e14 + e15 + e24 + e25 + e45 ≤ 5 →\n  e12 + e14 + e16 + e24 + e26 + e46 ≤ 5 →\n  e12 + e15 + e16 + e25 + e26 + e56 ≤ 5 →\n  e13 + e14 + e15 + e34 + e35 + e45 ≤ 5 →\n  e13 + e14 + e16 + e34 + e36 + e46 ≤ 5 →\n  e13 + e15 + e16 + e35 + e36 + e56 ≤ 5 →\n  e14 + e15 + e16 + e45 + e46 + e56 ≤ 5 →\n  e23 + e24 + e25 + e34 + e35 + e45 ≤ 5 →\n  e23 + e24 + e26 + e34 + e36 + e46 ≤ 5 →\n  e23 + e25 + e26 + e35 + e36 + e56 ≤ 5 →\n  e24 + e25 + e26 + e45 + e46 + e56 ≤ 5 →\n  e34 + e35 + e36 + e45 + e46 + e56 ≤ 5 →\n  e12 + e13 + e14 + e15 + e16 + e23 + e24 + e25 + e26 + e34 + e35 + e36 + e45 + e46 + e56 ≤ 12",
		// True Aurifeuillean factorization (n >= 2)
		"∀ (n : Nat), n ≥ 2 → ∃ (a b : Nat), a > 1 ∧ b > a ∧ n ^ 4 + n ^ 2 + 1 = a * b ∧ Nat.gcd a b = 1",
		// True exponent-2 abelian group theorem
		"∀ (G : Type) (mul : G → G → G) (e : G), (∀ a b c : G, mul (mul a b) c = mul a (mul b c)) → (∀ a : G, mul e a = a ∧ mul a e = a) → (∀ g : G, mul g g = e) → ∀ (a b : G), mul a b = mul b a",
		// True List zip length and foldl/foldr theorems
		"∀ (α β : Type) (xs : List α) (ys : List β), (List.zip xs ys).length = Nat.min xs.length ys.length",
		"∀ (α : Type) (xs ys : List α), (xs ++ ys).reverse = ys.reverse ++ xs.reverse",
		"∀ (xs : List Int), xs.foldl (fun a b => a + b) 0 = xs.foldr (fun a b => a + b) 0",
		// True matrix let := identities
		"∀ (a11 a12 a21 a22 b11 b12 b21 b22 : Int),\n  let c11 := a11 * b11 + a12 * b21\n  let c12 := a11 * b12 + a12 * b22\n  let c21 := a21 * b11 + a22 * b21\n  let c22 := a21 * b12 + a22 * b22\n  c11 * c22 - c12 * c21 = (a11 * a22 - a12 * a21) * (b11 * b22 - b12 * b21)",
		"∀ (a b c d : Int),\n  let tr := a + d\n  let det := a * d - b * c\n  (a * a + b * c) - tr * a + det = 0 ∧\n  (a * b + b * d) - tr * b = 0 ∧\n  (c * a + d * c) - tr * c = 0 ∧\n  (c * b + d * d) - tr * d + det = 0",
	}

	for _, stmt := range trueCases {
		start := time.Now()
		cex := HuntCounterexample(stmt)
		if time.Since(start) > 2*time.Second {
			t.Fatalf("HuntCounterexample took >2s on true theorem %q", stmt)
		}
		if cex.Found {
			t.Fatalf("FALSE REFUTATION on true theorem %q: %+v", stmt, cex)
		}
	}
}
