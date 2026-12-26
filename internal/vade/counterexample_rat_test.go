package vade

import (
	"strings"
	"testing"
	"time"
)

func assertCleanRefutationAxioms(t *testing.T, name, axLine string) {
	t.Helper()
	if strings.TrimSpace(axLine) == "" {
		t.Fatalf("%s: empty axiom output", name)
	}
	for _, bad := range []string{"sorryAx", "Lean.ofReduceBool", "Lean.trustCompiler"} {
		if strings.Contains(axLine, bad) {
			t.Fatalf("%s: forbidden axiom %q in %s", name, bad, axLine)
		}
	}
}

func TestRatAndStructCounterexampleRatRefutations(t *testing.T) {
	leanBin := findLeanBinary(t)

	cases := []struct {
		name string
		stmt string
	}{
		{
			name: "rat_amgm_missing_pos",
			stmt: "∀ (a b : Rat), 2 ≤ a / b + b / a",
		},
		{
			name: "rat_amgm_tight3",
			stmt: "∀ (a b : Rat), 0 < a → 0 < b → 3 ≤ a / b + b / a",
		},
		{
			name: "rat_titu_missing_pos",
			stmt: "∀ (a b x y : Rat), x ≠ 0 → y ≠ 0 → x + y ≠ 0 → (a + b) ^ 2 / (x + y) ≤ a ^ 2 / x + b ^ 2 / y",
		},
		{
			name: "rat_nesbitt_overclaim",
			stmt: "∀ (a b c : Rat), 0 < a → 0 < b → 0 < c → 2 ≤ a / (b + c) + b / (c + a) + c / (a + b)",
		},
		{
			name: "rat_frac_sq_ge_self",
			stmt: "∀ (x : Rat), 0 < x → x ≤ x ^ 2",
		},
		{
			name: "rat_frac_pow3_ge_pow2",
			stmt: "∀ (x : Rat), 0 < x → x ^ 2 ≤ x ^ 3",
		},
		{
			name: "rat_div_self_zero_trap",
			stmt: "∀ (x : Rat), x / x = 1",
		},
		{
			name: "rat_cyclic3_overclaim4",
			stmt: "∀ (u v w : Rat), 0 < u → 0 < v → 0 < w → 4 ≤ u / v + v / w + w / u",
		},
		{
			name: "rat_partial_frac_wrong_sign",
			stmt: "∀ (a b : Rat), a - b ≠ 0 → a + b ≠ 0 → 1 / (a - b) + 1 / (a + b) = 2 * b / (a ^ 2 - b ^ 2)",
		},
		{
			name: "rat_conj_hyp_and_neg",
			stmt: "∀ (p q : Rat), (0 < p ∧ 0 < q) → ¬ (p / q + q / p = 2)",
		},
		{
			name: "rat_unparenthesized_binders",
			stmt: "∀ x y : Rat, x ^ 2 + y ^ 2 > 0",
		},
		{
			name: "rat_interleaved_forall",
			stmt: "∀ (a : Rat), 0 < a → ∀ (b : Rat), 0 < b → a / b ≤ 1",
		},
		{
			name: "rat_amgm_nonzero_missing_pos",
			stmt: "∀ (a b : Rat), a ≠ 0 → b ≠ 0 → 2 ≤ a / b + b / a",
		},
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			start := time.Now()
			cex := HuntRatAndStructCounterexample(tc.stmt)
			elapsed := time.Since(start)
			if !cex.Supported || !cex.Found {
				t.Fatalf("HuntRatAndStructCounterexample failed on %s: %+v", tc.name, cex)
			}
			if elapsed > 200*time.Millisecond {
				t.Fatalf("Rat search for %s took too long: %v", tc.name, elapsed)
			}
			_, axLine, err := VerifyCounterexampleInLean(leanBin, t.TempDir(), tc.name, tc.stmt, cex)
			if err != nil {
				t.Fatalf("VerifyCounterexampleInLean(%s) failed (witness %s): %v", tc.name, cex.Summary, err)
			}
			assertCleanRefutationAxioms(t, tc.name, axLine)
			t.Logf("%s refuted in %v with (%s), axioms: %s", tc.name, elapsed, cex.Summary, axLine)
		})
	}
}

func TestRatAndStructCounterexampleListRefutations(t *testing.T) {
	leanBin := findLeanBinary(t)

	cases := []struct {
		name string
		stmt string
	}{
		{
			name: "list_append_comm",
			stmt: "∀ (α : Type) (xs ys : List α), xs ++ ys = ys ++ xs",
		},
		{
			name: "list_reverse_append_wrong_order",
			stmt: "∀ (α : Type) (xs ys : List α), List.reverse (xs ++ ys) = List.reverse xs ++ List.reverse ys",
		},
		{
			name: "list_filter_len_eq",
			stmt: "∀ (α : Type) (p : α → Bool) (xs : List α), List.length (List.filter p xs) = List.length xs",
		},
		{
			name: "list_reverse_id_false",
			stmt: "∀ (α : Type) (xs : List α), List.reverse xs = xs",
		},
		{
			name: "list_map_comm_false",
			stmt: "∀ (α : Type) (f g : α → α) (xs : List α), List.map f (List.map g xs) = List.map g (List.map f xs)",
		},
		{
			name: "list_sum_append_mul_false",
			stmt: "∀ (xs ys : List Nat), List.sum (xs ++ ys) = List.sum xs * List.sum ys",
		},
		{
			name: "list_nonempty_sum_pos_false",
			stmt: "∀ (xs : List Nat), List.length xs > 0 → List.sum xs > 0",
		},
		{
			name: "list_filter_reverse_eq_false",
			stmt: "∀ (A : Type) (pred : A → Bool) (l : List A), List.filter pred (List.reverse l) = List.filter pred l",
		},
		{
			name: "list_implicit_type_append_comm",
			stmt: "∀ {T : Type} (l1 l2 : List T), l1 ++ l2 = l2 ++ l1",
		},
		{
			name: "list_postfix_reverse_append_false",
			stmt: "∀ (α : Type) (xs ys : List α), (xs ++ ys).reverse = xs.reverse ++ ys.reverse",
		},
		{
			name: "list_lambda_neq_filter",
			stmt: "∀ (xs : List Nat), List.length (List.filter (fun x => x != 0) xs) = List.length xs",
		},
		{
			name: "list_int_sum_nonneg_false",
			stmt: "∀ (xs : List Int), 0 ≤ List.sum xs",
		},
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			cex := HuntRatAndStructCounterexample(tc.stmt)
			if !cex.Supported || !cex.Found {
				t.Fatalf("HuntRatAndStructCounterexample failed on %s: %+v", tc.name, cex)
			}
			_, axLine, err := VerifyCounterexampleInLean(leanBin, t.TempDir(), tc.name, tc.stmt, cex)
			if err != nil {
				t.Fatalf("VerifyCounterexampleInLean(%s) failed (witness %s): %v", tc.name, cex.Summary, err)
			}
			assertCleanRefutationAxioms(t, tc.name, axLine)
			t.Logf("%s refuted with (%s), axioms: %s", tc.name, cex.Summary, axLine)
		})
	}
}

func TestRatAndStructCounterexampleAlgebraRefutations(t *testing.T) {
	leanBin := findLeanBinary(t)

	cases := []struct {
		name string
		stmt string
	}{
		{
			name: "alg_group_is_abelian",
			stmt: "∀ (G : Type) (op : G → G → G) (e : G) (inv : G → G), (∀ x y z, op (op x y) z = op x (op y z)) → (∀ x, op e x = x) → (∀ x, op (inv x) x = e) → ∀ x y, op x y = op y x",
		},
		{
			name: "alg_group_shoe_sock_wrong_order",
			stmt: "∀ (H : Type) (star : H → H → H) (u : H) (rev : H → H), (∀ x y z, star (star x y) z = star x (star y z)) → (∀ x, star u x = x) → (∀ x, star (rev x) x = u) → ∀ a b, rev (star a b) = star (rev a) (rev b)",
		},
		{
			name: "alg_monoid_left_cancel",
			stmt: "∀ (M : Type) (op : M → M → M) (e : M), (∀ x y z, op (op x y) z = op x (op y z)) → (∀ x, op e x = x) → (∀ x, op x e = x) → ∀ a b c, op a b = op a c → b = c",
		},
		{
			name: "alg_magma_is_assoc",
			stmt: "∀ (S : Type) (mul : S → S → S), ∀ x y z, mul (mul x y) z = mul x (mul y z)",
		},
		{
			name: "alg_unital_comm_loop_is_assoc",
			stmt: "∀ (G : Type) (op : G → G → G) (e : G), (∀ x, op e x = x) → (∀ x, op x e = x) → (∀ x y, op x y = op y x) → (∀ x, op x x = e) → ∀ x y z, op (op x y) z = op x (op y z)",
		},
		{
			name: "alg_left_id_right_inv_not_right_id",
			stmt: "∀ (G : Type) (op : G → G → G) (e : G) (inv : G → G), (∀ x y z, op (op x y) z = op x (op y z)) → (∀ x, op e x = x) → (∀ x, op x (inv x) = e) → ∀ a, op a e = a",
		},
		{
			name: "alg_left_id_not_unique",
			stmt: "∀ (G : Type) (op : G → G → G) (e1 e2 : G), (∀ x, op e1 x = x) → (∀ x, op e2 x = x) → e1 = e2",
		},
		{
			name: "alg_group_is_involution",
			stmt: "∀ (G : Type) (op : G → G → G) (e : G) (inv : G → G), (∀ x y z, op (op x y) z = op x (op y z)) → (∀ x, op e x = x) → (∀ x, op (inv x) x = e) → ∀ x, op x x = e",
		},
		{
			name: "alg_monoid_has_left_inv",
			stmt: "∀ (M : Type) (op : M → M → M) (e : M), (∀ x y z, op (op x y) z = op x (op y z)) → (∀ x, op e x = x) → (∀ x, op x e = x) → ∀ x, ∃ y, op y x = e",
		},
		{
			name: "alg_ring_is_comm",
			stmt: "∀ (R : Type) (add mul : R → R → R) (z : R) (neg : R → R), (∀ x y w, add (add x y) w = add x (add y w)) → (∀ x, add z x = x) → (∀ x, add (neg x) x = z) → (∀ x y, add x y = add y x) → (∀ x y w, mul x (add y w) = add (mul x y) (mul x w)) → (∀ x y w, mul (add x y) w = add (mul x w) (mul y w)) → ∀ a b, mul a b = mul b a",
		},
		{
			name: "alg_ring_is_domain",
			stmt: "∀ (R : Type) (add mul : R → R → R) (z one : R) (neg : R → R), (∀ x y w, add (add x y) w = add x (add y w)) → (∀ x, add z x = x) → (∀ x, add (neg x) x = z) → (∀ x y, add x y = add y x) → (∀ x y w, mul (mul x y) w = mul x (mul y w)) → (∀ x, mul one x = x) → (∀ x y w, mul x (add y w) = add (mul x y) (mul x w)) → (∀ x y w, mul (add x y) w = add (mul x w) (mul y w)) → ∀ a b, mul a b = z → a = z ∨ b = z",
		},
		{
			name: "alg_eckmann_hilton_missing_interchange",
			stmt: "∀ (M : Type) (op1 op2 : M → M → M) (e : M), (∀ x, op1 e x = x) → (∀ x, op1 x e = x) → (∀ x, op2 e x = x) → (∀ x, op2 x e = x) → ∀ a b, op1 a b = op2 a b",
		},
		{
			name: "alg_implicit_carrier_nonabelian",
			stmt: "∀ {G : Type} (op : G → G → G) (e : G) (inv : G → G), (∀ x y z, op (op x y) z = op x (op y z)) → (∀ x, op e x = x) → (∀ x, op (inv x) x = e) → ∀ x y, op x y = op y x",
		},
		{
			name: "alg_comm_ring_is_domain",
			stmt: "∀ (R : Type) (add mul : R → R → R) (z one : R) (neg : R → R), (∀ x y w, add (add x y) w = add x (add y w)) → (∀ x, add z x = x) → (∀ x, add (neg x) x = z) → (∀ x y, add x y = add y x) → (∀ x y w, mul (mul x y) w = mul x (mul y w)) → (∀ x y, mul x y = mul y x) → (∀ x, mul one x = x) → (∀ x y w, mul x (add y w) = add (mul x y) (mul x w)) → (∀ x y w, mul (add x y) w = add (mul x w) (mul y w)) → ∀ a b, mul a b = z → a = z ∨ b = z",
		},
		{
			name: "alg_unparenthesized_sig_binders",
			stmt: "∀ G : Type, ∀ op : G → G → G, ∀ x y z, op (op x y) z = op x (op y z)",
		},
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			cex := HuntRatAndStructCounterexample(tc.stmt)
			if !cex.Supported || !cex.Found {
				t.Fatalf("HuntRatAndStructCounterexample failed on %s: %+v", tc.name, cex)
			}
			_, axLine, err := VerifyCounterexampleInLean(leanBin, t.TempDir(), tc.name, tc.stmt, cex)
			if err != nil {
				t.Fatalf("VerifyCounterexampleInLean(%s) failed (witness %s): %v", tc.name, cex.Summary, err)
			}
			assertCleanRefutationAxioms(t, tc.name, axLine)
			t.Logf("%s refuted with (%s), axioms: %s", tc.name, cex.Summary, axLine)
		})
	}
}

func TestRatAndStructCounterexampleNeverFalselyRefutesTrueTheorems(t *testing.T) {
	trueCases := []struct {
		name string
		stmt string
	}{
		// Extra unseen Rat truths
		{"rat_amgm_prod4", "∀ (a b : Rat), 0 < a → 0 < b → 4 ≤ (a + b) * (1 / a + 1 / b)"},
		{"rat_sq_nonneg", "∀ (x : Rat), 0 ≤ x ^ 2"},
		{"rat_neg_sq_nonpos", "∀ (x : Rat), -x ^ 2 ≤ 0"},
		{"rat_inv_inv", "∀ (x : Rat), x ≠ 0 → 1 / (1 / x) = x"},
		{"rat_div0_identity", "∀ (x : Rat), x / 0 = 0"},
		// Extra unseen List truths
		{"list_nil_append", "∀ (α : Type) (xs : List α), [] ++ xs = xs"},
		{"list_append_assoc", "∀ (α : Type) (xs ys zs : List α), (xs ++ ys) ++ zs = xs ++ (ys ++ zs)"},
		{"list_length_map", "∀ (α β : Type) (f : α → β) (xs : List α), List.length (List.map f xs) = List.length xs"},
		{"list_map_reverse", "∀ (α β : Type) (f : α → β) (xs : List α), List.map f (List.reverse xs) = List.reverse (List.map f xs)"},
		{"list_sum_reverse", "∀ (xs : List Nat), List.sum (List.reverse xs) = List.sum xs"},
		// List Int soundness regressions (Nat List.length subtraction & Euclidean Int.ediv)
		{"list_int_length_nat_sub", "∀ (xs : List Int), List.length xs - (List.length xs + 1) = 0"},
		{"list_int_sum_ediv_pos", "∀ (xs : List Int), List.sum xs = -1 → List.sum xs / 2 = -1"},
		{"list_int_sum_ediv_neg", "∀ (xs : List Int), List.sum xs = -1 → List.sum xs / (-2) = 1"},
		{"list_int_sum_literal_sub", "∀ (xs : List Int), List.sum xs = 0 - 1 → List.sum xs = -1"},
		{"list_int_sum_ascribed_sub", "∀ (xs : List Int), List.sum xs = (0 - 1 : Int) → List.sum xs = -1"},
		{"list_int_eq_list_lit_sub", "∀ (xs : List Int), xs = [0 - 1] → List.sum xs = -1"},
		{"list_int_ascribed_list_lit_sub", "∀ (xs : List Int), xs = ([0 - 1] : List Int) → List.sum xs = -1"},
		// Extra unseen Abstract Algebra truths
		{"alg_ring_mul_zero_right", "∀ (R : Type) (add mul : R → R → R) (z : R) (neg : R → R), (∀ x y w, add (add x y) w = add x (add y w)) → (∀ x, add z x = x) → (∀ x, add (neg x) x = z) → (∀ x y, add x y = add y x) → (∀ x y w, mul x (add y w) = add (mul x y) (mul x w)) → (∀ x y w, mul (add x y) w = add (mul x w) (mul y w)) → ∀ a, mul a z = z"},
		{"alg_group_right_cancel", "∀ (G : Type) (op : G → G → G) (e : G) (inv : G → G), (∀ x y z, op (op x y) z = op x (op y z)) → (∀ x, op e x = x) → (∀ x, op (inv x) x = e) → ∀ a b c, op a c = op b c → a = b"},
		// Out-of-scope Nat/Int truths must return Found=false
		{"nat_add_comm", "∀ (a b : Nat), a + b = b + a"},
		{"int_cayley_hamilton_2x2", "∀ (a b c d : Int), (a * a + b * c) - (a + d) * a + (a * d - b * c) = 0"},
	}

	for _, tc := range trueCases {
		t.Run(tc.name, func(t *testing.T) {
			if cex := HuntRatAndStructCounterexample(tc.stmt); cex.Found {
				t.Fatalf("SOUNDNESS VIOLATION: falsely refuted true theorem %s (%s): %s", tc.name, cex.Summary, tc.stmt)
			}
		})
	}
}
