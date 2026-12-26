package vade

import (
	"context"
	"fmt"
	"strings"
	"testing"
)

// alSynthTestProposer wraps SynthesizeAlgebraListProof as a zero-AI
// LeanProposer for live Lean 4 kernel verification via ProveConjectureLoop.
type alSynthTestProposer struct{}

func (alSynthTestProposer) Propose(_ context.Context, conj LeanConjecture, _ []VerifiedLemma, _ int, _ string) (string, error) {
	body, ok := SynthesizeAlgebraListProof(conj.Statement)
	if !ok {
		return "", fmt.Errorf("SynthesizeAlgebraListProof declined %q", conj.Statement)
	}
	return body, nil
}

func runAlSynthLiveCases(t *testing.T, cases []struct {
	name   string
	domain string
	stmt   string
}) {
	t.Helper()
	leanBin := findLeanBinary(t)
	ctx := context.Background()

	for _, tc := range cases {
		tc := tc
		t.Run(tc.name, func(t *testing.T) {
			synth, ok := SynthesizeAlgebraListProof(tc.stmt)
			if !ok {
				t.Fatalf("expected SynthesizeAlgebraListProof to synthesize proof for %q", tc.stmt)
			}
			if err := VerifyCandidateProofBody(synth); err != nil {
				t.Fatalf("synthesized proof failed anti-cheat guard: %v\n%s", err, synth)
			}

			out, err := ProveConjectureLoop(ctx, LeanConjecture{
				Name:               tc.name,
				Statement:          tc.stmt,
				Domain:             tc.domain,
				MaxAttempts:        1,
				SkipCounterexample: true,
			}, NewLemmaLibrary(), alSynthTestProposer{}, leanBin, t.TempDir())
			if err != nil {
				t.Fatalf("ProveConjectureLoop errored: %v", err)
			}
			if out.EpistemicStatus != "PROVED" || !out.VerifiedByLean || out.Attempts != 1 {
				t.Fatalf("expected PROVED on attempt 1 with 0 AI calls, got %+v\nsynthesized proof:\n%s", out, synth)
			}
			if strings.Contains(out.Axioms, "sorryAx") {
				t.Fatalf("proof used sorryAx: %s", out.Axioms)
			}
			if strings.Contains(out.Axioms, "ofReduceBool") || strings.Contains(out.Axioms, "trustCompiler") {
				t.Fatalf("proof used native_decide/ofReduceBool/trustCompiler: %s", out.Axioms)
			}
		})
	}
}

func TestAlgebraListSynthesizerProvesAbstractAlgebraAndMatrixZeroAI(t *testing.T) {
	cases := []struct {
		name   string
		domain string
		stmt   string
	}{
		// Engine A1: Groups, Monoids, Identity Uniqueness, Involutions, Eckmann–Hilton, Abstract Rings
		{
			name:   "al_a1_group_id_unique",
			domain: "abstract_algebra",
			stmt:   "∀ (G : Type) (op : G → G → G) (e1 e2 : G), (∀ x, op e1 x = x) → (∀ x, op x e2 = x) → e1 = e2",
		},
		{
			name:   "al_a1_group_right_inv",
			domain: "abstract_algebra",
			stmt:   "∀ (G : Type) (op : G → G → G) (e : G) (inv : G → G), (∀ x y z, op (op x y) z = op x (op y z)) → (∀ x, op e x = x) → (∀ x, op (inv x) x = e) → ∀ a, op a (inv a) = e",
		},
		{
			name:   "al_a1_group_right_id",
			domain: "abstract_algebra",
			stmt:   "∀ (G : Type) (op : G → G → G) (e : G) (inv : G → G), (∀ x y z, op (op x y) z = op x (op y z)) → (∀ x, op e x = x) → (∀ x, op (inv x) x = e) → ∀ a, op a e = a",
		},
		{
			name:   "al_a1_group_left_cancel",
			domain: "abstract_algebra",
			stmt:   "∀ (G : Type) (op : G → G → G) (e : G) (inv : G → G), (∀ x y z, op (op x y) z = op x (op y z)) → (∀ x, op e x = x) → (∀ x, op (inv x) x = e) → ∀ a b c, op a b = op a c → b = c",
		},
		{
			name:   "al_a1_group_right_cancel",
			domain: "abstract_algebra",
			stmt:   "∀ (G : Type) (op : G → G → G) (e : G) (inv : G → G), (∀ x y z, op (op x y) z = op x (op y z)) → (∀ x, op e x = x) → (∀ x, op (inv x) x = e) → ∀ a b c, op a c = op b c → a = b",
		},
		{
			name:   "al_a1_group_inv_inv",
			domain: "abstract_algebra",
			stmt:   "∀ (G : Type) (op : G → G → G) (e : G) (inv : G → G), (∀ x y z, op (op x y) z = op x (op y z)) → (∀ x, op e x = x) → (∀ x, op (inv x) x = e) → ∀ a, inv (inv a) = a",
		},
		{
			name:   "al_a1_group_shoe_sock",
			domain: "abstract_algebra",
			stmt:   "∀ (G : Type) (op : G → G → G) (e : G) (inv : G → G), (∀ x y z, op (op x y) z = op x (op y z)) → (∀ x, op e x = x) → (∀ x, op (inv x) x = e) → ∀ a b, inv (op a b) = op (inv b) (inv a)",
		},
		{
			name:   "al_a1_group_shoe_sock_3way",
			domain: "abstract_algebra",
			stmt:   "∀ (G : Type) (op : G → G → G) (e : G) (inv : G → G), (∀ x y z, op (op x y) z = op x (op y z)) → (∀ x, op e x = x) → (∀ x, op (inv x) x = e) → ∀ a b c, inv (op (op a b) c) = op (inv c) (op (inv b) (inv a))",
		},
		{
			name:   "al_a1_group_alpha_renamed_dual_flipped",
			domain: "abstract_algebra",
			stmt:   "∀ (S : Type) (dot : S → S → S) (one : S) (recip : S → S), (∀ u, one = dot u (recip u)) → (∀ u, u = dot u one) → (∀ u v w, dot u (dot v w) = dot (dot u v) w) → ∀ p q, recip (dot p q) = dot (recip q) (recip p)",
		},
		{
			name:   "al_a1_group_comm_inv_hyp",
			domain: "abstract_algebra",
			stmt:   "∀ (G : Type) (op : G → G → G) (e : G) (inv : G → G), (∀ x y z, op (op x y) z = op x (op y z)) → (∀ x, op e x = x) → (∀ x, op (inv x) x = e) → ∀ a b, op a b = e → op b a = e",
		},
		{
			name:   "al_a1_involution_abelian",
			domain: "abstract_algebra",
			stmt:   "∀ (G : Type) (op : G → G → G) (e : G) (inv : G → G), (∀ x y z, op (op x y) z = op x (op y z)) → (∀ x, op e x = x) → (∀ x, op (inv x) x = e) → (∀ x, op x x = e) → ∀ a b, op a b = op b a",
		},
		{
			name:   "al_a1_involution_abelian_no_inv",
			domain: "abstract_algebra",
			stmt:   "∀ (M : Type) (star : M → M → M) (id : M), (∀ x y z, star (star x y) z = star x (star y z)) → (∀ x, star id x = x) → (∀ x, star x x = id) → ∀ u v, star u v = star v u",
		},
		{
			name:   "al_a1_eckmann_hilton_comm",
			domain: "abstract_algebra",
			stmt:   "∀ (M : Type) (op1 op2 : M → M → M) (e : M), (∀ x, op1 e x = x) → (∀ x, op1 x e = x) → (∀ x, op2 e x = x) → (∀ x, op2 x e = x) → (∀ a b c d, op1 (op2 a b) (op2 c d) = op2 (op1 a c) (op1 b d)) → ∀ a b, op1 a b = op1 b a",
		},
		{
			name:   "al_a1_eckmann_hilton_distinct_ids_full",
			domain: "abstract_algebra",
			stmt:   "∀ (X : Type) (f g : X → X → X) (u v : X), (∀ x, f u x = x) → (∀ x, f x u = x) → (∀ x, g v x = x) → (∀ x, g x v = x) → (∀ a b c d, f (g a b) (g c d) = g (f a c) (f b d)) → ∀ p q r, u = v ∧ f p q = g p q ∧ f p q = f q p ∧ f (f p q) r = f p (f q r)",
		},
		{
			name:   "al_a1_ring_zero_and_neg_mul_neg",
			domain: "abstract_algebra",
			stmt:   "∀ (R : Type) (add mul : R → R → R) (z : R) (neg : R → R), (∀ x y w, add (add x y) w = add x (add y w)) → (∀ x, add z x = x) → (∀ x, add (neg x) x = z) → (∀ x y, add x y = add y x) → (∀ x y w, mul x (add y w) = add (mul x y) (mul x w)) → (∀ x y w, mul (add x y) w = add (mul x w) (mul y w)) → ∀ a b, mul a z = z ∧ mul z a = z ∧ mul (neg a) b = neg (mul a b) ∧ mul (neg a) (neg b) = mul a b",
		},
		{
			name:   "al_a1_ring_alpha_renamed",
			domain: "abstract_algebra",
			stmt:   "∀ (K : Type) (plus times : K → K → K) (zero : K) (opp : K → K), (∀ x y w, plus (plus x y) w = plus x (plus y w)) → (∀ x, plus x zero = x) → (∀ x, plus (opp x) x = zero) → (∀ x y, plus x y = plus y x) → (∀ x y w, times x (plus y w) = plus (times x y) (times x w)) → (∀ x y w, times (plus x y) w = plus (times x w) (times y w)) → ∀ u v, times (opp u) (opp v) = times u v",
		},
		{
			name:   "al_a1_var_collision_hygiene",
			domain: "abstract_algebra",
			stmt:   "∀ (G : Type) (op : G → G → G) (e : G) (inv : G → G), (∀ _al_x _al_y _al_z, op (op _al_x _al_y) _al_z = op _al_x (op _al_y _al_z)) → (∀ _al_h, op e _al_h = _al_h) → (∀ _al_rinv, op (inv _al_rinv) _al_rinv = e) → ∀ _al_u, op _al_u (inv _al_u) = e",
		},

		// Engine A3: Componentwise Matrix Algebra over Int and Rat
		{
			name:   "al_a3_mat2_det_mul_int",
			domain: "matrix_algebra",
			stmt:   "∀ (a b c d e f g h : Int), (a * e + b * g) * (c * f + d * h) - (a * f + b * h) * (c * e + d * g) = (a * d - b * c) * (e * h - f * g)",
		},
		{
			name:   "al_a3_mat2_det_mul_rat",
			domain: "matrix_algebra",
			stmt:   "∀ (a b c d e f g h : Rat), (a * e + b * g) * (c * f + d * h) - (a * f + b * h) * (c * e + d * g) = (a * d - b * c) * (e * h - f * g)",
		},
		{
			name:   "al_a3_mat2_cayley_hamilton_int",
			domain: "matrix_algebra",
			stmt:   "∀ (a b c d : Int), (a * a + b * c) - (a + d) * a + (a * d - b * c) = 0 ∧ (a * b + b * d) - (a + d) * b = 0 ∧ (c * a + d * c) - (a + d) * c = 0 ∧ (c * b + d * d) - (a + d) * d + (a * d - b * c) = 0",
		},
		{
			name:   "al_a3_mat2_cayley_hamilton_rat",
			domain: "matrix_algebra",
			stmt:   "∀ (a b c d : Rat), (a ^ 2 + b * c) - (a + d) * a + (a * d - b * c) = 0 ∧ (a * b + b * d) - (a + d) * b = 0 ∧ (c * a + d * c) - (a + d) * c = 0 ∧ (c * b + d ^ 2) - (a + d) * d + (a * d - b * c) = 0",
		},
		{
			name:   "al_a3_mat2_trace_cyclic_int",
			domain: "matrix_algebra",
			stmt:   "∀ (a b c d e f g h : Int), (a * e + b * g) + (c * f + d * h) = (e * a + f * c) + (g * b + h * d)",
		},
		{
			name:   "al_a3_mat2_adjugate_int",
			domain: "matrix_algebra",
			stmt:   "∀ (a b c d : Int), a * d + b * (-c) = a * d - b * c ∧ a * (-b) + b * a = 0 ∧ c * d + d * (-c) = 0 ∧ c * (-b) + d * a = a * d - b * c",
		},
		{
			name:   "al_a3_mat2_sl2_unimodular_int",
			domain: "matrix_algebra",
			stmt:   "∀ (a b c d e f g h : Int), a * d - b * c = 1 → e * h - f * g = 1 → (a * e + b * g) * (c * f + d * h) - (a * f + b * h) * (c * e + d * g) = 1",
		},
		{
			name:   "al_a3_mat2_sl2_unimodular_rat",
			domain: "matrix_algebra",
			stmt:   "∀ (a b c d e f g h : Rat), a * d - b * c = 1 ∧ e * h - f * g = 1 → (a * e + b * g) * (c * f + d * h) - (a * f + b * h) * (c * e + d * g) = 1",
		},
		{
			name:   "al_a3_mat3_det_mul_int",
			domain: "matrix_algebra",
			stmt:   "∀ (a11 a12 a13 a21 a22 a23 a31 a32 a33 b11 b12 b13 b21 b22 b23 b31 b32 b33 : Int), (a11 * b11 + a12 * b21 + a13 * b31) * ((a21 * b12 + a22 * b22 + a23 * b32) * (a31 * b13 + a32 * b23 + a33 * b33) - (a21 * b13 + a22 * b23 + a23 * b33) * (a31 * b12 + a32 * b22 + a33 * b32)) - (a11 * b12 + a12 * b22 + a13 * b32) * ((a21 * b11 + a22 * b21 + a23 * b31) * (a31 * b13 + a32 * b23 + a33 * b33) - (a21 * b13 + a22 * b23 + a23 * b33) * (a31 * b11 + a32 * b21 + a33 * b31)) + (a11 * b13 + a12 * b23 + a13 * b33) * ((a21 * b11 + a22 * b21 + a23 * b31) * (a31 * b12 + a32 * b22 + a33 * b32) - (a21 * b12 + a22 * b22 + a23 * b32) * (a31 * b11 + a32 * b21 + a33 * b31)) = (a11 * (a22 * a33 - a23 * a32) - a12 * (a21 * a33 - a23 * a31) + a13 * (a21 * a32 - a22 * a31)) * (b11 * (b22 * b33 - b23 * b32) - b12 * (b21 * b33 - b23 * b31) + b13 * (b21 * b32 - b22 * b31))",
		},
	}

	runAlSynthLiveCases(t, cases)
}

func TestAlgebraListSynthesizerProvesStructuralListsZeroAI(t *testing.T) {
	cases := []struct {
		name   string
		domain string
		stmt   string
	}{
		{
			name:   "al_a2_list_reverse_reverse",
			domain: "structural_lists",
			stmt:   "∀ (α : Type) (xs : List α), List.reverse (List.reverse xs) = xs",
		},
		{
			name:   "al_a2_list_reverse_append",
			domain: "structural_lists",
			stmt:   "∀ (α : Type) (xs ys : List α), List.reverse (xs ++ ys) = List.reverse ys ++ List.reverse xs",
		},
		{
			name:   "al_a2_list_length_append",
			domain: "structural_lists",
			stmt:   "∀ (α : Type) (xs ys : List α), List.length (xs ++ ys) = List.length xs + List.length ys",
		},
		{
			name:   "al_a2_list_length_reverse",
			domain: "structural_lists",
			stmt:   "∀ (α : Type) (xs : List α), List.length (List.reverse xs) = List.length xs",
		},
		{
			name:   "al_a2_list_length_map",
			domain: "structural_lists",
			stmt:   "∀ (α β : Type) (f : α → β) (xs : List α), List.length (List.map f xs) = List.length xs",
		},
		{
			name:   "al_a2_list_map_append",
			domain: "structural_lists",
			stmt:   "∀ (α β : Type) (f : α → β) (xs ys : List α), List.map f (xs ++ ys) = List.map f xs ++ List.map f ys",
		},
		{
			name:   "al_a2_list_map_map",
			domain: "structural_lists",
			stmt:   "∀ (α β γ : Type) (f : α → β) (g : β → γ) (xs : List α), List.map g (List.map f xs) = List.map (fun x => g (f x)) xs",
		},
		{
			name:   "al_a2_list_map_reverse",
			domain: "structural_lists",
			stmt:   "∀ (α β : Type) (f : α → β) (xs : List α), List.map f (List.reverse xs) = List.reverse (List.map f xs)",
		},
		{
			name:   "al_a2_list_length_filter_le",
			domain: "structural_lists",
			stmt:   "∀ (α : Type) (p : α → Bool) (xs : List α), List.length (List.filter p xs) ≤ List.length xs",
		},
		{
			name:   "al_a2_list_sum_append_nat",
			domain: "structural_lists",
			stmt:   "∀ (xs ys : List Nat), List.sum (xs ++ ys) = List.sum xs + List.sum ys",
		},
		{
			name:   "al_a2_list_sum_reverse_nat",
			domain: "structural_lists",
			stmt:   "∀ (xs : List Nat), List.sum (List.reverse xs) = List.sum xs",
		},
		{
			name:   "al_a2_list_sum_map_mul_nat",
			domain: "structural_lists",
			stmt:   "∀ (c : Nat) (xs : List Nat), List.sum (List.map (fun x => c * x) xs) = c * List.sum xs",
		},
		{
			name:   "al_a2_list_sum_append_int",
			domain: "structural_lists",
			stmt:   "∀ (xs ys : List Int), List.sum (xs ++ ys) = List.sum xs + List.sum ys",
		},
		{
			name:   "al_a2_list_sum_map_mul_int",
			domain: "structural_lists",
			stmt:   "∀ (c : Int) (xs : List Int), List.sum (List.map (fun x => c * x) xs) = c * List.sum xs",
		},
		{
			name:   "al_a2_list_filter_append",
			domain: "structural_lists",
			stmt:   "∀ (α : Type) (p : α → Bool) (xs ys : List α), List.filter p (xs ++ ys) = List.filter p xs ++ List.filter p ys",
		},
		{
			name:   "al_a2_list_take_drop",
			domain: "structural_lists",
			stmt:   "∀ (α : Type) (n : Nat) (xs : List α), List.take n xs ++ List.drop n xs = xs",
		},
		{
			name:   "al_a2_list_length_replicate",
			domain: "structural_lists",
			stmt:   "∀ (α : Type) (n : Nat) (x : α), List.length (List.replicate n x) = n",
		},
		{
			name:   "al_a2_list_foldl_append",
			domain: "structural_lists",
			stmt:   "∀ (α β : Type) (f : α → β → α) (init : α) (xs ys : List β), List.foldl f init (xs ++ ys) = List.foldl f (List.foldl f init xs) ys",
		},
		{
			name:   "al_a2_list_foldr_append",
			domain: "structural_lists",
			stmt:   "∀ (α β : Type) (f : α → β → β) (init : β) (xs ys : List α), List.foldr f init (xs ++ ys) = List.foldr f (List.foldr f init ys) xs",
		},
		{
			name:   "al_a2_list_implicit_reordered_dot",
			domain: "structural_lists",
			stmt:   "∀ {T : Type} (ys xs : List T), (xs ++ ys).reverse = ys.reverse ++ xs.reverse",
		},
		{
			name:   "al_a2_list_foldl_sum_nat",
			domain: "structural_lists",
			stmt:   "∀ (xs : List Nat), List.foldl (fun acc x => acc + x) 0 xs = List.sum xs",
		},
		{
			name:   "al_a2_list_int_length_nat_sub",
			domain: "structural_lists",
			stmt:   "∀ (xs : List Int), List.length xs - (List.length xs + 1) = 0",
		},
	}

	runAlSynthLiveCases(t, cases)
}

func TestAlgebraListSynthesizerRejectsFalseAndLinearClaims(t *testing.T) {
	rejects := []struct {
		name string
		stmt string
	}{
		// Abstract Algebra False Claims (A1)
		{
			name: "false_group_is_abelian_s3",
			stmt: "∀ (G : Type) (op : G → G → G) (e : G) (inv : G → G), (∀ x y z, op (op x y) z = op x (op y z)) → (∀ x, op e x = x) → (∀ x, op (inv x) x = e) → ∀ x y, op x y = op y x",
		},
		{
			name: "false_group_shoe_sock_wrong_order_s3",
			stmt: "∀ (G : Type) (op : G → G → G) (e : G) (inv : G → G), (∀ x y z, op (op x y) z = op x (op y z)) → (∀ x, op e x = x) → (∀ x, op (inv x) x = e) → ∀ a b, inv (op a b) = op (inv a) (inv b)",
		},
		{
			name: "false_group_every_elem_involution_c3",
			stmt: "∀ (G : Type) (op : G → G → G) (e : G) (inv : G → G), (∀ x y z, op (op x y) z = op x (op y z)) → (∀ x, op e x = x) → (∀ x, op (inv x) x = e) → ∀ a, op a a = e",
		},
		{
			name: "false_monoid_left_cancel",
			stmt: "∀ (M : Type) (op : M → M → M) (e : M), (∀ x y z, op (op x y) z = op x (op y z)) → (∀ x, op e x = x) → (∀ x, op x e = x) → ∀ a b c, op a b = op a c → b = c",
		},
		{
			name: "false_left_id_right_inv_trap",
			stmt: "∀ (G : Type) (op : G → G → G) (e : G) (inv : G → G), (∀ x y z, op (op x y) z = op x (op y z)) → (∀ x, op e x = x) → (∀ x, op x (inv x) = e) → ∀ a, op a e = a",
		},
		{
			name: "false_two_left_ids_equal",
			stmt: "∀ (G : Type) (op : G → G → G) (e1 e2 : G), (∀ x, op e1 x = x) → (∀ x, op e2 x = x) → e1 = e2",
		},
		{
			name: "false_involution_without_assoc",
			stmt: "∀ (G : Type) (op : G → G → G) (e : G), (∀ x, op e x = x) → (∀ x, op x e = x) → (∀ x, op x x = e) → ∀ a b, op a b = op b a",
		},
		{
			name: "false_eckmann_hilton_missing_interchange",
			stmt: "∀ (M : Type) (op1 op2 : M → M → M) (e : M), (∀ x, op1 e x = x) → (∀ x, op1 x e = x) → (∀ x, op2 e x = x) → (∀ x, op2 x e = x) → ∀ a b, op1 a b = op1 b a",
		},
		{
			name: "false_ring_mul_comm",
			stmt: "∀ (R : Type) (add mul : R → R → R) (z : R) (neg : R → R), (∀ x y w, add (add x y) w = add x (add y w)) → (∀ x, add z x = x) → (∀ x, add (neg x) x = z) → (∀ x y, add x y = add y x) → (∀ x y w, mul x (add y w) = add (mul x y) (mul x w)) → (∀ x y w, mul (add x y) w = add (mul x w) (mul y w)) → ∀ a b, mul a b = mul b a",
		},
		{
			name: "false_ring_no_zero_divisors",
			stmt: "∀ (R : Type) (add mul : R → R → R) (z : R) (neg : R → R), (∀ x y w, add (add x y) w = add x (add y w)) → (∀ x, add z x = x) → (∀ x, add (neg x) x = z) → (∀ x y, add x y = add y x) → (∀ x y w, mul x (add y w) = add (mul x y) (mul x w)) → (∀ x y w, mul (add x y) w = add (mul x w) (mul y w)) → ∀ a b, mul a b = z → a = z",
		},
		{
			name: "false_nearring_left_zero_missing_right_distrib",
			stmt: "∀ (R : Type) (add mul : R → R → R) (z : R) (neg : R → R), (∀ x y w, add (add x y) w = add x (add y w)) → (∀ x, add z x = x) → (∀ x, add (neg x) x = z) → (∀ x y, add x y = add y x) → (∀ x y w, mul x (add y w) = add (mul x y) (mul x w)) → ∀ a, mul z a = z",
		},
		{
			name: "false_group_burnside_exp3_abelian_heis3",
			stmt: "∀ (G : Type) (op : G → G → G) (e : G) (inv : G → G), (∀ x y z, op (op x y) z = op x (op y z)) → (∀ x, op e x = x) → (∀ x, op (inv x) x = e) → (∀ x, op x (op x x) = e) → ∀ a b, op a b = op b a",
		},
		{
			name: "false_group_exp7_free_group",
			stmt: "∀ (G : Type) (op : G → G → G) (e : G) (inv : G → G), (∀ x y z, op (op x y) z = op x (op y z)) → (∀ x, op e x = x) → (∀ x, op (inv x) x = e) → ∀ x, op x (op x (op x (op x (op x (op x x))))) = e",
		},

		// Structural List False Claims (A2)
		{
			name: "false_list_append_comm",
			stmt: "∀ (α : Type) (xs ys : List α), xs ++ ys = ys ++ xs",
		},
		{
			name: "false_list_reverse_append_wrong_order",
			stmt: "∀ (α : Type) (xs ys : List α), List.reverse (xs ++ ys) = List.reverse xs ++ List.reverse ys",
		},
		{
			name: "false_list_length_filter_eq",
			stmt: "∀ (α : Type) (p : α → Bool) (xs : List α), List.length (List.filter p xs) = List.length xs",
		},
		{
			name: "false_list_map_comm",
			stmt: "∀ (α : Type) (f g : α → α) (xs : List α), List.map f (List.map g xs) = List.map g (List.map f xs)",
		},
		{
			name: "false_list_int_sum_filter_le",
			stmt: "∀ (p : Int → Bool) (xs : List Int), List.sum (List.filter p xs) ≤ List.sum xs",
		},
		{
			name: "false_list_foldl_eq_foldr",
			stmt: "∀ (α : Type) (f : α → α → α) (init : α) (xs : List α), List.foldl f init xs = List.foldr f init xs",
		},
		{
			name: "false_list_length_bounded_10",
			stmt: "∀ (xs : List Nat), List.length xs < 10",
		},
		{
			name: "false_list_length_bounded_million",
			stmt: "∀ (xs : List Nat), List.length xs < 1000000",
		},
		{
			name: "false_list_sum_bounded_100",
			stmt: "∀ (xs : List Nat), List.sum xs < 100",
		},
		{
			name: "false_list_sum_le_10_len",
			stmt: "∀ (xs : List Nat), List.sum xs ≤ 10 * List.length xs",
		},
		{
			name: "false_list_replicate_bounded_10",
			stmt: "∀ (α : Type) (n : Nat) (x : α), List.length (List.replicate n x) < 10",
		},
		{
			name: "false_list_int_length_sub_lt",
			stmt: "∀ (xs : List Int), List.length xs - 1 < List.length xs",
		},
		{
			name: "false_list_int_ediv_trunc",
			stmt: "∀ (xs : List Int), List.sum xs = -1 → List.sum xs / 2 = 0",
		},

		// Matrix Algebra False Claims (A3)
		{
			name: "false_mat2_det_additive",
			stmt: "∀ (a b c d e f g h : Int), (a + e) * (d + h) - (b + f) * (c + g) = (a * d - b * c) + (e * h - f * g)",
		},
		{
			name: "false_mat2_sl2_sum_det1",
			stmt: "∀ (a b c d e f g h : Int), a * d - b * c = 1 → e * h - f * g = 1 → (a + e) * (d + h) - (b + f) * (c + g) = 1",
		},
		{
			name: "false_mat2_cayley_hamilton_wrong_sign",
			stmt: "∀ (a b c d : Int), (a * a + b * c) + (a + d) * a + (a * d - b * c) = 0",
		},
		{
			name: "false_mat2_zero_product_split",
			stmt: "∀ (a b c d : Int), a * b = 0 → c * d = 0 → a = 0",
		},

		// Linear Nat/Int & Rat Fraction Claims MUST Be Declined (Escalation & Engine #8 Hygiene)
		{
			name: "decline_linear_nat_add_comm",
			stmt: "∀ a b : Nat, a + b = b + a",
		},
		{
			name: "decline_linear_nat_add_zero_escalation",
			stmt: "∀ a b : Nat, a + b + 0 = b + a",
		},
		{
			name: "decline_linear_int_eq_add1",
			stmt: "∀ a b : Int, a = b → a + 1 = b + 1",
		},
		{
			name: "decline_linear_4var_int",
			stmt: "∀ a b c d : Int, (a + b) + (c + d) = (d + c) + (b + a)",
		},
		{
			name: "decline_rat_fractional_ineq_for_engine8",
			stmt: "∀ (a b : Rat), 0 < a → 0 < b → 2 ≤ a / b + b / a",
		},
	}

	for _, tc := range rejects {
		t.Run(tc.name, func(t *testing.T) {
			if body, ok := SynthesizeAlgebraListProof(tc.stmt); ok {
				t.Fatalf("SynthesizeAlgebraListProof must NOT claim %q, got:\n%s", tc.stmt, body)
			}
		})
	}
}
