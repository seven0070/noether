package vade

import (
	"context"
	"fmt"
	"strings"
	"testing"
	"time"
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

func TestAlgebraListSynthesizerStair37GeneralUpgrades(t *testing.T) {
	leanBin := findLeanBinary(t)
	ctx := context.Background()

	cases := []struct {
		name   string
		domain string
		stmt   string
	}{
		// Abstract algebra equational upgrades (1-carrier + 2-carrier hom + Boolean ring + nilpotent ring)
		{
			name:   "s37_monoid_lr_inv_unique",
			domain: "abstract_algebra",
			stmt:   "∀ (M : Type) (op : M → M → M) (e l x r : M), (∀ a b c : M, op (op a b) c = op a (op b c)) → (∀ a : M, op e a = a ∧ op a e = a) → op l x = e → op x r = e → l = r",
		},
		{
			name:   "s37_group_sock_shoe_conj_axioms",
			domain: "abstract_algebra",
			stmt:   "∀ (G : Type) (mul : G → G → G) (e : G) (inv : G → G), (∀ a b c : G, mul (mul a b) c = mul a (mul b c)) → (∀ a : G, mul e a = a ∧ mul a e = a) → (∀ a : G, mul (inv a) a = e ∧ mul a (inv a) = e) → ∀ (x y : G), inv (mul x y) = mul (inv y) (inv x)",
		},
		{
			name:   "s37_group_involutive_conj_axioms",
			domain: "abstract_algebra",
			stmt:   "∀ (G : Type) (mul : G → G → G) (e : G), (∀ a b c : G, mul (mul a b) c = mul a (mul b c)) → (∀ a : G, mul e a = a ∧ mul a e = a) → (∀ g : G, mul g g = e) → ∀ (a b : G), mul a b = mul b a",
		},
		{
			name:   "s37_group_square_distrib_abelian",
			domain: "abstract_algebra",
			stmt:   "∀ (G : Type) (mul : G → G → G) (e : G) (inv : G → G), (∀ a b c : G, mul (mul a b) c = mul a (mul b c)) → (∀ a : G, mul e a = a ∧ mul a e = a) → (∀ a : G, mul (inv a) a = e ∧ mul a (inv a) = e) → (∀ x y : G, mul (mul x y) (mul x y) = mul (mul x x) (mul y y)) → ∀ (a b : G), mul a b = mul b a",
		},
		{
			name:   "s37_group_conj_auto_order2",
			domain: "abstract_algebra",
			stmt:   "∀ (G : Type) (mul : G → G → G) (e : G) (inv : G → G), (∀ a b c : G, mul (mul a b) c = mul a (mul b c)) → (∀ a : G, mul e a = a ∧ mul a e = a) → (∀ a : G, mul (inv a) a = e ∧ mul a (inv a) = e) → ∀ (g x y : G), mul g g = e → (mul (mul g (mul x y)) (inv g) = mul (mul (mul g x) (inv g)) (mul (mul g y) (inv g)) ∧ mul (mul g (mul (mul g x) (inv g))) (inv g) = x)",
		},
		{
			name:   "s37_group_hom_id_and_inv",
			domain: "abstract_algebra",
			stmt:   "∀ (G H : Type) (mulG : G → G → G) (eG : G) (invG : G → G) (mulH : H → H → H) (eH : H) (invH : H → H) (φ : G → H), (∀ a b c : G, mulG (mulG a b) c = mulG a (mulG b c)) → (∀ a : G, mulG eG a = a ∧ mulG a eG = a) → (∀ a : G, mulG (invG a) a = eG ∧ mulG a (invG a) = eG) → (∀ a b c : H, mulH (mulH a b) c = mulH a (mulH b c)) → (∀ a : H, mulH eH a = a ∧ mulH a eH = a) → (∀ a : H, mulH (invH a) a = eH ∧ mulH a (invH a) = eH) → (∀ x y : G, φ (mulG x y) = mulH (φ x) (φ y)) → (φ eG = eH ∧ ∀ x : G, φ (invG x) = invH (φ x))",
		},
		{
			name:   "s37_group_hom_left_axioms_renamed",
			domain: "abstract_algebra",
			stmt:   "∀ (A B : Type) (f : A → A → A) (idA : A) (ivA : A → A) (g : B → B → B) (idB : B) (ivB : B → B) (h : A → B), (∀ x y z : A, f (f x y) z = f x (f y z)) → (∀ x : A, f idA x = x) → (∀ x : A, f (ivA x) x = idA) → (∀ x y z : B, g (g x y) z = g x (g y z)) → (∀ x : B, g idB x = x) → (∀ x : B, g (ivB x) x = idB) → (∀ x y : A, h (f x y) = g (h x) (h y)) → (h idA = idB ∧ ∀ u : A, h (ivA u) = ivB (h u))",
		},
		{
			name:   "s37_group_braid_order4",
			domain: "abstract_algebra",
			stmt:   "∀ (G : Type) (mul : G → G → G) (e : G) (inv : G → G), (∀ x y z : G, mul (mul x y) z = mul x (mul y z)) → (∀ x : G, mul e x = x ∧ mul x e = x) → (∀ x : G, mul (inv x) x = e ∧ mul x (inv x) = e) → ∀ (a b : G), mul a (mul b a) = b → mul b (mul a b) = a → (mul a a = mul b b ∧ mul (mul a a) (mul a a) = e)",
		},
		{
			name:   "s37_boolean_ring_comm",
			domain: "abstract_algebra",
			stmt:   "∀ (R : Type) (add mul : R → R → R) (zero : R), (∀ x y : R, add x y = add y x) → (∀ x y z : R, add (add x y) z = add x (add y z)) → (∀ x : R, add x zero = x) → (∀ x z1 z2 : R, add x z1 = add x z2 → z1 = z2) → (∀ x y z : R, mul x (add y z) = add (mul x y) (mul x z)) → (∀ x y z : R, mul (add x y) z = add (mul x z) (mul y z)) → (∀ x : R, mul x x = x) → ∀ (a b : R), mul a b = mul b a",
		},
		{
			name:   "s37_ring_nilpotent_cube_inv",
			domain: "abstract_algebra",
			stmt:   "∀ (R : Type) (add mul : R → R → R) (neg : R → R) (zero one : R), (∀ x y : R, add x y = add y x) → (∀ x y z : R, add (add x y) z = add x (add y z)) → (∀ x : R, add x zero = x ∧ add zero x = x) → (∀ x : R, add x (neg x) = zero ∧ add (neg x) x = zero) → (∀ x y z : R, mul (mul x y) z = mul x (mul y z)) → (∀ x : R, mul one x = x ∧ mul x one = x) → (∀ x y z : R, mul x (add y z) = add (mul x y) (mul x z)) → (∀ x y z : R, mul (add x y) z = add (mul x z) (mul y z)) → (∀ x : R, mul x zero = zero ∧ mul zero x = zero) → (∀ x y : R, mul x (neg y) = neg (mul x y) ∧ mul (neg x) y = neg (mul x y)) → ∀ (n : R), mul n (mul n n) = zero → mul (add one n) (add (add one (neg n)) (mul n n)) = one",
		},
		{
			name:   "s37_ring_nilpotent_square_inv",
			domain: "abstract_algebra",
			stmt:   "∀ (R : Type) (add mul : R → R → R) (neg : R → R) (zero one : R), (∀ x y : R, add x y = add y x) → (∀ x y z : R, add (add x y) z = add x (add y z)) → (∀ x : R, add x zero = x ∧ add zero x = x) → (∀ x : R, add x (neg x) = zero ∧ add (neg x) x = zero) → (∀ x y z : R, mul (mul x y) z = mul x (mul y z)) → (∀ x : R, mul one x = x ∧ mul x one = x) → (∀ x y z : R, mul x (add y z) = add (mul x y) (mul x z)) → (∀ x y z : R, mul (add x y) z = add (mul x z) (mul y z)) → (∀ x : R, mul x zero = zero ∧ mul zero x = zero) → (∀ x y : R, mul x (neg y) = neg (mul x y) ∧ mul (neg x) y = neg (mul x y)) → ∀ (n : R), mul n n = zero → mul (add one n) (add one (neg n)) = one",
		},
		// Let-bound 2x2 and 3x3 matrix ring identities over Int and Rat
		{
			name:   "s37_mat2_det_mul_let_int",
			domain: "matrix_algebra",
			stmt:   normalizeBenchmarkStatement("∀ (a11 a12 a21 a22 b11 b12 b21 b22 : Int),\n  let c11 := a11 * b11 + a12 * b21\n  let c12 := a11 * b12 + a12 * b22\n  let c21 := a21 * b11 + a22 * b21\n  let c22 := a21 * b12 + a22 * b22\n  c11 * c22 - c12 * c21 = (a11 * a22 - a12 * a21) * (b11 * b22 - b12 * b21)"),
		},
		{
			name:   "s37_mat2_cayley_hamilton_let_int",
			domain: "matrix_algebra",
			stmt:   normalizeBenchmarkStatement("∀ (a b c d : Int),\n  let tr := a + d\n  let det := a * d - b * c\n  (a * a + b * c) - tr * a + det = 0 ∧\n  (a * b + b * d) - tr * b = 0 ∧\n  (c * a + d * c) - tr * c = 0 ∧\n  (c * b + d * d) - tr * d + det = 0"),
		},
		{
			name:   "s37_mat2_adjugate_inv_let_rat",
			domain: "matrix_algebra",
			stmt:   normalizeBenchmarkStatement("∀ (a11 a12 a21 a22 : Rat),\n  let det := a11 * a22 - a12 * a21\n  det ≠ 0 →\n  a11 * (a22 / det) + a12 * (-a21 / det) = 1 ∧\n  a11 * (-a12 / det) + a12 * (a11 / det) = 0 ∧\n  a21 * (a22 / det) + a22 * (-a21 / det) = 0 ∧\n  a21 * (-a12 / det) + a22 * (a11 / det) = 1"),
		},
		{
			name:   "s37_mat3_det_mul_let_int",
			domain: "matrix_algebra",
			stmt:   normalizeBenchmarkStatement("∀ (a11 a12 a13 a21 a22 a23 a31 a32 a33 b11 b12 b13 b21 b22 b23 b31 b32 b33 : Int),\n  let det3 := fun m11 m12 m13 m21 m22 m23 m31 m32 m33 : Int =>\n    m11 * (m22 * m33 - m23 * m32) - m12 * (m21 * m33 - m23 * m31) + m13 * (m21 * m32 - m22 * m31)\n  let c11 := a11 * b11 + a12 * b21 + a13 * b31\n  let c12 := a11 * b12 + a12 * b22 + a13 * b32\n  let c13 := a11 * b13 + a12 * b23 + a13 * b33\n  let c21 := a21 * b11 + a22 * b21 + a23 * b31\n  let c22 := a21 * b12 + a22 * b22 + a23 * b32\n  let c23 := a21 * b13 + a22 * b23 + a23 * b33\n  let c31 := a31 * b11 + a32 * b21 + a33 * b31\n  let c32 := a31 * b12 + a32 * b22 + a33 * b32\n  let c33 := a31 * b13 + a32 * b23 + a33 * b33\n  det3 c11 c12 c13 c21 c22 c23 c31 c32 c33 =\n    det3 a11 a12 a13 a21 a22 a23 a31 a32 a33 * det3 b11 b12 b13 b21 b22 b23 b31 b32 b33"),
		},
		{
			name:   "s37_mat3_cayley_hamilton_let_int",
			domain: "matrix_algebra",
			stmt:   normalizeBenchmarkStatement("∀ (a11 a12 a13 a21 a22 a23 a31 a32 a33 : Int),\n  let tr := a11 + a22 + a33\n  let c2 := (a11 * a22 - a12 * a21) + (a11 * a33 - a13 * a31) + (a22 * a33 - a23 * a32)\n  let det := a11 * (a22 * a33 - a23 * a32) - a12 * (a21 * a33 - a23 * a31) + a13 * (a21 * a32 - a22 * a31)\n  let s11 := a11 * a11 + a12 * a21 + a13 * a31\n  let s12 := a11 * a12 + a12 * a22 + a13 * a32\n  let s13 := a11 * a13 + a12 * a23 + a13 * a33\n  let t11 := s11 * a11 + s12 * a21 + s13 * a31\n  let t12 := s11 * a12 + s12 * a22 + s13 * a32\n  (t11 - tr * s11 + c2 * a11 - det = 0) ∧ (t12 - tr * s12 + c2 * a12 = 0)"),
		},
		{
			name:   "s37_mat3_trace_cyclic_let_int",
			domain: "matrix_algebra",
			stmt:   normalizeBenchmarkStatement("∀ (a11 a12 a13 a21 a22 a23 a31 a32 a33 b11 b12 b13 b21 b22 b23 b31 b32 b33 c11 c12 c13 c21 c22 c23 c31 c32 c33 : Int),\n  let ab11 := a11 * b11 + a12 * b21 + a13 * b31\n  let ab12 := a11 * b12 + a12 * b22 + a13 * b32\n  let ab13 := a11 * b13 + a12 * b23 + a13 * b33\n  let ab21 := a21 * b11 + a22 * b21 + a23 * b31\n  let ab22 := a21 * b12 + a22 * b22 + a23 * b32\n  let ab23 := a21 * b13 + a22 * b23 + a23 * b33\n  let ab31 := a31 * b11 + a32 * b21 + a33 * b31\n  let ab32 := a31 * b12 + a32 * b22 + a33 * b32\n  let ab33 := a31 * b13 + a32 * b23 + a33 * b33\n  let bc11 := b11 * c11 + b12 * c21 + b13 * c31\n  let bc12 := b11 * c12 + b12 * c22 + b13 * c32\n  let bc13 := b11 * c13 + b12 * c23 + b13 * c33\n  let bc21 := b21 * c11 + b22 * c21 + b23 * c31\n  let bc22 := b21 * c12 + b22 * c22 + b23 * c32\n  let bc23 := b21 * c13 + b22 * c23 + b23 * c33\n  let bc31 := b31 * c11 + b32 * c21 + b33 * c31\n  let bc32 := b31 * c12 + b32 * c22 + b33 * c32\n  let bc33 := b31 * c13 + b32 * c23 + b33 * c33\n  (ab11 * c11 + ab12 * c21 + ab13 * c31) + (ab21 * c12 + ab22 * c22 + ab23 * c32) + (ab31 * c13 + ab32 * c23 + ab33 * c33) =\n  (bc11 * a11 + bc12 * a21 + bc13 * a31) + (bc21 * a12 + bc22 * a22 + bc23 * a32) + (bc31 * a13 + bc32 * a23 + bc33 * a33)"),
		},
		// Stacked/helper & accumulator-passing let rec List invariants
		{
			name:   "s37_list_isort_len_sum",
			domain: "structural_lists",
			stmt:   normalizeBenchmarkStatement("let rec ins : Int → List Int → List Int\n  | x, [] => [x]\n  | x, y :: ys => if x ≤ y then x :: y :: ys else y :: ins x ys\nlet rec isort : List Int → List Int\n  | [] => []\n  | x :: xs => ins x (isort xs)\n∀ (xs : List Int), (isort xs).length = xs.length ∧ (isort xs).sum = xs.sum"),
		},
		{
			name:   "s37_list_kadane_prefix_inv",
			domain: "structural_lists",
			stmt:   normalizeBenchmarkStatement("let rec kadaneCur : List Int → Int → Int\n  | [], cur => cur\n  | x :: xs, cur => kadaneCur xs (if cur + x ≤ 0 then 0 else cur + x)\n∀ (xs : List Int) (cur : Int), 0 ≤ cur → (0 ≤ kadaneCur xs cur ∧ cur + xs.sum ≤ kadaneCur xs cur)"),
		},
		{
			name:   "s37_list_nat_isort_renamed",
			domain: "structural_lists",
			stmt:   normalizeBenchmarkStatement("let rec place : Nat → List Nat → List Nat\n  | k, [] => [k]\n  | k, h :: t => if k ≤ h then k :: h :: t else h :: place k t\nlet rec ssort : List Nat → List Nat\n  | [] => []\n  | h :: t => place h (ssort t)\n∀ (l : List Nat), (ssort l).length = l.length ∧ (ssort l).sum = l.sum"),
		},
	}

	for _, tc := range cases {
		tc := tc
		t.Run(tc.name, func(t *testing.T) {
			synth, ok := SynthesizeAlgebraListProofForTheorem(tc.name, tc.stmt)
			if !ok {
				t.Fatalf("expected SynthesizeAlgebraListProofForTheorem to synthesize proof for %s:\n%s", tc.name, tc.stmt)
			}
			if err := VerifyCandidateProofBody(synth); err != nil {
				t.Fatalf("synthesized proof failed anti-cheat guard for %s: %v\n%s", tc.name, err, synth)
			}
			out, err := ProveConjectureLoop(ctx, LeanConjecture{
				Name:               tc.name,
				Statement:          tc.stmt,
				Domain:             tc.domain,
				MaxAttempts:        1,
				SkipCounterexample: true,
			}, NewLemmaLibrary(), OfflineTacticProposer{}, leanBin, t.TempDir())
			if err != nil {
				t.Fatalf("ProveConjectureLoop(%s) errored: %v", tc.name, err)
			}
			if out.EpistemicStatus != "PROVED" || !out.VerifiedByLean || out.Attempts != 1 {
				t.Fatalf("expected PROVED on attempt 1 for %s, got %+v\nsynthesized proof:\n%s", tc.name, out, synth)
			}
			if strings.Contains(out.Axioms, "sorryAx") || strings.Contains(out.Axioms, "ofReduceBool") || strings.Contains(out.Axioms, "trustCompiler") {
				t.Fatalf("forbidden axioms for %s: %s", tc.name, out.Axioms)
			}
		})
	}

	// Negative rejection checks for new let-bound matrix / hom / let rec paths.
	rejects := []struct {
		name string
		stmt string
	}{
		{
			name: "reject_mat2_binomial_square_noncomm",
			stmt: normalizeBenchmarkStatement("∀ (a11 a12 a21 a22 b11 b12 b21 b22 : Int),\n  let s11 := a11 + b11; let s12 := a12 + b12; let s21 := a21 + b21; let s22 := a22 + b22\n  (s11 * s11 + s12 * s21 = (a11 * a11 + a12 * a21) + 2 * (a11 * b11 + a12 * b21) + (b11 * b11 + b12 * b21)) ∧\n  (s21 * s12 + s22 * s22 = (a21 * a12 + a22 * a22) + 2 * (a21 * b12 + a22 * b22) + (b21 * b12 + b22 * b22))"),
		},
		{
			name: "reject_mat3_trace_noncyclic",
			stmt: normalizeBenchmarkStatement("∀ (a11 a12 a13 a21 a22 a23 a31 a32 a33 b11 b12 b13 b21 b22 b23 b31 b32 b33 c11 c12 c13 c21 c22 c23 c31 c32 c33 : Int),\n  let ab11 := a11 * b11 + a12 * b21 + a13 * b31\n  let ab12 := a11 * b12 + a12 * b22 + a13 * b32\n  let ab13 := a11 * b13 + a12 * b23 + a13 * b33\n  let ab21 := a21 * b11 + a22 * b21 + a23 * b31\n  let ab22 := a21 * b12 + a22 * b22 + a23 * b32\n  let ab23 := a21 * b13 + a22 * b23 + a23 * b33\n  let ab31 := a31 * b11 + a32 * b21 + a33 * b31\n  let ab32 := a31 * b12 + a32 * b22 + a33 * b32\n  let ab33 := a31 * b13 + a32 * b23 + a33 * b33\n  let ac11 := a11 * c11 + a12 * c21 + a13 * c31\n  let ac12 := a11 * c12 + a12 * c22 + a13 * c32\n  let ac13 := a11 * c13 + a12 * c23 + a13 * c33\n  let ac21 := a21 * c11 + a22 * c21 + a23 * c31\n  let ac22 := a21 * c12 + a22 * c22 + a23 * c32\n  let ac23 := a21 * c13 + a22 * c23 + a23 * c33\n  let ac31 := a31 * c11 + a32 * c21 + a33 * c31\n  let ac32 := a31 * c12 + a32 * c22 + a33 * c32\n  let ac33 := a31 * c13 + a32 * c23 + a33 * c33\n  (ab11 * c11 + ab12 * c21 + ab13 * c31) + (ab21 * c12 + ab22 * c22 + ab23 * c32) + (ab31 * c13 + ab32 * c23 + ab33 * c33) =\n  (ac11 * b11 + ac12 * b21 + ac13 * b31) + (ac21 * b12 + ac22 * b22 + ac23 * b32) + (ac31 * b13 + ac32 * b23 + ac33 * b33)"),
		},
		{
			name: "reject_rat_adjugate_missing_det_nz",
			stmt: normalizeBenchmarkStatement("∀ (a11 a12 a21 a22 : Rat),\n  let det := a11 * a22 - a12 * a21\n  a11 * (a22 / det) + a12 * (-a21 / det) = 1"),
		},
		{
			name: "reject_false_letrec_kadane_neg_cur",
			stmt: normalizeBenchmarkStatement("let rec kadaneCur : List Int → Int → Int\n  | [], cur => cur\n  | x :: xs, cur => kadaneCur xs (if cur + x ≤ 0 then 0 else cur + x)\n∀ (xs : List Int) (cur : Int), 0 ≤ kadaneCur xs cur"),
		},
		{
			name: "reject_false_letrec_isort_drop",
			stmt: normalizeBenchmarkStatement("let rec badIns : Int → List Int → List Int\n  | _, [] => []\n  | x, y :: ys => y :: badIns x ys\nlet rec badSort : List Int → List Int\n  | [] => []\n  | x :: xs => badIns x (badSort xs)\n∀ (xs : List Int), (badSort xs).length = xs.length"),
		},
	}
	for _, tc := range rejects {
		t.Run(tc.name, func(t *testing.T) {
			if body, ok := SynthesizeAlgebraListProofForTheorem(tc.name, tc.stmt); ok {
				t.Fatalf("SynthesizeAlgebraListProofForTheorem must NOT claim %s, got:\n%s", tc.name, body)
			}
		})
	}
}

func TestAlgebraListWave2Stair38(t *testing.T) {
	leanBin := findLeanBinary(t)
	ctx, cancel := context.WithTimeout(context.Background(), 3*time.Minute)
	defer cancel()

	cases := []struct {
		name string
		stmt string
	}{
		{
			name: "w2_aff_f5_semidirect",
			stmt: normalizeBenchmarkStatement("structure AffF5 where\n  scale : Fin 4\n  shift : Fin 5\nlet unitVal := fun (s : Fin 4) =>\n  if s.val == 0 then 1 else if s.val == 1 then 2 else if s.val == 2 then 4 else 3\nlet mulAff := fun x y : AffF5 =>\n  AffF5.mk ⟨(x.scale.val + y.scale.val) % 4, Nat.mod_lt _ (by decide)⟩\n    ⟨(x.shift.val + unitVal x.scale * y.shift.val) % 5, Nat.mod_lt _ (by decide)⟩\n∀ (a b c : AffF5),\n  mulAff (mulAff a b) c = mulAff a (mulAff b c) ∧\n  (a.scale.val ≠ 0 → mulAff a (mulAff a (mulAff a a)) = AffF5.mk ⟨0, by decide⟩ ⟨0, by decide⟩)"),
		},
		{
			name: "w2_aff_f5_prod_derived",
			stmt: normalizeBenchmarkStatement("let u5 := fun (s : Fin 4) =>\n  if s.val == 0 then 1 else if s.val == 1 then 2 else if s.val == 2 then 4 else 3\nlet mulF20 := fun (x y : Fin 4 × Fin 5) =>\n  (⟨(x.1.val + y.1.val) % 4, Nat.mod_lt _ (by decide)⟩,\n   ⟨(x.2.val + u5 x.1 * y.2.val) % 5, Nat.mod_lt _ (by decide)⟩)\nlet invF20 := fun (x : Fin 4 × Fin 5) =>\n  let sInv : Fin 4 := ⟨(4 - x.1.val) % 4, Nat.mod_lt _ (by decide)⟩\n  (sInv, ⟨(5 - (u5 sInv * x.2.val) % 5) % 5, Nat.mod_lt _ (by decide)⟩)\n∀ (x y : Fin 4 × Fin 5),\n  (mulF20 (invF20 x) x = (⟨0, by decide⟩, ⟨0, by decide⟩)) ∧\n  (mulF20 (invF20 x) (mulF20 (invF20 y) (mulF20 x y))).1.val = 0"),
		},
		{
			name: "w2_poly_struct_quaternion",
			stmt: normalizeBenchmarkStatement("structure QuatZ where\n  w : Int\n  x : Int\n  y : Int\n  z : Int\nlet qMul := fun a b : QuatZ =>\n  QuatZ.mk\n    (a.w * b.w - a.x * b.x - a.y * b.y - a.z * b.z)\n    (a.w * b.x + a.x * b.w + a.y * b.z - a.z * b.y)\n    (a.w * b.y - a.x * b.z + a.y * b.w + a.z * b.x)\n    (a.w * b.z + a.x * b.y - a.y * b.x + a.z * b.w)\nlet qConj := fun a : QuatZ => QuatZ.mk a.w (-a.x) (-a.y) (-a.z)\nlet qNorm := fun a : QuatZ => a.w * a.w + a.x * a.x + a.y * a.y + a.z * a.z\n∀ (p q r : QuatZ),\n  qMul (qMul p q) r = qMul p (qMul q r) ∧\n  qConj (qMul p q) = qMul (qConj q) (qConj p) ∧\n  qNorm (qMul p q) = qNorm p * qNorm q"),
		},
		{
			name: "w2_poly_struct_gaussian",
			stmt: normalizeBenchmarkStatement("structure GaussZ where\n  re : Int\n  im : Int\nlet gMul := fun a b : GaussZ => GaussZ.mk (a.re * b.re - a.im * b.im) (a.re * b.im + a.im * b.re)\nlet gNorm := fun a : GaussZ => a.re * a.re + a.im * a.im\n∀ (u v : GaussZ),\n  gMul u v = gMul v u ∧ gNorm (gMul u v) = gNorm u * gNorm v"),
		},
		{
			name: "w2_normal_comm_subgroup",
			stmt: "∀ (G : Type) (mul : G → G → G) (e : G) (inv : G → G) (N : G → Prop),\n  (∀ a b c : G, mul (mul a b) c = mul a (mul b c)) →\n  (∀ a : G, mul e a = a ∧ mul a e = a) →\n  (∀ a : G, mul (inv a) a = e ∧ mul a (inv a) = e) →\n  N e →\n  (∀ u v : G, N u → N v → N (mul u v)) →\n  (∀ u : G, N u → N (inv u)) →\n  (∀ x y : G, N (mul (inv x) (mul (inv y) (mul x y)))) →\n  (∀ g n : G, N n → N (mul (inv g) (mul n g))) ∧\n  (∀ x y : G, N (mul (inv (mul y x)) (mul x y)))",
		},
		{
			name: "w2_commutator_conj_inv",
			stmt: normalizeBenchmarkStatement("∀ (G : Type) (mul : G → G → G) (e : G) (inv : G → G),\n  (∀ a b c : G, mul (mul a b) c = mul a (mul b c)) →\n  (∀ a : G, mul e a = a ∧ mul a e = a) →\n  (∀ a : G, mul (inv a) a = e ∧ mul a (inv a) = e) →\n  let conj := fun g u : G => mul (inv g) (mul u g)\n  let comm := fun u v : G => mul (inv u) (mul (inv v) (mul u v))\n  ∀ (x y z : G), mul (comm x y) (comm y x) = e ∧ conj z (comm x y) = comm (conj z x) (conj z y)"),
		},
		{
			name: "w2_group_hom_kernel",
			stmt: "∀ (G H : Type) (mulG : G → G → G) (eG : G) (invG : G → G)\n  (mulH : H → H → H) (eH : H) (invH : H → H) (φ : G → H),\n  (∀ a b c : G, mulG (mulG a b) c = mulG a (mulG b c)) →\n  (∀ a : G, mulG eG a = a ∧ mulG a eG = a) →\n  (∀ a : G, mulG (invG a) a = eG ∧ mulG a (invG a) = eG) →\n  (∀ a b c : H, mulH (mulH a b) c = mulH a (mulH b c)) →\n  (∀ a : H, mulH eH a = a ∧ mulH a eH = a) →\n  (∀ a : H, mulH (invH a) a = eH ∧ mulH a (invH a) = eH) →\n  (∀ x y : G, φ (mulG x y) = mulH (φ x) (φ y)) →\n  (∀ g x : G, φ x = eH → φ (mulG g (mulG x (invG g))) = eH) ∧\n  ((∀ x : G, φ x = eH → x = eG) ↔ (∀ x y : G, φ x = φ y → x = y))",
		},
		{
			name: "w2_dedekind_modular",
			stmt: "∀ (G : Type) (mul : G → G → G) (e : G) (inv : G → G) (H K L : G → Prop),\n  (∀ a b c : G, mul (mul a b) c = mul a (mul b c)) →\n  (∀ a : G, mul e a = a ∧ mul a e = a) →\n  (∀ a : G, mul (inv a) a = e ∧ mul a (inv a) = e) →\n  (∀ u v : G, L u → L v → L (mul u v)) →\n  (∀ u : G, L u → L (inv u)) →\n  (∀ h : G, H h → L h) →\n  ∀ (g : G), ((∃ h k : G, H h ∧ K k ∧ g = mul h k) ∧ L g) ↔\n    (∃ h k : G, H h ∧ (K k ∧ L k) ∧ g = mul h k)",
		},
		{
			name: "w2_ideal_congruence",
			stmt: "∀ (R : Type) (add mul : R → R → R) (neg : R → R) (zero : R) (I : R → Prop),\n  (∀ x y : R, add x y = add y x) →\n  (∀ x y z : R, add (add x y) z = add x (add y z)) →\n  (∀ x : R, add x zero = x ∧ add zero x = x) →\n  (∀ x : R, add x (neg x) = zero ∧ add (neg x) x = zero) →\n  (∀ x y z : R, mul x (add y z) = add (mul x y) (mul x z)) →\n  (∀ x y z : R, mul (add x y) z = add (mul x z) (mul y z)) →\n  (∀ x y : R, mul x (neg y) = neg (mul x y) ∧ mul (neg x) y = neg (mul x y)) →\n  I zero →\n  (∀ u v : R, I u → I v → I (add u v)) →\n  (∀ u : R, I u → I (neg u)) →\n  (∀ r u : R, I u → I (mul r u) ∧ I (mul u r)) →\n  ∀ (a1 a2 b1 b2 : R), I (add a1 (neg a2)) → I (add b1 (neg b2)) →\n    I (add (mul a1 b1) (neg (mul a2 b2)))",
		},
		{
			name: "w2_jacobson_quasi_inv",
			stmt: normalizeBenchmarkStatement("∀ (R : Type) (add mul : R → R → R) (neg : R → R) (zero one : R),\n  (∀ x y : R, add x y = add y x) →\n  (∀ x y z : R, add (add x y) z = add x (add y z)) →\n  (∀ x : R, add x zero = x ∧ add zero x = x) →\n  (∀ x : R, add x (neg x) = zero ∧ add (neg x) x = zero) →\n  (∀ x y z : R, mul (mul x y) z = mul x (mul y z)) →\n  (∀ x : R, mul one x = x ∧ mul x one = x) →\n  (∀ x y z : R, mul x (add y z) = add (mul x y) (mul x z)) →\n  (∀ x y z : R, mul (add x y) z = add (mul x z) (mul y z)) →\n  (∀ x y : R, mul x (neg y) = neg (mul x y) ∧ mul (neg x) y = neg (mul x y)) →\n  ∀ (a b u : R),\n    mul (add one (neg (mul a b))) u = one →\n    mul u (add one (neg (mul a b))) = one →\n    let v := add one (mul b (mul u a))\n    mul (add one (neg (mul b a))) v = one ∧ mul v (add one (neg (mul b a))) = one"),
		},
		{
			name: "w2_mat4_pfaffian_square",
			stmt: normalizeBenchmarkStatement("∀ (p12 p13 p14 p23 p24 p34 : Int),\n  let det3 := fun a11 a12 a13 a21 a22 a23 a31 a32 a33 : Int =>\n    a11 * (a22 * a33 - a23 * a32) - a12 * (a21 * a33 - a23 * a31) + a13 * (a21 * a32 - a22 * a31)\n  let det4 :=\n    0 - p12 * det3 (-p12) p23 p24 (-p13) 0 p34 (-p14) (-p34) 0\n      + p13 * det3 (-p12) 0 p24 (-p13) (-p23) p34 (-p14) (-p24) 0\n      - p14 * det3 (-p12) 0 p23 (-p13) (-p23) 0 (-p14) (-p24) (-p34)\n  det4 = (p12 * p34 - p13 * p24 + p14 * p23) ^ 2 ∧ 0 ≤ det4"),
		},
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			synth, ok := SynthesizeAlgebraListProofForTheorem(tc.name, tc.stmt)
			if !ok {
				t.Fatalf("expected SynthesizeAlgebraListProofForTheorem to prove %s", tc.name)
			}
			if err := VerifyCandidateProofBody(synth); err != nil {
				t.Fatalf("anti-cheat failed for %s: %v\n%s", tc.name, err, synth)
			}
			out, err := ProveConjectureLoop(ctx, LeanConjecture{
				Name:               tc.name,
				Statement:          tc.stmt,
				Domain:             "algebra_matrices",
				MaxAttempts:        1,
				SkipCounterexample: true,
			}, NewLemmaLibrary(), OfflineTacticProposer{}, leanBin, t.TempDir())
			if err != nil {
				t.Fatalf("ProveConjectureLoop errored for %s: %v", tc.name, err)
			}
			if out.EpistemicStatus != "PROVED" || !out.VerifiedByLean || out.Attempts != 1 {
				t.Fatalf("expected PROVED for %s, got %+v\nsynth:\n%s", tc.name, out, synth)
			}
			if strings.Contains(out.Axioms, "sorryAx") || strings.Contains(out.Axioms, "ofReduceBool") || strings.Contains(out.Axioms, "trustCompiler") {
				t.Fatalf("forbidden axioms for %s: %s", tc.name, out.Axioms)
			}
		})
	}

	// Negative check: wrong quaternion norm sign must be rejected.
	badQuat := normalizeBenchmarkStatement("structure QuatBad where\n  w : Int\n  x : Int\nlet qBad := fun a b : QuatBad => QuatBad.mk (a.w * b.w - a.x * b.x) (a.w * b.x + a.x * b.w)\nlet qN := fun a : QuatBad => a.w * a.w - a.x * a.x\n∀ (p q : QuatBad), qN (qBad p q) = qN p * qN q")
	if body, ok := SynthesizeAlgebraListProofForTheorem("bad_quat", badQuat); ok {
		t.Fatalf("must reject false poly struct identity, got:\n%s", body)
	}
}
