package vade

import (
	"context"
	"strings"
	"testing"
	"time"
)

func TestHOQuantifierProvesAllFamiliesInLean(t *testing.T) {
	leanBin := findLeanBinary(t)
	ctx := context.Background()

	cases := []struct {
		name string
		stmt string
	}{
		{
			name: "hoq_galois_nat_mono_and_unit",
			stmt: "∀ (L R : Nat → Nat), (∀ (x y : Nat), L x ≤ y ↔ x ≤ R y) → ((∀ (a b : Nat), a ≤ b → L a ≤ L b) ∧ (∀ (x : Nat), x ≤ R (L x)))",
		},
		{
			name: "hoq_galois_int_counit_monoR_triangle",
			stmt: "∀ (F G : Int → Int), (∀ (u v : Int), F u ≤ v ↔ u ≤ G v) → ((∀ (y : Int), F (G y) ≤ y) ∧ (∀ (a b : Int), a ≤ b → G a ≤ G b) ∧ (∀ (x : Int), F (G (F x)) = F x) ∧ (∀ (y : Int), G (F (G y)) = G y))",
		},
		{
			name: "hoq_galois_flipped_ascii",
			stmt: "forall (R L : Nat -> Nat), (forall x y : Nat, x <= R y <-> L x <= y) -> (forall x : Nat, x <= R (L x))",
		},
		{
			name: "hoq_section_retraction_full",
			stmt: "∀ (α β : Type) (s : α → β) (r : β → α), (∀ (x : α), r (s x) = x) → ((∀ (x1 x2 : α), s x1 = s x2 → x1 = x2) ∧ (∀ (a : α), ∃ (b : β), r b = a) ∧ (∀ (b : β), s (r (s (r b))) = s (r b)))",
		},
		{
			name: "hoq_section_retraction_reversed_and_cube",
			stmt: "∀ (A B : Type) (r : B → A) (s : A → B), (∀ x : A, x = r (s x)) → ((∀ b : B, s (r (s (r (s (r b))))) = s (r b)) ∧ (∀ a : A, s (r (s a)) = s a))",
		},
		{
			name: "hoq_balanced_modulo_int",
			stmt: "∀ (a m : Int), m ≥ 2 → ∃ (q r : Int), a = m * q + r ∧ 2 * r ≤ m ∧ -m < 2 * r",
		},
		{
			name: "hoq_balanced_modulo_int_strict_upper",
			stmt: "∀ (x d : Int), d ≥ 1 → ∃ (q r : Int), d * q + r = x ∧ -d ≤ 2 * r ∧ 2 * r < d",
		},
		{
			name: "hoq_standard_modulo_int",
			stmt: "∀ (a m : Int), m ≥ 1 → ∃ (q r : Int), a = m * q + r ∧ 0 ≤ r ∧ r < m",
		},
		{
			name: "hoq_knaster_tarski_nat",
			stmt: "∀ (f : Nat → Nat) (B : Nat), (∀ (x y : Nat), x ≤ y → f x ≤ f y) → (∀ (x : Nat), x ≤ B → f x ≤ B) → ∃ (z : Nat), z ≤ B ∧ f z = z",
		},
		{
			name: "hoq_knaster_tarski_swapped_binders_and_hyps",
			stmt: "∀ (N : Nat) (h : Nat → Nat), (∀ x : Nat, x ≤ N → h x ≤ N) → (∀ a b : Nat, a ≤ b → h a ≤ h b) → ∃ p : Nat, h p = p ∧ p ≤ N",
		},
		{
			name: "hoq_bool_endomorphism_cube",
			stmt: "∀ (f : Bool → Bool) (b : Bool), f (f (f b)) = f b",
		},
		{
			name: "hoq_bool_endomorphism_fourth_eq_sq",
			stmt: "∀ (g : Bool → Bool) (x : Bool), g (g (g (g x))) = g (g x)",
		},
		{
			name: "hoq_bool_two_endomorphism_assoc_check",
			stmt: "∀ (f : Bool → Bool) (b : Bool), f (f (f (f (f b)))) = f b",
		},
		{
			name: "hoq_bool_endomorphism_fix_or_cycle",
			stmt: "∀ (f : Bool → Bool), (∀ x : Bool, f (f x) = x) ∨ (∀ x : Bool, f (f x) = f x)",
		},
		{
			name: "hoq_pigeonhole_bool_window3",
			stmt: "∀ (f : Nat → Bool) (n : Nat), ∃ (i j : Nat), n ≤ i ∧ i < j ∧ j ≤ n + 2 ∧ f i = f j",
		},
		{
			name: "hoq_pigeonhole_bool_shifted_window",
			stmt: "∀ (k : Nat) (seq : Nat → Bool), ∃ (i j : Nat), k + 5 ≤ i ∧ i < j ∧ j ≤ k + 8 ∧ seq j = seq i",
		},
		{
			name: "hoq_discrete_ivt_up_weak_strict",
			stmt: "∀ (g : Nat → Int) (N : Nat), g 0 ≤ 0 → 0 < g (N + 1) → ∃ (k : Nat), k ≤ N ∧ g k ≤ 0 ∧ 0 < g (k + 1)",
		},
		{
			name: "hoq_discrete_ivt_up_ltN_nonzero_thresh",
			stmt: "∀ (N : Nat) (g : Nat → Int), g 0 < 5 → 5 ≤ g N → ∃ (k : Nat), k < N ∧ g k < 5 ∧ 5 ≤ g (k + 1)",
		},
		{
			name: "hoq_discrete_ivt_down_crossing",
			stmt: "∀ (g : Nat → Int) (N : Nat), 0 < g 0 → g (N + 1) ≤ 0 → ∃ (k : Nat), k ≤ N ∧ 0 < g k ∧ g (k + 1) ≤ 0",
		},
		{
			name: "hoq_cantor_diagonal_prop",
			stmt: "∀ (α : Type) (φ : α → (α → Prop)), ¬ (∀ (P : α → Prop), ∃ (a : α), ∀ (x : α), φ a x ↔ P x)",
		},
		{
			name: "hoq_cantor_diagonal_prop_imp_false",
			stmt: "∀ (U : Type) (R : U → U → Prop), (∀ (Q : U → Prop), ∃ (u : U), ∀ (v : U), Q v ↔ R u v) → False",
		},
		{
			name: "hoq_cantor_diagonal_bool",
			stmt: "∀ (α : Type) (φ : α → α → Bool), ¬ (∀ (f : α → Bool), ∃ (a : α), ∀ (x : α), φ a x = f x)",
		},
		{
			name: "hoq_cantor_diagonal_dual_positive",
			stmt: "∀ (α : Type) (φ : α → α → Prop), ∃ (P : α → Prop), ∀ (a : α), ∃ (x : α), ¬ (φ a x ↔ P x)",
		},
		{
			name: "hoq_binder_hygiene_collision_names",
			stmt: "∀ (f : Nat → Nat) (B : Nat), (∀ (x y : Nat), x ≤ y → f x ≤ f y) → (∀ (_ho_x : Nat), _ho_x ≤ B → f _ho_x ≤ B) → ∃ (z : Nat), z ≤ B ∧ f z = z",
		},
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			tac, ok := SynthesizeHOQuantifierProof(tc.stmt)
			if !ok {
				t.Fatalf("SynthesizeHOQuantifierProof declined %q", tc.stmt)
			}
			if err := VerifyCandidateProofBody(tac); err != nil {
				t.Fatalf("anti-cheat guard rejected tactic: %v\n%s", err, tac)
			}
			out, err := ProveConjectureLoop(ctx, LeanConjecture{
				Name:               tc.name,
				Statement:          tc.stmt,
				Domain:             "quantifier_higher_order",
				MaxAttempts:        1,
				SkipCounterexample: true,
			}, NewLemmaLibrary(), OfflineTacticProposer{}, leanBin, t.TempDir())
			if err != nil {
				t.Fatalf("ProveConjectureLoop errored: %v", err)
			}
			if out.EpistemicStatus != "PROVED" || !out.VerifiedByLean || out.Attempts != 1 {
				t.Fatalf("expected PROVED on attempt 1, got %+v\ntactic:\n%s", out, tac)
			}
			if strings.Contains(out.Axioms, "sorryAx") || strings.Contains(out.Axioms, "ofReduceBool") || strings.Contains(out.Axioms, "trustCompiler") {
				t.Fatalf("disallowed axiom in %q: %s", tc.name, out.Axioms)
			}
		})
	}
}

func TestHOQuantifierRejectsFalseAndOutOfScopeClaims(t *testing.T) {
	rejects := []string{
		// False Bool endomorphism (involution)
		"∀ (f : Bool → Bool) (b : Bool), f (f b) = b",
		// False Knaster-Tarski missing monotonicity
		"∀ (f : Nat → Nat) (B : Nat), B ≥ 1 → (∀ (x : Nat), x ≤ B → f x ≤ B) → ∃ (z : Nat), z ≤ B ∧ f z = z",
		// False discrete IVT claiming exact zero
		"∀ (g : Nat → Int) (N : Nat), g 0 < 0 → 0 < g (N + 1) → ∃ (k : Nat), k ≤ N + 1 ∧ g k = 0",
		// False Skolem bounded shift
		"∀ (R : Nat → Nat → Prop), (∀ (x : Nat), ∃ (y : Nat), R x y) → ∃ (s : Nat), ∀ (x : Nat), R x (x + s) ∨ R x s",
		// False pigeonhole window of size 2
		"∀ (f : Nat → Bool) (n : Nat), ∃ (i j : Nat), n ≤ i ∧ i < j ∧ j ≤ n + 1 ∧ f i = f j",
		// False Galois connection (flipped polarity)
		"∀ (L R : Nat → Nat), (∀ (x y : Nat), L x ≤ y ↔ R y ≤ x) → (∀ (x : Nat), x ≤ R (L x))",
		// False balanced modulo interval too narrow
		"∀ (a m : Int), m ≥ 2 → ∃ (q r : Int), a = m * q + r ∧ 2 * r < m ∧ -m < 2 * r",
		// Out of scope: non-Galois, linear arithmetic
		"∀ a b : Nat, a + b = b + a",
		"∀ (f : Nat → Nat) (x : Nat), f (f x) = f x",
	}
	for _, stmt := range rejects {
		if tac, ok := SynthesizeHOQuantifierProof(stmt); ok {
			t.Fatalf("SynthesizeHOQuantifierProof must reject %q, got:\n%s", stmt, tac)
		}
	}
}

func TestHOQuantifierWave2Stair38(t *testing.T) {
	leanBin := findLeanBinary(t)
	ctx, cancel := context.WithTimeout(context.Background(), 3*time.Minute)
	defer cancel()

	cases := []struct {
		name string
		stmt string
	}{
		{
			name: "w2_kt_lfp",
			stmt: "∀ (α : Type) (F : (α → Prop) → (α → Prop)),\n  (∀ P Q : α → Prop, (∀ x : α, P x → Q x) → (∀ x : α, F P x → F Q x)) →\n  let lfp : α → Prop := fun x => ∀ P : α → Prop, (∀ y : α, F P y → P y) → P x\n  (∀ x : α, F lfp x ↔ lfp x) ∧\n  (∀ Q : α → Prop, (∀ y : α, F Q y ↔ Q y) → ∀ x : α, lfp x → Q x)",
		},
		{
			name: "w2_kt_gfp",
			stmt: "∀ (α : Type) (F : (α → Prop) → (α → Prop)),\n  (∀ P Q : α → Prop, (∀ x : α, P x → Q x) → (∀ x : α, F P x → F Q x)) →\n  let gfp : α → Prop := fun x => ∃ P : α → Prop, (∀ y : α, P y → F P y) ∧ P x\n  (∀ x : α, gfp x ↔ F gfp x) ∧\n  (∀ Q : α → Prop, (∀ y : α, Q y → F Q y) → ∀ x : α, Q x → gfp x)",
		},
		{
			name: "w2_csb_graph",
			stmt: "∀ (α β : Type) (f : α → β) (g : β → α),\n  (∀ x1 x2 : α, f x1 = f x2 → x1 = x2) →\n  (∀ y1 y2 : β, g y1 = g y2 → y1 = y2) →\n  ∃ (R : α → β → Prop),\n    (∀ x : α, ∃ y : β, R x y ∧ ∀ y' : β, R x y' → y' = y) ∧\n    (∀ y : β, ∃ x : α, R x y ∧ ∀ x' : α, R x' y → x' = x)",
		},
		{
			name: "w2_tarski_envelope",
			stmt: "∀ (α : Type) (cl : (α → Prop) → (α → Prop)),\n  (∀ A : α → Prop, ∀ x : α, A x → cl A x) →\n  (∀ A B : α → Prop, (∀ x : α, A x → B x) → (∀ x : α, cl A x → cl B x)) →\n  (∀ A : α → Prop, ∀ x : α, cl (cl A) x → cl A x) →\n  ∀ (A : α → Prop) (x : α),\n    cl A x ↔ (∀ K : α → Prop, (∀ z : α, cl K z → K z) → (∀ z : α, A z → K z) → K x)",
		},
		{
			name: "w2_galois_closure",
			stmt: "∀ (α β : Type) (L : (α → Prop) → (β → Prop)) (R : (β → Prop) → (α → Prop)),\n  (∀ (A : α → Prop) (B : β → Prop), (∀ y : β, L A y → B y) ↔ (∀ x : α, A x → R B x)) →\n  ∀ (A : α → Prop),\n    (∀ x : α, A x → R (L A) x) ∧\n    (∀ x : α, R (L (R (L A))) x ↔ R (L A) x) ∧\n    (∀ y : β, L (R (L A)) y ↔ L A y)",
		},
		{
			name: "w2_wf_lex_ind",
			stmt: "∀ (P : Nat → Nat → Prop),\n  (∀ a b : Nat,\n    (∀ a' b' : Nat, (a' < a ∨ (a' = a ∧ b' < b)) → P a' b') → P a b) →\n  ∀ a b : Nat, P a b",
		},
		{
			name: "w2_wf_no_inf_lex",
			stmt: "∀ (f : Nat → Nat × Nat),\n  ∃ k : Nat,\n    ¬ ((f (k + 1)).1 < (f k).1 ∨ ((f (k + 1)).1 = (f k).1 ∧ (f (k + 1)).2 < (f k).2))",
		},
		{
			name: "w2_cauchy_stab_nat",
			stmt: "∀ (f : Nat → Nat) (B : Nat),\n  (∀ n : Nat, f n ≤ f (n + 1)) →\n  (∀ n : Nat, f n ≤ B) →\n  ∃ N : Nat, ∀ m : Nat, m ≥ N → f m = f N",
		},
		{
			name: "w2_bool_cofinal",
			stmt: "∀ (f : Nat → Bool),\n  ∃ b : Bool, ∀ N : Nat, ∃ m : Nat, m ≥ N ∧ f m = b",
		},
		{
			name: "w2_fin3_inf_php",
			stmt: "∀ (f : Nat → Fin 3),\n  ∃ c : Fin 3, ∀ N : Nat, ∃ m : Nat, m ≥ N ∧ f m = c",
		},
		{
			name: "w2_well_ordering_min",
			stmt: "∀ (P : Nat → Prop),\n  (∃ n : Nat, P n) → ∃ m : Nat, P m ∧ ∀ k : Nat, P k → m ≤ k",
		},
		{
			name: "w2_fin4_to_fin3_php",
			stmt: "∀ (f : Fin 4 → Fin 3),\n  ∃ (i j : Fin 4), i ≠ j ∧ f i = f j",
		},
		{
			name: "w2_fin3_inj_iff_surj",
			stmt: "∀ (f : Fin 3 → Fin 3),\n  (∀ x y : Fin 3, f x = f y → x = y) ↔ (∀ z : Fin 3, ∃ x : Fin 3, f x = z)",
		},
		{
			name: "w2_fin3_inj_pow6",
			stmt: "∀ (f : Fin 3 → Fin 3),\n  (∀ x y : Fin 3, f x = f y → x = y) →\n  ∀ x : Fin 3, f (f (f (f (f (f x))))) = x",
		},
		{
			name: "w2_preimage_image",
			stmt: "∀ (α β : Type) (f : α → β),\n  let img := fun (A : α → Prop) (y : β) => ∃ x : α, A x ∧ f x = y\n  let pre := fun (B : β → Prop) (x : α) => B (f x)\n  ((∀ x1 x2 : α, f x1 = f x2 → x1 = x2) ↔\n    (∀ (A : α → Prop) (x : α), pre (img A) x ↔ A x)) ∧\n  ((∀ y : β, ∃ x : α, f x = y) ↔\n    (∀ (B : β → Prop) (y : β), img (pre B) y ↔ B y))",
		},
		{
			name: "w2_lawvere_fixpoint",
			stmt: "∀ (α β : Type) (Φ : α → α → β) (σ : β → β),\n  (∀ g : α → β, ∃ a : α, ∀ x : α, Φ a x = g x) →\n  ∃ b : β, σ b = b",
		},
		{
			name: "w2_tc_idempotent",
			stmt: "∀ (α : Type) (R : α → α → Prop),\n  let tc := fun (S : α → α → Prop) (x y : α) =>\n    ∀ T : α → α → Prop,\n      (∀ a b : α, S a b → T a b) →\n      (∀ a b c : α, T a b → T b c → T a c) →\n      T x y\n  (∀ x y : α, R x y → tc R x y) ∧\n  (∀ x y z : α, tc R x y → tc R y z → tc R x z) ∧\n  (∀ x y : α, tc (tc R) x y ↔ tc R x y)",
		},
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			tac, ok := SynthesizeHOQuantifierProof(tc.stmt)
			if !ok {
				t.Fatalf("expected SynthesizeHOQuantifierProof to prove %s", tc.name)
			}
			if err := VerifyCandidateProofBody(tac); err != nil {
				t.Fatalf("anti-cheat failed for %s: %v\n%s", tc.name, err, tac)
			}
			out, err := ProveConjectureLoop(ctx, LeanConjecture{
				Name:               tc.name,
				Statement:          tc.stmt,
				Domain:             "quantifier_higher_order",
				MaxAttempts:        1,
				SkipCounterexample: true,
			}, NewLemmaLibrary(), OfflineTacticProposer{}, leanBin, t.TempDir())
			if err != nil {
				t.Fatalf("ProveConjectureLoop errored for %s: %v", tc.name, err)
			}
			if out.EpistemicStatus != "PROVED" || !out.VerifiedByLean || out.Attempts != 1 {
				t.Fatalf("expected PROVED for %s, got %+v\ntactic:\n%s", tc.name, out, tac)
			}
			if strings.Contains(out.Axioms, "sorryAx") || strings.Contains(out.Axioms, "ofReduceBool") || strings.Contains(out.Axioms, "trustCompiler") {
				t.Fatalf("disallowed axiom in %q: %s", tc.name, out.Axioms)
			}
		})
	}

	// False HO claims MUST be rejected!
	rejects := []string{
		"∀ (f : Fin 3 → Fin 3), (∀ x y : Fin 3, f x = f y → x = y) → ∀ x : Fin 3, f (f (f (f x))) = x",
		"∀ (f : Fin 3 → Fin 3), ∃ (i j : Fin 3), i ≠ j ∧ f i = f j",
		"∀ (f : Nat → Nat), (∀ x y : Nat, f x = f y → x = y) → ∀ z : Nat, ∃ x : Nat, f x = z",
	}
	for _, stmt := range rejects {
		if tac, ok := SynthesizeHOQuantifierProof(stmt); ok {
			t.Fatalf("must reject false HO claim %q, got:\n%s", stmt, tac)
		}
	}
}
