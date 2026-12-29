package vade

import (
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"
)

func requireStair38Lean(t *testing.T) string {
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

func TestCounterexampleStair38AllTrapClassesAndLeanVerification(t *testing.T) {
	leanBin := requireStair38Lean(t)
	tmpDir := t.TempDir()

	cases := []struct {
		name string
		stmt string
	}{
		{
			name: "lex_weighted_ranking",
			stmt: "∀ (a b a' b' : Nat), (a' < a ∨ (a' = a ∧ b' < b)) → 2 * a' + b' < 2 * a + b",
		},
		{
			name: "poly_primality_2n2_plus_29",
			stmt: "∀ (n d : Nat), 1 < d → d < 2 * n * n + 29 → (2 * n * n + 29) % d ≠ 0",
		},
		{
			name: "pell_d13_bound",
			stmt: "∀ (x y : Nat), y > 0 → x * x ≠ 1 + 13 * y * y",
		},
		{
			name: "euler_sqrt_converse_mod15",
			stmt: "∀ (a : Int), a % 3 ≠ 0 → a % 5 ≠ 0 → (a * a - 1) % 15 = 0 → ∃ (x : Int), (x * x - a) % 15 = 0",
		},
		{
			name: "piecewise_rat_abs_max",
			stmt: "let absR := fun (u : Rat) => if 0 ≤ u then u else -u; let maxR := fun (u v : Rat) => if u ≤ v then v else u; ∀ (x y z : Rat), maxR (absR (x + y + z)) (maxR (absR (x + y - z)) (absR (x - y + z))) = absR x + absR y + absR z",
		},
		{
			name: "markov_norm_rat",
			stmt: "∀ (p q x y : Rat), 0 < p → p < 1 → 0 < q → q < 1 → let x' := (1 - p) * x + p * y; let y' := (1 - q) * x + q * y; x' ^ 2 + y' ^ 2 ≤ x ^ 2 + y ^ 2",
		},
		{
			name: "group_exp4_noncentral_squares",
			stmt: "∀ (G : Type) (mul : G → G → G) (e : G) (inv : G → G), (∀ a b c : G, mul (mul a b) c = mul a (mul b c)) → (∀ a : G, mul e a = a ∧ mul a e = a) → (∀ a : G, mul (inv a) a = e ∧ mul a (inv a) = e) → (∀ g : G, mul (mul g g) (mul g g) = e) → ∀ (x y : G), mul (mul x x) y = mul y (mul x x)",
		},
		{
			name: "ring_sum_sq_zero_cube",
			stmt: "∀ (R : Type) (add mul : R → R → R) (neg : R → R) (zero one : R), (∀ x y : R, add x y = add y x) → (∀ x y z : R, add (add x y) z = add x (add y z)) → (∀ x : R, add x zero = x ∧ add zero x = x) → (∀ x : R, add x (neg x) = zero ∧ add (neg x) x = zero) → (∀ x y z : R, mul (mul x y) z = mul x (mul y z)) → (∀ x : R, mul one x = x ∧ mul x one = x) → (∀ x y z : R, mul x (add y z) = add (mul x y) (mul x z)) → (∀ x y z : R, mul (add x y) z = add (mul x z) (mul y z)) → ∀ (a b : R), mul a a = zero → mul b b = zero → mul (add a b) (mul (add a b) (add a b)) = zero",
		},
		{
			name: "ring_dedekind_finite",
			stmt: "∀ (R : Type) (add mul : R → R → R) (neg : R → R) (zero one : R), (∀ x y : R, add x y = add y x) → (∀ x y z : R, add (add x y) z = add x (add y z)) → (∀ x : R, add x zero = x ∧ add zero x = x) → (∀ x : R, add x (neg x) = zero ∧ add (neg x) x = zero) → (∀ x y z : R, mul (mul x y) z = mul x (mul y z)) → (∀ x : R, mul one x = x ∧ mul x one = x) → (∀ x y z : R, mul x (add y z) = add (mul x y) (mul x z)) → (∀ x y z : R, mul (add x y) z = add (mul x z) (mul y z)) → ∀ (a b : R), mul a b = one → mul b a = one",
		},
		{
			name: "normal_subgroup_nontransitive",
			stmt: "∀ (G : Type) (mul : G → G → G) (e : G) (inv : G → G) (H K : G → Prop), (∀ a b c : G, mul (mul a b) c = mul a (mul b c)) → (∀ a : G, mul e a = a ∧ mul a e = a) → (∀ a : G, mul (inv a) a = e ∧ mul a (inv a) = e) → H e → K e → (∀ u v : G, H u → H v → H (mul u v)) → (∀ u : G, H u → H (inv u)) → (∀ u v : G, K u → K v → K (mul u v)) → (∀ u : G, K u → K (inv u)) → (∀ k : G, K k → H k) → (∀ g h : G, H h → H (mul (inv g) (mul h g))) → (∀ h k : G, H h → K k → K (mul (inv h) (mul k h))) → ∀ (g k : G), K k → K (mul (inv g) (mul k g))",
		},
		{
			name: "mat4_naive_block_det",
			stmt: "∀ (a11 a12 a21 a22 b11 b12 b21 b22 c11 c12 c21 c22 d11 d12 d21 d22 : Int), let det3 := fun m11 m12 m13 m21 m22 m23 m31 m32 m33 : Int => m11 * (m22 * m33 - m23 * m32) - m12 * (m21 * m33 - m23 * m31) + m13 * (m21 * m32 - m22 * m31); let det4 := a11 * det3 a22 b21 b22 c12 d11 d12 c22 d21 d22 - a12 * det3 a21 b21 b22 c11 d11 d12 c21 d21 d22 + b11 * det3 a21 a22 b22 c11 c12 d12 c21 c22 d22 - b12 * det3 a21 a22 b21 c11 c12 d11 c21 c22 d21; let p11 := (a11 * d11 + a12 * d21) - (b11 * c11 + b12 * c21); let p12 := (a11 * d12 + a12 * d22) - (b11 * c12 + b12 * c22); let p21 := (a21 * d11 + a22 * d21) - (b21 * c11 + b22 * c21); let p22 := (a21 * d12 + a22 * d22) - (b21 * c12 + b22 * c22); det4 = p11 * p22 - p12 * p21",
		},
		{
			name: "adt_stack_vm_sub",
			stmt: "inductive ExprA where\n  | lit : Int → ExprA\n  | add : ExprA → ExprA → ExprA\n  | sub : ExprA → ExprA → ExprA\ninductive InstrA where\n  | push : Int → InstrA\n  | addOp : InstrA\n  | subOp : InstrA\nlet rec evalA : ExprA → Int\n  | .lit n => n\n  | .add a b => evalA a + evalA b\n  | .sub a b => evalA a - evalA b\nlet rec compA : ExprA → List InstrA\n  | .lit n => [.push n]\n  | .add a b => compA a ++ compA b ++ [.addOp]\n  | .sub a b => compA a ++ compA b ++ [.subOp]\nlet rec runA : List InstrA → List Int → List Int\n  | [], stk => stk\n  | .push n :: cs, stk => runA cs (n :: stk)\n  | .addOp :: cs, top :: nxt :: stk => runA cs ((top + nxt) :: stk)\n  | .subOp :: cs, top :: nxt :: stk => runA cs ((top - nxt) :: stk)\n  | _ :: _, stk => stk\n∀ (e : ExprA), runA (compA e) [] = [evalA e]",
		},
		{
			name: "option_orelse_dist",
			stmt: "let optOr := fun (a b : Option Int) => match a with | some v => some v | none => b; ∀ (m1 m2 : Option Int) (f : Int → Option Int), Option.bind (optOr m1 m2) f = optOr (Option.bind m1 f) (Option.bind m2 f)",
		},
		{
			name: "list_adj_compress",
			stmt: "let rec compAdj : List Int → List Int | [] => [] | [x] => [x] | x :: y :: rest => if x == y then compAdj (y :: rest) else x :: compAdj (y :: rest); let rec cntVal : Int → List Int → Nat | _, [] => 0 | q, x :: xs => (if q == x then 1 else 0) + cntVal q xs; ∀ (xs : List Int) (q : Int), cntVal q (compAdj xs) ≤ 1",
		},
		{
			name: "list_merge_comm",
			stmt: "let rec mrg : List Int → List Int → List Int | [], ys => ys | xs, [] => xs | x :: xs, y :: ys => if x ≤ y then x :: mrg xs (y :: ys) else y :: mrg (x :: xs) ys; ∀ (xs ys : List Int), mrg xs ys = mrg ys xs",
		},
		{
			name: "ramsey_k5_2color",
			stmt: "∀ (red : Fin 5 → Fin 5 → Bool), (∀ x y : Fin 5, red x y = red y x) → ∃ (u v w : Fin 5), u ≠ v ∧ v ≠ w ∧ u ≠ w ∧ ((red u v = true ∧ red v w = true ∧ red u w = true) ∨ (red u v = false ∧ red v w = false ∧ red u w = false))",
		},
		{
			name: "bipartite_2reg_c5",
			stmt: "∀ (adj : Fin 5 → Fin 5 → Bool), (∀ x : Fin 5, adj x x = false) → (∀ x y : Fin 5, adj x y = adj y x) → (∀ x y : Fin 5, x ≠ y → ∃ z : Fin 5, adj x z = true) → (∀ a b c : Fin 5, ¬ (adj a b = true ∧ adj b c = true ∧ adj c a = true)) → ∃ (col : Fin 5 → Bool), ∀ x y : Fin 5, adj x y = true → col x ≠ col y",
		},
		{
			name: "min_deg2_order6_diam3",
			stmt: "∀ (adj : Fin 6 → Fin 6 → Bool), (∀ x : Fin 6, adj x x = false) → (∀ x y : Fin 6, adj x y = adj y x) → (∀ x : Fin 6, ∃ y z : Fin 6, y ≠ z ∧ adj x y = true ∧ adj x z = true) → ∀ u v : Fin 6, u = v ∨ adj u v = true ∨ (∃ w : Fin 6, adj u w = true ∧ adj w v = true) ∨ (∃ w1 w2 : Fin 6, adj u w1 = true ∧ adj w1 w2 = true ∧ adj w2 v = true)",
		},
		{
			name: "hall_4x4_pair_fail",
			stmt: "∀ (G : Fin 4 → Fin 4 → Bool), (∀ i : Fin 4, ∃ j : Fin 4, G i j = true) → (∀ i1 i2 : Fin 4, i1 ≠ i2 → ∃ j1 j2 : Fin 4, j1 ≠ j2 ∧ (G i1 j1 = true ∨ G i2 j1 = true) ∧ (G i1 j2 = true ∨ G i2 j2 = true)) → (∀ j : Fin 4, ∃ i : Fin 4, G i j = true) → ∃ m0 m1 m2 m3 : Fin 4, m0 ≠ m1 ∧ m0 ≠ m2 ∧ m0 ≠ m3 ∧ m1 ≠ m2 ∧ m1 ≠ m3 ∧ m2 ≠ m3 ∧ G ⟨0, by decide⟩ m0 = true ∧ G ⟨1, by decide⟩ m1 = true ∧ G ⟨2, by decide⟩ m2 = true ∧ G ⟨3, by decide⟩ m3 = true",
		},
		{
			name: "ho_nat_inj_not_surj",
			stmt: "∀ (f : Nat → Nat), (∀ x y : Nat, f x = f y → x = y) → (∀ z : Nat, ∃ x : Nat, f x = z)",
		},
		{
			name: "ho_skolem_swap",
			stmt: "∀ (R : Nat → Nat → Prop), (∀ x : Nat, ∃ y : Nat, ∀ z : Nat, z ≤ x → R y z) → (∃ y : Nat, ∀ x : Nat, ∃ z : Nat, z ≥ x ∧ R y z)",
		},
		{
			name: "ho_tarski_union_fin3",
			stmt: "∀ (cl : (Fin 3 → Prop) → (Fin 3 → Prop)), (∀ A : Fin 3 → Prop, ∀ x : Fin 3, A x → cl A x) → (∀ A B : Fin 3 → Prop, (∀ x : Fin 3, A x → B x) → (∀ x : Fin 3, cl A x → cl B x)) → (∀ A : Fin 3 → Prop, ∀ x : Fin 3, cl (cl A) x → cl A x) → ∀ (A B : Fin 3 → Prop) (x : Fin 3), cl (fun z => A z ∨ B z) x → (cl A x ∨ cl B x)",
		},
		{
			name: "ho_fin3_inj_pow4",
			stmt: "∀ (f : Fin 3 → Fin 3), (∀ x y : Fin 3, f x = f y → x = y) → ∀ x : Fin 3, f (f (f (f x))) = x",
		},
		{
			name: "ho_preimage_image_roundtrip",
			stmt: "∀ (α β : Type) (f : α → β) (A : α → Prop) (x : α), (∃ x' : α, A x' ∧ f x' = f x) → A x",
		},
		{
			name: "moser_circle_regions",
			stmt: "let rec binom : Nat → Nat → Nat | 0, 0 => 1 | 0, _ + 1 => 0 | _ + 1, 0 => 1 | n + 1, k + 1 => binom n k + binom n (k + 1); ∀ (n : Nat), n ≥ 1 → 1 + binom n 2 + binom n 4 = 2 ^ (n - 1)",
		},
		{
			name: "kleene_fin3_osc",
			stmt: "let rec iterF : ((Fin 3 → Nat) → (Fin 3 → Nat)) → Nat → (Fin 3 → Nat) | _, 0 => fun _ => 0 | F, k + 1 => F (iterF F k); ∀ (F : (Fin 3 → Nat) → (Fin 3 → Nat)) (M : Nat), (∀ u : Fin 3 → Nat, ∀ i : Fin 3, F u i ≤ M) → ∃ s : Nat, ∀ i : Fin 3, iterF F (s + 1) i = iterF F s i",
		},
		{
			name: "heron_sqrt2_rat",
			stmt: "let rec heron2 : Nat → Rat | 0 => 2 | n + 1 => (heron2 n + 2 / heron2 n) / 2; ∃ (n : Nat), (heron2 n) ^ 2 = 2",
		},
		{
			name: "adt_local_order_not_sorted",
			stmt: "inductive ITree where\n  | empty : ITree\n  | node : ITree → Int → ITree → ITree\nlet rootLe := fun (t : ITree) (bound : Int) =>\n  match t with\n  | .empty => true\n  | .node _ v _ => decide (v ≤ bound)\nlet rootGe := fun (bound : Int) (t : ITree) =>\n  match t with\n  | .empty => true\n  | .node _ v _ => decide (bound ≤ v)\nlet rec locOrd : ITree → Bool\n  | .empty => true\n  | .node l v r => rootLe l v && rootGe v r && locOrd l && locOrd r\nlet rec inord : ITree → List Int\n  | .empty => []\n  | .node l v r => inord l ++ [v] ++ inord r\nlet rec isSrt : List Int → Bool\n  | [] => true\n  | [_] => true\n  | a :: b :: rest => decide (a ≤ b) && isSrt (b :: rest)\n∀ (t : ITree), locOrd t = true → isSrt (inord t) = true",
		},
		{
			name: "adt_equal_child_heights",
			stmt: "inductive STree where\n  | leaf : STree\n  | fork : STree → STree → STree\nlet rec shH : STree → Nat\n  | .leaf => 0\n  | .fork l r => 1 + Nat.max (shH l) (shH r)\nlet rec shN : STree → Nat\n  | .leaf => 0\n  | .fork l r => 1 + shN l + shN r\n∀ (l r : STree), shH l = shH r → 2 ^ (shH (.fork l r)) ≤ shN (.fork l r) + 1",
		},
		{
			name: "adt_dfa_depth3_diff",
			stmt: "let stepA := fun (q : Fin 5) (b : Bool) =>\n  if b then (if h : q.val < 4 then (⟨q.val + 1, by omega⟩ : Fin 5) else ⟨4, by decide⟩)\n  else ⟨0, by decide⟩\nlet stepB := fun (q : Fin 5) (b : Bool) =>\n  if b then (if h : q.val < 3 then (⟨q.val + 1, by omega⟩ : Fin 5) else ⟨3, by decide⟩)\n  else ⟨0, by decide⟩\nlet rec runA : Fin 5 → List Bool → Fin 5\n  | q, [] => q\n  | q, b :: bs => runA (stepA q b) bs\nlet rec runB : Fin 5 → List Bool → Fin 5\n  | q, [] => q\n  | q, b :: bs => runB (stepB q b) bs\n∀ (w : List Bool), ((runA ⟨0, by decide⟩ w).val == 4) = ((runB ⟨0, by decide⟩ w).val == 4)",
		},
		{
			name: "adt_poly_critical_cubic",
			stmt: "inductive PAST where\n  | var : PAST\n  | cst : Int → PAST\n  | add : PAST → PAST → PAST\n  | mul : PAST → PAST → PAST\nlet rec evP : Int → PAST → Int\n  | x, .var => x\n  | _, .cst c => c\n  | x, .add a b => evP x a + evP x b\n  | x, .mul a b => evP x a * evP x b\nlet rec dfP : PAST → PAST\n  | .var => .cst 1\n  | .cst _ => .cst 0\n  | .add a b => .add (dfP a) (dfP b)\n  | .mul a b => .add (.mul (dfP a) b) (.mul a (dfP b))\n∀ (e : PAST) (x h : Int), evP x (dfP e) = 0 → (h * h * h) ∣ (evP (x + h) e - evP x e)",
		},
		{
			name: "nt_fermat_multibase_modpow",
			stmt: "let rec modPow : Nat → Nat → Nat → Nat → Nat\n  | 0, _, _, _ => 1\n  | fuel + 1, b, e, m =>\n    if e == 0 then 1\n    else\n      let half := modPow fuel ((b * b) % m) (e / 2) m\n      if e % 2 == 1 then (b * half) % m else half\n∀ (n : Nat), n > 1 → n % 2 = 1 → n % 3 ≠ 0 → n % 5 ≠ 0 → n % 11 ≠ 0 → modPow 12 2 (n - 1) n = 1 → modPow 12 3 (n - 1) n = 1 → modPow 12 5 (n - 1) n = 1 → ∀ (d : Nat), 1 < d → d < n → n % d ≠ 0",
		},
		{
			name: "nt_fib_mat2_trace_modpow",
			stmt: "let matMul := fun (A B : Nat × Nat × Nat × Nat) (m : Nat) => ((A.1 * B.1 + A.2.1 * B.2.2.1) % m, (A.1 * B.2.1 + A.2.1 * B.2.2.2) % m, (A.2.2.1 * B.1 + A.2.2.2 * B.2.2.1) % m, (A.2.2.1 * B.2.1 + A.2.2.2 * B.2.2.2) % m)\nlet rec matPowMod : Nat → (Nat × Nat × Nat × Nat) → Nat → Nat → Nat × Nat × Nat × Nat\n  | 0, _, _, _ => (1, 0, 0, 1)\n  | fuel + 1, M, e, m =>\n    if e == 0 then (1, 0, 0, 1)\n    else\n      let half := matPowMod fuel (matMul M M m) (e / 2) m\n      if e % 2 == 1 then matMul M half m else half\n∀ (n : Nat), n > 1 → n % 2 = 1 → n % 3 ≠ 0 → n % 5 ≠ 0 → let P := matPowMod 12 (1, 1, 1, 0) n n; (P.1 + P.2.2.2) % n = 1 → ∀ (d : Nat), 1 < d → d < n → n % d ≠ 0",
		},
		{
			name: "nt_fact_2adic_deficit3",
			stmt: "let rec v2Val : Nat → Nat → Nat | 0, _ => 0 | fuel + 1, m => if m > 0 && m % 2 == 0 then 1 + v2Val fuel (m / 2) else 0; let rec v2Fact : Nat → Nat | 0 => 0 | k + 1 => v2Fact k + v2Val (k + 1) (k + 1); ∀ (n : Nat), v2Fact n + 3 ≥ n",
		},
		{
			name: "comb_bell_cap_3pow",
			stmt: "let rec stir2 : Nat → Nat → Nat | 0, 0 => 1 | 0, _ + 1 => 0 | _ + 1, 0 => 0 | n + 1, k + 1 => stir2 n k + (k + 1) * stir2 n (k + 1); let rec bellAux : Nat → Nat → Nat | n, 0 => stir2 n 0 | n, k + 1 => bellAux n k + stir2 n (k + 1); ∀ (n : Nat), bellAux n n ≤ 3 ^ n",
		},
		{
			name: "comb_turan_k3_order7",
			stmt: "let rec countRow : (Fin 7 → Bool) → Nat → Nat | _, 0 => 0 | row, k + 1 => countRow row k + (if h : k < 7 then (if row ⟨k, h⟩ then 1 else 0) else 0); let rec dartCount : (Fin 7 → Fin 7 → Bool) → Nat → Nat | _, 0 => 0 | adj, i + 1 => dartCount adj i + (if h : i < 7 then countRow (adj ⟨i, h⟩) 7 else 0); ∀ (adj : Fin 7 → Fin 7 → Bool), (∀ x : Fin 7, adj x x = false) → (∀ x y : Fin 7, adj x y = adj y x) → (∀ a b c : Fin 7, ¬ (adj a b = true ∧ adj b c = true ∧ adj c a = true)) → dartCount adj 7 ≤ 22",
		},
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			cex := HuntCounterexample(tc.stmt)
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

func TestCounterexampleStair38NeverFalselyRefutesTrue(t *testing.T) {
	trues := []struct {
		name string
		stmt string
	}{
		{
			name: "fin3_inj_pow6_id",
			stmt: "∀ (f : Fin 3 → Fin 3), (∀ x y : Fin 3, f x = f y → x = y) → ∀ x : Fin 3, f (f (f (f (f (f x))))) = x",
		},
		{
			name: "tarski_union_converse",
			stmt: "∀ (cl : (Fin 3 → Prop) → (Fin 3 → Prop)), (∀ A : Fin 3 → Prop, ∀ x : Fin 3, A x → cl A x) → (∀ A B : Fin 3 → Prop, (∀ x : Fin 3, A x → B x) → (∀ x : Fin 3, cl A x → cl B x)) → (∀ A : Fin 3 → Prop, ∀ x : Fin 3, cl (cl A) x → cl A x) → ∀ (A B : Fin 3 → Prop) (x : Fin 3), (cl A x ∨ cl B x) → cl (fun z => A z ∨ B z) x",
		},
		{
			name: "poly_ast_quadratic_h2",
			stmt: "inductive PTree where\n  | var : PTree\n  | cst : Int → PTree\n  | add : PTree → PTree → PTree\n  | mul : PTree → PTree → PTree\nlet rec evP : Int → PTree → Int\n  | x, .var => x\n  | _, .cst c => c\n  | x, .add a b => evP x a + evP x b\n  | x, .mul a b => evP x a * evP x b\nlet rec dfP : PTree → PTree\n  | .var => .cst 1\n  | .cst _ => .cst 0\n  | .add a b => .add (dfP a) (dfP b)\n  | .mul a b => .add (.mul (dfP a) b) (.mul a (dfP b))\n∀ (e : PTree) (x h : Int), (h * h) ∣ (evP (x + h) e - evP x e - h * evP x (dfP e))",
		},
		{
			name: "ramsey_k6_true",
			stmt: "∀ (red : Fin 6 → Fin 6 → Bool), (∀ x y : Fin 6, red x y = red y x) → ∃ (u v w : Fin 6), u ≠ v ∧ v ≠ w ∧ u ≠ w ∧ ((red u v = true ∧ red v w = true ∧ red u w = true) ∨ (red u v = false ∧ red v w = false ∧ red u w = false))",
		},
		{
			name: "hall_3x3_true",
			stmt: "∀ (G : Fin 3 → Fin 3 → Bool), (∀ i : Fin 3, ∃ j : Fin 3, G i j = true) → (∀ i1 i2 : Fin 3, i1 ≠ i2 → ∃ j1 j2 : Fin 3, j1 ≠ j2 ∧ (G i1 j1 = true ∨ G i2 j1 = true) ∧ (G i1 j2 = true ∨ G i2 j2 = true)) → (∀ j : Fin 3, ∃ i : Fin 3, G i j = true) → ∃ m0 m1 m2 : Fin 3, m0 ≠ m1 ∧ m0 ≠ m2 ∧ m1 ≠ m2 ∧ G ⟨0, by decide⟩ m0 = true ∧ G ⟨1, by decide⟩ m1 = true ∧ G ⟨2, by decide⟩ m2 = true",
		},
		{
			name: "heron_rat_descent_true",
			stmt: "let rec heron2 : Nat → Rat\n  | 0 => 2\n  | n + 1 => (heron2 n + 2 / heron2 n) / 2\n∀ (n : Nat),\n  0 < heron2 n ∧ 2 < (heron2 n) ^ 2 ∧ heron2 (n + 1) < heron2 n",
		},
		{
			name: "chebyshev_pell_mod6_true",
			stmt: "let rec uSeq : Nat → Int\n  | 0 => 2\n  | 1 => 4\n  | n + 2 => 4 * uSeq (n + 1) - uSeq n\n∀ (n : Nat),\n  (uSeq (n + 1)) ^ 2 - 4 * uSeq (n + 1) * uSeq n + (uSeq n) ^ 2 = -12 ∧\n  uSeq n % 6 = (if n % 2 == 0 then 2 else 4) ∧\n  (uSeq n) ^ 2 ≥ 4",
		},
		{
			name: "kleene_monotone_fin4_true",
			stmt: "let rec iterF : ((Fin 4 → Nat) → (Fin 4 → Nat)) → Nat → (Fin 4 → Nat)\n  | _, 0 => fun _ => 0\n  | F, k + 1 => F (iterF F k)\n∀ (F : (Fin 4 → Nat) → (Fin 4 → Nat)) (M : Nat),\n  (∀ u v : Fin 4 → Nat, (∀ i : Fin 4, u i ≤ v i) → (∀ i : Fin 4, F u i ≤ F v i)) →\n  (∀ u : Fin 4 → Nat, ∀ i : Fin 4, F u i ≤ M) →\n  ∃ s : Nat, s ≤ 4 * M ∧ ∀ i : Fin 4, iterF F (s + 1) i = iterF F s i",
		},
	}
	for _, tc := range trues {
		t.Run(tc.name, func(t *testing.T) {
			cex := HuntCounterexample(tc.stmt)
			if cex.Found {
				t.Fatalf("falsely reported counterexample for true theorem %s: %+v", tc.name, cex)
			}
		})
	}
}
