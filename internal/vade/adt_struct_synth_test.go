package vade

import (
	"context"
	"strings"
	"testing"
)

func TestADTStructSynthesizerProvesAllFamiliesZeroAI(t *testing.T) {
	leanBin := findLeanBinary(t)
	ctx := context.Background()

	cases := []struct {
		name string
		stmt string
	}{
		{
			name: "adt_btree_leaves_branches",
			stmt: `inductive BinTree where
  | tip : Int → BinTree
  | fork : BinTree → BinTree → BinTree
let rec nLeaves : BinTree → Nat
  | .tip _ => 1
  | .fork l r => nLeaves l + nLeaves r
let rec nForks : BinTree → Nat
  | .tip _ => 0
  | .fork l r => 1 + nForks l + nForks r
∀ (t : BinTree), nLeaves t = nForks t + 1`,
		},
		{
			name: "adt_btree_mirror_inorder_sum",
			stmt: `inductive ITree where
  | empty : ITree
  | node : ITree → Int → ITree → ITree
let rec flip : ITree → ITree
  | .empty => .empty
  | .node l v r => .node (flip r) v (flip l)
let rec toOrd : ITree → List Int
  | .empty => []
  | .node l v r => toOrd l ++ [v] ++ toOrd r
let rec total : ITree → Int
  | .empty => 0
  | .node l v r => total l + v + total r
∀ (t : ITree), toOrd (flip t) = (toOrd t).reverse ∧ total (flip t) = total t`,
		},
		{
			name: "adt_leaf_tree_parity_and_cs",
			stmt: `inductive LTree where
  | leaf : Int → LTree
  | node : LTree → LTree → LTree
let rec lCnt : LTree → Int
  | .leaf _ => 1
  | .node l r => lCnt l + lCnt r
let rec lSum : LTree → Int
  | .leaf v => v
  | .node l r => lSum l + lSum r
let rec lSq : LTree → Int
  | .leaf v => v * v
  | .node l r => lSq l + lSq r
∀ (t : LTree), (lSq t - lSum t) % 2 = 0 ∧ lCnt t * lSq t ≥ (lSum t) ^ 2`,
		},
		{
			name: "adt_bst_interval_and_search",
			stmt: `inductive SearchT where
  | nil : SearchT
  | fork : SearchT → Int → SearchT → SearchT
let rec ins : Int → SearchT → SearchT
  | x, .nil => .fork .nil x .nil
  | x, .fork l k r =>
    if x < k then .fork (ins x l) k r
    else if k < x then .fork l k (ins x r)
    else .fork l k r
let rec bnd : Int → Int → SearchT → Prop
  | _, _, .nil => True
  | lo, hi, .fork l k r => lo < k ∧ k < hi ∧ bnd lo k l ∧ bnd k hi r
let rec find : Int → SearchT → Bool
  | _, .nil => false
  | x, .fork l k r => if x < k then find x l else if k < x then find x r else true
∀ (t : SearchT) (lo hi x : Int),
  lo < x → x < hi → bnd lo hi t →
  bnd lo hi (ins x t) ∧ find x (ins x t) = true`,
		},
		{
			name: "adt_bst_membership_and_size",
			stmt: `inductive SearchT2 where
  | nil : SearchT2
  | fork : SearchT2 → Int → SearchT2 → SearchT2
let rec ins2 : Int → SearchT2 → SearchT2
  | x, .nil => .fork .nil x .nil
  | x, .fork l k r =>
    if x < k then .fork (ins2 x l) k r
    else if k < x then .fork l k (ins2 x r)
    else .fork l k r
let rec mem2 : Int → SearchT2 → Bool
  | _, .nil => false
  | q, .fork l k r => (q == k) || mem2 q l || mem2 q r
let rec sz2 : SearchT2 → Nat
  | .nil => 0
  | .fork l _ r => 1 + sz2 l + sz2 r
∀ (t : SearchT2) (x q : Int),
  mem2 q (ins2 x t) = ((q == x) || mem2 q t) ∧
  sz2 t ≤ sz2 (ins2 x t) ∧ sz2 (ins2 x t) ≤ sz2 t + 1`,
		},
		{
			name: "adt_braun_insert_balance_size",
			stmt: `inductive BHeap where
  | empty : BHeap
  | hnode : Int → BHeap → BHeap → BHeap
let rec bIns : Int → BHeap → BHeap
  | x, .empty => .hnode x .empty .empty
  | x, .hnode v l r =>
    if x ≤ v then .hnode x (bIns v r) l
    else .hnode v (bIns x r) l
let rec bSz : BHeap → Nat
  | .empty => 0
  | .hnode _ l r => 1 + bSz l + bSz r
let rec bOk : BHeap → Prop
  | .empty => True
  | .hnode _ l r => bSz r ≤ bSz l ∧ bSz l ≤ bSz r + 1 ∧ bOk l ∧ bOk r
∀ (h : BHeap) (x : Int),
  bSz (bIns x h) = bSz h + 1 ∧ (bOk h → bOk (bIns x h))`,
		},
		{
			name: "adt_braun_meld_order_sum",
			stmt: `inductive BHeap2 where
  | empty : BHeap2
  | hnode : Int → BHeap2 → BHeap2 → BHeap2
let rec hIns : Int → BHeap2 → BHeap2
  | x, .empty => .hnode x .empty .empty
  | x, .hnode v l r =>
    if x ≤ v then .hnode x (hIns v r) l
    else .hnode v (hIns x r) l
let rec hMeld : BHeap2 → BHeap2 → BHeap2
  | .empty, h2 => h2
  | .hnode v l r, h2 => hIns v (hMeld l (hMeld r h2))
let rec hAbove : Int → BHeap2 → Prop
  | _, .empty => True
  | m, .hnode v l r => m ≤ v ∧ hAbove v l ∧ hAbove v r
let rec hSum : BHeap2 → Int
  | .empty => 0
  | .hnode v l r => v + hSum l + hSum r
∀ (h1 h2 : BHeap2) (m : Int),
  hSum (hMeld h1 h2) = hSum h1 + hSum h2 ∧
  (hAbove m h1 → hAbove m h2 → hAbove m (hMeld h1 h2))`,
		},
		{
			name: "adt_stack_vm_compiler",
			stmt: `inductive Exp where
  | lit : Int → Exp
  | add : Exp → Exp → Exp
  | sub : Exp → Exp → Exp
  | mul : Exp → Exp → Exp
inductive Ins where
  | push : Int → Ins
  | opAdd : Ins
  | opSub : Ins
  | opMul : Ins
let rec ev : Exp → Int
  | .lit n => n
  | .add a b => ev a + ev b
  | .sub a b => ev a - ev b
  | .mul a b => ev a * ev b
let rec comp : Exp → List Ins
  | .lit n => [.push n]
  | .add a b => comp a ++ comp b ++ [.opAdd]
  | .sub a b => comp a ++ comp b ++ [.opSub]
  | .mul a b => comp a ++ comp b ++ [.opMul]
let rec run : List Ins → List Int → List Int
  | [], stk => stk
  | .push n :: code, stk => run code (n :: stk)
  | .opAdd :: code, y :: x :: stk => run code ((x + y) :: stk)
  | .opSub :: code, y :: x :: stk => run code ((x - y) :: stk)
  | .opMul :: code, y :: x :: stk => run code ((x * y) :: stk)
  | _ :: _, stk => stk
∀ (e : Exp) (cont : List Ins) (stk : List Int),
  run (comp e ++ cont) stk = run cont (ev e :: stk)`,
		},
		{
			name: "adt_const_fold_semantics_size",
			stmt: `inductive SExpr where
  | var : Nat → SExpr
  | cst : Int → SExpr
  | plus : SExpr → SExpr → SExpr
  | times : SExpr → SExpr → SExpr
let rec evalS : (Nat → Int) → SExpr → Int
  | env, .var i => env i
  | _, .cst c => c
  | env, .plus a b => evalS env a + evalS env b
  | env, .times a b => evalS env a * evalS env b
let rec nCnt : SExpr → Nat
  | .var _ => 1
  | .cst _ => 1
  | .plus a b => 1 + nCnt a + nCnt b
  | .times a b => 1 + nCnt a + nCnt b
let fPlus := fun (u v : SExpr) =>
  match u, v with
  | .cst c1, .cst c2 => SExpr.cst (c1 + c2)
  | .cst c1, b' => if c1 == 0 then b' else .plus (.cst c1) b'
  | a', .cst c2 => if c2 == 0 then a' else .plus a' (.cst c2)
  | a', b' => .plus a' b'
let fTimes := fun (u v : SExpr) =>
  match u, v with
  | .cst c1, .cst c2 => SExpr.cst (c1 * c2)
  | .cst c1, b' => if c1 == 0 then .cst 0 else if c1 == 1 then b' else .times (.cst c1) b'
  | a', .cst c2 => if c2 == 0 then .cst 0 else if c2 == 1 then a' else .times a' (.cst c2)
  | a', b' => .times a' b'
let rec cFold : SExpr → SExpr
  | .var i => .var i
  | .cst c => .cst c
  | .plus a b => fPlus (cFold a) (cFold b)
  | .times a b => fTimes (cFold a) (cFold b)
∀ (env : Nat → Int) (e : SExpr),
  evalS env (cFold e) = evalS env e ∧ nCnt (cFold e) ≤ nCnt e`,
		},
		{
			name: "adt_poly_ast_diff_taylor",
			stmt: `inductive PExpr where
  | var : PExpr
  | cst : Int → PExpr
  | add : PExpr → PExpr → PExpr
  | mul : PExpr → PExpr → PExpr
let rec evP : Int → PExpr → Int
  | x, .var => x
  | _, .cst c => c
  | x, .add a b => evP x a + evP x b
  | x, .mul a b => evP x a * evP x b
let rec dfP : PExpr → PExpr
  | .var => .cst 1
  | .cst _ => .cst 0
  | .add a b => .add (dfP a) (dfP b)
  | .mul a b => .add (.mul (dfP a) b) (.mul a (dfP b))
∀ (e : PExpr) (x h : Int),
  (h * h) ∣ (evP (x + h) e - evP x e - h * evP x (dfP e))`,
		},
		{
			name: "adt_option_monad_fusion",
			stmt: `∀ (α β γ : Type) (m : Option α) (f : α → Option β) (g : β → Option γ) (h : β → γ),
  Option.bind (Option.bind m f) g = Option.bind m (fun x => Option.bind (f x) g) ∧
  Option.map h (Option.bind m f) = Option.bind m (fun x => Option.map h (f x))`,
		},
		{
			name: "adt_array_push_map_tolist",
			stmt: `∀ (α β : Type) (arr : Array α) (x : α) (f : α → β),
  ((arr.push x).map f).toList = arr.toList.map f ++ [f x] ∧
  (arr.push x).size = arr.size + 1`,
		},
		{
			name: "adt_sum_partition_bimap",
			stmt: `let rec splitE : List (Int ⊕ Bool) → List Int × List Bool
  | [] => ([], [])
  | .inl n :: rest => let p := splitE rest; (n :: p.1, p.2)
  | .inr b :: rest => let p := splitE rest; (p.1, b :: p.2)
let mapE := fun (f : Int → Int) (g : Bool → Bool) (item : Int ⊕ Bool) =>
  match item with
  | .inl n => (Sum.inl (f n) : Int ⊕ Bool)
  | .inr b => (Sum.inr (g b) : Int ⊕ Bool)
∀ (xs : List (Int ⊕ Bool)) (f1 f2 : Int → Int) (g1 g2 : Bool → Bool),
  (splitE xs).1.length + (splitE xs).2.length = xs.length ∧
  (xs.map (mapE f1 g1)).map (mapE f2 g2) =
    xs.map (mapE (fun n => f2 (f1 n)) (fun b => g2 (g1 b)))`,
		},
		{
			name: "adt_merge_len_sum",
			stmt: `let rec mrg : List Int → List Int → List Int
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys =>
    if x ≤ y then x :: mrg xs (y :: ys)
    else y :: mrg (x :: xs) ys
∀ (xs ys : List Int),
  (mrg xs ys).length = xs.length + ys.length ∧
  (mrg xs ys).sum = xs.sum + ys.sum`,
		},
		{
			name: "adt_merge_sorted",
			stmt: `let rec mrgO : List Int → List Int → List Int
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys =>
    if x ≤ y then x :: mrgO xs (y :: ys)
    else y :: mrgO (x :: xs) ys
let rec geAll : Int → List Int → Prop
  | _, [] => True
  | b, z :: zs => b ≤ z ∧ geAll z zs
let rec sorted : List Int → Prop
  | [] => True
  | z :: zs => geAll z zs
∀ (xs ys : List Int), sorted xs → sorted ys → sorted (mrgO xs ys)`,
		},
		{
			name: "adt_partition_occ",
			stmt: `let rec occ : Int → List Int → Nat
  | _, [] => 0
  | q, x :: xs => (if q == x then 1 else 0) + occ q xs
∀ (p q : Int) (xs : List Int),
  let lo := xs.filter (fun x => decide (x < p))
  let hi := xs.filter (fun x => !decide (x < p))
  occ q (lo ++ (p :: hi)) = occ q (p :: xs)`,
		},
		{
			name: "adt_rle_roundtrip",
			stmt: `let rec rep : Nat → Int → List Int
  | 0, _ => []
  | k + 1, v => v :: rep k v
let rec dec : List (Nat × Int) → List Int
  | [] => []
  | (k, v) :: rest => rep k v ++ dec rest
let rec psh : Int → List (Nat × Int) → List (Nat × Int)
  | x, [] => [(1, x)]
  | x, (k, v) :: rest => if x == v then (k + 1, v) :: rest else (1, x) :: (k, v) :: rest
let rec enc : List Int → List (Nat × Int)
  | [] => []
  | x :: xs => psh x (enc xs)
∀ (xs : List Int), dec (enc xs) = xs`,
		},
		{
			name: "adt_dfa_mod5_horner",
			stmt: `let step5 := fun (s : Fin 5) (b : Bool) =>
  (⟨(2 * s.val + (if b then 1 else 0)) % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5)
let rec run5 : Fin 5 → List Bool → Fin 5
  | s, [] => s
  | s, b :: bs => run5 (step5 s b) bs
let rec horner : Nat → List Bool → Nat
  | acc, [] => acc
  | acc, b :: bs => horner (2 * acc + (if b then 1 else 0)) bs
∀ (bs : List Bool) (acc : Nat),
  (run5 ⟨acc % 5, Nat.mod_lt _ (by decide)⟩ bs).val = horner acc bs % 5`,
		},
		{
			name: "adt_dfa_product_intersection",
			stmt: `∀ (S1 S2 α : Type) (δ1 : S1 → α → S1) (δ2 : S2 → α → S2)
  (acc1 : S1 → Bool) (acc2 : S2 → Bool),
  let rec run1 : S1 → List α → S1
    | q, [] => q
    | q, a :: w => run1 (δ1 q a) w
  let rec run2 : S2 → List α → S2
    | q, [] => q
    | q, a :: w => run2 (δ2 q a) w
  let rec runProd : S1 × S2 → List α → S1 × S2
    | p, [] => p
    | p, a :: w => runProd (δ1 p.1 a, δ2 p.2 a) w
  ∀ (w : List α) (q1 : S1) (q2 : S2),
    let pf := runProd (q1, q2) w
    (acc1 pf.1 && acc2 pf.2) = (acc1 (run1 q1 w) && acc2 (run2 q2 w))`,
		},
		{
			name: "adt_dfa_bisim_quotient",
			stmt: `let δBig := fun (q : Fin 4) (b : Bool) =>
  let nxt := if b then (if q.val % 2 == 0 then q.val + 1 else q.val - 1) else (q.val + 2) % 4
  (⟨nxt % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4)
let δSmall : Bool → Bool → Bool := fun s b => xor s b
let rec runB : Fin 4 → List Bool → Fin 4
  | q, [] => q
  | q, b :: bs => runB (δBig q b) bs
let rec runS : Bool → List Bool → Bool
  | s, [] => s
  | s, b :: bs => runS (δSmall s b) bs
∀ (bs : List Bool) (q : Fin 4),
  ((runB q bs).val % 2 == 1) = runS (q.val % 2 == 1) bs`,
		},
		{
			name: "adt_ackermann_lower",
			stmt: `let rec ackFn : Nat → Nat → Nat
  | 0, n => n + 1
  | m + 1, 0 => ackFn m 1
  | m + 1, n + 1 => ackFn m (ackFn (m + 1) n)
∀ (m n : Nat), n + 1 ≤ ackFn m n ∧ m + 1 ≤ ackFn m n`,
		},
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			norm := normalizeBenchmarkStatement(tc.stmt)
			tac, ok := SynthesizeADTStructProof(norm)
			if !ok {
				t.Fatalf("SynthesizeADTStructProof declined %s", tc.name)
			}
			if err := VerifyCandidateProofBody(tac); err != nil {
				t.Fatalf("anti-cheat rejected %s tactic: %v\n%s", tc.name, err, tac)
			}
			out, err := ProveConjectureLoop(ctx, LeanConjecture{
				Name:               tc.name,
				Statement:          norm,
				Domain:             "adt_algorithms",
				MaxAttempts:        1,
				SkipCounterexample: true,
			}, NewLemmaLibrary(), OfflineTacticProposer{}, leanBin, t.TempDir())
			if err != nil {
				t.Fatalf("ProveConjectureLoop error on %s: %v", tc.name, err)
			}
			if out.EpistemicStatus != "PROVED" || !out.VerifiedByLean {
				t.Fatalf("expected PROVED for %s, got %+v\nTactic:\n%s", tc.name, out, tac)
			}
			if strings.Contains(out.Axioms, "sorryAx") || strings.Contains(out.Axioms, "ofReduceBool") || strings.Contains(out.Axioms, "trustCompiler") {
				t.Fatalf("forbidden axioms on %s: %s", tc.name, out.Axioms)
			}
		})
	}
}

func TestADTStructSynthesizerRejectsFalseTraps(t *testing.T) {
	traps := []struct {
		name string
		stmt string
	}{
		{
			name: "false_stack_vm_reversed_sub",
			stmt: `inductive SubA where
  | lit : Int → SubA
  | sub : SubA → SubA → SubA
inductive SubI where
  | push : Int → SubI
  | subOp : SubI
let rec evSub : SubA → Int
  | .lit n => n
  | .sub a b => evSub a - evSub b
let rec cpSub : SubA → List SubI
  | .lit n => [.push n]
  | .sub a b => cpSub a ++ cpSub b ++ [.subOp]
let rec rnSub : List SubI → List Int → List Int
  | [], stk => stk
  | .push n :: cs, stk => rnSub cs (n :: stk)
  | .subOp :: cs, top :: nxt :: stk => rnSub cs ((top - nxt) :: stk)
  | _ :: _, stk => stk
∀ (e : SubA) (cont : List SubI) (stk : List Int), rnSub (cpSub e ++ cont) stk = rnSub cont (evSub e :: stk)`,
		},
		{
			name: "false_leaves_eq_branches",
			stmt: `inductive BT where
  | leaf : Int → BT
  | branch : BT → BT → BT
let rec cL : BT → Nat
  | .leaf _ => 1
  | .branch l r => cL l + cL r
let rec cB : BT → Nat
  | .leaf _ => 0
  | .branch l r => 1 + cB l + cB r
∀ (t : BT), cL t = cB t`,
		},
		{
			name: "false_option_orelse_dist",
			stmt: `let optOr := fun (a b : Option Int) =>
  match a with
  | some v => some v
  | none => b
∀ (m1 m2 : Option Int) (f : Int → Option Int),
  Option.bind (optOr m1 m2) f = optOr (Option.bind m1 f) (Option.bind m2 f)`,
		},
		{
			name: "false_merge_comm",
			stmt: `let rec mergeG : List Int → List Int → List Int
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys =>
    if x ≤ y then x :: mergeG xs (y :: ys)
    else y :: mergeG (x :: xs) ys
∀ (xs ys : List Int), mergeG xs ys = mergeG ys xs`,
		},
		{
			name: "false_dfa_wrong_mod",
			stmt: `let stepBad := fun (s : Fin 3) (b : Bool) =>
  (⟨(2 * s.val + (if b then 1 else 0)) % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3)
let rec runBad : Fin 3 → List Bool → Fin 3
  | s, [] => s
  | s, b :: bs => runBad (stepBad s b) bs
let rec hornerBad : Nat → List Bool → Nat
  | acc, [] => acc
  | acc, b :: bs => hornerBad (3 * acc + (if b then 1 else 0)) bs
∀ (bs : List Bool) (acc : Nat),
  (runBad ⟨acc % 3, Nat.mod_lt _ (by decide)⟩ bs).val = hornerBad acc bs % 3`,
		},
	}

	for _, tc := range traps {
		if tac, ok := SynthesizeADTStructProof(normalizeBenchmarkStatement(tc.stmt)); ok {
			t.Fatalf("SynthesizeADTStructProof MUST reject false trap %s, got:\n%s", tc.name, tac)
		}
	}
}
