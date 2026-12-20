package kernel

import (
	"math/big"
	"strings"
	"testing"

	"noether/internal/diag"
	"noether/internal/sat/rup"
)

func mustRatStr(s string) *big.Rat {
	r, ok := new(big.Rat).SetString(s)
	if !ok {
		panic("bad rat: " + s)
	}
	return r
}

func makeSpan() diag.Span {
	return diag.Span{File: "v2_test.noe", Line: 1, Col: 1, EndCol: 10}
}

func TestV2SchemaAndV1Rejection(t *testing.T) {
	sp := makeSpan()
	grob, err := NewObligation("g1", sp, StatusProved, RuleGrobnerIdeal, "x^2 - y^2 in <x - y>",
		GrobnerIdealEvidence{
			Target:    "x^2 - y^2",
			Gens:      []string{"x - y"},
			Cofactors: []string{"x + y"},
			Vars:      []string{"x", "y"},
		})
	if err != nil {
		t.Fatal(err)
	}

	// Valid inside cert/v2.
	c2 := FinalizeCertV2(strings.Repeat("a", 64), []Obligation{grob})
	if c2.Schema != SchemaV2 {
		t.Fatalf("expected schema %q, got %q", SchemaV2, c2.Schema)
	}
	if err := Verify(c2); err != nil {
		t.Fatalf("valid cert/v2 failed: %v", err)
	}
	raw, err := MarshalCert(c2)
	if err != nil {
		t.Fatal(err)
	}
	decoded, err := UnmarshalCert(raw)
	if err != nil {
		t.Fatal(err)
	}
	if err := Verify(decoded); err != nil {
		t.Fatalf("round-tripped cert/v2 failed: %v", err)
	}

	// MUST reject ANY v2 rule inside cert/v1!
	c1 := FinalizeCert(strings.Repeat("a", 64), []Obligation{grob})
	if c1.Schema != SchemaV1 {
		t.Fatalf("expected schema %q, got %q", SchemaV1, c1.Schema)
	}
	assertErrCode(t, Verify(c1), "E_CERT_INVALID")

	// Also reject v2 rule nested inside a v1 obligation's sub_proofs!
	refl, _ := NewObligation("r1", sp, StatusProved, RuleRefl, "x == x", ReflEvidence{Expr: "x"})
	refl.SubProofs = []Obligation{grob}
	c1Nested := FinalizeCert(strings.Repeat("a", 64), []Obligation{refl})
	assertErrCode(t, Verify(c1Nested), "E_CERT_INVALID")

	// All 11 v2 rules must be rejected inside cert/v1.
	v2Rules := []Rule{
		RuleGrobnerIdeal, RuleNullstellensatz, RuleSmtUnsat, RuleSmtModel,
		RuleMatCert, RuleOdeEnclosure, RuleQuantumCert, RulePdeMonitor,
		RuleBmcCert, RuleSynthCert, RuleLoopInvariant,
	}
	for _, r := range v2Rules {
		if !ValidRule(r) || !IsV2Rule(r) {
			t.Fatalf("rule %s must be ValidRule and IsV2Rule", r)
		}
		ob := Obligation{ID: "x", Span: sp, Status: StatusProved, Rule: r, Goal: "test"}
		c := FinalizeCert(strings.Repeat("b", 64), []Obligation{ob})
		assertErrCode(t, Verify(c), "E_CERT_INVALID")
	}

	// Unsupported schema rejected.
	cBad := *c2
	cBad.Schema = "cert/v99"
	cBad.KernelDigestSHA256 = ComputeDigest(&cBad)
	assertErrCode(t, Verify(&cBad), "E_CERT_INVALID")
}

func TestV2GrobnerAndNullstellensatz(t *testing.T) {
	sp := makeSpan()

	// Positive GrobnerIdeal.
	ok, _ := NewObligation("g1", sp, StatusProved, RuleGrobnerIdeal, "x^2*y - x*y^2 in <x-y, y>",
		GrobnerIdealEvidence{
			Target:    "x^2*y - x*y^2",
			Gens:      []string{"x - y", "y"},
			Cofactors: []string{"x*y", "0"},
			Vars:      []string{"x", "y"},
		})
	if err := VerifyObligation(&ok); err != nil {
		t.Fatalf("valid GrobnerIdeal failed: %v", err)
	}

	// Negative: wrong cofactor.
	badCof, _ := NewObligation("g2", sp, StatusProved, RuleGrobnerIdeal, "x^2 - y^2 in <x-y>",
		GrobnerIdealEvidence{
			Target:    "x^2 - y^2",
			Gens:      []string{"x - y"},
			Cofactors: []string{"x - y"},
		})
	assertErrCode(t, VerifyObligation(&badCof), "E_CERT_INVALID")

	// Negative: status promotion/demotion (must be PROVED only).
	badStatus, _ := NewObligation("g3", sp, StatusCertified, RuleGrobnerIdeal, "x in <x>",
		GrobnerIdealEvidence{Target: "x", Gens: []string{"x"}, Cofactors: []string{"1"}})
	assertErrCode(t, VerifyObligation(&badStatus), "E_CERT_PROMOTION_FORBIDDEN")

	// Negative: non-polynomial cofactor (rational function).
	badRat, _ := NewObligation("g4", sp, StatusProved, RuleGrobnerIdeal, "1 in <x>",
		GrobnerIdealEvidence{Target: "1", Gens: []string{"x"}, Cofactors: []string{"1/x"}})
	assertErrCode(t, VerifyObligation(&badRat), "E_CERT_INVALID")

	// Negative: undeclared var.
	badVar, _ := NewObligation("g5", sp, StatusProved, RuleGrobnerIdeal, "x in <x>",
		GrobnerIdealEvidence{Target: "x", Gens: []string{"x"}, Cofactors: []string{"1"}, Vars: []string{"y"}})
	assertErrCode(t, VerifyObligation(&badVar), "E_CERT_INVALID")

	// Positive Nullstellensatz: x^2 - 1, x^2 + 1 -> (1/2)*(x^2+1) - (1/2)*(x^2-1) = 1.
	nsOK, _ := NewObligation("n1", sp, StatusProved, RuleNullstellensatz, "1 in <x^2-1, x^2+1>",
		NullstellensatzEvidence{
			Gens:      []string{"x^2 - 1", "x^2 + 1"},
			Cofactors: []string{"-1/2", "1/2"},
			Vars:      []string{"x"},
		})
	if err := VerifyObligation(&nsOK); err != nil {
		t.Fatalf("valid Nullstellensatz failed: %v", err)
	}

	// Negative Nullstellensatz: sum != 1.
	nsBad, _ := NewObligation("n2", sp, StatusProved, RuleNullstellensatz, "1 in <x^2-1, x^2+1>",
		NullstellensatzEvidence{
			Gens:      []string{"x^2 - 1", "x^2 + 1"},
			Cofactors: []string{"1", "1"},
		})
	assertErrCode(t, VerifyObligation(&nsBad), "E_CERT_INVALID")

	// Negative Nullstellensatz: CERTIFIED forbidden.
	nsStat, _ := NewObligation("n3", sp, StatusCertified, RuleNullstellensatz, "1 in <1>",
		NullstellensatzEvidence{Gens: []string{"1"}, Cofactors: []string{"1"}})
	assertErrCode(t, VerifyObligation(&nsStat), "E_CERT_PROMOTION_FORBIDDEN")
}

func TestV2SmtUnsat(t *testing.T) {
	sp := makeSpan()

	// 1) Farkas lemma: atom 0 = "x <= 0", atom 1 = "x >= 2".
	// Original clauses assert both true: {+0}, {+1}.
	// Theory lemma: {-0, -1} justified by Farkas on (x <= 0) and (-x <= -2).
	l0 := rup.Lit(0, false)
	l1 := rup.Lit(1, false)
	farkasEv := SmtUnsatEvidence{
		NumVars: 2,
		Clauses: []rup.Clause{{l0}, {l1}},
		Atoms: []SmtAtom{
			{Var: 0, Kind: "lra", Expr: "x <= 0"},
			{Var: 1, Kind: "lra", Expr: "x >= 2"},
		},
		Lemmas: []TLemma{
			{
				Theory: "farkas",
				Clause: rup.Clause{rup.Neg(l0), rup.Neg(l1)},
				Vars:   []string{"x"},
				Farkas: &LinArithEvidence{
					A:       [][]string{{"1"}, {"-1"}},
					B:       []string{"0", "-2"},
					FarkasY: []string{"1", "1"},
				},
			},
		},
		Trace: []rup.Clause{{}},
	}
	okFarkas, _ := NewObligation("sf1", sp, StatusProved, RuleSmtUnsat, "UNSAT", farkasEv)
	if err := VerifyObligation(&okFarkas); err != nil {
		t.Fatalf("valid SmtUnsat Farkas failed: %v", err)
	}

	// Negative: bad Farkas weights (negative y).
	badFarkasEv := farkasEv
	badFarkasEv.Lemmas = []TLemma{
		{
			Theory: "farkas",
			Clause: rup.Clause{rup.Neg(l0), rup.Neg(l1)},
			Vars:   []string{"x"},
			Farkas: &LinArithEvidence{
				A:       [][]string{{"1"}, {"-1"}},
				B:       []string{"0", "-2"},
				FarkasY: []string{"-1", "1"},
			},
		},
	}
	badFarkas, _ := NewObligation("sf2", sp, StatusProved, RuleSmtUnsat, "UNSAT", badFarkasEv)
	assertErrCode(t, VerifyObligation(&badFarkas), "E_CERT_INVALID")

	// Negative: forged Farkas row not matching clause literals!
	forgedFarkasEv := SmtUnsatEvidence{
		NumVars: 2,
		Clauses: []rup.Clause{{l0}, {l1}},
		Atoms: []SmtAtom{
			{Var: 0, Kind: "lra", Expr: "x <= 5"},
			{Var: 1, Kind: "lra", Expr: "x >= 2"},
		},
		Lemmas: []TLemma{
			{
				Theory: "farkas",
				Clause: rup.Clause{rup.Neg(l0), rup.Neg(l1)},
				Vars:   []string{"x"},
				Farkas: &LinArithEvidence{
					A:       [][]string{{"1"}, {"-1"}},
					B:       []string{"0", "-2"}, // forged b[0]=0 instead of 5!
					FarkasY: []string{"1", "1"},
				},
			},
		},
		Trace: []rup.Clause{{}},
	}
	forgedFarkas, _ := NewObligation("sf3", sp, StatusProved, RuleSmtUnsat, "UNSAT", forgedFarkasEv)
	assertErrCode(t, VerifyObligation(&forgedFarkas), "E_CERT_INVALID")

	// 2) EUF lemma: a == b, b == c => f(a) == f(c)
	ea := rup.Lit(0, false)
	eb := rup.Lit(1, false)
	ec := rup.Lit(2, false)
	eufEv := SmtUnsatEvidence{
		NumVars: 3,
		Clauses: []rup.Clause{{ea}, {eb}, {rup.Neg(ec)}},
		Atoms: []SmtAtom{
			{Var: 0, Kind: "eq", Expr: "a == b"},
			{Var: 1, Kind: "eq", Expr: "b == c"},
			{Var: 2, Kind: "eq", Expr: "f(a) == f(c)"},
		},
		Lemmas: []TLemma{
			{
				Theory: "euf",
				Clause: rup.Clause{rup.Neg(ea), rup.Neg(eb), ec},
				Euf: &EufProof{
					Premises: []int32{ea, eb},
					Steps: []EufStep{
						{Kind: "refl", LHS: "a", RHS: "a"},
						{Kind: "cong", Func: "f", LHS: "f(a)", RHS: "f(b)"},
						{Kind: "cong", Func: "f", LHS: "f(b)", RHS: "f(c)"},
						{Kind: "trans", LHS: "f(a)", RHS: "f(c)", From: []int{1, 2}},
					},
					ConclLit: ec,
				},
			},
		},
		Trace: []rup.Clause{{}},
	}
	okEuf, _ := NewObligation("se1", sp, StatusProved, RuleSmtUnsat, "UNSAT", eufEv)
	if err := VerifyObligation(&okEuf); err != nil {
		t.Fatalf("valid SmtUnsat EUF failed: %v", err)
	}

	// Negative: broken EUF trans chain.
	badEufEv := eufEv
	badEufEv.Lemmas = []TLemma{
		{
			Theory: "euf",
			Clause: rup.Clause{rup.Neg(ea), rup.Neg(eb), ec},
			Euf: &EufProof{
				Premises: []int32{ea, eb},
				Steps: []EufStep{
					{Kind: "refl", LHS: "a", RHS: "a"},
					{Kind: "trans", LHS: "f(a)", RHS: "f(c)", From: []int{0, 0}},
				},
				ConclLit: ec,
			},
		},
	}
	badEuf, _ := NewObligation("se2", sp, StatusProved, RuleSmtUnsat, "UNSAT", badEufEv)
	assertErrCode(t, VerifyObligation(&badEuf), "E_CERT_INVALID")

	// 3) CG cut lemma: 2*x <= 3, int(x) => x <= 1.
	c0 := rup.Lit(0, false)
	c1 := rup.Lit(1, false)
	cgEv := SmtUnsatEvidence{
		NumVars: 2,
		Clauses: []rup.Clause{{c0}, {rup.Neg(c1)}},
		Atoms: []SmtAtom{
			{Var: 0, Kind: "lia", Expr: "2*x <= 3"},
			{Var: 1, Kind: "lia", Expr: "x <= 1"},
		},
		IntVars: []string{"x"},
		Lemmas: []TLemma{
			{
				Theory: "cg_cut",
				Clause: rup.Clause{rup.Neg(c0), c1},
				CGCut: &CGCutProof{
					A:         [][]string{{"2"}},
					B:         []string{"3"},
					Y:         []string{"1/2"},
					Vars:      []string{"x"},
					IntVars:   []string{"x"},
					CutCoeffs: []string{"1"},
					CutRHS:    "1",
				},
			},
		},
		Trace: []rup.Clause{{}},
	}
	okCG, _ := NewObligation("sc1", sp, StatusProved, RuleSmtUnsat, "UNSAT", cgEv)
	if err := VerifyObligation(&okCG); err != nil {
		t.Fatalf("valid SmtUnsat cg_cut failed: %v", err)
	}

	// Negative: CG cut claiming tighter RHS 0 < floor(3/2) = 1.
	badCGEv := cgEv
	badCGEv.Atoms = []SmtAtom{
		{Var: 0, Kind: "lia", Expr: "2*x <= 3"},
		{Var: 1, Kind: "lia", Expr: "x <= 0"},
	}
	badCGEv.Lemmas = []TLemma{
		{
			Theory: "cg_cut",
			Clause: rup.Clause{rup.Neg(c0), c1},
			CGCut: &CGCutProof{
				A:         [][]string{{"2"}},
				B:         []string{"3"},
				Y:         []string{"1/2"},
				Vars:      []string{"x"},
				IntVars:   []string{"x"},
				CutCoeffs: []string{"1"},
				CutRHS:    "0",
			},
		},
	}
	badCG, _ := NewObligation("sc2", sp, StatusProved, RuleSmtUnsat, "UNSAT", badCGEv)
	assertErrCode(t, VerifyObligation(&badCG), "E_CERT_INVALID")

	// 4) BB split lemma: 2*x <= 3 AND -2*x <= -3 (i.e. x = 3/2) is LIA-UNSAT!
	b0, b1 := rup.Lit(0, false), rup.Lit(1, false)
	bbEv := SmtUnsatEvidence{
		NumVars: 2,
		Clauses: []rup.Clause{{b0}, {b1}},
		Atoms: []SmtAtom{
			{Var: 0, Kind: "lia", Expr: "2*x <= 3"},
			{Var: 1, Kind: "lia", Expr: "2*x >= 3"},
		},
		IntVars: []string{"x"},
		Lemmas: []TLemma{
			{
				Theory: "bb_split",
				Clause: rup.Clause{rup.Neg(b0), rup.Neg(b1)},
				Vars:   []string{"x"},
				BBSplit: &BBSplitNode{
					Var:   "x",
					Floor: "1",
					Left: &BBSplitNode{
						// x <= 1 and -2x <= -3 => y=[2, 1], y^T b = 2 - 3 = -1 < 0
						Farkas: &LinArithEvidence{
							A:       [][]string{{"1"}, {"-2"}},
							B:       []string{"1", "-3"},
							FarkasY: []string{"2", "1"},
						},
					},
					Right: &BBSplitNode{
						// -x <= -2 and 2x <= 3 => y=[2, 1], y^T b = -4 + 3 = -1 < 0
						Farkas: &LinArithEvidence{
							A:       [][]string{{"-1"}, {"2"}},
							B:       []string{"-2", "3"},
							FarkasY: []string{"2", "1"},
						},
					},
				},
			},
		},
		Trace: []rup.Clause{{}},
	}
	okBB, _ := NewObligation("sb1", sp, StatusProved, RuleSmtUnsat, "UNSAT", bbEv)
	if err := VerifyObligation(&okBB); err != nil {
		t.Fatalf("valid SmtUnsat bb_split failed: %v", err)
	}

	// Negative: broken RUP trace.
	badRupEv := farkasEv
	badRupEv.Trace = []rup.Clause{}
	badRup, _ := NewObligation("sr1", sp, StatusProved, RuleSmtUnsat, "UNSAT", badRupEv)
	assertErrCode(t, VerifyObligation(&badRup), "E_CERT_INVALID")

	// Negative: bv_blast empty-clause forgery.
	bvForgeEv := SmtUnsatEvidence{
		NumVars: 1,
		Clauses: []rup.Clause{{rup.Lit(0, false)}},
		Lemmas: []TLemma{
			{
				Theory: "bv_blast",
				Clause: rup.Clause{rup.Lit(0, true)},
				BVBlast: &BVBlastProof{
					NumVars: 1,
					Clauses: []rup.Clause{{}},
					Trace:   []rup.Clause{{}},
				},
			},
		},
		Trace: []rup.Clause{{}},
	}
	bvForge, _ := NewObligation("sbv1", sp, StatusProved, RuleSmtUnsat, "UNSAT", bvForgeEv)
	assertErrCode(t, VerifyObligation(&bvForge), "E_CERT_INVALID")
}

func TestV2SmtModel(t *testing.T) {
	sp := makeSpan()
	ev := SmtModelEvidence{
		NumVars: 3,
		Clauses: []rup.Clause{{rup.Lit(0, false)}, {rup.Lit(1, false)}, {rup.Lit(2, true)}},
		Atoms: []SmtAtom{
			{Var: 0, Kind: "lia", Expr: "x + y == 5"},
			{Var: 1, Kind: "eq", Expr: "f(a) == f(b)"},
			{Var: 2, Kind: "eq", Expr: "a == c"},
		},
		Model:      []bool{true, true, false},
		RatEnv:     map[string]string{"x": "2", "y": "3"},
		IntVars:    []string{"x", "y"},
		EufClasses: [][]string{{"a", "b"}, {"f(a)", "f(b)"}, {"c"}},
	}
	ok, _ := NewObligation("m1", sp, StatusProved, RuleSmtModel, "SAT", ev)
	if err := VerifyObligation(&ok); err != nil {
		t.Fatalf("valid SmtModel failed: %v", err)
	}

	// Negative: fractional int_var!
	badInt := ev
	badInt.RatEnv = map[string]string{"x": "5/2", "y": "5/2"}
	obInt, _ := NewObligation("m2", sp, StatusProved, RuleSmtModel, "SAT", badInt)
	assertErrCode(t, VerifyObligation(&obInt), "E_CERT_INVALID")

	// Negative: broken EUF congruence (a == b, but f(a) and f(b) in separate classes).
	badCong := ev
	badCong.EufClasses = [][]string{{"a", "b"}, {"f(a)"}, {"f(b)"}, {"c"}}
	obCong, _ := NewObligation("m3", sp, StatusProved, RuleSmtModel, "SAT", badCong)
	assertErrCode(t, VerifyObligation(&obCong), "E_CERT_INVALID")

	// Negative: atom contradicts model.
	badAtom := ev
	badAtom.RatEnv = map[string]string{"x": "2", "y": "4"}
	obAtom, _ := NewObligation("m4", sp, StatusProved, RuleSmtModel, "SAT", badAtom)
	assertErrCode(t, VerifyObligation(&obAtom), "E_CERT_INVALID")
}

func TestV2MatCert(t *testing.T) {
	sp := makeSpan()

	// 1) inv
	invOK, _ := NewObligation("mi1", sp, StatusProved, RuleMatCert, "inv(A)",
		MatCertEvidence{
			Op: "inv",
			A:  [][]string{{"2", "1"}, {"1", "1"}},
			B:  [][]string{{"1", "-1"}, {"-1", "2"}},
		})
	if err := VerifyObligation(&invOK); err != nil {
		t.Fatalf("MatCert inv failed: %v", err)
	}
	invBad, _ := NewObligation("mi2", sp, StatusProved, RuleMatCert, "inv(A)",
		MatCertEvidence{
			Op: "inv",
			A:  [][]string{{"2", "1"}, {"1", "1"}},
			B:  [][]string{{"1", "0"}, {"0", "1"}},
		})
	assertErrCode(t, VerifyObligation(&invBad), "E_CERT_INVALID")

	// 2) solve
	solveOK, _ := NewObligation("ms1", sp, StatusProved, RuleMatCert, "solve",
		MatCertEvidence{
			Op:  "solve",
			A:   [][]string{{"2", "1"}, {"1", "3"}},
			RHS: []string{"5", "5"},
			X:   []string{"2", "1"},
		})
	if err := VerifyObligation(&solveOK); err != nil {
		t.Fatalf("MatCert solve failed: %v", err)
	}

	// 3) nullspace
	nsOK, _ := NewObligation("mn1", sp, StatusProved, RuleMatCert, "nullspace",
		MatCertEvidence{
			Op:     "nullspace",
			A:      [][]string{{"1", "2", "3"}, {"2", "4", "6"}},
			N:      [][]string{{"-2", "-3"}, {"1", "0"}, {"0", "1"}},
			Pivots: []int{1, 2},
		})
	if err := VerifyObligation(&nsOK); err != nil {
		t.Fatalf("MatCert nullspace failed: %v", err)
	}

	// 4) det with permutation P = [1, 0] (odd, sgn = -1):
	// A = [[0, 2], [3, 4]] -> P*A = [[3, 4], [0, 2]] -> det = -6.
	detOK, _ := NewObligation("md1", sp, StatusProved, RuleMatCert, "det(A) == -6",
		MatCertEvidence{
			Op:  "det",
			A:   [][]string{{"0", "2"}, {"3", "4"}},
			Det: "-6",
			LU: &MatLUWitness{
				P: []int{1, 0},
				L: [][]string{{"1", "0"}, {"0", "1"}},
				U: [][]string{{"3", "4"}, {"0", "2"}},
			},
		})
	if err := VerifyObligation(&detOK); err != nil {
		t.Fatalf("MatCert det failed: %v", err)
	}
	detBad, _ := NewObligation("md2", sp, StatusProved, RuleMatCert, "det(A) == 6",
		MatCertEvidence{
			Op:  "det",
			A:   [][]string{{"0", "2"}, {"3", "4"}},
			Det: "6",
			LU: &MatLUWitness{
				P: []int{1, 0},
				L: [][]string{{"1", "0"}, {"0", "1"}},
				U: [][]string{{"3", "4"}, {"0", "2"}},
			},
		})
	assertErrCode(t, VerifyObligation(&detBad), "E_CERT_INVALID")

	// 5) rref
	rrefOK, _ := NewObligation("mr1", sp, StatusProved, RuleMatCert, "rref(A)",
		MatCertEvidence{
			Op:   "rref",
			A:    [][]string{{"2", "0"}, {"1", "1"}},
			E:    [][]string{{"1/2", "0"}, {"-1/2", "1"}},
			EInv: [][]string{{"2", "0"}, {"1", "1"}},
			R:    [][]string{{"1", "0"}, {"0", "1"}},
		})
	if err := VerifyObligation(&rrefOK); err != nil {
		t.Fatalf("MatCert rref failed: %v", err)
	}

	// 6) charpoly: A = [[2, 1], [1, 2]], det(λI - A) = λ^2 - 4λ + 3 = (λ-1)(λ-3).
	// Evaluate at λ = 0, 1, 2 (3 = n+1 distinct points):
	// λ=0: [[-2,-1],[-1,-2]] -> det=3
	// λ=1: [[-1,-1],[-1,-1]] -> det=0
	// λ=2: [[0,-1],[-1,0]]   -> det=-1 (with P=[1,0]!)
	charOK, _ := NewObligation("mc1", sp, StatusProved, RuleMatCert, "charpoly(A)",
		MatCertEvidence{
			Op:     "charpoly",
			A:      [][]string{{"2", "1"}, {"1", "2"}},
			Coeffs: []string{"3", "-4", "1"},
			CharEvals: []CharPolyEvalWitness{
				{
					Lambda: "0",
					Value:  "3",
					LU: MatLUWitness{
						P: []int{0, 1},
						L: [][]string{{"1", "0"}, {"1/2", "1"}},
						U: [][]string{{"-2", "-1"}, {"0", "-3/2"}},
					},
				},
				{
					Lambda: "1",
					Value:  "0",
					LU: MatLUWitness{
						P: []int{0, 1},
						L: [][]string{{"1", "0"}, {"1", "1"}},
						U: [][]string{{"-1", "-1"}, {"0", "0"}},
					},
				},
				{
					Lambda: "2",
					Value:  "-1",
					LU: MatLUWitness{
						P: []int{1, 0},
						L: [][]string{{"1", "0"}, {"0", "1"}},
						U: [][]string{{"-1", "0"}, {"0", "-1"}},
					},
				},
			},
		})
	if err := VerifyObligation(&charOK); err != nil {
		t.Fatalf("MatCert charpoly failed: %v", err)
	}

	// Negative: charpoly missing one witness (only 2 < 3 = n+1).
	charShort, _ := NewObligation("mc2", sp, StatusProved, RuleMatCert, "charpoly(A)",
		MatCertEvidence{
			Op:     "charpoly",
			A:      [][]string{{"2", "1"}, {"1", "2"}},
			Coeffs: []string{"3", "-4", "1"},
			CharEvals: []CharPolyEvalWitness{
				{
					Lambda: "0",
					LU: MatLUWitness{
						P: []int{0, 1},
						L: [][]string{{"1", "0"}, {"1/2", "1"}},
						U: [][]string{{"-2", "-1"}, {"0", "-3/2"}},
					},
				},
				{
					Lambda: "1",
					LU: MatLUWitness{
						P: []int{0, 1},
						L: [][]string{{"1", "0"}, {"1", "1"}},
						U: [][]string{{"-1", "-1"}, {"0", "0"}},
					},
				},
			},
		})
	assertErrCode(t, VerifyObligation(&charShort), "E_CERT_INVALID")

	// 7) krawczyk (CERTIFIED ONLY)
	krOK, _ := NewObligation("mk1", sp, StatusCertified, RuleMatCert, "krawczyk",
		MatCertEvidence{
			Op:   "krawczyk",
			AIv:  [][][2]string{{{"2", "2"}, {"0", "0"}}, {{"0", "0"}, {"3", "3"}}},
			BIv:  [][2]string{{"4", "4"}, {"9", "9"}},
			XBox: [][2]string{{"19/10", "21/10"}, {"29/10", "31/10"}},
		})
	if err := VerifyObligation(&krOK); err != nil {
		t.Fatalf("MatCert krawczyk failed: %v", err)
	}

	// Negative: krawczyk promoted to PROVED forbidden!
	krPromo, _ := NewObligation("mk2", sp, StatusProved, RuleMatCert, "krawczyk",
		MatCertEvidence{
			Op:   "krawczyk",
			AIv:  [][][2]string{{{"2", "2"}, {"0", "0"}}, {{"0", "0"}, {"3", "3"}}},
			BIv:  [][2]string{{"4", "4"}, {"9", "9"}},
			XBox: [][2]string{{"19/10", "21/10"}, {"29/10", "31/10"}},
		})
	assertErrCode(t, VerifyObligation(&krPromo), "E_CERT_PROMOTION_FORBIDDEN")

	// Negative: krawczyk non-subset box (does not contain solution x=(2,3)).
	krBad, _ := NewObligation("mk3", sp, StatusCertified, RuleMatCert, "krawczyk",
		MatCertEvidence{
			Op:   "krawczyk",
			AIv:  [][][2]string{{{"2", "2"}, {"0", "0"}}, {{"0", "0"}, {"3", "3"}}},
			BIv:  [][2]string{{"4", "4"}, {"9", "9"}},
			XBox: [][2]string{{"0", "1"}, {"0", "1"}},
		})
	assertErrCode(t, VerifyObligation(&krBad), "E_CERT_INVALID")
}

func TestV2OdeEnclosure(t *testing.T) {
	sp := makeSpan()

	// y' = y, y(0) = 1 -> two contiguous steps [0, 1/4] -> [1/4, 1/2].
	// Exact: e^0.25 ≈ 1.2840254, e^0.5 ≈ 1.6487213.
	ev := OdeEnclosureEvidence{
		Vars: []string{"y"},
		RHS:  []string{"y"},
		Steps: []OdeStepEvidence{
			{
				T0:    [2]string{"0", "0"},
				T1:    [2]string{"1/4", "1/4"},
				YIn:   [][2]string{{"1", "1"}},
				YHull: [][2]string{{"1", "3/2"}},
				YOut:  [][2]string{{"1284/1000", "1285/1000"}},
				Order: 4,
			},
			{
				T0:    [2]string{"1/4", "1/4"},
				T1:    [2]string{"1/2", "1/2"},
				YIn:   [][2]string{{"1284/1000", "1285/1000"}},
				YHull: [][2]string{{"1284/1000", "2"}},
				YOut:  [][2]string{{"164/100", "166/100"}},
				Order: 4,
			},
		},
	}
	ok, _ := NewObligation("ode1", sp, StatusCertified, RuleOdeEnclosure, "y' = y", ev)
	if err := VerifyObligation(&ok); err != nil {
		t.Fatalf("valid OdeEnclosure failed: %v", err)
	}

	// Negative: promotion to PROVED forbidden.
	promo, _ := NewObligation("ode2", sp, StatusProved, RuleOdeEnclosure, "y' = y", ev)
	assertErrCode(t, VerifyObligation(&promo), "E_CERT_PROMOTION_FORBIDDEN")

	// Negative: non-contiguous step in time.
	badTime := ev
	badTime.Steps = append([]OdeStepEvidence(nil), ev.Steps...)
	badTime.Steps[1].T0 = [2]string{"3/10", "3/10"}
	obTime, _ := NewObligation("ode3", sp, StatusCertified, RuleOdeEnclosure, "y' = y", badTime)
	assertErrCode(t, VerifyObligation(&obTime), "E_CERT_INVALID")

	// Negative: y_out too narrow (does not enclose Taylor remainder).
	badOut := ev
	badOut.Steps = []OdeStepEvidence{
		{
			T0:    [2]string{"0", "0"},
			T1:    [2]string{"1/4", "1/4"},
			YIn:   [][2]string{{"1", "1"}},
			YHull: [][2]string{{"1", "3/2"}},
			YOut:  [][2]string{{"12840254/10000000", "12840255/10000000"}},
			Order: 4,
		},
	}
	obOut, _ := NewObligation("ode4", sp, StatusCertified, RuleOdeEnclosure, "y' = y", badOut)
	assertErrCode(t, VerifyObligation(&obOut), "E_CERT_INVALID")

	// Negative: Picard-Lindelof hull too tight.
	badHull := ev
	badHull.Steps = []OdeStepEvidence{
		{
			T0:    [2]string{"0", "0"},
			T1:    [2]string{"1/4", "1/4"},
			YIn:   [][2]string{{"1", "1"}},
			YHull: [][2]string{{"1", "11/10"}}, // 1 + 0.25*1.1 = 1.275 > 1.1!
			YOut:  [][2]string{{"1", "3/2"}},
			Order: 4,
		},
	}
	obHull, _ := NewObligation("ode5", sp, StatusCertified, RuleOdeEnclosure, "y' = y", badHull)
	assertErrCode(t, VerifyObligation(&obHull), "E_CERT_INVALID")
}

func TestV2QuantumCert(t *testing.T) {
	sp := makeSpan()
	pauliX := [][]ComplexRatEntry{{{"0", "0"}, {"1", "0"}}, {{"1", "0"}, {"0", "0"}}}
	pauliY := [][]ComplexRatEntry{{{"0", "0"}, {"0", "-1"}}, {{"0", "1"}, {"0", "0"}}}
	pauliZ := [][]ComplexRatEntry{{{"1", "0"}, {"0", "0"}}, {{"0", "0"}, {"-1", "0"}}}
	twoIZ := [][]ComplexRatEntry{{{"0", "2"}, {"0", "0"}}, {{"0", "0"}, {"0", "-2"}}}
	ket0 := []ComplexRatEntry{{"1", "0"}, {"0", "0"}}

	// Exact ComplexRat -> PROVED
	hOK, _ := NewObligation("q1", sp, StatusProved, RuleQuantumCert, "X hermitian",
		QuantumCertEvidence{Kind: "hermitian", Mode: "ComplexRat", A: pauliX})
	if err := VerifyObligation(&hOK); err != nil {
		t.Fatalf("QuantumCert hermitian ComplexRat failed: %v", err)
	}
	uOK, _ := NewObligation("q2", sp, StatusProved, RuleQuantumCert, "Y unitary",
		QuantumCertEvidence{Kind: "unitary", Mode: "ComplexRat", A: pauliY})
	if err := VerifyObligation(&uOK); err != nil {
		t.Fatalf("QuantumCert unitary ComplexRat failed: %v", err)
	}
	commOK, _ := NewObligation("q3", sp, StatusProved, RuleQuantumCert, "[X,Y] = 2iZ",
		QuantumCertEvidence{Kind: "commutator", Mode: "ComplexRat", A: pauliX, B: pauliY, C: twoIZ})
	if err := VerifyObligation(&commOK); err != nil {
		t.Fatalf("QuantumCert commutator ComplexRat failed: %v", err)
	}
	heisOK, _ := NewObligation("q4", sp, StatusProved, RuleQuantumCert, "Heisenberg X,Y on |0>",
		QuantumCertEvidence{Kind: "heisenberg", Mode: "ComplexRat", A: pauliX, B: pauliY, Psi: ket0})
	if err := VerifyObligation(&heisOK); err != nil {
		t.Fatalf("QuantumCert heisenberg ComplexRat failed: %v", err)
	}

	// ComplexIV -> CERTIFIED (Pauli X Hermitian)
	pauliXIv := [][]ComplexIVEntry{
		{{Re: [2]string{"0", "0"}, Im: [2]string{"0", "0"}}, {Re: [2]string{"1", "1"}, Im: [2]string{"0", "0"}}},
		{{Re: [2]string{"1", "1"}, Im: [2]string{"0", "0"}}, {Re: [2]string{"0", "0"}, Im: [2]string{"0", "0"}}},
	}
	ivOK, _ := NewObligation("q5", sp, StatusCertified, RuleQuantumCert, "X hermitian IV",
		QuantumCertEvidence{Kind: "hermitian", Mode: "ComplexIV", AIv: pauliXIv})
	if err := VerifyObligation(&ivOK); err != nil {
		t.Fatalf("QuantumCert ComplexIV failed: %v", err)
	}
	// ComplexIV promoted to PROVED forbidden!
	ivPromo, _ := NewObligation("q6", sp, StatusProved, RuleQuantumCert, "X hermitian IV",
		QuantumCertEvidence{Kind: "hermitian", Mode: "ComplexIV", AIv: pauliXIv})
	assertErrCode(t, VerifyObligation(&ivPromo), "E_CERT_PROMOTION_FORBIDDEN")

	// float64 -> CHECKED ONLY!
	fOK, _ := NewObligation("q7", sp, StatusChecked, RuleQuantumCert, "Z hermitian f64",
		QuantumCertEvidence{Kind: "hermitian", Mode: "float64", A: pauliZ, Tol: 1e-12})
	if err := VerifyObligation(&fOK); err != nil {
		t.Fatalf("QuantumCert float64 CHECKED failed: %v", err)
	}
	// Adversarial: float64 promoted to PROVED or CERTIFIED MUST FAIL!
	fProved, _ := NewObligation("q8", sp, StatusProved, RuleQuantumCert, "Z hermitian f64",
		QuantumCertEvidence{Kind: "hermitian", Mode: "float64", A: pauliZ, Tol: 1e-12})
	assertErrCode(t, VerifyObligation(&fProved), "E_CERT_PROMOTION_FORBIDDEN")
	fCert, _ := NewObligation("q9", sp, StatusCertified, RuleQuantumCert, "Z hermitian f64",
		QuantumCertEvidence{Kind: "hermitian", Mode: "float64", A: pauliZ, Tol: 1e-12})
	assertErrCode(t, VerifyObligation(&fCert), "E_CERT_PROMOTION_FORBIDDEN")
}

func TestV2PdeMonitor(t *testing.T) {
	sp := makeSpan()
	ok, _ := NewObligation("p1", sp, StatusChecked, RulePdeMonitor, "ns2d monitor",
		PdeMonitorEvidence{
			Scheme:      "ns2d-rk4-fft",
			CFL:         0.22,
			CFLLimit:    0.5,
			MaxDiv:      1e-13,
			EnergyRatio: 0.992,
			NormErr:     1e-14,
			Tol:         1e-6,
		})
	if err := VerifyObligation(&ok); err != nil {
		t.Fatalf("valid PdeMonitor failed: %v", err)
	}

	// Negative: CFL > CFLLimit.
	badCFL, _ := NewObligation("p2", sp, StatusChecked, RulePdeMonitor, "ns2d monitor",
		PdeMonitorEvidence{
			Scheme:      "ns2d-rk4-fft",
			CFL:         0.75,
			CFLLimit:    0.5,
			MaxDiv:      1e-13,
			EnergyRatio: 0.99,
			NormErr:     1e-14,
			Tol:         1e-6,
		})
	assertErrCode(t, VerifyObligation(&badCFL), "E_CERT_INVALID")

	// Negative: promoted to CERTIFIED or PROVED forbidden!
	promoCert, _ := NewObligation("p3", sp, StatusCertified, RulePdeMonitor, "ns2d monitor",
		PdeMonitorEvidence{
			Scheme: "ns2d-rk4-fft", CFL: 0.1, CFLLimit: 0.5, MaxDiv: 0, EnergyRatio: 1.0, NormErr: 0, Tol: 1e-6,
		})
	assertErrCode(t, VerifyObligation(&promoCert), "E_CERT_PROMOTION_FORBIDDEN")
}

func TestV2BmcSynthAndLoopInvariant(t *testing.T) {
	sp := makeSpan()

	// 1) BmcCert refuted trace
	bmcRefOK, _ := NewObligation("b1", sp, StatusRefuted, RuleBmcCert, "counter bad state",
		BmcCertEvidence{
			Mode:  "refuted",
			K:     2,
			Init:  "x == 0",
			Trans: "x_next == x + 1",
			Safe:  "x < 2",
			Trace: []BmcStep{
				{Step: 0, State: map[string]string{"x": "0"}},
				{Step: 1, State: map[string]string{"x": "1"}},
				{Step: 2, State: map[string]string{"x": "2"}},
			},
		})
	if err := VerifyObligation(&bmcRefOK); err != nil {
		t.Fatalf("valid BmcCert refuted failed: %v", err)
	}
	// Bad transition trace rejected.
	bmcRefBad, _ := NewObligation("b2", sp, StatusRefuted, RuleBmcCert, "bad trace",
		BmcCertEvidence{
			Mode:  "refuted",
			K:     2,
			Init:  "x == 0",
			Trans: "x_next == x + 1",
			Safe:  "x < 2",
			Trace: []BmcStep{
				{Step: 0, State: map[string]string{"x": "0"}},
				{Step: 1, State: map[string]string{"x": "2"}},
			},
		})
	assertErrCode(t, VerifyObligation(&bmcRefBad), "E_CERT_INVALID")

	// 2) BmcCert bounded with SatUnsatRup sub-proof (BOUNDED ONLY)
	rup2Clauses := []rup.Clause{
		{rup.Lit(0, false), rup.Lit(1, false)},
		{rup.Lit(0, true)},
		{rup.Lit(1, true)},
	}
	rupSub, _ := NewObligation("rup1", sp, StatusProved, RuleSatUnsatRup, "UNSAT k=1",
		SatUnsatRupEvidence{
			NumVars: 2,
			Clauses: rup2Clauses,
			Trace:   []rup.Clause{{}},
		})
	bmcBndOK, _ := NewObligation("b3", sp, StatusBounded, RuleBmcCert, "bounded safe",
		BmcCertEvidence{Mode: "bounded", K: 1, Init: "x == 0", Trans: "x_next == x", Safe: "x == 0"}, rupSub)
	if err := VerifyObligation(&bmcBndOK); err != nil {
		t.Fatalf("valid BmcCert bounded failed: %v", err)
	}
	bmcBndPromo, _ := NewObligation("b4", sp, StatusProved, RuleBmcCert, "bounded safe",
		BmcCertEvidence{Mode: "bounded", K: 1, Init: "x == 0", Trans: "x_next == x", Safe: "x == 0"}, rupSub)
	assertErrCode(t, VerifyObligation(&bmcBndPromo), "E_CERT_PROMOTION_FORBIDDEN")

	// 3) BmcCert k_induction requires 3 PROVED role-bound non-Refl sub-proofs!
	pBase, _ := NewObligation("base", sp, StatusProved, RuleSatUnsatRup, "NOT(base_unsafe)",
		SatUnsatRupEvidence{NumVars: 2, Clauses: rup2Clauses, Trace: []rup.Clause{{}}})
	pStep, _ := NewObligation("step", sp, StatusProved, RuleSatUnsatRup, "NOT(ind_step_unsafe)",
		SatUnsatRupEvidence{NumVars: 2, Clauses: rup2Clauses, Trace: []rup.Clause{{}}})
	pSafe, _ := NewObligation("safe", sp, StatusProved, RuleSatUnsatRup, "NOT(safety_violated_inductive)",
		SatUnsatRupEvidence{NumVars: 2, Clauses: rup2Clauses, Trace: []rup.Clause{{}}})
	bmcKIndOK, _ := NewObligation("b5", sp, StatusProved, RuleBmcCert, "k-ind safe",
		BmcCertEvidence{Mode: "k_induction", K: 1, Init: "x == 0", Trans: "x_next == x", Safe: "x == 0"}, pBase, pStep, pSafe)
	if err := VerifyObligation(&bmcKIndOK); err != nil {
		t.Fatalf("valid BmcCert k_induction failed: %v", err)
	}
	// Adversarial: BOUNDED premise in k_induction MUST FAIL!
	pBnd, _ := NewObligation("step_bnd", sp, StatusBounded, RuleBoundedForall, "x >= 0",
		BoundedForallEvidence{Var: "x", Lo: "0", Hi: "5", Expr: "x >= 0", Limit: 10})
	bmcKIndBad, _ := NewObligation("b6", sp, StatusProved, RuleBmcCert, "k-ind fake",
		BmcCertEvidence{Mode: "k_induction", K: 1, Init: "x == 0", Trans: "x_next == x", Safe: "x == 0"}, pBase, pBnd, pSafe)
	assertErrCode(t, VerifyObligation(&bmcKIndBad), "E_CERT_PROMOTION_FORBIDDEN")

	// 4) SynthCert bounded + smt
	synBndOK, _ := NewObligation("sy1", sp, StatusBounded, RuleSynthCert, "double(x)",
		SynthCertEvidence{
			Spec:      "res == x + x",
			Candidate: "2 * x",
			Mode:      "bounded",
			Inputs:    []map[string]string{{"x": "0"}, {"x": "3"}, {"x": "-5"}},
		})
	if err := VerifyObligation(&synBndOK); err != nil {
		t.Fatalf("valid SynthCert bounded failed: %v", err)
	}
	// Adversarial: SynthCert bounded promoted to PROVED forbidden!
	synBndPromo, _ := NewObligation("sy2", sp, StatusProved, RuleSynthCert, "double(x)",
		SynthCertEvidence{
			Spec:      "res == x + x",
			Candidate: "2 * x",
			Mode:      "bounded",
			Inputs:    []map[string]string{{"x": "0"}},
		})
	assertErrCode(t, VerifyObligation(&synBndPromo), "E_CERT_PROMOTION_FORBIDDEN")

	smtUnsatBind, _ := NewObligation("su1b", sp, StatusProved, RuleSmtUnsat, "UNSAT ¬spec (x + x != 2*x)",
		SmtUnsatEvidence{
			NumVars: 1,
			Clauses: []rup.Clause{{rup.Lit(0, false)}, {rup.Lit(0, true)}},
			Atoms:   []SmtAtom{{Var: 0, Kind: "lra", Expr: "x + x == 2*x"}},
			Trace:   []rup.Clause{{}},
		})
	synSmtOK, _ := NewObligation("sy3", sp, StatusProved, RuleSynthCert, "double(x)",
		SynthCertEvidence{Spec: "res == 2*x", Candidate: "x + x", Mode: "smt"}, smtUnsatBind)
	if err := VerifyObligation(&synSmtOK); err != nil {
		t.Fatalf("valid SynthCert smt failed: %v", err)
	}

	// 5) LoopInvariant honest Combine!
	rup3Clauses := []rup.Clause{
		{rup.Lit(0, false), rup.Lit(1, false), rup.Lit(2, false)},
		{rup.Lit(0, true)},
		{rup.Lit(1, true)},
		{rup.Lit(2, true)},
	}
	pLoopBase, _ := NewObligation("base", sp, StatusProved, RuleSatUnsatRup, "base: i == 0 => inv",
		SatUnsatRupEvidence{NumVars: 2, Clauses: rup2Clauses, Trace: []rup.Clause{{}}})
	pLoopStep, _ := NewObligation("step", sp, StatusProved, RuleSatUnsatRup, "step: inv && cond => inv_next",
		SatUnsatRupEvidence{NumVars: 3, Clauses: rup3Clauses, Trace: []rup.Clause{{}}})
	pPost, _ := NewObligation("post", sp, StatusProved, RuleSatUnsatRup, "post: inv && !cond => i == n",
		SatUnsatRupEvidence{NumVars: 2, Clauses: rup2Clauses, Trace: []rup.Clause{{}}})
	liProved, _ := NewObligation("li1", sp, StatusProved, RuleLoopInvariant, "loop ok",
		LoopInvariantEvidence{
			Pre: "i == 0", Cond: "i < n", Trans: "i_next == i + 1", Inv: "0 <= i && i <= n", Post: "i == n",
			BaseID: "base", StepID: "step", PostID: "post",
		}, pLoopBase, pLoopStep, pPost)
	if err := VerifyObligation(&liProved); err != nil {
		t.Fatalf("valid LoopInvariant PROVED failed: %v", err)
	}

	// Honest BOUNDED when termination is BOUNDED.
	pTermBnd, _ := NewObligation("term", sp, StatusBounded, RuleBoundedForall, "term: variant n - i >= 0",
		BoundedForallEvidence{Var: "i", Lo: "0", Hi: "5", Expr: "i <= 5", Limit: 10})
	liBnd, _ := NewObligation("li2", sp, StatusBounded, RuleLoopInvariant, "loop bnd",
		LoopInvariantEvidence{
			Pre: "i == 0", Cond: "i < n", Trans: "i_next == i + 1", Inv: "0 <= i && i <= n", Post: "i == n", Variant: "n - i",
			BaseID: "base", StepID: "step", PostID: "post", TermID: "term",
		}, pLoopBase, pLoopStep, pPost, pTermBnd)
	if err := VerifyObligation(&liBnd); err != nil {
		t.Fatalf("valid LoopInvariant BOUNDED failed: %v", err)
	}

	// Adversarial: lying LoopInvariant status PROVED when termination is BOUNDED!
	liLie, _ := NewObligation("li3", sp, StatusProved, RuleLoopInvariant, "loop lie",
		LoopInvariantEvidence{
			Pre: "i == 0", Cond: "i < n", Trans: "i_next == i + 1", Inv: "0 <= i && i <= n", Post: "i == n", Variant: "n - i",
			BaseID: "base", StepID: "step", PostID: "post", TermID: "term",
		}, pLoopBase, pLoopStep, pPost, pTermBnd)
	assertErrCode(t, VerifyObligation(&liLie), "E_CERT_PROMOTION_FORBIDDEN")

	// Sanity check helper unused warnings never occur.
	if strings.Contains(mustRatStr("1/2").RatString(), " ") {
		t.Fatal("unreachable")
	}
}

func TestV2RedTeamRemediations(t *testing.T) {
	sp := makeSpan()

	// 1) EUF premise step enables bare-variable transitivity: a == b, b == c, a != c.
	l0 := rup.Lit(0, false)
	l1 := rup.Lit(1, false)
	l2 := rup.Lit(2, false)
	eufTransEv := SmtUnsatEvidence{
		NumVars: 3,
		Clauses: []rup.Clause{{l0}, {l1}, {l2}},
		Atoms: []SmtAtom{
			{Var: 0, Kind: "eq", Expr: "a == b"},
			{Var: 1, Kind: "eq", Expr: "b == c"},
			{Var: 2, Kind: "neq", Expr: "a != c"},
		},
		Lemmas: []TLemma{{
			Theory: "euf",
			Clause: rup.Clause{rup.Neg(l0), rup.Neg(l1), rup.Neg(l2)},
			Euf: &EufProof{
				Premises: []int32{l0, l1, l2},
				Steps: []EufStep{
					{Kind: "premise", LHS: "a", RHS: "b"},
					{Kind: "premise", LHS: "b", RHS: "c"},
					{Kind: "trans", LHS: "a", RHS: "c", From: []int{0, 1}},
				},
				ConclLit: -1,
			},
		}},
		Trace: []rup.Clause{{}},
	}
	eufTransOb, _ := NewObligation("euf-trans", sp, StatusProved, RuleSmtUnsat, "UNSAT", eufTransEv)
	if err := VerifyObligation(&eufTransOb); err != nil {
		t.Fatalf("valid EUF premise+trans failed: %v", err)
	}
	// Forged premise step not in ep.Premises must fail.
	eufBadPrem := eufTransEv
	eufBadPrem.Lemmas = []TLemma{{
		Theory: "euf",
		Clause: rup.Clause{rup.Neg(l0), rup.Neg(l1), rup.Neg(l2)},
		Euf: &EufProof{
			Premises: []int32{l0, l2},
			Steps: []EufStep{
				{Kind: "premise", LHS: "a", RHS: "b"},
				{Kind: "premise", LHS: "b", RHS: "c"},
				{Kind: "trans", LHS: "a", RHS: "c", From: []int{0, 1}},
			},
			ConclLit: -1,
		},
	}}
	eufBadOb, _ := NewObligation("euf-bad-prem", sp, StatusProved, RuleSmtUnsat, "UNSAT", eufBadPrem)
	assertErrCode(t, VerifyObligation(&eufBadOb), "E_CERT_INVALID")

	// 2) parseRat exponent cap rejects OOM-scale exponents.
	if _, err := parseRat("1e1000000000"); err == nil {
		t.Fatal("parseRat must reject huge exponent 1e1000000000")
	}
	if _, err := parseRat("1e-100001"); err == nil {
		t.Fatal("parseRat must reject exponent -100001")
	}
	if _, err := parseRat("1e100"); err != nil {
		t.Fatalf("parseRat rejected valid exponent 1e100: %v", err)
	}

	// 3) parseKExpr nesting depth cap rejects deeply nested parens.
	deep := strings.Repeat("(", 200) + "1" + strings.Repeat(")", 200)
	if _, err := parseKExpr(deep); err == nil {
		t.Fatal("parseKExpr must reject 200-deep nested parentheses")
	}

	// 4) Single case-variant JSON key rejected.
	c := FinalizeCertV2(strings.Repeat("a", 64), []Obligation{eufTransOb})
	raw, _ := MarshalCert(c)
	mut := strings.Replace(string(raw), `"schema":`, `"Schema":`, 1)
	if _, err := UnmarshalCert([]byte(mut)); err == nil {
		t.Fatal("UnmarshalCert must reject single case-variant key 'Schema'")
	}

	// 5) ComplexIV hermitian rejects non-finite entry.
	qInf, _ := NewObligation("q-iv-inf", sp, StatusCertified, RuleQuantumCert, "hermitian",
		QuantumCertEvidence{
			Kind: "hermitian",
			Mode: "ComplexIV",
			AIv:  [][]ComplexIVEntry{{{Re: [2]string{"1e100001", "1e100001"}, Im: [2]string{"0", "0"}}}},
			Tol:  1e-6,
			Prec: 64,
		})
	assertErrCode(t, VerifyObligation(&qInf), "E_CERT_INVALID")
}
