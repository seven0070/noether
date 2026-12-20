package smt

import (
	"encoding/json"
	"fmt"
	"math/big"
	"testing"
	"time"

	"noether/internal/sat"
	"noether/internal/sat/rup"
)

func rat(p, q int64) *big.Rat { return big.NewRat(p, q) }

func TestEUFCongruenceAndTransitivity(t *testing.T) {
	// a = b && f(a) != f(b) -> UNSAT with congruence proof lemma.
	s := NewSolver()
	a := s.Term("a")
	b := s.Term("b")
	fa := s.Term("f", a)
	fb := s.Term("f", b)
	s.AssertEq(a, b)
	s.AssertNeq(fa, fb)

	res := s.Solve(true)
	if res.Status != UNSAT {
		t.Fatalf("expected UNSAT, got %s", res.Status)
	}
	if err := rup.VerifyUNSAT(res.NumVars, res.AllClauses(), res.RUPTrace); err != nil {
		t.Fatalf("RUP verify failed: %v", err)
	}
	foundCong := false
	for _, lem := range res.Lemmas {
		if lem.Kind == "euf" && lem.EUF != nil {
			for _, st := range lem.EUF.Steps {
				if st.Kind == "congruence" {
					foundCong = true
				}
			}
		}
	}
	if !foundCong {
		t.Fatalf("expected EUF congruence step in lemmas, got %+v", res.Lemmas)
	}

	// Transitivity chain: a=b, b=c, c=d, f(a)!=f(d) -> UNSAT.
	s2 := NewSolver()
	a2, b2, c2, d2 := s2.Term("a"), s2.Term("b"), s2.Term("c"), s2.Term("d")
	fa2, fd2 := s2.Term("f", a2), s2.Term("f", d2)
	s2.AssertEq(a2, b2)
	s2.AssertEq(b2, c2)
	s2.AssertEq(c2, d2)
	s2.AssertNeq(fa2, fd2)

	res2 := s2.Solve(true)
	if res2.Status != UNSAT {
		t.Fatalf("transitivity chain: expected UNSAT, got %s", res2.Status)
	}
	if err := rup.VerifyUNSAT(res2.NumVars, res2.AllClauses(), res2.RUPTrace); err != nil {
		t.Fatalf("transitivity chain RUP verify failed: %v", err)
	}
	// Expect at least 3 premise literals in the EUF explanation of f(a)==f(d).
	maxPrem := 0
	for _, lem := range res2.Lemmas {
		if lem.EUF != nil && len(lem.EUF.Premises) > maxPrem {
			maxPrem = len(lem.EUF.Premises)
		}
	}
	if maxPrem < 3 {
		t.Fatalf("expected >= 3 EUF premises in transitivity chain, got %d", maxPrem)
	}
}

func TestEUFBacktrackingSAT(t *testing.T) {
	// (a=b || c=d) && f(a)!=f(b) && g(c)=h(d) -> SAT with c=d.
	s := NewSolver()
	a, b, c, d := s.Term("a"), s.Term("b"), s.Term("c"), s.Term("d")
	fa, fb := s.Term("f", a), s.Term("f", b)
	gc, hd := s.Term("g", c), s.Term("h", d)

	eqAB := s.Eq(a, b)
	eqCD := s.Eq(c, d)
	s.AddClause(eqAB, eqCD)
	s.AssertNeq(fa, fb)
	s.AssertEq(gc, hd)

	res := s.Solve(true)
	if res.Status != SAT {
		t.Fatalf("expected SAT, got %s", res.Status)
	}
	if !res.BoolModel[rup.LitVar(eqCD)] {
		t.Fatal("expected c=d to be true in model")
	}
	if res.BoolModel[rup.LitVar(eqAB)] {
		t.Fatal("expected a=b to be false in model")
	}
	if err := rup.VerifyModel(res.NumVars, res.AllClauses(), res.BoolModel); err != nil {
		t.Fatalf("model verification failed: %v", err)
	}
}

func TestLRAFarkasAndWitness(t *testing.T) {
	// UNSAT: x + y <= 1, x >= 1, y > 0 (strict inequality Farkas!)
	s := NewSolver()
	s.AssertArith(LinearConstraint{Coeffs: LinearExpr{"x": rat(1, 1), "y": rat(1, 1)}, Op: OpLE, RHS: rat(1, 1)})
	s.AssertArith(LinearConstraint{Coeffs: LinearExpr{"x": rat(1, 1)}, Op: OpGE, RHS: rat(1, 1)})
	s.AssertArith(LinearConstraint{Coeffs: LinearExpr{"y": rat(1, 1)}, Op: OpGT, RHS: rat(0, 1)})

	res := s.Solve(true)
	if res.Status != UNSAT {
		t.Fatalf("strict LRA: expected UNSAT, got %s", res.Status)
	}
	if err := rup.VerifyUNSAT(res.NumVars, res.AllClauses(), res.RUPTrace); err != nil {
		t.Fatalf("strict LRA RUP verify failed: %v", err)
	}
	foundFarkas := false
	for _, lem := range res.Lemmas {
		if lem.Kind == "farkas" && lem.Farkas != nil {
			if err := VerifyFarkas(lem.Farkas); err != nil {
				t.Fatalf("invalid Farkas cert: %v", err)
			}
			foundFarkas = true
		}
	}
	if !foundFarkas {
		t.Fatalf("expected Farkas lemma, got %+v", res.Lemmas)
	}

	// Non-strict UNSAT cycle via Simplex pivoting:
	// x - y <= -1, y - z <= -1, z - x <= 1
	s2 := NewSolver()
	s2.AssertArith(LinearConstraint{Coeffs: LinearExpr{"x": rat(1, 1), "y": rat(-1, 1)}, Op: OpLE, RHS: rat(-1, 1)})
	s2.AssertArith(LinearConstraint{Coeffs: LinearExpr{"y": rat(1, 1), "z": rat(-1, 1)}, Op: OpLE, RHS: rat(-1, 1)})
	s2.AssertArith(LinearConstraint{Coeffs: LinearExpr{"z": rat(1, 1), "x": rat(-1, 1)}, Op: OpLE, RHS: rat(1, 1)})

	res2 := s2.Solve(true)
	if res2.Status != UNSAT {
		t.Fatalf("cycle LRA: expected UNSAT, got %s", res2.Status)
	}
	if err := rup.VerifyUNSAT(res2.NumVars, res2.AllClauses(), res2.RUPTrace); err != nil {
		t.Fatalf("cycle LRA RUP verify failed: %v", err)
	}

	// Feasible witness with strict inequalities: x > 1/3, x < 1/2, y == 2*x + 1
	s3 := NewSolver()
	c1 := LinearConstraint{Coeffs: LinearExpr{"x": rat(1, 1)}, Op: OpGT, RHS: rat(1, 3)}
	c2 := LinearConstraint{Coeffs: LinearExpr{"x": rat(1, 1)}, Op: OpLT, RHS: rat(1, 2)}
	c3 := LinearConstraint{Coeffs: LinearExpr{"y": rat(1, 1), "x": rat(-2, 1)}, Op: OpEQ, RHS: rat(1, 1)}
	s3.AssertArith(c1)
	s3.AssertArith(c2)
	s3.AssertArith(c3)

	res3 := s3.Solve(true)
	if res3.Status != SAT {
		t.Fatalf("feasible LRA: expected SAT, got %s", res3.Status)
	}
	for _, c := range []LinearConstraint{c1, c2, c3} {
		if !c.Eval(res3.RatEnv) {
			t.Fatalf("witness %v violates %v", res3.RatEnvStr, c)
		}
	}
}

func TestLRABoolCombination(t *testing.T) {
	// (x >= 5 || y >= 5) && x <= 2 && y <= 3 -> UNSAT
	s := NewSolver()
	lx := s.Arith(LinearConstraint{Coeffs: LinearExpr{"x": rat(1, 1)}, Op: OpGE, RHS: rat(5, 1)})
	ly := s.Arith(LinearConstraint{Coeffs: LinearExpr{"y": rat(1, 1)}, Op: OpGE, RHS: rat(5, 1)})
	s.AddClause(lx, ly)
	s.AssertArith(LinearConstraint{Coeffs: LinearExpr{"x": rat(1, 1)}, Op: OpLE, RHS: rat(2, 1)})
	s.AssertArith(LinearConstraint{Coeffs: LinearExpr{"y": rat(1, 1)}, Op: OpLE, RHS: rat(3, 1)})

	res := s.Solve(true)
	if res.Status != UNSAT {
		t.Fatalf("expected UNSAT, got %s", res.Status)
	}
	if err := rup.VerifyUNSAT(res.NumVars, res.AllClauses(), res.RUPTrace); err != nil {
		t.Fatalf("RUP verify failed: %v", err)
	}
}

func TestLIAUnsatAnd12VarFeasible(t *testing.T) {
	// 2*x + 2*y == 3 over Z -> UNSAT via CG cut!
	s := NewSolver()
	s.DeclareInt("x")
	s.DeclareInt("y")
	s.AssertArith(LinearConstraint{
		Coeffs: LinearExpr{"x": rat(2, 1), "y": rat(2, 1)},
		Op:     OpEQ,
		RHS:    rat(3, 1),
	})

	res := s.Solve(true)
	if res.Status != UNSAT {
		t.Fatalf("2x+2y==3: expected UNSAT, got %s", res.Status)
	}
	if res.BBTree == nil {
		t.Fatal("expected non-nil BBTree proof certificate")
	}
	if err := VerifyBBProof(res.BBTree, map[string]bool{"x": true, "y": true}); err != nil {
		t.Fatalf("VerifyBBProof failed: %v", err)
	}
	if err := rup.VerifyUNSAT(res.NumVars, res.AllClauses(), res.RUPTrace); err != nil {
		t.Fatalf("RUP verify failed: %v", err)
	}
	t.Logf("2x+2y==3 UNSAT: cuts=%d bb_nodes=%d proof_kind=%s", res.Stats.Cuts, res.Stats.BBNodes, res.BBTree.Kind)

	// Strictly between consecutive integers: 2 < x < 3 over Z -> UNSAT!
	s2 := NewSolver()
	s2.DeclareInt("x")
	s2.AssertArith(LinearConstraint{Coeffs: LinearExpr{"x": rat(1, 1)}, Op: OpGT, RHS: rat(2, 1)})
	s2.AssertArith(LinearConstraint{Coeffs: LinearExpr{"x": rat(1, 1)}, Op: OpLT, RHS: rat(3, 1)})
	res2 := s2.Solve(true)
	if res2.Status != UNSAT {
		t.Fatalf("2<x<3: expected UNSAT, got %s", res2.Status)
	}
	if err := VerifyBBProof(res2.BBTree, map[string]bool{"x": true}); err != nil {
		t.Fatalf("2<x<3 VerifyBBProof failed: %v", err)
	}
	if err := rup.VerifyUNSAT(res2.NumVars, res2.AllClauses(), res2.RUPTrace); err != nil {
		t.Fatalf("2<x<3 RUP verify failed: %v", err)
	}

	// Feasible integer-only system with 12 variables (exceeds old v1 6-var cap!).
	const n = 12
	s3 := NewSolver()
	var cs []LinearConstraint
	sumAll := make(LinearExpr)
	for i := 0; i < n; i++ {
		name := fmt.Sprintf("x%d", i)
		s3.DeclareInt(name)
		sumAll[name] = rat(1, 1)
		cLo := LinearConstraint{Coeffs: LinearExpr{name: rat(1, 1)}, Op: OpGE, RHS: rat(1, 1)}
		cHi := LinearConstraint{Coeffs: LinearExpr{name: rat(1, 1)}, Op: OpLE, RHS: rat(10, 1)}
		s3.AssertArith(cLo)
		s3.AssertArith(cHi)
		cs = append(cs, cLo, cHi)
		if i > 0 {
			prev := fmt.Sprintf("x%d", i-1)
			cStep := LinearConstraint{
				Coeffs: LinearExpr{name: rat(1, 1), prev: rat(-1, 1)},
				Op:     OpGE,
				RHS:    rat(0, 1),
			}
			s3.AssertArith(cStep)
			cs = append(cs, cStep)
		}
	}
	// Sum == 42 forces non-trivial balancing across all 12 integer variables.
	cSum := LinearConstraint{Coeffs: sumAll, Op: OpEQ, RHS: rat(42, 1)}
	s3.AssertArith(cSum)
	cs = append(cs, cSum)

	res3 := s3.Solve(true)
	if res3.Status != SAT {
		t.Fatalf("12-var LIA: expected SAT, got %s", res3.Status)
	}
	for i := 0; i < n; i++ {
		name := fmt.Sprintf("x%d", i)
		v, ok := res3.RatEnv[name]
		if !ok || !v.IsInt() {
			t.Fatalf("12-var LIA: var %s not integer: %v", name, v)
		}
	}
	for _, c := range cs {
		if !c.Eval(res3.RatEnv) {
			t.Fatalf("12-var LIA: constraint violated by %v: %+v", res3.RatEnvStr, c)
		}
	}
	t.Logf("12-var LIA SAT: env=%v", res3.RatEnvStr)
}

func TestArraysAndSortedBinarySearch(t *testing.T) {
	// select(store(a, i, 7), i) != 7 -> UNSAT
	s := NewSolver()
	arr := s.Term("a")
	idx := s.Term("i")
	seven := s.Term("7")
	st := s.Arrays.Store(arr, idx, seven)
	sel := s.Arrays.Select(st, idx)
	s.AssertNeq(sel, seven)

	res := s.Solve(true)
	if res.Status != UNSAT {
		t.Fatalf("ROW-eq: expected UNSAT, got %s", res.Status)
	}
	if err := rup.VerifyUNSAT(res.NumVars, res.AllClauses(), res.RUPTrace); err != nil {
		t.Fatalf("ROW-eq RUP verify failed: %v", err)
	}

	// ROW-neq: i != j && select(store(a, i, 7), j) != select(a, j) -> UNSAT
	s2 := NewSolver()
	arr2 := s2.Term("a")
	i2, j2 := s2.Term("i"), s2.Term("j")
	v2 := s2.Term("7")
	st2 := s2.Arrays.Store(arr2, i2, v2)
	selSt := s2.Arrays.Select(st2, j2)
	selOrig := s2.Arrays.Select(arr2, j2)
	s2.AssertNeq(i2, j2)
	s2.AssertNeq(selSt, selOrig)

	res2 := s2.Solve(true)
	if res2.Status != UNSAT {
		t.Fatalf("ROW-neq: expected UNSAT, got %s", res2.Status)
	}
	if err := rup.VerifyUNSAT(res2.NumVars, res2.AllClauses(), res2.RUPTrace); err != nil {
		t.Fatalf("ROW-neq RUP verify failed: %v", err)
	}

	// bsearch proof obligation:
	// sorted(a), lo <= mid < hi, a[mid] > t => a[hi-1] > t
	// Negate conclusion: a[hi-1] <= t -> UNSAT!
	s3 := NewSolver()
	s3.DeclareInt("lo")
	s3.DeclareInt("mid")
	s3.DeclareInt("hi")
	s3.DeclareInt("t")

	a3 := s3.Term("a")
	midT := s3.Term("mid")
	him1T := s3.Term("hi_minus_1")

	s3.DeclareInt("hi_m1")
	_, aMidVar := s3.SelectTerm(a3, midT, LinearExpr{"mid": rat(1, 1)})
	_, aHim1Var := s3.SelectTerm(a3, him1T, LinearExpr{"hi_m1": rat(1, 1)})
	s3.AssertArith(LinearConstraint{
		Coeffs: LinearExpr{"hi_m1": rat(1, 1), "hi": rat(-1, 1)},
		Op:     OpEQ,
		RHS:    rat(-1, 1),
	})

	s3.AssertSorted(a3)
	s3.AssertArith(LinearConstraint{Coeffs: LinearExpr{"lo": rat(1, 1), "mid": rat(-1, 1)}, Op: OpLE, RHS: rat(0, 1)})
	s3.AssertArith(LinearConstraint{Coeffs: LinearExpr{"mid": rat(1, 1), "hi": rat(-1, 1)}, Op: OpLT, RHS: rat(0, 1)})
	s3.AssertArith(LinearConstraint{Coeffs: LinearExpr{aMidVar: rat(1, 1), "t": rat(-1, 1)}, Op: OpGT, RHS: rat(0, 1)})
	s3.AssertArith(LinearConstraint{Coeffs: LinearExpr{aHim1Var: rat(1, 1), "t": rat(-1, 1)}, Op: OpLE, RHS: rat(0, 1)})

	res3 := s3.Solve(true)
	if res3.Status != UNSAT {
		t.Fatalf("sorted bsearch: expected UNSAT, got %s", res3.Status)
	}
	if err := rup.VerifyUNSAT(res3.NumVars, res3.AllClauses(), res3.RUPTrace); err != nil {
		t.Fatalf("sorted bsearch RUP verify failed: %v", err)
	}
}

func TestBVBitBlastAndModLowering(t *testing.T) {
	// (x + y == 5) && (x < 3) && (y < 2) (8-bit unsigned) -> UNSAT with RUP proof!
	x := BVVar{Name: "x", Width: 8}
	y := BVVar{Name: "y", Width: 8}
	res, err := SolveBV([]BVPred{
		{Kind: "eq", L: BVAdd{L: x, R: y}, R: BVConst{Val: 5, Width: 8}},
		{Kind: "ult", L: x, R: BVConst{Val: 3, Width: 8}},
		{Kind: "ult", L: y, R: BVConst{Val: 2, Width: 8}},
	}, true)
	if err != nil {
		t.Fatalf("SolveBV error: %v", err)
	}
	if res.Status != UNSAT {
		t.Fatalf("BV UNSAT: expected UNSAT, got %s", res.Status)
	}
	if err := rup.VerifyUNSAT(res.CNF.NumVars, res.CNF.Clauses, res.RUPTrace); err != nil {
		t.Fatalf("BV RUP verify failed: %v", err)
	}

	// (x ^ y == 0xAA) && (x == 0x55) -> SAT with y == 0xFF
	res2, err := SolveBV([]BVPred{
		{Kind: "eq", L: BVXor{L: x, R: y}, R: BVConst{Val: 0xAA, Width: 8}},
		{Kind: "eq", L: x, R: BVConst{Val: 0x55, Width: 8}},
	}, true)
	if err != nil {
		t.Fatalf("SolveBV SAT error: %v", err)
	}
	if res2.Status != SAT {
		t.Fatalf("BV SAT: expected SAT, got %s", res2.Status)
	}
	if res2.Model["y"] != 0xFF {
		t.Fatalf("expected y=0xFF, got 0x%X", res2.Model["y"])
	}
	if err := rup.VerifyModel(res2.CNF.NumVars, res2.CNF.Clauses, res2.SatModel); err != nil {
		t.Fatalf("BV model verify failed: %v", err)
	}

	// Linear modular lowering: 17 == r (mod 5) -> r == 2, q == 3.
	cs, err := LowerMod(LinearExpr{}, big.NewInt(5), LinearExpr{"r": rat(1, 1)}, "q")
	if err != nil {
		t.Fatal(err)
	}
	// Set constant RHS = 17: -5*q - r == -17
	cs[0].RHS = rat(-17, 1)
	s := NewSolver()
	s.DeclareInt("q")
	s.DeclareInt("r")
	for _, c := range cs {
		s.AssertArith(c)
	}
	mres := s.Solve(true)
	if mres.Status != SAT {
		t.Fatalf("LowerMod: expected SAT, got %s", mres.Status)
	}
	if mres.RatEnv["r"].Cmp(rat(2, 1)) != 0 || mres.RatEnv["q"].Cmp(rat(3, 1)) != 0 {
		t.Fatalf("LowerMod: expected r=2, q=3, got %v", mres.RatEnvStr)
	}

	// LowerModEq: a == b (mod 4) with a=1, b=3 -> UNSAT!
	eqC, err := LowerModEq(LinearExpr{"a": rat(1, 1)}, LinearExpr{"b": rat(1, 1)}, big.NewInt(4), "qm")
	if err != nil {
		t.Fatal(err)
	}
	s2 := NewSolver()
	s2.DeclareInt("a")
	s2.DeclareInt("b")
	s2.DeclareInt("qm")
	s2.AssertArith(eqC)
	s2.AssertArith(LinearConstraint{Coeffs: LinearExpr{"a": rat(1, 1)}, Op: OpEQ, RHS: rat(1, 1)})
	s2.AssertArith(LinearConstraint{Coeffs: LinearExpr{"b": rat(1, 1)}, Op: OpEQ, RHS: rat(3, 1)})
	mres2 := s2.Solve(true)
	if mres2.Status != UNSAT {
		t.Fatalf("LowerModEq 1==3 mod 4: expected UNSAT, got %s", mres2.Status)
	}
}

func TestSchurS3Raw(t *testing.T) {
	// n=13 is SAT (raw, zero sym-break).
	start := time.Now()
	f13, cv13 := SchurCNF(13, 3)
	r13 := sat.Solve(f13, true)
	d13 := time.Since(start)
	if r13.Status != "SAT" {
		t.Fatalf("Schur S(3) n=13: expected SAT, got %s", r13.Status)
	}
	if err := rup.VerifyModel(f13.NumVars, f13.Clauses, r13.Model); err != nil {
		t.Fatalf("Schur n=13 VerifyModel failed: %v", err)
	}
	coloring, err := ExtractSchurColoring(13, 3, cv13, r13.Model)
	if err != nil {
		t.Fatalf("Schur n=13 extract failed: %v", err)
	}
	if err := VerifySchurColoring(13, 3, coloring); err != nil {
		t.Fatalf("Schur n=13 VerifySchurColoring failed: %v", err)
	}
	t.Logf("Schur S(3) n=13 SAT: vars=%d clauses=%d conflicts=%d elapsed=%v coloring=%v",
		f13.NumVars, len(f13.Clauses), r13.Conflicts, d13, coloring[1:])

	// n=14 is UNSAT (raw, zero sym-break).
	start = time.Now()
	f14, _ := SchurCNF(14, 3)
	r14 := sat.Solve(f14, true)
	d14 := time.Since(start)
	if r14.Status != "UNSAT" {
		t.Fatalf("Schur S(3) n=14: expected UNSAT, got %s", r14.Status)
	}
	if err := rup.VerifyUNSAT(f14.NumVars, f14.Clauses, r14.RUPTrace); err != nil {
		t.Fatalf("Schur n=14 VerifyUNSAT failed: %v", err)
	}
	t.Logf("Schur S(3) n=14 UNSAT: vars=%d clauses=%d conflicts=%d rup_clauses=%d elapsed=%v",
		f14.NumVars, len(f14.Clauses), r14.Conflicts, len(r14.RUPTrace), d14)
}

func TestRamseyR34Raw(t *testing.T) {
	// K_8 is SAT (raw).
	start := time.Now()
	f8, _ := RamseyCNF(8, 3, 4)
	r8 := sat.Solve(f8, true)
	d8 := time.Since(start)
	if r8.Status != "SAT" {
		t.Fatalf("R(3,4) K_8: expected SAT, got %s", r8.Status)
	}
	if err := rup.VerifyModel(f8.NumVars, f8.Clauses, r8.Model); err != nil {
		t.Fatalf("R(3,4) K_8 VerifyModel failed: %v", err)
	}
	t.Logf("Ramsey R(3,4) K_8 SAT: vars=%d clauses=%d conflicts=%d elapsed=%v",
		f8.NumVars, len(f8.Clauses), r8.Conflicts, d8)

	// K_9 is UNSAT (raw, zero sym-break).
	start = time.Now()
	f9, _ := RamseyCNF(9, 3, 4)
	r9 := sat.Solve(f9, true)
	d9 := time.Since(start)
	if r9.Status != "UNSAT" {
		t.Fatalf("R(3,4) K_9: expected UNSAT, got %s", r9.Status)
	}
	if err := rup.VerifyUNSAT(f9.NumVars, f9.Clauses, r9.RUPTrace); err != nil {
		t.Fatalf("R(3,4) K_9 VerifyUNSAT failed: %v", err)
	}
	t.Logf("Ramsey R(3,4) K_9 UNSAT: vars=%d clauses=%d conflicts=%d rup_clauses=%d elapsed=%v",
		f9.NumVars, len(f9.Clauses), r9.Conflicts, len(r9.RUPTrace), d9)
}

func TestResultJSONRoundTrip(t *testing.T) {
	s := NewSolver()
	s.DeclareInt("x")
	s.DeclareInt("y")
	s.AssertArith(LinearConstraint{Coeffs: LinearExpr{"x": rat(2, 1), "y": rat(2, 1)}, Op: OpEQ, RHS: rat(3, 1)})
	res := s.Solve(true)
	if res.Status != UNSAT {
		t.Fatalf("expected UNSAT, got %s", res.Status)
	}
	data, err := json.Marshal(res)
	if err != nil {
		t.Fatalf("json.Marshal failed: %v", err)
	}
	var decoded Result
	if err := json.Unmarshal(data, &decoded); err != nil {
		t.Fatalf("json.Unmarshal failed: %v", err)
	}
	if decoded.Status != UNSAT || decoded.BBTree == nil || len(decoded.Lemmas) == 0 {
		t.Fatalf("JSON round-trip lost fields: %+v", decoded)
	}
}

func TestLRADirectAssertOpEQAndBudget(t *testing.T) {
	// 1. Direct LRASolver.Assert(OpEQ): x == 5 && x < 3 must be UNSAT on both Assert and Check.
	lra := NewLRASolver()
	if confl, _ := lra.Assert(LinearConstraint{Coeffs: LinearExpr{"x": rat(1, 1)}, Op: OpEQ, RHS: rat(5, 1)}, 0); confl != nil {
		t.Fatalf("unexpected conflict on x == 5: %v", confl)
	}
	confl, cert := lra.Assert(LinearConstraint{Coeffs: LinearExpr{"x": rat(1, 1)}, Op: OpLT, RHS: rat(3, 1)}, 2)
	if confl == nil || cert == nil {
		t.Fatalf("expected conflict on x == 5 && x < 3, got nil")
	}
	if err := VerifyFarkas(cert); err != nil {
		t.Fatalf("invalid Farkas cert from OpEQ conflict: %v", err)
	}
	chkConfl, chkCert := lra.Check()
	if chkConfl == nil || chkCert == nil {
		t.Fatalf("expected Check() to report cached conflict on x == 5 && x < 3")
	}
	if err := VerifyFarkas(chkCert); err != nil {
		t.Fatalf("invalid Farkas cert from Check(): %v", err)
	}

	// Multi-variable OpEQ contradiction: x + y == 5 && x + y >= 6 -> UNSAT.
	lra2 := NewLRASolver()
	lra2.Assert(LinearConstraint{Coeffs: LinearExpr{"x": rat(1, 1), "y": rat(1, 1)}, Op: OpEQ, RHS: rat(5, 1)}, 0)
	lra2.Assert(LinearConstraint{Coeffs: LinearExpr{"x": rat(1, 1), "y": rat(1, 1)}, Op: OpGE, RHS: rat(6, 1)}, 2)
	if c, f, err := lra2.CheckWithErr(); err != nil || c == nil || f == nil {
		t.Fatalf("expected UNSAT on multi-var OpEQ contradiction, got confl=%v err=%v", c, err)
	} else if err := VerifyFarkas(f); err != nil {
		t.Fatalf("invalid multi-var OpEQ Farkas cert: %v", err)
	}

	// Push/Pop after immediate bound conflict clears cached conflict.
	lra3 := NewLRASolver()
	lra3.Assert(LinearConstraint{Coeffs: LinearExpr{"x": rat(1, 1)}, Op: OpEQ, RHS: rat(5, 1)}, 0)
	lra3.Push()
	if c, _ := lra3.Assert(LinearConstraint{Coeffs: LinearExpr{"x": rat(1, 1)}, Op: OpLT, RHS: rat(3, 1)}, 2); c == nil {
		t.Fatalf("expected level-1 bound conflict")
	}
	lra3.Pop(0)
	if c, _, err := lra3.CheckWithErr(); err != nil || c != nil {
		t.Fatalf("expected SAT after Pop(0), got confl=%v err=%v", c, err)
	}

	// 2. Pivot budget exhaustion returns ErrPivotBudgetExhausted (and Check panics rather than returning SAT).
	lraB := NewLRASolver()
	lraB.SetMaxPivots(1)
	lraB.Assert(LinearConstraint{Coeffs: LinearExpr{"x": rat(1, 1), "y": rat(-1, 1)}, Op: OpLE, RHS: rat(-1, 1)}, 0)
	lraB.Assert(LinearConstraint{Coeffs: LinearExpr{"y": rat(1, 1), "z": rat(-1, 1)}, Op: OpLE, RHS: rat(-1, 1)}, 2)
	lraB.Assert(LinearConstraint{Coeffs: LinearExpr{"z": rat(1, 1), "x": rat(-1, 1)}, Op: OpLE, RHS: rat(1, 1)}, 4)
	lraB.Push()
	confl, cert, err := lraB.CheckWithErr()
	if err != ErrPivotBudgetExhausted {
		t.Fatalf("expected ErrPivotBudgetExhausted, got err=%v confl=%v cert=%v", err, confl, cert)
	}
	if lraB.Err() != ErrPivotBudgetExhausted {
		t.Fatalf("expected lraB.Err() == ErrPivotBudgetExhausted, got %v", lraB.Err())
	}
	didPanic := false
	func() {
		defer func() {
			if r := recover(); r == ErrPivotBudgetExhausted {
				didPanic = true
			}
		}()
		lraB.Check()
	}()
	if !didPanic {
		t.Fatalf("expected Check() to panic with ErrPivotBudgetExhausted on budget exhaustion")
	}
	lraB.Pop(0)
	if lraB.Err() != nil {
		t.Fatalf("expected Pop(0) to clear lastErr, got %v", lraB.Err())
	}
}

func TestEUFPushInternPopCongruence(t *testing.T) {
	euf := NewEUFSolver()
	a := euf.Intern("a")
	b := euf.Intern("b")
	euf.Push()
	fa := euf.Intern("f", a)
	fb := euf.Intern("f", b)
	// Also test nested push/pop with a constant and binary term.
	euf.Push()
	c := euf.Intern("c")
	_ = euf.Intern("g", a, c)
	euf.Pop(1)
	if euf.NumTerms() != 4 {
		t.Fatalf("expected 4 terms after Pop(1), got %d", euf.NumTerms())
	}
	euf.Pop(0)
	if euf.NumTerms() != 2 {
		t.Fatalf("expected 2 terms after Pop(0), got %d", euf.NumTerms())
	}

	fa2 := euf.Intern("f", a)
	fb2 := euf.Intern("f", b)
	if fa2 != fa || fb2 != fb {
		t.Fatalf("expected identical TermIDs after Pop/re-Intern: got (%d,%d), want (%d,%d)", fa2, fb2, fa, fb)
	}
	euf.AssertEq(a, b, 0)
	if euf.Find(fa2) != euf.Find(fb2) {
		t.Fatalf("congruence missed after Push/Intern/Pop/re-Intern: f(a) rep %d != f(b) rep %d", euf.Find(fa2), euf.Find(fb2))
	}
	_, cert := euf.Explain(fa2, fb2)
	if cert == nil || len(cert.Steps) == 0 {
		t.Fatalf("expected non-empty EUF congruence explanation after Pop/re-Intern")
	}
}

func TestArrayNestedStoreROWFixpoint(t *testing.T) {
	// 2-level nested store created inner-to-outer.
	s := NewSolver()
	a, i, j, v, w := s.Term("a"), s.Term("i"), s.Term("j"), s.Term("v"), s.Term("w")
	st1 := s.Arrays.Store(a, j, w)
	st2 := s.Arrays.Store(st1, i, v)
	sel := s.Arrays.Select(st2, j)
	s.AssertNeq(i, j)
	s.AssertNeq(sel, w)
	res := s.Solve(true)
	if res.Status != UNSAT {
		t.Fatalf("nested 2-level store: expected UNSAT, got %s", res.Status)
	}
	if err := rup.VerifyUNSAT(res.NumVars, res.AllClauses(), res.RUPTrace); err != nil {
		t.Fatalf("nested 2-level store RUP failed: %v", err)
	}
	// Repeated Solve should remain UNSAT cleanly without corrupting state.
	resRepeat := s.Solve(true)
	if resRepeat.Status != UNSAT {
		t.Fatalf("nested 2-level store repeat Solve: expected UNSAT, got %s", resRepeat.Status)
	}
	if err := rup.VerifyUNSAT(resRepeat.NumVars, resRepeat.AllClauses(), resRepeat.RUPTrace); err != nil {
		t.Fatalf("nested 2-level store repeat RUP failed: %v", err)
	}

	// 3-level nested store created inner-to-outer.
	s3 := NewSolver()
	a3, i3, j3, k3 := s3.Term("a"), s3.Term("i"), s3.Term("j"), s3.Term("k")
	u3, v3, w3 := s3.Term("u"), s3.Term("v"), s3.Term("w")
	stA := s3.Arrays.Store(a3, k3, u3)
	stB := s3.Arrays.Store(stA, j3, w3)
	stC := s3.Arrays.Store(stB, i3, v3)
	sel3 := s3.Arrays.Select(stC, k3)
	s3.AssertNeq(i3, k3)
	s3.AssertNeq(j3, k3)
	s3.AssertNeq(sel3, u3)
	res3 := s3.Solve(true)
	if res3.Status != UNSAT {
		t.Fatalf("nested 3-level store: expected UNSAT, got %s", res3.Status)
	}
	if err := rup.VerifyUNSAT(res3.NumVars, res3.AllClauses(), res3.RUPTrace); err != nil {
		t.Fatalf("nested 3-level store RUP failed: %v", err)
	}
}

func TestCGCutRawRHSAndLemmaMetadata(t *testing.T) {
	// 1. Solver populates TLemma.CGCut alongside BBSplit for cg_cut lemmas.
	s := NewSolver()
	s.DeclareInt("x")
	s.DeclareInt("y")
	s.AssertArith(LinearConstraint{
		Coeffs: LinearExpr{"x": rat(2, 1), "y": rat(2, 1)},
		Op:     OpEQ,
		RHS:    rat(3, 1),
	})
	res := s.Solve(true)
	if res.Status != UNSAT {
		t.Fatalf("2x+2y==3: expected UNSAT, got %s", res.Status)
	}
	intMap := map[string]bool{"x": true, "y": true}
	foundCG := false
	for _, lem := range res.Lemmas {
		if lem.Kind == "cg_cut" {
			foundCG = true
			if lem.CGCut == nil {
				t.Fatalf("expected TLemma.CGCut to be populated on cg_cut lemma")
			}
			if lem.BBSplit == nil {
				t.Fatalf("expected TLemma.BBSplit to remain populated on cg_cut lemma")
			}
			if err := VerifyCGCut(lem.CGCut, intMap); err != nil {
				t.Fatalf("VerifyCGCut failed on emitted lemma: %v", err)
			}
			// Verify RawRHS rejects tampering.
			tampered := *lem.CGCut
			tampered.RawRHS = "999"
			if err := VerifyCGCut(&tampered, intMap); err == nil {
				t.Fatalf("expected VerifyCGCut to reject tampered RawRHS")
			}
		}
	}
	if !foundCG {
		t.Fatalf("expected at least one cg_cut lemma in result, got %+v", res.Lemmas)
	}

	// 2. Direct gomoryCut emits exact sum(w_i * b_i) in RawRHS (never shifted by -fb0).
	lra := NewLRASolver()
	// 2x + y = 3, y = 0 => x = 3/2. Pivot x into basis with tight integer non-basics s=3, y=0.
	lra.Assert(LinearConstraint{Coeffs: LinearExpr{"x": rat(2, 1), "y": rat(1, 1)}, Op: OpEQ, RHS: rat(3, 1)}, 0)
	lra.Assert(LinearConstraint{Coeffs: LinearExpr{"y": rat(1, 1)}, Op: OpEQ, RHS: rat(0, 1)}, 2)
	if c, _, err := lra.CheckWithErr(); err != nil || c != nil {
		t.Fatalf("expected feasible relaxation, got confl=%v err=%v", c, err)
	}
	xID := lra.varIndex["x"]
	if lra.basicRow[xID] < 0 {
		lra.pivot(0, xID)
	}
	cutCert, cutC, ok := gomoryCut(lra, xID, intMap)
	if !ok {
		t.Fatalf("expected gomoryCut to succeed for fractional basic var x=3/2")
	}
	if err := VerifyCGCut(cutCert, intMap); err != nil {
		t.Fatalf("gomoryCut produced invalid cert (RawRHS=%q RHS=%q): %v", cutCert.RawRHS, cutCert.RHS, err)
	}
	if cutCert.RawRHS != "-3/2" || cutCert.RHS != "-2" {
		t.Fatalf("unexpected gomoryCut RHS metadata: got RawRHS=%q RHS=%q, want RawRHS=\"-3/2\" RHS=\"-2\"", cutCert.RawRHS, cutCert.RHS)
	}
	if cutC.Op != OpLE || cutC.Coeffs["x"].Cmp(rat(-1, 1)) != 0 || cutC.Coeffs["y"].Cmp(rat(-1, 1)) != 0 {
		t.Fatalf("unexpected gomoryCut constraint: %+v", cutC)
	}
}
