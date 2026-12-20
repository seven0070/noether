package sym

import (
	"math/big"
	"strings"
	"testing"
	"time"
)

func assertBasisValid(t *testing.T, gb *GrobnerBasis) {
	t.Helper()
	// Every basis element must be monic and satisfy Basis[k] == Σ Cofactors[k][j]*Gens[j].
	for k := range gb.Basis {
		if len(gb.basisPoly[k]) == 0 {
			t.Fatalf("basis[%d] is unexpectedly zero", k)
		}
		if gb.basisPoly[k][0].coeff.Cmp(big.NewRat(1, 1)) != 0 {
			t.Fatalf("basis[%d] = %s is not monic (lc=%s)", k, gb.Basis[k], gb.basisPoly[k][0].coeff.RatString())
		}
		ok, err := VerifyCofactors(gb.Gens, gb.Basis[k], gb.Cofactors[k])
		if err != nil {
			t.Fatalf("VerifyCofactors(basis[%d]) error: %v", k, err)
		}
		if !ok {
			t.Fatalf("VerifyCofactors(basis[%d]) failed for %s", k, gb.Basis[k])
		}
		// Check reducedness: no term of basis[k] is divisible by LM(basis[m]) for m != k.
		for m := range gb.Basis {
			if m == k {
				continue
			}
			lm := gb.basisPoly[m][0].exps
			for ti, term := range gb.basisPoly[k] {
				if monomDivides(lm, term.exps) {
					t.Fatalf("basis[%d] term %d is divisible by LM(basis[%d]) (not reduced)", k, ti, m)
				}
			}
		}
	}
}

func assertRemainderReduced(t *testing.T, gb *GrobnerBasis, rem Expr) {
	t.Helper()
	tp, err := FromExpr(rem)
	if err != nil {
		t.Fatalf("FromExpr(rem) error: %v", err)
	}
	if tp.IsZero() {
		t.Fatalf("expected nonzero remainder, got 0")
	}
	varIdx := make(map[string]int, len(gb.Vars))
	for i, v := range gb.Vars {
		varIdx[v] = i
	}
	for _, m := range tp.Terms {
		exps := make([]int, len(gb.Vars))
		for i, v := range tp.Vars {
			if idx, ok := varIdx[v]; ok {
				exps[idx] = m.Exps[i]
			}
		}
		for k, gk := range gb.basisPoly {
			if monomDivides(gk[0].exps, exps) {
				t.Fatalf("remainder %s has term divisible by LM(basis[%d]=%s)", rem, k, gb.Basis[k])
			}
		}
	}
}

func TestGrobnerTextbookReducedBasis(t *testing.T) {
	// Cox-Little-O'Shea Ch. 2 §7 Example:
	// I = ⟨x^3 - 2*x*y, x^2*y - 2*y^2 + x⟩ under grlex (x > y)
	// Reduced monic basis is {x^2, x*y, y^2 - (1/2)*x}.
	x, y := Var("x"), Var("y")
	gens := []Expr{
		Sub(PowInt(x, 3), Mul(ConstInt(2), x, y)),
		Add(Sub(Mul(PowInt(x, 2), y), Mul(ConstInt(2), PowInt(y, 2))), x),
	}
	gb, err := ComputeGrobner(gens, []string{"x", "y"}, GrobnerOptions{Order: OrderGrlex})
	if err != nil {
		t.Fatalf("ComputeGrobner error: %v", err)
	}
	assertBasisValid(t, gb)

	want := []Expr{
		PowInt(x, 2),
		Mul(x, y),
		Sub(PowInt(y, 2), Mul(ConstRat(big.NewRat(1, 2)), x)),
	}
	if len(gb.Basis) != len(want) {
		t.Fatalf("got %d basis elements (%v), want %d (%v)", len(gb.Basis), gb.Basis, len(want), want)
	}
	for i := range want {
		pGot, _ := FromExpr(gb.Basis[i])
		pWant, _ := FromExpr(want[i])
		if !pGot.Equal(pWant) {
			t.Fatalf("basis[%d] = %s, want %s", i, gb.Basis[i], want[i])
		}
	}
}

func TestGrobnerIdealMembershipAndCofactors(t *testing.T) {
	x, y := Var("x"), Var("y")
	f1 := Sub(PowInt(x, 2), ConstInt(1))
	f2 := Sub(Mul(x, y), ConstInt(1))
	gens := []Expr{f1, f2}

	gb, err := ComputeGrobner(gens, []string{"x", "y"}, GrobnerOptions{})
	if err != nil {
		t.Fatalf("ComputeGrobner error: %v", err)
	}
	if gb.Order != OrderGrevlex {
		t.Fatalf("expected default order grevlex, got %s", gb.Order)
	}
	assertBasisValid(t, gb)

	// x - y = x*(x*y - 1) - y*(x^2 - 1) ∈ ⟨f1, f2⟩
	target := Sub(x, y)
	mem, cof, rem, err := IdealMember(gb, target)
	if err != nil {
		t.Fatalf("IdealMember error: %v", err)
	}
	if !mem {
		t.Fatalf("expected %s to be in ideal, got rem=%s", target, rem)
	}
	if !Equal(rem, ConstInt(0)) {
		t.Fatalf("expected zero remainder, got %s", rem)
	}
	ok, err := VerifyCofactors(gens, target, cof)
	if err != nil || !ok {
		t.Fatalf("VerifyCofactors failed: ok=%v err=%v cof=%v", ok, err, cof)
	}

	// Verify tampered cofactor is rejected.
	bad := append([]Expr(nil), cof...)
	bad[0] = Add(bad[0], ConstInt(1))
	ok, err = VerifyCofactors(gens, target, bad)
	if err != nil || ok {
		t.Fatalf("expected tampered cofactor to fail, got ok=%v err=%v", ok, err)
	}

	// Extra variable in target: z*(x - y) ∈ ⟨f1, f2⟩
	z := Var("z")
	targetExtra := Mul(z, Sub(x, y))
	mem, cof, rem, err = IdealMember(gb, targetExtra)
	if err != nil || !mem {
		t.Fatalf("expected %s in ideal, got mem=%v rem=%s err=%v", targetExtra, mem, rem, err)
	}
	ok, err = VerifyCofactors(gens, targetExtra, cof)
	if err != nil || !ok {
		t.Fatalf("VerifyCofactors(extra var) failed: ok=%v err=%v", ok, err)
	}
}

func TestGrobnerNonMemberCanonicalRemainder(t *testing.T) {
	x, y := Var("x"), Var("y")
	gens := []Expr{Sub(y, ConstInt(1))}
	gb, err := ComputeGrobner(gens, []string{"x", "y"}, GrobnerOptions{Order: OrderLex})
	if err != nil {
		t.Fatalf("ComputeGrobner error: %v", err)
	}
	assertBasisValid(t, gb)

	// x^2 + y ≡ x^2 + 1 (mod y - 1); note LT(x^2+y) = x^2 is NOT divisible by y!
	target := Add(PowInt(x, 2), y)
	mem, cof, rem, err := IdealMember(gb, target)
	if err != nil {
		t.Fatalf("IdealMember error: %v", err)
	}
	if mem {
		t.Fatalf("expected %s NOT in ⟨y-1⟩", target)
	}
	if cof != nil {
		t.Fatalf("expected nil cofactors for non-member, got %v", cof)
	}
	assertRemainderReduced(t, gb, rem)

	wantRem, _ := FromExpr(Add(PowInt(x, 2), ConstInt(1)))
	gotRem, _ := FromExpr(rem)
	if !gotRem.Equal(wantRem) {
		t.Fatalf("got remainder %s, want canonical normal form %s", rem, wantRem)
	}

	// Non-member with extra variable z: z + y ≡ z + 1 (mod y - 1)
	targetZ := Add(Var("z"), y)
	mem, _, rem, err = IdealMember(gb, targetZ)
	if err != nil || mem {
		t.Fatalf("expected %s NOT in ⟨y-1⟩, got mem=%v err=%v", targetZ, mem, err)
	}
	wantZ, _ := FromExpr(Add(Var("z"), ConstInt(1)))
	gotZ, _ := FromExpr(rem)
	if !gotZ.Equal(wantZ) {
		t.Fatalf("got remainder %s, want %s", rem, wantZ)
	}
}

func TestGrobnerNullstellensatz(t *testing.T) {
	x, y := Var("x"), Var("y")

	// {x*y - 1, x} has no solution: 1 = 1*(x*y - 1) - y*(x)
	gens := []Expr{Sub(Mul(x, y), ConstInt(1)), x}
	incon, cof, err := Nullstellensatz(gens, []string{"x", "y"}, GrobnerOptions{})
	if err != nil {
		t.Fatalf("Nullstellensatz error: %v", err)
	}
	if !incon {
		t.Fatalf("expected {x*y-1, x} to be inconsistent")
	}
	ok, err := VerifyCofactors(gens, ConstInt(1), cof)
	if err != nil || !ok {
		t.Fatalf("VerifyCofactors failed: ok=%v err=%v cof=%v", ok, err, cof)
	}

	// {x^2 + y^2 - 1, x - 2, y^2 + 2} is inconsistent over C (y^2 = -3 vs y^2 = -2).
	gens2 := []Expr{
		Sub(Add(PowInt(x, 2), PowInt(y, 2)), ConstInt(1)),
		Sub(x, ConstInt(2)),
		Add(PowInt(y, 2), ConstInt(2)),
	}
	incon, cof, err = Nullstellensatz(gens2, []string{"x", "y"}, GrobnerOptions{})
	if err != nil {
		t.Fatalf("Nullstellensatz(gens2) error: %v", err)
	}
	if !incon {
		t.Fatalf("expected gens2 to be inconsistent over C")
	}
	ok, err = VerifyCofactors(gens2, ConstInt(1), cof)
	if err != nil || !ok {
		t.Fatalf("VerifyCofactors(gens2) failed: ok=%v err=%v", ok, err)
	}

	// {x^2 + y^2 - 1, x - 2} IS consistent over C (x=2, y=±i*sqrt(3)).
	gensCons := []Expr{
		Sub(Add(PowInt(x, 2), PowInt(y, 2)), ConstInt(1)),
		Sub(x, ConstInt(2)),
	}
	incon, cof, err = Nullstellensatz(gensCons, []string{"x", "y"}, GrobnerOptions{})
	if err != nil {
		t.Fatalf("Nullstellensatz(consistent) error: %v", err)
	}
	if incon || cof != nil {
		t.Fatalf("expected consistent system over C, got incon=%v cof=%v", incon, cof)
	}

	// Constant nonzero generator short-circuit.
	gensConst := []Expr{x, ConstInt(5)}
	incon, cof, err = Nullstellensatz(gensConst, []string{"x"}, GrobnerOptions{})
	if err != nil || !incon {
		t.Fatalf("expected constant generator to be inconsistent, got incon=%v err=%v", incon, err)
	}
	ok, err = VerifyCofactors(gensConst, ConstInt(1), cof)
	if err != nil || !ok {
		t.Fatalf("VerifyCofactors(const) failed: ok=%v err=%v cof=%v", ok, err, cof)
	}
}

func TestGrobnerEulerLineCollinearity(t *testing.T) {
	// Triangle A=(0,0), B=(1,0), C=(u,v) with v != 0 (Rabinowitsch: 1 - t*v).
	// Circumcenter O=(ox,oy), Centroid G=(gx,gy), Orthocenter H=(hx,hy).
	u, v, tVar := Var("u"), Var("v"), Var("t")
	ox, oy := Var("ox"), Var("oy")
	gx, gy := Var("gx"), Var("gy")
	hx, hy := Var("hx"), Var("hy")

	f1 := Sub(Mul(ConstInt(2), ox), ConstInt(1))                                       // |OA|^2 = |OB|^2
	f2 := Sub(Add(Mul(ConstInt(2), u, ox), Mul(ConstInt(2), v, oy)), Add(PowInt(u, 2), PowInt(v, 2))) // |OA|^2 = |OC|^2
	f3 := Sub(Sub(Mul(ConstInt(3), gx), u), ConstInt(1))                               // 3*gx = u + 1
	f4 := Sub(Mul(ConstInt(3), gy), v)                                                 // 3*gy = v
	f5 := Sub(hx, u)                                                                   // CH ⊥ AB
	f6 := Add(Mul(Sub(hx, ConstInt(1)), u), Mul(hy, v))                                // BH ⊥ AC
	f7 := Sub(ConstInt(1), Mul(tVar, v))                                               // non-degeneracy: v != 0

	gens := []Expr{f1, f2, f3, f4, f5, f6, f7}
	g := Sub(Mul(Sub(gx, ox), Sub(hy, oy)), Mul(Sub(gy, oy), Sub(hx, ox))) // O, G, H collinear

	start := time.Now()
	gb, err := ComputeGrobner(gens, nil, GrobnerOptions{Order: OrderGrevlex})
	if err != nil {
		t.Fatalf("ComputeGrobner(Euler) error: %v", err)
	}
	mem, cof, rem, err := IdealMember(gb, g)
	elapsed := time.Since(start)
	if err != nil {
		t.Fatalf("IdealMember(Euler) error: %v", err)
	}
	t.Logf("Euler line (grevlex, sorted vars): basis=%d elapsed=%s", len(gb.Basis), elapsed)

	if elapsed >= 500*time.Millisecond {
		t.Fatalf("Euler line exceeded 500ms budget: %s", elapsed)
	}
	if !mem {
		t.Fatalf("Euler line collinearity failed: rem=%s", rem)
	}
	if !Equal(rem, ConstInt(0)) {
		t.Fatalf("expected zero remainder, got %s", rem)
	}
	assertBasisValid(t, gb)

	ok, err := VerifyCofactors(gens, g, cof)
	if err != nil || !ok {
		t.Fatalf("VerifyCofactors(Euler) failed: ok=%v err=%v", ok, err)
	}

	// Also prove Euler line directly via Nullstellensatz + Rabinowitsch on g.
	sVar := Var("s")
	nsGens := append(append([]Expr(nil), gens...), Sub(ConstInt(1), Mul(sVar, g)))
	startNS := time.Now()
	incon, nsCof, err := Nullstellensatz(nsGens, nil, GrobnerOptions{Order: OrderGrevlex})
	elapsedNS := time.Since(startNS)
	if err != nil {
		t.Fatalf("Nullstellensatz(Euler) error: %v", err)
	}
	t.Logf("Euler line Nullstellensatz: elapsed=%s", elapsedNS)
	if !incon {
		t.Fatalf("expected Nullstellensatz inconsistency for Euler line")
	}
	ok, err = VerifyCofactors(nsGens, ConstInt(1), nsCof)
	if err != nil || !ok {
		t.Fatalf("VerifyCofactors(Euler NS) failed: ok=%v err=%v", ok, err)
	}
}

func TestGrobnerOrderInvarianceAndLexElimination(t *testing.T) {
	// I = ⟨x^2 + y^2 - 1, x^2 - y⟩
	x, y := Var("x"), Var("y")
	gens := []Expr{
		Sub(Add(PowInt(x, 2), PowInt(y, 2)), ConstInt(1)),
		Sub(PowInt(x, 2), y),
	}
	members := []Expr{
		Sub(Add(PowInt(y, 2), y), ConstInt(1)),
		Add(Mul(x, PowInt(y, 2)), Sub(Mul(x, y), x)),
	}
	nonMembers := []Expr{
		Add(x, y),
		ConstInt(1),
	}

	orders := []MonomialOrder{OrderGrevlex, OrderGrlex, OrderLex}
	for _, ord := range orders {
		gb, err := ComputeGrobner(gens, []string{"x", "y"}, GrobnerOptions{Order: ord})
		if err != nil {
			t.Fatalf("order %s ComputeGrobner error: %v", ord, err)
		}
		assertBasisValid(t, gb)

		for _, m := range members {
			ok, cof, rem, err := IdealMember(gb, m)
			if err != nil || !ok || !Equal(rem, ConstInt(0)) {
				t.Fatalf("order %s: expected %s member, got ok=%v rem=%s err=%v", ord, m, ok, rem, err)
			}
			verified, err := VerifyCofactors(gens, m, cof)
			if err != nil || !verified {
				t.Fatalf("order %s: cofactor verification failed for %s: %v", ord, m, err)
			}
		}
		for _, nm := range nonMembers {
			ok, _, rem, err := IdealMember(gb, nm)
			if err != nil || ok {
				t.Fatalf("order %s: expected %s non-member, got ok=%v err=%v", ord, nm, ok, err)
			}
			assertRemainderReduced(t, gb, rem)
		}

		if ord == OrderLex {
			// Lex order with x > y MUST eliminate x from at least one basis element (y^2 + y - 1).
			foundElim := false
			for _, b := range gb.Basis {
				p, _ := FromExpr(b)
				if len(p.Vars) == 1 && p.Vars[0] == "y" {
					want, _ := FromExpr(Sub(Add(PowInt(y, 2), y), ConstInt(1)))
					if p.Equal(want) {
						foundElim = true
					}
				}
			}
			if !foundElim {
				t.Fatalf("lex basis %v did not contain eliminated polynomial y^2 + y - 1", gb.Basis)
			}
		}
	}
}

func TestGrobnerCyclic3AndDoSCaps(t *testing.T) {
	x, y, z := Var("x"), Var("y"), Var("z")
	cyclic3 := []Expr{
		Add(x, y, z),
		Add(Mul(x, y), Mul(y, z), Mul(z, x)),
		Sub(Mul(x, y, z), ConstInt(1)),
	}
	gb, err := ComputeGrobner(cyclic3, []string{"x", "y", "z"}, GrobnerOptions{Order: OrderGrevlex})
	if err != nil {
		t.Fatalf("ComputeGrobner(cyclic3) error: %v", err)
	}
	assertBasisValid(t, gb)

	// z^3 - 1 ∈ cyclic3
	target := Sub(PowInt(z, 3), ConstInt(1))
	mem, cof, _, err := IdealMember(gb, target)
	if err != nil || !mem {
		t.Fatalf("expected z^3 - 1 ∈ cyclic3, got mem=%v err=%v", mem, err)
	}
	ok, err := VerifyCofactors(cyclic3, target, cof)
	if err != nil || !ok {
		t.Fatalf("VerifyCofactors(cyclic3) failed: ok=%v err=%v", ok, err)
	}

	// DoS caps must return clean errors.
	_, err = ComputeGrobner(cyclic3, []string{"x", "y", "z"}, GrobnerOptions{Order: OrderLex, MaxPairs: 1})
	if err == nil || !strings.Contains(err.Error(), "max pairs") {
		t.Fatalf("expected max pairs error, got %v", err)
	}
	_, err = ComputeGrobner(cyclic3, []string{"x", "y", "z"}, GrobnerOptions{Order: OrderLex, MaxIters: 1})
	if err == nil || !strings.Contains(err.Error(), "max iterations") {
		t.Fatalf("expected max iterations error, got %v", err)
	}
	_, err = ComputeGrobner(cyclic3, []string{"x", "y", "z"}, GrobnerOptions{Order: OrderLex, MaxDegree: 2})
	if err == nil || !strings.Contains(err.Error(), "max degree") {
		t.Fatalf("expected max degree error on generators, got %v", err)
	}
	// All generators have degree 2, but S-pair lcm(x^2, x*y) = x^2*y has degree 3.
	spairDeg := []Expr{Sub(PowInt(x, 2), y), Sub(Mul(x, y), z)}
	_, err = ComputeGrobner(spairDeg, []string{"x", "y", "z"}, GrobnerOptions{Order: OrderLex, MaxDegree: 2})
	if err == nil || !strings.Contains(err.Error(), "max degree") {
		t.Fatalf("expected max degree error on S-pair, got %v", err)
	}
}

func TestGrobnerEdgeCases(t *testing.T) {
	x := Var("x")

	// Empty ideal.
	gb, err := ComputeGrobner(nil, nil, GrobnerOptions{})
	if err != nil {
		t.Fatalf("empty gens error: %v", err)
	}
	if len(gb.Basis) != 0 {
		t.Fatalf("expected empty basis, got %v", gb.Basis)
	}
	mem, cof, rem, err := IdealMember(gb, ConstInt(0))
	if err != nil || !mem || !Equal(rem, ConstInt(0)) || len(cof) != 0 {
		t.Fatalf("0 ∈ ⟨⟩ failed: mem=%v cof=%v rem=%v err=%v", mem, cof, rem, err)
	}
	mem, _, rem, err = IdealMember(gb, x)
	if err != nil || mem || !Equal(rem, x) {
		t.Fatalf("x ∉ ⟨⟩ failed: mem=%v rem=%v err=%v", mem, rem, err)
	}
	incon, _, err := Nullstellensatz(nil, nil, GrobnerOptions{})
	if err != nil || incon {
		t.Fatalf("expected empty system consistent, got incon=%v err=%v", incon, err)
	}

	// All-zero and duplicate generators preserve cofactor alignment.
	dupGens := []Expr{ConstInt(0), Sub(PowInt(x, 2), ConstInt(1)), Sub(PowInt(x, 2), ConstInt(1))}
	gb, err = ComputeGrobner(dupGens, []string{"x"}, GrobnerOptions{})
	if err != nil {
		t.Fatalf("dupGens error: %v", err)
	}
	assertBasisValid(t, gb)
	if len(gb.Cofactors[0]) != 3 {
		t.Fatalf("expected 3 cofactors aligned with original gens, got %d", len(gb.Cofactors[0]))
	}
	mem, cof, _, err = IdealMember(gb, ConstInt(0))
	if err != nil || !mem || len(cof) != 3 {
		t.Fatalf("0 ∈ dupGens failed: mem=%v len(cof)=%d err=%v", mem, len(cof), err)
	}

	// Non-polynomial input error.
	if _, err := ComputeGrobner([]Expr{Call("sin", x)}, nil, GrobnerOptions{}); err == nil {
		t.Fatalf("expected error for non-polynomial generator sin(x)")
	}
	// Missing variable from explicit variable list.
	if _, err := ComputeGrobner([]Expr{Add(x, Var("y"))}, []string{"x"}, GrobnerOptions{}); err == nil {
		t.Fatalf("expected error for undeclared variable y")
	}
	// Invalid option cap.
	if _, err := ComputeGrobner([]Expr{x}, nil, GrobnerOptions{MaxIters: -1}); err == nil {
		t.Fatalf("expected error for negative MaxIters")
	}
	// Mismatched cofactor length in VerifyCofactors.
	if _, err := VerifyCofactors([]Expr{x}, x, nil); err == nil {
		t.Fatalf("expected error for mismatched cofactor length")
	}
}

func TestCmpMonomGrevlex(t *testing.T) {
	// For x > y > z: x^2 > xy > y^2 > xz > yz > z^2.
	order := [][]int{
		{2, 0, 0}, // x^2
		{1, 1, 0}, // xy
		{0, 2, 0}, // y^2
		{1, 0, 1}, // xz
		{0, 1, 1}, // yz
		{0, 0, 2}, // z^2
	}
	for i := 0; i < len(order); i++ {
		for j := i + 1; j < len(order); j++ {
			if c := cmpMonom(order[i], 2, order[j], 2, OrderGrevlex); c <= 0 {
				t.Fatalf("grevlex: expected %v > %v, got %d", order[i], order[j], c)
			}
			if c := cmpMonom(order[j], 2, order[i], 2, OrderGrevlex); c >= 0 {
				t.Fatalf("grevlex: expected %v < %v, got %d", order[j], order[i], c)
			}
		}
	}
}
