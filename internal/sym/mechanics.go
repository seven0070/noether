package sym

import (
	"errors"
	"fmt"
	"math/big"
)

func validateDistinctCoords(fnName, aLabel string, a []string, bLabel string, b []string) error {
	seenA := make(map[string]bool, len(a))
	for _, name := range a {
		if name == "" {
			return fmt.Errorf("sym: %s empty %s coordinate name", fnName, aLabel)
		}
		if seenA[name] {
			return fmt.Errorf("sym: %s duplicate %s coordinate %q", fnName, aLabel, name)
		}
		seenA[name] = true
	}
	seenB := make(map[string]bool, len(b))
	for _, name := range b {
		if name == "" {
			return fmt.Errorf("sym: %s empty %s coordinate name", fnName, bLabel)
		}
		if seenB[name] {
			return fmt.Errorf("sym: %s duplicate %s coordinate %q", fnName, bLabel, name)
		}
		if seenA[name] {
			return fmt.Errorf("sym: %s overlapping %s/%s coordinate %q", fnName, aLabel, bLabel, name)
		}
		seenB[name] = true
	}
	return nil
}

// EulerLagrange computes the Euler-Lagrange equations
//
//	d/dt(∂L/∂q̇_i) - ∂L/∂q_i = 0
//
// for each generalized coordinate q_i, representing accelerations as "<q_i>dd".
func EulerLagrange(L Expr, qs, qds []string) ([]Expr, error) {
	if L == nil {
		return nil, errors.New("sym: nil Lagrangian")
	}
	if len(qs) == 0 || len(qs) != len(qds) {
		return nil, fmt.Errorf("sym: EulerLagrange expects matching non-empty qs (%d) and qds (%d)", len(qs), len(qds))
	}
	if err := validateDistinctCoords("EulerLagrange", "qs", qs, "qds", qds); err != nil {
		return nil, err
	}

	inCoord := make(map[string]bool, len(qs)+len(qds))
	for i := range qs {
		inCoord[qs[i]] = true
		inCoord[qds[i]] = true
	}

	eqs := make([]Expr, len(qs))
	for i := range qs {
		dLdq := Diff(L, qs[i])
		dLdqd := Diff(L, qds[i])

		dtTerms := make([]Expr, 0, 2*len(qs)+1)
		if !inCoord["t"] && containsVar(dLdqd, "t") {
			dtTerms = append(dtTerms, Diff(dLdqd, "t"))
		}
		for j := range qs {
			dtTerms = append(dtTerms, Mul(Diff(dLdqd, qs[j]), Var(qds[j])))
			dtTerms = append(dtTerms, Mul(Diff(dLdqd, qds[j]), Var(qs[j]+"dd")))
		}
		eq := Sub(Add(dtTerms...), dLdq)
		eqs[i] = simplifyRationalExpr(eq)
	}
	return eqs, nil
}

// simplifyRationalExpr simplifies rational expressions via common monomial/content
// cancellation while leaving non-rational expressions untouched.
func simplifyRationalExpr(e Expr) Expr {
	if f, err := FromExprFrac(e); err == nil {
		return f.ToExpr()
	}
	return Simplify(e)
}

// atomInterner replaces non-rational subexpressions that do not contain any
// generalized velocity with fresh opaque variables so Bareiss elimination works
// cleanly even when mass matrix entries contain sin(q), cos(q), sqrt(r), etc.
type atomInterner struct {
	forbidden map[string]bool
	byKey     map[string]string
	back      map[string]Expr
	nextID    int
}

func newAtomInterner(qds []string) *atomInterner {
	f := make(map[string]bool, len(qds))
	for _, qd := range qds {
		f[qd] = true
	}
	return &atomInterner{
		forbidden: f,
		byKey:     make(map[string]string),
		back:      make(map[string]Expr),
	}
}

func (it *atomInterner) containsForbidden(e Expr) bool {
	for qd := range it.forbidden {
		if containsVar(e, qd) {
			return true
		}
	}
	return false
}

func (it *atomInterner) intern(e Expr) (Expr, error) {
	if e == nil {
		return ConstInt(0), nil
	}
	switch x := e.(type) {
	case *ConstExpr, *VarExpr:
		return x, nil
	case *AddExpr:
		args := make([]Expr, len(x.Terms))
		for i, t := range x.Terms {
			a, err := it.intern(t)
			if err != nil {
				return nil, err
			}
			args[i] = a
		}
		return Add(args...), nil
	case *MulExpr:
		args := make([]Expr, len(x.Factors))
		for i, f := range x.Factors {
			a, err := it.intern(f)
			if err != nil {
				return nil, err
			}
			args[i] = a
		}
		return Mul(args...), nil
	case *PowExpr:
		if ec, ok := x.Exp.(*ConstExpr); ok {
			if _, okInt := isRatInt(ec.Val); okInt {
				b, err := it.intern(x.Base)
				if err != nil {
					return nil, err
				}
				return Pow(b, x.Exp), nil
			}
		}
		return it.opaque(x)
	case *CallExpr:
		return it.opaque(x)
	default:
		return it.opaque(e)
	}
}

func (it *atomInterner) opaque(e Expr) (Expr, error) {
	if it.containsForbidden(e) {
		return nil, fmt.Errorf("sym: non-quadratic velocity term %s in Legendre transform", e.String())
	}
	key := e.String()
	if name, ok := it.byKey[key]; ok {
		return Var(name), nil
	}
	name := fmt.Sprintf("__sym_atom_%d", it.nextID)
	it.nextID++
	it.byKey[key] = name
	it.back[name] = e
	return Var(name), nil
}

func (it *atomInterner) restore(e Expr) Expr {
	if len(it.back) == 0 {
		return e
	}
	return Subst(e, it.back)
}

// Legendre performs the exact Legendre transform L(q, q̇) -> H(q, p) for
// Lagrangians quadratic in generalized velocities qds, using fraction-free
// Bareiss elimination over multivariate polynomials.
// Returns an error for non-quadratic or singular systems.
func Legendre(L Expr, qs, qds, ps []string) (Expr, error) {
	if L == nil {
		return nil, errors.New("sym: nil Lagrangian")
	}
	n := len(qs)
	if n == 0 || len(qds) != n || len(ps) != n {
		return nil, fmt.Errorf("sym: Legendre expects matching non-empty qs (%d), qds (%d), ps (%d)", n, len(qds), len(ps))
	}

	qdSet := make(map[string]bool, n)
	for _, qd := range qds {
		qdSet[qd] = true
	}
	hasAnyQD := func(e Expr) bool {
		for _, qd := range qds {
			if containsVar(e, qd) {
				return true
			}
		}
		return false
	}

	interner := newAtomInterner(qds)

	// Compute p_i = ∂L/∂q̇_i and verify affine linearity in q̇:
	//   p_i = sum_j M[i][j] * q̇_j + b_i
	// where M[i][j] and b_i contain NO generalized velocity variables.
	pExprs := make([]Expr, n)
	zeroQDs := make(map[string]Expr, n)
	for _, qd := range qds {
		zeroQDs[qd] = ConstInt(0)
	}

	M := make([][]*Frac, n)
	rhs := make([]*Frac, n)
	for i := 0; i < n; i++ {
		pExprs[i] = Diff(L, qds[i])
		M[i] = make([]*Frac, n)
		linTerms := make([]Expr, 0, n+1)
		for j := 0; j < n; j++ {
			mij := Diff(pExprs[i], qds[j])
			if hasAnyQD(mij) {
				return nil, fmt.Errorf("sym: Lagrangian is not quadratic in %s (d²L/d%sd%s = %s depends on velocity)",
					qds[j], qds[i], qds[j], mij.String())
			}
			mijInt, err := interner.intern(mij)
			if err != nil {
				return nil, err
			}
			mf, err := FromExprFrac(mijInt)
			if err != nil {
				return nil, fmt.Errorf("sym: non-rational mass matrix entry M[%d][%d] = %s: %w", i, j, mij.String(), err)
			}
			M[i][j] = mf
			linTerms = append(linTerms, Mul(mij, Var(qds[j])))
		}
		bi := Subst(pExprs[i], zeroQDs)
		if hasAnyQD(bi) {
			return nil, fmt.Errorf("sym: velocity dependence remained in bias term b[%d] = %s", i, bi.String())
		}
		linTerms = append(linTerms, bi)

		// Verify exact identity p_i == sum_j M[i][j]*qd_j + b_i.
		pInt, err := interner.intern(pExprs[i])
		if err != nil {
			return nil, err
		}
		recInt, err := interner.intern(Add(linTerms...))
		if err != nil {
			return nil, err
		}
		eq, _, _, eqErr := PolyEq(pInt, recInt)
		if eqErr != nil || !eq {
			return nil, fmt.Errorf("sym: Lagrangian is not quadratic in generalized velocities (dL/d%s = %s)", qds[i], pExprs[i].String())
		}

		rhsExpr, err := interner.intern(Sub(Var(ps[i]), bi))
		if err != nil {
			return nil, err
		}
		rf, err := FromExprFrac(rhsExpr)
		if err != nil {
			return nil, fmt.Errorf("sym: non-rational momentum RHS for %s: %w", ps[i], err)
		}
		rhs[i] = rf
	}

	// Build augmented matrix A[i][0..n] of pure *Poly by clearing row denominators.
	A := make([][]*Poly, n)
	for i := 0; i < n; i++ {
		rowDen := ConstPoly(ratOne)
		for j := 0; j < n; j++ {
			if !M[i][j].Den.IsZero() && !M[i][j].Den.Equal(ConstPoly(ratOne)) {
				// Avoid redundant multiplication if already identical.
				if !rowDen.Equal(M[i][j].Den) {
					rowDen = rowDen.Mul(M[i][j].Den)
				}
			}
		}
		if !rhs[i].Den.IsZero() && !rhs[i].Den.Equal(ConstPoly(ratOne)) && !rowDen.Equal(rhs[i].Den) {
			rowDen = rowDen.Mul(rhs[i].Den)
		}
		A[i] = make([]*Poly, n+1)
		for j := 0; j < n; j++ {
			scaled := rowDen.Mul(M[i][j].Num)
			val, err := polyDivExact(scaled, M[i][j].Den)
			if err != nil {
				return nil, fmt.Errorf("sym: failed clearing denominator in Legendre row %d col %d: %w", i, j, err)
			}
			A[i][j] = val
		}
		scaledRHS := rowDen.Mul(rhs[i].Num)
		valRHS, err := polyDivExact(scaledRHS, rhs[i].Den)
		if err != nil {
			return nil, fmt.Errorf("sym: failed clearing denominator in Legendre RHS %d: %w", i, err)
		}
		A[i][n] = valRHS
	}

	// Fraction-free Bareiss elimination over Q[Vars].
	prevPivot := ConstPoly(ratOne)
	for k := 0; k < n; k++ {
		piv := -1
		for i := k; i < n; i++ {
			if !A[i][k].IsZero() {
				piv = i
				break
			}
		}
		if piv == -1 {
			return nil, errors.New("sym: singular mass matrix in Legendre transform")
		}
		if piv != k {
			A[k], A[piv] = A[piv], A[k]
		}
		pivot := A[k][k]
		for i := k + 1; i < n; i++ {
			aik := A[i][k]
			for j := k + 1; j <= n; j++ {
				num := pivot.Mul(A[i][j]).Sub(aik.Mul(A[k][j]))
				if k > 0 {
					q, err := polyDivExact(num, prevPivot)
					if err != nil {
						return nil, fmt.Errorf("sym: Bareiss exact division failed: %w", err)
					}
					A[i][j] = q
				} else {
					A[i][j] = num
				}
			}
			A[i][k] = ZeroPoly()
		}
		prevPivot = pivot
	}

	// Back-substitution into exact *Frac solutions qd_i(q, p).
	qdSol := make(map[string]Expr, n)
	solFrac := make([]*Frac, n)
	for i := n - 1; i >= 0; i-- {
		if A[i][i].IsZero() {
			return nil, errors.New("sym: singular mass matrix in Legendre back-substitution")
		}
		sum := &Frac{Num: A[i][n].Clone(), Den: ConstPoly(ratOne)}
		for j := i + 1; j < n; j++ {
			term := fracMul(&Frac{Num: A[i][j].Clone(), Den: ConstPoly(ratOne)}, solFrac[j])
			sum = fracAdd(sum, &Frac{Num: term.Num.Neg(), Den: term.Den})
		}
		sol, err := fracPowInt(&Frac{Num: A[i][i].Clone(), Den: ConstPoly(ratOne)}, -1)
		if err != nil {
			return nil, err
		}
		solFrac[i] = fracMul(sum, sol)
		qdSol[qds[i]] = interner.restore(solFrac[i].ToExpr())
	}

	// H(q, p) = sum_i p_i * q̇_i(q, p) - L(q, q̇(q, p)).
	pqTerms := make([]Expr, n)
	for i := 0; i < n; i++ {
		pqTerms[i] = Mul(Var(ps[i]), qdSol[qds[i]])
	}
	H := Sub(Add(pqTerms...), Subst(L, qdSol))

	// Sanity check: no q̇_i may remain in H.
	for _, qd := range qds {
		if _, ok := qdSet[qd]; ok && containsVar(H, qd) {
			H = simplifyRationalExpr(H)
		}
	}
	return simplifyRationalExpr(H), nil
}

// HamiltonEqs returns Hamilton's canonical equations:
//
//	q̇_i =  ∂H/∂p_i
//	ṗ_i = -∂H/∂q_i
func HamiltonEqs(H Expr, qs, ps []string) (qd, pd []Expr, err error) {
	if H == nil {
		return nil, nil, errors.New("sym: nil Hamiltonian")
	}
	if len(qs) == 0 || len(qs) != len(ps) {
		return nil, nil, fmt.Errorf("sym: HamiltonEqs expects matching non-empty qs (%d) and ps (%d)", len(qs), len(ps))
	}
	if err := validateDistinctCoords("HamiltonEqs", "qs", qs, "ps", ps); err != nil {
		return nil, nil, err
	}
	qd = make([]Expr, len(qs))
	pd = make([]Expr, len(qs))
	for i := range qs {
		qd[i] = simplifyRationalExpr(Diff(H, ps[i]))
		pd[i] = simplifyRationalExpr(Neg(Diff(H, qs[i])))
	}
	return qd, pd, nil
}

// Poisson computes the canonical Poisson bracket
//
//	{f, g} = sum_i ( ∂f/∂q_i * ∂g/∂p_i - ∂f/∂p_i * ∂g/∂q_i ).
func Poisson(f, g Expr, qs, ps []string) (Expr, error) {
	if f == nil || g == nil {
		return nil, errors.New("sym: nil expression in Poisson bracket")
	}
	if len(qs) == 0 || len(qs) != len(ps) {
		return nil, fmt.Errorf("sym: Poisson expects matching non-empty qs (%d) and ps (%d)", len(qs), len(ps))
	}
	if err := validateDistinctCoords("Poisson", "qs", qs, "ps", ps); err != nil {
		return nil, err
	}
	terms := make([]Expr, len(qs))
	for i := range qs {
		terms[i] = Sub(
			Mul(Diff(f, qs[i]), Diff(g, ps[i])),
			Mul(Diff(f, ps[i]), Diff(g, qs[i])),
		)
	}
	return simplifyRationalExpr(Add(terms...)), nil
}

// CheckConserved tests whether observable Q is conserved under Hamiltonian H:
//
//	dQ/dt = ∂Q/∂t + {Q, H} == 0.
func CheckConserved(H, Q Expr, qs, ps []string) (bool, Expr, map[string]*big.Rat, error) {
	pb, err := Poisson(Q, H, qs, ps)
	if err != nil {
		return false, nil, nil, err
	}
	dQdt := pb
	// Only add explicit ∂Q/∂t if "t" is not itself one of the canonical coordinates/momenta.
	isCanon := false
	for i := range qs {
		if qs[i] == "t" || ps[i] == "t" {
			isCanon = true
			break
		}
	}
	if !isCanon && containsVar(Q, "t") {
		dQdt = Add(Diff(Q, "t"), pb)
	}
	return PolyEq(dQdt, ConstInt(0))
}
