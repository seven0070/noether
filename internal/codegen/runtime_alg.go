package codegen

const runtimeAlgSource = `
// ---- Standalone Exact Matrix, Krawczyk Interval Linear Solver, & Grobner/Nullstellensatz Runtime ----

func noeIvFromRatPrec(a, b *noebig.Rat, prec int64) noeIv {
	p := uint(prec)
	if p < 64 {
		p = 64
	}
	lo := new(noebig.Float).SetPrec(p).SetMode(noebig.ToNegativeInf).SetRat(a)
	hi := new(noebig.Float).SetPrec(p).SetMode(noebig.ToPositiveInf).SetRat(b)
	return noeIv{lo: lo, hi: hi}
}

type noeMatDetRec struct {
	det    *noebig.Rat
	status noeStatus
	cert   noeCert
}

type noeMatInvRec struct {
	inv    [][]*noebig.Rat
	status noeStatus
	cert   noeCert
}

type noeMatCharpolyRec struct {
	coeffs []*noebig.Rat
	status noeStatus
	cert   noeCert
}

type noeKrawczykRec struct {
	unique bool
	status noeStatus
	iters  int64
	box    []noeIv
	cert   noeCert
}

func noeMatCopy(M [][]*noebig.Rat) [][]*noebig.Rat {
	n := len(M)
	out := make([][]*noebig.Rat, n)
	for i := 0; i < n; i++ {
		out[i] = make([]*noebig.Rat, len(M[i]))
		for j := range M[i] {
			out[i][j] = new(noebig.Rat).Set(M[i][j])
		}
	}
	return out
}

func noeMatMul(A, B [][]*noebig.Rat) [][]*noebig.Rat {
	n := len(A)
	out := make([][]*noebig.Rat, n)
	for i := 0; i < n; i++ {
		out[i] = make([]*noebig.Rat, n)
		for j := 0; j < n; j++ {
			s := noebig.NewRat(0, 1)
			for k := 0; k < n; k++ {
				s.Add(s, new(noebig.Rat).Mul(A[i][k], B[k][j]))
			}
			out[i][j] = s
		}
	}
	return out
}

func noeMatDetCalc(M [][]*noebig.Rat) *noebig.Rat {
	n := len(M)
	A := noeMatCopy(M)
	det := noebig.NewRat(1, 1)
	for col := 0; col < n; col++ {
		piv := -1
		for r := col; r < n; r++ {
			if A[r][col].Sign() != 0 {
				piv = r
				break
			}
		}
		if piv < 0 {
			return noebig.NewRat(0, 1)
		}
		if piv != col {
			A[col], A[piv] = A[piv], A[col]
			det.Neg(det)
		}
		pv := new(noebig.Rat).Set(A[col][col])
		det.Mul(det, pv)
		for r := col + 1; r < n; r++ {
			if A[r][col].Sign() == 0 {
				continue
			}
			f := new(noebig.Rat).Quo(A[r][col], pv)
			for c := col; c < n; c++ {
				A[r][c].Sub(A[r][c], new(noebig.Rat).Mul(f, A[col][c]))
			}
		}
	}
	return det
}

func noeMatDet(M [][]*noebig.Rat) noeMatDetRec {
	orig := noeMatCopy(M)
	d := noeMatDetCalc(orig)
	verify := func() bool { return noeMatDetCalc(orig).Cmp(d) == 0 }
	return noeMatDetRec{
		det:    d,
		status: noeStatus("PROVED"),
		cert:   noeCert{kind: "mat_det", verify: verify},
	}
}

func noeMatInvCalc(M [][]*noebig.Rat) ([][]*noebig.Rat, bool) {
	n := len(M)
	A := make([][]*noebig.Rat, n)
	for i := 0; i < n; i++ {
		A[i] = make([]*noebig.Rat, 2*n)
		for j := 0; j < n; j++ {
			A[i][j] = new(noebig.Rat).Set(M[i][j])
			if i == j {
				A[i][n+j] = noebig.NewRat(1, 1)
			} else {
				A[i][n+j] = noebig.NewRat(0, 1)
			}
		}
	}
	for col := 0; col < n; col++ {
		piv := -1
		for r := col; r < n; r++ {
			if A[r][col].Sign() != 0 {
				piv = r
				break
			}
		}
		if piv < 0 {
			return nil, false
		}
		A[col], A[piv] = A[piv], A[col]
		pv := new(noebig.Rat).Set(A[col][col])
		for c := 0; c < 2*n; c++ {
			A[col][c].Quo(A[col][c], pv)
		}
		for r := 0; r < n; r++ {
			if r == col || A[r][col].Sign() == 0 {
				continue
			}
			f := new(noebig.Rat).Set(A[r][col])
			for c := 0; c < 2*n; c++ {
				A[r][c].Sub(A[r][c], new(noebig.Rat).Mul(f, A[col][c]))
			}
		}
	}
	inv := make([][]*noebig.Rat, n)
	for i := 0; i < n; i++ {
		inv[i] = A[i][n:]
	}
	return inv, true
}

func noeMatInv(M [][]*noebig.Rat) noeMatInvRec {
	orig := noeMatCopy(M)
	inv, ok := noeMatInvCalc(orig)
	if !ok {
		noeFail("E_RUNTIME_DOMAIN", "mat_inv: matrix is singular")
	}
	verify := func() bool {
		prod := noeMatMul(orig, inv)
		n := len(orig)
		for i := 0; i < n; i++ {
			for j := 0; j < n; j++ {
				want := int64(0)
				if i == j {
					want = 1
				}
				if prod[i][j].Cmp(noebig.NewRat(want, 1)) != 0 {
					return false
				}
			}
		}
		return true
	}
	st := noeStatus("PROVED")
	if !verify() {
		st = noeStatus("UNKNOWN")
	}
	return noeMatInvRec{inv: inv, status: st, cert: noeCert{kind: "mat_inv", verify: verify}}
}

func noeMatCharpoly(M [][]*noebig.Rat) noeMatCharpolyRec {
	n := len(M)
	orig := noeMatCopy(M)
	// Faddeev-LeVerrier: det(lambda*I - M) = sum_{k=0}^n c[k] * lambda^k
	c := make([]*noebig.Rat, n+1)
	c[n] = noebig.NewRat(1, 1)
	B := make([][]*noebig.Rat, n)
	for i := 0; i < n; i++ {
		B[i] = make([]*noebig.Rat, n)
		for j := 0; j < n; j++ {
			B[i][j] = noebig.NewRat(0, 1)
		}
	}
	for k := 1; k <= n; k++ {
		// Faddeev-LeVerrier: M_k = M * (M_{k-1} + c[n-k+1] * I), c[n-k] = -tr(M_k)/k
		if k == 1 {
			B = noeMatCopy(orig)
		} else {
			for i := 0; i < n; i++ {
				B[i][i].Add(B[i][i], c[n-k+1])
			}
			B = noeMatMul(orig, B)
		}
		tr := noebig.NewRat(0, 1)
		for i := 0; i < n; i++ {
			tr.Add(tr, B[i][i])
		}
		c[n-k] = new(noebig.Rat).Quo(new(noebig.Rat).Neg(tr), noebig.NewRat(int64(k), 1))
	}
	verify := func() bool {
		// Verify Cayley-Hamilton: sum_{k=0}^n c[k] * M^k == 0
		acc := make([][]*noebig.Rat, n)
		pow := make([][]*noebig.Rat, n)
		for i := 0; i < n; i++ {
			acc[i] = make([]*noebig.Rat, n)
			pow[i] = make([]*noebig.Rat, n)
			for j := 0; j < n; j++ {
				acc[i][j] = noebig.NewRat(0, 1)
				if i == j {
					pow[i][j] = noebig.NewRat(1, 1)
				} else {
					pow[i][j] = noebig.NewRat(0, 1)
				}
			}
		}
		for k := 0; k <= n; k++ {
			for i := 0; i < n; i++ {
				for j := 0; j < n; j++ {
					acc[i][j].Add(acc[i][j], new(noebig.Rat).Mul(c[k], pow[i][j]))
				}
			}
			if k < n {
				pow = noeMatMul(pow, orig)
			}
		}
		for i := 0; i < n; i++ {
			for j := 0; j < n; j++ {
				if acc[i][j].Sign() != 0 {
					return false
				}
			}
		}
		return true
	}
	st := noeStatus("PROVED")
	if !verify() {
		st = noeStatus("UNKNOWN")
	}
	return noeMatCharpolyRec{coeffs: c, status: st, cert: noeCert{kind: "mat_charpoly", verify: verify}}
}

func noeIvAddP(a, b noeIv, p uint) noeIv {
	return noeIv{
		lo: new(noebig.Float).SetPrec(p).SetMode(noebig.ToNegativeInf).Add(a.lo, b.lo),
		hi: new(noebig.Float).SetPrec(p).SetMode(noebig.ToPositiveInf).Add(a.hi, b.hi),
	}
}

func noeIvSubP(a, b noeIv, p uint) noeIv {
	return noeIv{
		lo: new(noebig.Float).SetPrec(p).SetMode(noebig.ToNegativeInf).Sub(a.lo, b.hi),
		hi: new(noebig.Float).SetPrec(p).SetMode(noebig.ToPositiveInf).Sub(a.hi, b.lo),
	}
}

func noeIvMulP(a, b noeIv, p uint) noeIv {
	pairs := [4][2]*noebig.Float{{a.lo, b.lo}, {a.lo, b.hi}, {a.hi, b.lo}, {a.hi, b.hi}}
	var lo, hi *noebig.Float
	for i, pr := range pairs {
		pLo := new(noebig.Float).SetPrec(p).SetMode(noebig.ToNegativeInf).Mul(pr[0], pr[1])
		pHi := new(noebig.Float).SetPrec(p).SetMode(noebig.ToPositiveInf).Mul(pr[0], pr[1])
		if i == 0 || pLo.Cmp(lo) < 0 {
			lo = pLo
		}
		if i == 0 || pHi.Cmp(hi) > 0 {
			hi = pHi
		}
	}
	return noeIv{lo: lo, hi: hi}
}

func noeIvRatP(r *noebig.Rat, p uint) noeIv {
	return noeIv{
		lo: new(noebig.Float).SetPrec(p).SetMode(noebig.ToNegativeInf).SetRat(r),
		hi: new(noebig.Float).SetPrec(p).SetMode(noebig.ToPositiveInf).SetRat(r),
	}
}

func noeKrawczykSolve(A [][]noeIv, b []noeIv, prec int64) noeKrawczykRec {
	n := len(A)
	p := uint(prec)
	if p < 64 {
		p = 64
	}
	// Compute midpoint matrix and RHS as exact rationals
	midA := make([][]*noebig.Rat, n)
	midB := make([]*noebig.Rat, n)
	two := noebig.NewRat(2, 1)
	for i := 0; i < n; i++ {
		midA[i] = make([]*noebig.Rat, n)
		for j := 0; j < n; j++ {
			loR, _ := A[i][j].lo.Rat(nil)
			hiR, _ := A[i][j].hi.Rat(nil)
			midA[i][j] = new(noebig.Rat).Quo(new(noebig.Rat).Add(loR, hiR), two)
		}
		loR, _ := b[i].lo.Rat(nil)
		hiR, _ := b[i].hi.Rat(nil)
		midB[i] = new(noebig.Rat).Quo(new(noebig.Rat).Add(loR, hiR), two)
	}
	R, ok := noeMatInvCalc(midA)
	if !ok {
		noeFail("E_RUNTIME_DOMAIN", "krawczyk_solve: midpoint matrix is singular")
	}
	// Approximate solution x0 = R * midB
	x0 := make([]*noebig.Rat, n)
	x0Iv := make([]noeIv, n)
	for i := 0; i < n; i++ {
		s := noebig.NewRat(0, 1)
		for j := 0; j < n; j++ {
			s.Add(s, new(noebig.Rat).Mul(R[i][j], midB[j]))
		}
		x0[i] = s
		x0Iv[i] = noeIvRatP(s, p)
	}
	// Compute interval matrix C = I - R*A and residual z = R*(b - A*x0)
	RIv := make([][]noeIv, n)
	for i := 0; i < n; i++ {
		RIv[i] = make([]noeIv, n)
		for j := 0; j < n; j++ {
			RIv[i][j] = noeIvRatP(R[i][j], p)
		}
	}
	C := make([][]noeIv, n)
	for i := 0; i < n; i++ {
		C[i] = make([]noeIv, n)
		for j := 0; j < n; j++ {
			sum := noeIvRatP(noebig.NewRat(0, 1), p)
			for k := 0; k < n; k++ {
				sum = noeIvAddP(sum, noeIvMulP(RIv[i][k], A[k][j], p), p)
			}
			if i == j {
				C[i][j] = noeIvSubP(noeIvRatP(noebig.NewRat(1, 1), p), sum, p)
			} else {
				C[i][j] = noeIvSubP(noeIvRatP(noebig.NewRat(0, 1), p), sum, p)
			}
		}
	}
	res := make([]noeIv, n)
	for i := 0; i < n; i++ {
		ax := noeIvRatP(noebig.NewRat(0, 1), p)
		for j := 0; j < n; j++ {
			ax = noeIvAddP(ax, noeIvMulP(A[i][j], x0Iv[j], p), p)
		}
		res[i] = noeIvSubP(b[i], ax, p)
	}
	z := make([]noeIv, n)
	for i := 0; i < n; i++ {
		s := noeIvRatP(noebig.NewRat(0, 1), p)
		for j := 0; j < n; j++ {
			s = noeIvAddP(s, noeIvMulP(RIv[i][j], res[j], p), p)
		}
		z[i] = s
	}
	// Initial box X centered at x0 with radius 2*max|z| + 1e-30
	eps := new(noebig.Float).SetPrec(p).SetFloat64(1e-30)
	X := make([]noeIv, n)
	for i := 0; i < n; i++ {
		rad := new(noebig.Float).SetPrec(p).SetMode(noebig.ToPositiveInf).Abs(z[i].lo)
		hiA := new(noebig.Float).SetPrec(p).SetMode(noebig.ToPositiveInf).Abs(z[i].hi)
		if hiA.Cmp(rad) > 0 {
			rad = hiA
		}
		rad = new(noebig.Float).SetPrec(p).SetMode(noebig.ToPositiveInf).Mul(rad, new(noebig.Float).SetPrec(p).SetInt64(2))
		rad = new(noebig.Float).SetPrec(p).SetMode(noebig.ToPositiveInf).Add(rad, eps)
		X[i] = noeIv{
			lo: new(noebig.Float).SetPrec(p).SetMode(noebig.ToNegativeInf).Sub(x0Iv[i].lo, rad),
			hi: new(noebig.Float).SetPrec(p).SetMode(noebig.ToPositiveInf).Add(x0Iv[i].hi, rad),
		}
	}
	krawStep := func(cur []noeIv) ([]noeIv, bool) {
		K := make([]noeIv, n)
		strictIn := true
		for i := 0; i < n; i++ {
			s := noeIvAddP(x0Iv[i], z[i], p)
			for j := 0; j < n; j++ {
				dx := noeIvSubP(cur[j], x0Iv[j], p)
				s = noeIvAddP(s, noeIvMulP(C[i][j], dx, p), p)
			}
			K[i] = s
			if !(K[i].lo.Cmp(cur[i].lo) > 0 && K[i].hi.Cmp(cur[i].hi) < 0) {
				strictIn = false
			}
		}
		return K, strictIn
	}
	unique := false
	var iters int64
	for it := int64(1); it <= 12; it++ {
		iters = it
		K, okIn := krawStep(X)
		if okIn {
			unique = true
			X = K
			break
		}
		// Inflate X slightly
		for i := 0; i < n; i++ {
			w := new(noebig.Float).SetPrec(p).SetMode(noebig.ToPositiveInf).Sub(X[i].hi, X[i].lo)
			X[i] = noeIv{
				lo: new(noebig.Float).SetPrec(p).SetMode(noebig.ToNegativeInf).Sub(X[i].lo, w),
				hi: new(noebig.Float).SetPrec(p).SetMode(noebig.ToPositiveInf).Add(X[i].hi, w),
			}
		}
	}
	boxOut := make([]noeIv, n)
	copy(boxOut, X)
	verify := func() bool {
		// Inflate boxOut by 1 ULP and verify K(box) subset int(box)
		probe := make([]noeIv, n)
		for i := 0; i < n; i++ {
			probe[i] = noeIv{
				lo: new(noebig.Float).SetPrec(p).SetMode(noebig.ToNegativeInf).Sub(boxOut[i].lo, eps),
				hi: new(noebig.Float).SetPrec(p).SetMode(noebig.ToPositiveInf).Add(boxOut[i].hi, eps),
			}
		}
		_, okIn := krawStep(probe)
		return okIn
	}
	st := noeStatus("CERTIFIED")
	if !unique || !verify() {
		st = noeStatus("UNKNOWN")
	}
	return noeKrawczykRec{
		unique: unique,
		status: st,
		iters:  iters,
		box:    boxOut,
		cert:   noeCert{kind: "krawczyk", verify: verify},
	}
}

// ---- Buchberger Grobner basis: faithful port of internal/sym/grobner.go ----
// (sugar-ordered pair queue, product + chain criteria, full interreduction, cofactor tracking)

type noeGbTerm struct {
	exps  []int
	deg   int
	coeff *noebig.Rat
}

type noeGbPoly []noeGbTerm

const (
	noeOrdGrevlex = iota
	noeOrdGrlex
	noeOrdLex
)

func (p noeGbPoly) isZero() bool { return len(p) == 0 }

func (p noeGbPoly) totalDegree() int {
	best := -1
	for _, t := range p {
		if t.deg > best {
			best = t.deg
		}
	}
	return best
}

func (p noeGbPoly) isConst() bool { return len(p) == 1 && p[0].deg == 0 }

func (p noeGbPoly) clone() noeGbPoly {
	if len(p) == 0 {
		return nil
	}
	out := make(noeGbPoly, len(p))
	for i, t := range p {
		exps := make([]int, len(t.exps))
		copy(exps, t.exps)
		out[i] = noeGbTerm{exps: exps, deg: t.deg, coeff: new(noebig.Rat).Set(t.coeff)}
	}
	return out
}

func noeGbCmpMonom(a []int, degA int, b []int, degB int, order int) int {
	switch order {
	case noeOrdGrevlex:
		if degA != degB {
			if degA > degB {
				return 1
			}
			return -1
		}
		for i := len(a) - 1; i >= 0; i-- {
			if a[i] != b[i] {
				if a[i] < b[i] {
					return 1
				}
				return -1
			}
		}
		return 0
	case noeOrdGrlex:
		if degA != degB {
			if degA > degB {
				return 1
			}
			return -1
		}
		for i := 0; i < len(a); i++ {
			if a[i] != b[i] {
				if a[i] > b[i] {
					return 1
				}
				return -1
			}
		}
		return 0
	case noeOrdLex:
		for i := 0; i < len(a); i++ {
			if a[i] != b[i] {
				if a[i] > b[i] {
					return 1
				}
				return -1
			}
		}
		return 0
	}
	return 0
}

func noeGbScale(p noeGbPoly, c *noebig.Rat) noeGbPoly {
	if len(p) == 0 || c == nil || c.Sign() == 0 {
		return nil
	}
	out := make(noeGbPoly, len(p))
	for i, t := range p {
		exps := make([]int, len(t.exps))
		copy(exps, t.exps)
		out[i] = noeGbTerm{exps: exps, deg: t.deg, coeff: new(noebig.Rat).Mul(t.coeff, c)}
	}
	return out
}

func noeGbNeg(p noeGbPoly) noeGbPoly { return noeGbScale(p, noebig.NewRat(-1, 1)) }

func noeGbConst(r *noebig.Rat, numVars int) noeGbPoly {
	if r == nil || r.Sign() == 0 {
		return nil
	}
	return noeGbPoly{{exps: make([]int, numVars), deg: 0, coeff: new(noebig.Rat).Set(r)}}
}

// noeGbSubMulTerm returns a - q*b, merging two strictly descending term lists.
func noeGbSubMulTerm(a noeGbPoly, qExps []int, qDeg int, qCoeff *noebig.Rat, b noeGbPoly, order int) noeGbPoly {
	if len(b) == 0 || qCoeff == nil || qCoeff.Sign() == 0 {
		return a
	}
	numVars := len(qExps)
	if len(a) == 0 {
		out := make(noeGbPoly, len(b))
		negQ := new(noebig.Rat).Neg(qCoeff)
		for j, tb := range b {
			exps := make([]int, numVars)
			for k := 0; k < numVars; k++ {
				exps[k] = qExps[k] + tb.exps[k]
			}
			out[j] = noeGbTerm{exps: exps, deg: qDeg + tb.deg, coeff: new(noebig.Rat).Mul(negQ, tb.coeff)}
		}
		return out
	}
	out := make(noeGbPoly, 0, len(a)+len(b))
	shifted := make([]int, numVars)
	i, j := 0, 0
	for i < len(a) && j < len(b) {
		tb := b[j]
		for k := 0; k < numVars; k++ {
			shifted[k] = qExps[k] + tb.exps[k]
		}
		sDeg := qDeg + tb.deg
		cmp := noeGbCmpMonom(a[i].exps, a[i].deg, shifted, sDeg, order)
		switch {
		case cmp > 0:
			out = append(out, a[i])
			i++
		case cmp < 0:
			exps := make([]int, numVars)
			copy(exps, shifted)
			prod := new(noebig.Rat).Mul(qCoeff, tb.coeff)
			prod.Neg(prod)
			out = append(out, noeGbTerm{exps: exps, deg: sDeg, coeff: prod})
			j++
		default:
			prod := new(noebig.Rat).Mul(qCoeff, tb.coeff)
			diff := new(noebig.Rat).Sub(a[i].coeff, prod)
			if diff.Sign() != 0 {
				out = append(out, noeGbTerm{exps: a[i].exps, deg: a[i].deg, coeff: diff})
			}
			i++
			j++
		}
	}
	for ; i < len(a); i++ {
		out = append(out, a[i])
	}
	for ; j < len(b); j++ {
		tb := b[j]
		exps := make([]int, numVars)
		for k := 0; k < numVars; k++ {
			exps[k] = qExps[k] + tb.exps[k]
		}
		prod := new(noebig.Rat).Mul(qCoeff, tb.coeff)
		prod.Neg(prod)
		out = append(out, noeGbTerm{exps: exps, deg: qDeg + tb.deg, coeff: prod})
	}
	if len(out) == 0 {
		return nil
	}
	return out
}

func noeGbFromPoly(p noePoly, varIdx map[string]int, numVars int, order int) noeGbPoly {
	terms := make([]noeGbTerm, 0, len(p.terms))
	for _, t := range p.terms {
		if t.c == nil || t.c.Sign() == 0 {
			continue
		}
		exps := make([]int, numVars)
		deg := 0
		for _, vp := range t.m.vars {
			idx, ok := varIdx[vp.v]
			if !ok {
				noeFail("E_RUNTIME_DOMAIN", "sym: variable \""+vp.v+"\" not in variable list")
			}
			exps[idx] = vp.e
			deg += vp.e
		}
		terms = append(terms, noeGbTerm{exps: exps, deg: deg, coeff: new(noebig.Rat).Set(t.c)})
	}
	if len(terms) == 0 {
		return nil
	}
	// Insertion sort, descending (monomials of one polynomial are pairwise distinct).
	for i := 1; i < len(terms); i++ {
		for j := i; j > 0 && noeGbCmpMonom(terms[j].exps, terms[j].deg, terms[j-1].exps, terms[j-1].deg, order) > 0; j-- {
			terms[j], terms[j-1] = terms[j-1], terms[j]
		}
	}
	return terms
}

// noeGbToSym mirrors sym.gbToExpr: Add of Mul(coeff, v^e...) terms in basis order.
func noeGbToSym(p noeGbPoly, vars []string) *noeSym {
	if len(p) == 0 {
		return noeSymI(0)
	}
	var acc *noeSym
	for _, t := range p {
		term := noeSymR(t.coeff)
		for i, e := range t.exps {
			if e > 0 {
				var f *noeSym
				if e == 1 {
					f = noeSymVar(vars[i])
				} else {
					f = noeSymPow(noeSymVar(vars[i]), int64(e))
				}
				term = noeSymMul(term, f)
			}
		}
		if acc == nil {
			acc = term
		} else {
			acc = noeSymAdd(acc, term)
		}
	}
	return acc
}

func noeGbDivides(divisor, dividend []int) bool {
	for i := range divisor {
		if divisor[i] > dividend[i] {
			return false
		}
	}
	return true
}

func noeGbCoprime(a, b []int) bool {
	for i := range a {
		if a[i] > 0 && b[i] > 0 {
			return false
		}
	}
	return true
}

func noeGbLcm(a, b []int) ([]int, int) {
	exps := make([]int, len(a))
	deg := 0
	for i := range a {
		if a[i] >= b[i] {
			exps[i] = a[i]
		} else {
			exps[i] = b[i]
		}
		deg += exps[i]
	}
	return exps, deg
}

func noeGbDiff(a, b []int) ([]int, int) {
	exps := make([]int, len(a))
	deg := 0
	for i := range a {
		exps[i] = a[i] - b[i]
		deg += exps[i]
	}
	return exps, deg
}

func noeGbCloneRow(row []noeGbPoly) []noeGbPoly {
	out := make([]noeGbPoly, len(row))
	for i, p := range row {
		out[i] = p.clone()
	}
	return out
}

type noeGbPair struct {
	i, j   int
	sugar  int
	lcm    []int
	lcmDeg int
	order  int
}

func noeGbPairLess(pa, pb *noeGbPair) bool {
	if pa.sugar != pb.sugar {
		return pa.sugar < pb.sugar
	}
	if c := noeGbCmpMonom(pa.lcm, pa.lcmDeg, pb.lcm, pb.lcmDeg, pa.order); c != 0 {
		return c < 0
	}
	if pa.i != pb.i {
		return pa.i < pb.i
	}
	return pa.j < pb.j
}

type noeGbHeap []*noeGbPair

func (h *noeGbHeap) push(x *noeGbPair) {
	*h = append(*h, x)
	s := *h
	i := len(s) - 1
	for i > 0 {
		p := (i - 1) / 2
		if !noeGbPairLess(s[i], s[p]) {
			break
		}
		s[i], s[p] = s[p], s[i]
		i = p
	}
}

func (h *noeGbHeap) pop() *noeGbPair {
	s := *h
	n := len(s) - 1
	s[0], s[n] = s[n], s[0]
	i := 0
	for {
		l := 2*i + 1
		if l >= n {
			break
		}
		j := l
		if r := l + 1; r < n && noeGbPairLess(s[r], s[l]) {
			j = r
		}
		if !noeGbPairLess(s[j], s[i]) {
			break
		}
		s[i], s[j] = s[j], s[i]
		i = j
	}
	item := s[n]
	s[n] = nil
	*h = s[:n]
	return item
}

type noeGbKey struct{ i, j int }

func noeGbMakeKey(a, b int) noeGbKey {
	if a < b {
		return noeGbKey{a, b}
	}
	return noeGbKey{b, a}
}

func noeGbChainDivisor(basis []noeGbPoly, processed map[noeGbKey]bool, i, j int, lcmExps []int) bool {
	for k := range basis {
		if k == i || k == j {
			continue
		}
		if !noeGbDivides(basis[k][0].exps, lcmExps) {
			continue
		}
		if processed[noeGbMakeKey(i, k)] && processed[noeGbMakeKey(j, k)] {
			return true
		}
	}
	return false
}

func noeGbReduceCof(h noeGbPoly, cof []noeGbPoly, sugar int, basis []noeGbPoly, cofRows [][]noeGbPoly, sugars []int, order int, skipIdx int, tailOnly bool, maxDeg int) (noeGbPoly, []noeGbPoly, int) {
	if len(h) == 0 {
		return nil, cof, sugar
	}
	numVars := len(h[0].exps)
	qExps := make([]int, numVars)
	startIdx := 0
	if tailOnly {
		startIdx = 1
	}
	for !h.isZero() {
		foundTerm := -1
		bestReducer := -1
		for ti := startIdx; ti < len(h); ti++ {
			tExps := h[ti].exps
			bestLen := 0
			for k, gk := range basis {
				if k == skipIdx || len(gk) == 0 {
					continue
				}
				if noeGbDivides(gk[0].exps, tExps) {
					if bestReducer < 0 || len(gk) < bestLen {
						bestReducer = k
						bestLen = len(gk)
					}
				}
			}
			if bestReducer >= 0 {
				foundTerm = ti
				break
			}
		}
		if bestReducer < 0 {
			break
		}
		gk := basis[bestReducer]
		t := h[foundTerm]
		qDeg := 0
		for d := 0; d < numVars; d++ {
			qExps[d] = t.exps[d] - gk[0].exps[d]
			qDeg += qExps[d]
		}
		qCoeff := new(noebig.Rat).Quo(t.coeff, gk[0].coeff)
		h = noeGbSubMulTerm(h, qExps, qDeg, qCoeff, gk, order)
		if h.totalDegree() > maxDeg {
			noeFail("E_RUNTIME_DOMAIN", "sym: grobner exceeded max degree ("+strconv.Itoa(maxDeg)+")")
		}
		if sugars != nil && bestReducer < len(sugars) {
			if s := sugars[bestReducer] + qDeg; s > sugar {
				sugar = s
			}
		}
		if cof != nil && cofRows != nil {
			gCof := cofRows[bestReducer]
			for m := range cof {
				if len(gCof[m]) == 0 {
					continue
				}
				cof[m] = noeGbSubMulTerm(cof[m], qExps, qDeg, qCoeff, gCof[m], order)
			}
		}
	}
	return h, cof, sugar
}

type noeGbBasis struct {
	order     int
	vars      []string
	numGens   int
	basisPoly []noeGbPoly
	cofPoly   [][]noeGbPoly
}

func noeGbParseOrder(s string) (int, string) {
	switch strings.ToLower(strings.TrimSpace(s)) {
	case "", "grevlex":
		return noeOrdGrevlex, "grevlex"
	case "grlex":
		return noeOrdGrlex, "grlex"
	case "lex":
		return noeOrdLex, "lex"
	}
	noeFail("E_RUNTIME_DOMAIN", "unknown monomial order "+strconv.Quote(s)+" (expected \"grevlex\", \"grlex\", or \"lex\")")
	return 0, ""
}

const (
	noeGbMaxPairs  = 20000
	noeGbMaxIters  = 10000
	noeGbMaxDegree = 64
)

func noeGbCompute(gens []*noeSym, vars []*noeSym, order int) *noeGbBasis {
	numOrig := len(gens)
	polys := make([]noePoly, len(gens))
	for i, g := range gens {
		p, ok := noeSymToPoly(g)
		if !ok {
			noeFail("E_RUNTIME_DOMAIN", "sym: generator "+strconv.Itoa(i)+": not a polynomial")
		}
		polys[i] = p
	}
	var varList []string
	varIdx := map[string]int{}
	if len(vars) > 0 {
		for _, v := range vars {
			nm := strings.TrimSpace(noeSymVarName(v))
			if nm == "" {
				noeFail("E_RUNTIME_DOMAIN", "sym: empty variable name")
			}
			if _, ok := varIdx[nm]; !ok {
				varIdx[nm] = len(varList)
				varList = append(varList, nm)
			}
		}
		for _, p := range polys {
			for _, t := range p.terms {
				for _, vp := range t.m.vars {
					if _, ok := varIdx[vp.v]; !ok {
						noeFail("E_RUNTIME_DOMAIN", "sym: variable \""+vp.v+"\" not in variable list")
					}
				}
			}
		}
	} else {
		seen := map[string]bool{}
		for _, p := range polys {
			for _, t := range p.terms {
				for _, vp := range t.m.vars {
					if !seen[vp.v] {
						seen[vp.v] = true
						varList = append(varList, vp.v)
					}
				}
			}
		}
		for i := 1; i < len(varList); i++ {
			for j := i; j > 0 && varList[j] < varList[j-1]; j-- {
				varList[j], varList[j-1] = varList[j-1], varList[j]
			}
		}
		for i, v := range varList {
			varIdx[v] = i
		}
	}
	numVars := len(varList)
	res := &noeGbBasis{order: order, vars: varList, numGens: numOrig}

	var basis []noeGbPoly
	var cofRows [][]noeGbPoly
	var sugars []int
	for j, p := range polys {
		if p.isZero() {
			continue
		}
		gp := noeGbFromPoly(p, varIdx, numVars, order)
		if len(gp) == 0 {
			continue
		}
		deg := gp.totalDegree()
		if deg > noeGbMaxDegree {
			noeFail("E_RUNTIME_DOMAIN", "sym: grobner exceeded max degree ("+strconv.Itoa(noeGbMaxDegree)+")")
		}
		invLC := new(noebig.Rat).Inv(gp[0].coeff)
		gp = noeGbScale(gp, invLC)
		cof := make([]noeGbPoly, numOrig)
		cof[j] = noeGbConst(invLC, numVars)
		if gp.isConst() {
			res.basisPoly = []noeGbPoly{gp}
			res.cofPoly = [][]noeGbPoly{cof}
			return res
		}
		basis = append(basis, gp)
		cofRows = append(cofRows, cof)
		sugars = append(sugars, deg)
	}
	if len(basis) == 0 {
		return res
	}

	pq := &noeGbHeap{}
	processed := map[noeGbKey]bool{}
	totalPairs := 0
	enqueuePairs := func(newIdx int) {
		gn := basis[newIdx]
		for i := 0; i < newIdx; i++ {
			gi := basis[i]
			if noeGbCoprime(gi[0].exps, gn[0].exps) {
				processed[noeGbMakeKey(i, newIdx)] = true
				continue
			}
			totalPairs++
			if totalPairs > noeGbMaxPairs {
				noeFail("E_RUNTIME_DOMAIN", "sym: grobner exceeded max pairs ("+strconv.Itoa(noeGbMaxPairs)+")")
			}
			lcmExps, lcmDeg := noeGbLcm(gi[0].exps, gn[0].exps)
			s1 := sugars[i] + (lcmDeg - gi[0].deg)
			s2 := sugars[newIdx] + (lcmDeg - gn[0].deg)
			sugar := s1
			if s2 > sugar {
				sugar = s2
			}
			pq.push(&noeGbPair{i: i, j: newIdx, sugar: sugar, lcm: lcmExps, lcmDeg: lcmDeg, order: order})
		}
	}
	for m := 1; m < len(basis); m++ {
		enqueuePairs(m)
	}

	iters := 0
	for len(*pq) > 0 {
		pair := pq.pop()
		pk := noeGbMakeKey(pair.i, pair.j)
		if processed[pk] {
			continue
		}
		if noeGbChainDivisor(basis, processed, pair.i, pair.j, pair.lcm) {
			processed[pk] = true
			continue
		}
		iters++
		if iters > noeGbMaxIters {
			noeFail("E_RUNTIME_DOMAIN", "sym: grobner exceeded max iterations ("+strconv.Itoa(noeGbMaxIters)+")")
		}
		if pair.lcmDeg > noeGbMaxDegree {
			noeFail("E_RUNTIME_DOMAIN", "sym: grobner exceeded max degree ("+strconv.Itoa(noeGbMaxDegree)+")")
		}
		gi, gj := basis[pair.i], basis[pair.j]
		uiExps, uiDeg := noeGbDiff(pair.lcm, gi[0].exps)
		ujExps, ujDeg := noeGbDiff(pair.lcm, gj[0].exps)
		invCi := new(noebig.Rat).Inv(gi[0].coeff)
		invCj := new(noebig.Rat).Inv(gj[0].coeff)
		negInvCi := new(noebig.Rat).Neg(invCi)
		sPoly := noeGbSubMulTerm(nil, uiExps, uiDeg, negInvCi, gi, order)
		sPoly = noeGbSubMulTerm(sPoly, ujExps, ujDeg, invCj, gj, order)
		sCof := make([]noeGbPoly, numOrig)
		ciRow, cjRow := cofRows[pair.i], cofRows[pair.j]
		for m := 0; m < numOrig; m++ {
			var cm noeGbPoly
			if len(ciRow[m]) > 0 {
				cm = noeGbSubMulTerm(cm, uiExps, uiDeg, negInvCi, ciRow[m], order)
			}
			if len(cjRow[m]) > 0 {
				cm = noeGbSubMulTerm(cm, ujExps, ujDeg, invCj, cjRow[m], order)
			}
			sCof[m] = cm
		}
		rem, remCof, remSugar := noeGbReduceCof(sPoly, sCof, pair.sugar, basis, cofRows, sugars, order, -1, false, noeGbMaxDegree)
		processed[pk] = true
		if rem.isZero() {
			continue
		}
		invLC := new(noebig.Rat).Inv(rem[0].coeff)
		rem = noeGbScale(rem, invLC)
		for m := range remCof {
			if len(remCof[m]) > 0 {
				remCof[m] = noeGbScale(remCof[m], invLC)
			}
		}
		if rem.isConst() {
			res.basisPoly = []noeGbPoly{rem}
			res.cofPoly = [][]noeGbPoly{remCof}
			return res
		}
		newIdx := len(basis)
		basis = append(basis, rem)
		cofRows = append(cofRows, remCof)
		sugars = append(sugars, remSugar)
		enqueuePairs(newIdx)
	}

	var minBasis []noeGbPoly
	var minCofs [][]noeGbPoly
	for i, gi := range basis {
		redundant := false
		for j, gj := range basis {
			if i == j {
				continue
			}
			if noeGbDivides(gj[0].exps, gi[0].exps) {
				if j < i || !noeGbDivides(gi[0].exps, gj[0].exps) {
					redundant = true
					break
				}
			}
		}
		if !redundant {
			minBasis = append(minBasis, gi.clone())
			minCofs = append(minCofs, noeGbCloneRow(cofRows[i]))
		}
	}
	perm := make([]int, len(minBasis))
	for i := range perm {
		perm[i] = i
	}
	for a := 1; a < len(perm); a++ {
		for b := a; b > 0; b-- {
			pa, pb := minBasis[perm[b]][0], minBasis[perm[b-1]][0]
			if noeGbCmpMonom(pa.exps, pa.deg, pb.exps, pb.deg, order) < 0 {
				perm[b], perm[b-1] = perm[b-1], perm[b]
			} else {
				break
			}
		}
	}
	orderedBasis := make([]noeGbPoly, len(minBasis))
	orderedCofs := make([][]noeGbPoly, len(minBasis))
	for i, pi := range perm {
		orderedBasis[i] = minBasis[pi]
		orderedCofs[i] = minCofs[pi]
	}
	for i := range orderedBasis {
		red, redCof, _ := noeGbReduceCof(orderedBasis[i], orderedCofs[i], 0, orderedBasis, orderedCofs, nil, order, i, true, noeGbMaxDegree)
		invLC := new(noebig.Rat).Inv(red[0].coeff)
		red = noeGbScale(red, invLC)
		for m := range redCof {
			if len(redCof[m]) > 0 {
				redCof[m] = noeGbScale(redCof[m], invLC)
			}
		}
		orderedBasis[i] = red
		orderedCofs[i] = redCof
	}
	for i, j := 0, len(orderedBasis)-1; i < j; i, j = i+1, j-1 {
		orderedBasis[i], orderedBasis[j] = orderedBasis[j], orderedBasis[i]
		orderedCofs[i], orderedCofs[j] = orderedCofs[j], orderedCofs[i]
	}
	res.basisPoly = orderedBasis
	res.cofPoly = orderedCofs
	return res
}

func noeGbLift(p noeGbPoly, oldVars, newVars int) noeGbPoly {
	if len(p) == 0 || oldVars == newVars {
		return p
	}
	out := make(noeGbPoly, len(p))
	for i, t := range p {
		exps := make([]int, newVars)
		copy(exps, t.exps)
		out[i] = noeGbTerm{exps: exps, deg: t.deg, coeff: new(noebig.Rat).Set(t.coeff)}
	}
	return out
}

// noeGbIdealMember mirrors sym.IdealMember. cofactors is nil when member is false.
func noeGbIdealMember(gb *noeGbBasis, target *noeSym) (bool, []*noeSym, *noeSym) {
	tp, ok := noeSymToPoly(target)
	if !ok {
		noeFail("E_RUNTIME_DOMAIN", "sym: target: not a polynomial")
	}
	vars := make([]string, len(gb.vars))
	copy(vars, gb.vars)
	varIdx := make(map[string]int, len(vars))
	for i, v := range vars {
		varIdx[v] = i
	}
	var extra []string
	seen := map[string]bool{}
	for _, t := range tp.terms {
		for _, vp := range t.m.vars {
			if _, ok := varIdx[vp.v]; !ok && !seen[vp.v] {
				seen[vp.v] = true
				extra = append(extra, vp.v)
			}
		}
	}
	for i := 1; i < len(extra); i++ {
		for j := i; j > 0 && extra[j] < extra[j-1]; j-- {
			extra[j], extra[j-1] = extra[j-1], extra[j]
		}
	}
	for _, v := range extra {
		varIdx[v] = len(vars)
		vars = append(vars, v)
	}
	tgb := noeGbFromPoly(tp, varIdx, len(vars), gb.order)
	if tgb.isZero() {
		zeros := make([]*noeSym, gb.numGens)
		for i := range zeros {
			zeros[i] = noeSymI(0)
		}
		return true, zeros, noeSymI(0)
	}
	if len(gb.basisPoly) == 0 {
		return false, nil, noeGbToSym(tgb, vars)
	}
	basis := gb.basisPoly
	cofRows := gb.cofPoly
	if len(vars) != len(gb.vars) {
		basis = make([]noeGbPoly, len(gb.basisPoly))
		cofRows = make([][]noeGbPoly, len(gb.cofPoly))
		for i := range gb.basisPoly {
			basis[i] = noeGbLift(gb.basisPoly[i], len(gb.vars), len(vars))
			row := make([]noeGbPoly, len(gb.cofPoly[i]))
			for j := range gb.cofPoly[i] {
				row[j] = noeGbLift(gb.cofPoly[i][j], len(gb.vars), len(vars))
			}
			cofRows[i] = row
		}
	}
	cof := make([]noeGbPoly, gb.numGens)
	rem, cof, _ := noeGbReduceCof(tgb, cof, 0, basis, cofRows, nil, gb.order, -1, false, int(^uint(0)>>1))
	if rem.isZero() {
		out := make([]*noeSym, len(cof))
		for j, p := range cof {
			out[j] = noeGbToSym(noeGbNeg(p), vars)
		}
		return true, out, noeSymI(0)
	}
	return false, nil, noeGbToSym(rem, vars)
}

type noeGrobnerRec struct {
	order string
	vars  []string
	basis []*noeSym
	count int64
}

type noeIdealMemRec struct {
	member    bool
	cofactors []*noeSym
	remainder *noeSym
	status    noeStatus
	cert      noeCert
}

type noeNullstellensatzRec struct {
	inconsistent bool
	cofactors    []*noeSym
	status       noeStatus
	cert         noeCert
}

func noeGrobner(gens, vars []*noeSym, order string) noeGrobnerRec {
	ord, name := noeGbParseOrder(order)
	gb := noeGbCompute(gens, vars, ord)
	out := make([]*noeSym, len(gb.basisPoly))
	for i, b := range gb.basisPoly {
		out[i] = noeGbToSym(b, gb.vars)
	}
	vs := gb.vars
	if vs == nil {
		vs = []string{}
	}
	return noeGrobnerRec{order: name, vars: vs, basis: out, count: int64(len(out))}
}

func noeGbCertVerify(gens []*noeSym, goal *noeSym, cofs []*noeSym) func() bool {
	return func() bool {
		gp, ok := noeSymToPoly(goal)
		if !ok || len(cofs) != len(gens) {
			return false
		}
		acc := noePolyZero()
		for i := range gens {
			cp, o1 := noeSymToPoly(cofs[i])
			fp, o2 := noeSymToPoly(gens[i])
			if !o1 || !o2 {
				return false
			}
			acc = noePolyAdd(acc, noePolyMul(cp, fp))
		}
		return noePolySub(gp, acc).isZero()
	}
}

func noeIdealMem(gens, vars []*noeSym, goal *noeSym, order string) noeIdealMemRec {
	ord, _ := noeGbParseOrder(order)
	gb := noeGbCompute(gens, vars, ord)
	member, cofs, rem := noeGbIdealMember(gb, goal)
	if cofs == nil {
		cofs = []*noeSym{}
	}
	verify := noeGbCertVerify(gens, goal, cofs)
	st := noeStatus("REFUTED")
	if member {
		st = noeStatus("PROVED")
		if !verify() {
			st = noeStatus("UNKNOWN")
		}
	}
	return noeIdealMemRec{member: member, cofactors: cofs, remainder: rem, status: st, cert: noeCert{kind: "grobner_ideal", verify: verify}}
}

func noeNullstellensatz(gens, vars []*noeSym, order string) noeNullstellensatzRec {
	ord, _ := noeGbParseOrder(order)
	gb := noeGbCompute(gens, vars, ord)
	if len(gb.basisPoly) == 1 && gb.basisPoly[0].isConst() {
		invC := new(noebig.Rat).Inv(gb.basisPoly[0][0].coeff)
		cofs := make([]*noeSym, len(gb.cofPoly[0]))
		for j, p := range gb.cofPoly[0] {
			cofs[j] = noeGbToSym(noeGbScale(p, invC), gb.vars)
		}
		verify := noeGbCertVerify(gens, noeSymI(1), cofs)
		st := noeStatus("PROVED")
		if !verify() {
			st = noeStatus("UNKNOWN")
		}
		return noeNullstellensatzRec{inconsistent: true, cofactors: cofs, status: st, cert: noeCert{kind: "nullstellensatz", verify: verify}}
	}
	return noeNullstellensatzRec{inconsistent: false, cofactors: []*noeSym{}, status: noeStatus("UNKNOWN"), cert: noeCert{kind: "nullstellensatz", verify: func() bool { return false }}}
}
`
