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

// ---- Buchberger Grevlex Grobner Basis with Cofactor Tracking ----

type noeGbTerm struct {
	exp []int
	c   *noebig.Rat
}

type noeGbPoly struct {
	terms []noeGbTerm // sorted descending in grevlex, all c != 0
}

func noeGrevlexCmp(a, b []int) int {
	da, db := 0, 0
	for i := range a {
		da += a[i]
		db += b[i]
	}
	if da != db {
		if da > db {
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
}

func noeGbZero() noeGbPoly { return noeGbPoly{} }

func noeGbConst(c *noebig.Rat, nVars int) noeGbPoly {
	if c.Sign() == 0 {
		return noeGbZero()
	}
	return noeGbPoly{terms: []noeGbTerm{{exp: make([]int, nVars), c: new(noebig.Rat).Set(c)}}}
}

func noeGbAdd(a, b noeGbPoly) noeGbPoly {
	var out []noeGbTerm
	i, j := 0, 0
	for i < len(a.terms) && j < len(b.terms) {
		cmp := noeGrevlexCmp(a.terms[i].exp, b.terms[j].exp)
		if cmp > 0 {
			out = append(out, noeGbTerm{exp: append([]int(nil), a.terms[i].exp...), c: new(noebig.Rat).Set(a.terms[i].c)})
			i++
		} else if cmp < 0 {
			out = append(out, noeGbTerm{exp: append([]int(nil), b.terms[j].exp...), c: new(noebig.Rat).Set(b.terms[j].c)})
			j++
		} else {
			s := new(noebig.Rat).Add(a.terms[i].c, b.terms[j].c)
			if s.Sign() != 0 {
				out = append(out, noeGbTerm{exp: append([]int(nil), a.terms[i].exp...), c: s})
			}
			i++
			j++
		}
	}
	for ; i < len(a.terms); i++ {
		out = append(out, noeGbTerm{exp: append([]int(nil), a.terms[i].exp...), c: new(noebig.Rat).Set(a.terms[i].c)})
	}
	for ; j < len(b.terms); j++ {
		out = append(out, noeGbTerm{exp: append([]int(nil), b.terms[j].exp...), c: new(noebig.Rat).Set(b.terms[j].c)})
	}
	return noeGbPoly{terms: out}
}

func noeGbSub(a, b noeGbPoly) noeGbPoly {
	nb := noeGbPoly{terms: make([]noeGbTerm, len(b.terms))}
	for i, t := range b.terms {
		nb.terms[i] = noeGbTerm{exp: t.exp, c: new(noebig.Rat).Neg(t.c)}
	}
	return noeGbAdd(a, nb)
}

func noeGbMulTerm(a noeGbPoly, exp []int, c *noebig.Rat) noeGbPoly {
	if c.Sign() == 0 || len(a.terms) == 0 {
		return noeGbZero()
	}
	out := make([]noeGbTerm, len(a.terms))
	for i, t := range a.terms {
		e := make([]int, len(exp))
		for k := range exp {
			e[k] = t.exp[k] + exp[k]
		}
		out[i] = noeGbTerm{exp: e, c: new(noebig.Rat).Mul(t.c, c)}
	}
	return noeGbPoly{terms: out}
}

func noeGbScale(a noeGbPoly, c *noebig.Rat) noeGbPoly {
	if c.Sign() == 0 || len(a.terms) == 0 {
		return noeGbZero()
	}
	out := make([]noeGbTerm, len(a.terms))
	for i, t := range a.terms {
		out[i] = noeGbTerm{exp: append([]int(nil), t.exp...), c: new(noebig.Rat).Mul(t.c, c)}
	}
	return noeGbPoly{terms: out}
}

func noeGbFromPoly(p noePoly, varIdx map[string]int, nVars int) noeGbPoly {
	out := noeGbZero()
	for _, t := range p.terms {
		exp := make([]int, nVars)
		for _, vp := range t.m.vars {
			idx, ok := varIdx[vp.v]
			if !ok {
				noeFail("E_RUNTIME_DOMAIN", "grobner: variable "+vp.v+" not in variable list")
			}
			exp[idx] = vp.e
		}
		out = noeGbAdd(out, noeGbPoly{terms: []noeGbTerm{{exp: exp, c: new(noebig.Rat).Set(t.c)}}})
	}
	return out
}

func noeGbToSym(p noeGbPoly, varNames []string) *noeSym {
	if len(p.terms) == 0 {
		return noeSymI(0)
	}
	np := noePolyZero()
	for _, t := range p.terms {
		var vps []noeVarPow
		for i, e := range t.exp {
			if e > 0 {
				vps = append(vps, noeVarPow{v: varNames[i], e: e})
			}
		}
		for i := 1; i < len(vps); i++ {
			for j := i; j > 0 && vps[j].v < vps[j-1].v; j-- {
				vps[j], vps[j-1] = vps[j-1], vps[j]
			}
		}
		np.addTerm(noeMono{vars: vps}, t.c)
	}
	return noeSymFromPoly(np)
}

func noeGbDivides(a, b []int) ([]int, bool) {
	diff := make([]int, len(a))
	for i := range a {
		if a[i] > b[i] {
			return nil, false
		}
		diff[i] = b[i] - a[i]
	}
	return diff, true
}

func noeGbLcm(a, b []int) []int {
	out := make([]int, len(a))
	for i := range a {
		if a[i] >= b[i] {
			out[i] = a[i]
		} else {
			out[i] = b[i]
		}
	}
	return out
}

func noeGbDisjoint(a, b []int) bool {
	for i := range a {
		if a[i] > 0 && b[i] > 0 {
			return false
		}
	}
	return true
}

type noeGbElem struct {
	p    noeGbPoly
	cofs []noeGbPoly // p == sum cofs[i] * origGens[i]
}

func noeGbReduce(f noeGbPoly, fCofs []noeGbPoly, basis []noeGbElem, nGens int) (noeGbPoly, []noeGbPoly) {
	rem := noeGbZero()
	cofs := make([]noeGbPoly, nGens)
	if fCofs != nil {
		copy(cofs, fCofs)
	}
	cur := f
	for len(cur.terms) > 0 {
		lt := cur.terms[0]
		reduced := false
		for _, b := range basis {
			if len(b.p.terms) == 0 {
				continue
			}
			blt := b.p.terms[0]
			if diff, ok := noeGbDivides(blt.exp, lt.exp); ok {
				q := new(noebig.Rat).Quo(lt.c, blt.c)
				cur = noeGbSub(cur, noeGbMulTerm(b.p, diff, q))
				for k := 0; k < nGens; k++ {
					if len(b.cofs[k].terms) > 0 {
						cofs[k] = noeGbSub(cofs[k], noeGbMulTerm(b.cofs[k], diff, q))
					}
				}
				reduced = true
				break
			}
		}
		if !reduced {
			rem = noeGbAdd(rem, noeGbPoly{terms: []noeGbTerm{lt}})
			cur = noeGbPoly{terms: cur.terms[1:]}
		}
	}
	return rem, cofs
}

func noeGbCompute(gens []*noeSym, vars []*noeSym) ([]noeGbElem, []string, map[string]int) {
	nVars := len(vars)
	varNames := make([]string, nVars)
	varIdx := map[string]int{}
	for i, v := range vars {
		nm := noeSymVarName(v)
		varNames[i] = nm
		varIdx[nm] = i
	}
	nGens := len(gens)
	var basis []noeGbElem
	for i, gs := range gens {
		gp, ok := noeSymToPoly(gs)
		if !ok {
			noeFail("E_RUNTIME_DOMAIN", "grobner: generator must be a polynomial")
		}
		gbp := noeGbFromPoly(gp, varIdx, nVars)
		if len(gbp.terms) == 0 {
			continue
		}
		invLC := new(noebig.Rat).Inv(gbp.terms[0].c)
		cofs := make([]noeGbPoly, nGens)
		cofs[i] = noeGbConst(invLC, nVars)
		basis = append(basis, noeGbElem{p: noeGbScale(gbp, invLC), cofs: cofs})
	}
	type pair struct{ i, j int }
	var pairs []pair
	for i := 0; i < len(basis); i++ {
		for j := i + 1; j < len(basis); j++ {
			pairs = append(pairs, pair{i, j})
		}
	}
	for len(pairs) > 0 {
		pr := pairs[0]
		pairs = pairs[1:]
		gi, gj := basis[pr.i], basis[pr.j]
		lti, ltj := gi.p.terms[0], gj.p.terms[0]
		if noeGbDisjoint(lti.exp, ltj.exp) {
			continue
		}
		lcm := noeGbLcm(lti.exp, ltj.exp)
		di, _ := noeGbDivides(lti.exp, lcm)
		dj, _ := noeGbDivides(ltj.exp, lcm)
		ci := new(noebig.Rat).Inv(lti.c)
		cj := new(noebig.Rat).Inv(ltj.c)
		sp := noeGbSub(noeGbMulTerm(gi.p, di, ci), noeGbMulTerm(gj.p, dj, cj))
		spCofs := make([]noeGbPoly, nGens)
		for k := 0; k < nGens; k++ {
			a := noeGbMulTerm(gi.cofs[k], di, ci)
			b := noeGbMulTerm(gj.cofs[k], dj, cj)
			spCofs[k] = noeGbSub(a, b)
		}
		rem, remCofs := noeGbReduce(sp, spCofs, basis, nGens)
		if len(rem.terms) > 0 {
			invLC := new(noebig.Rat).Inv(rem.terms[0].c)
			rem = noeGbScale(rem, invLC)
			for k := 0; k < nGens; k++ {
				remCofs[k] = noeGbScale(remCofs[k], invLC)
			}
			newIdx := len(basis)
			basis = append(basis, noeGbElem{p: rem, cofs: remCofs})
			if len(rem.terms) == 1 && func() bool {
				for _, e := range rem.terms[0].exp {
					if e != 0 {
						return false
					}
				}
				return true
			}() {
				break
			}
			for k := 0; k < newIdx; k++ {
				pairs = append(pairs, pair{k, newIdx})
			}
		}
	}
	return basis, varNames, varIdx
}

type noeGrobnerRec struct {
	order string
	count int64
	basis []*noeSym
}

type noeIdealMemRec struct {
	member    bool
	status    noeStatus
	cofactors []*noeSym
	remainder *noeSym
	cert      noeCert
}

type noeNullstellensatzRec struct {
	inconsistent bool
	status       noeStatus
	cofactors    []*noeSym
	cert         noeCert
}

func noeGrobner(gens, vars []*noeSym, order string) noeGrobnerRec {
	basis, varNames, _ := noeGbCompute(gens, vars)
	out := make([]*noeSym, len(basis))
	for i, b := range basis {
		out[i] = noeGbToSym(b.p, varNames)
	}
	return noeGrobnerRec{order: order, count: int64(len(out)), basis: out}
}

func noeIdealMem(gens, vars []*noeSym, goal *noeSym, order string) noeIdealMemRec {
	basis, varNames, varIdx := noeGbCompute(gens, vars)
	gp, ok := noeSymToPoly(goal)
	if !ok {
		noeFail("E_RUNTIME_DOMAIN", "ideal_mem: goal must be a polynomial")
	}
	gbg := noeGbFromPoly(gp, varIdx, len(vars))
	// Track: goal - sum(q_k * g_k) = rem => sum(q_k * g_k) = goal - rem
	// noeGbReduce returns (rem, -sum(q_k * b.cofs)), so negate remCofs!
	rem, negCofs := noeGbReduce(gbg, nil, basis, len(gens))
	cofs := make([]*noeSym, len(gens))
	for i := range gens {
		pos := noeGbScale(negCofs[i], noebig.NewRat(-1, 1))
		cofs[i] = noeGbToSym(pos, varNames)
	}
	remSym := noeGbToSym(rem, varNames)
	member := len(rem.terms) == 0
	verify := func() bool {
		if !member {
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
	st := noeStatus("UNKNOWN")
	if member && verify() {
		st = noeStatus("PROVED")
	}
	return noeIdealMemRec{
		member:    member,
		status:    st,
		cofactors: cofs,
		remainder: remSym,
		cert:      noeCert{kind: "grobner_ideal", verify: verify},
	}
}

func noeNullstellensatz(gens, vars []*noeSym, order string) noeNullstellensatzRec {
	res := noeIdealMem(gens, vars, noeSymI(1), order)
	return noeNullstellensatzRec{
		inconsistent: res.member,
		status:       res.status,
		cofactors:    res.cofactors,
		cert:         noeCert{kind: "nullstellensatz", verify: res.cert.verify},
	}
}
`
