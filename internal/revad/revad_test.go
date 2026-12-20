package revad

import (
	"errors"
	"math"
	"math/big"
	"testing"

	"noether/internal/diag"
	"noether/internal/dim"
	"noether/internal/sym"
	"noether/internal/tensor"
)

func assertRevadErrCode(t *testing.T, err error, want string) *diag.RuntimeError {
	t.Helper()
	if err == nil {
		t.Fatalf("expected error %s, got nil", want)
	}
	var re *diag.RuntimeError
	if !errors.As(err, &re) {
		t.Fatalf("expected *diag.RuntimeError with code %s, got %T: %v", want, err, err)
	}
	if re.Diag.Code != want {
		t.Fatalf("expected error code %s, got %s (%s)", want, re.Diag.Code, re.Diag.Message)
	}
	return re
}

func approxEqual(a, b, tol float64) bool {
	diff := math.Abs(a - b)
	return diff <= tol || diff <= tol*math.Max(math.Abs(a), math.Abs(b))
}

func centralFDGrad(t *testing.T, fn func(*Tape, []Var) (Var, error), x []float64, dims []dim.Vec, h float64) []float64 {
	t.Helper()
	g := make([]float64, len(x))
	xp := append([]float64(nil), x...)
	for i := range x {
		orig := xp[i]
		step := h * math.Max(1.0, math.Abs(orig))
		xp[i] = orig + step
		fp, _, _, err := RevGrad(fn, xp, dims)
		if err != nil {
			t.Fatalf("FD +h failed at %d: %v", i, err)
		}
		xp[i] = orig - step
		fm, _, _, err := RevGrad(fn, xp, dims)
		if err != nil {
			t.Fatalf("FD -h failed at %d: %v", i, err)
		}
		xp[i] = orig
		g[i] = (fp - fm) / (2.0 * step)
	}
	return g
}

func TestScalarOpsAndAliasing(t *testing.T) {
	fn := func(tp *Tape, xs []Var) (Var, error) {
		x, y, z := xs[0], xs[1], xs[2]
		a, err := tp.Add(x, x) // aliasing add
		if err != nil {
			return Var{}, err
		}
		b, err := tp.Mul(x, x) // aliasing mul
		if err != nil {
			return Var{}, err
		}
		c, err := tp.Div(b, y)
		if err != nil {
			return Var{}, err
		}
		d, err := tp.Sub(a, c)
		if err != nil {
			return Var{}, err
		}
		e, err := tp.Neg(d)
		if err != nil {
			return Var{}, err
		}
		p, err := tp.PowConst(y, 1.5)
		if err != nil {
			return Var{}, err
		}
		sq, err := tp.Sqrt(z)
		if err != nil {
			return Var{}, err
		}
		s1, err := tp.Sin(x)
		if err != nil {
			return Var{}, err
		}
		c1, err := tp.Cos(y)
		if err != nil {
			return Var{}, err
		}
		ex, err := tp.Exp(tp.Const(0.5, dim.Dimensionless()))
		if err != nil {
			return Var{}, err
		}
		lnv, err := tp.Ln(z)
		if err != nil {
			return Var{}, err
		}
		th, err := tp.Tanh(x)
		if err != nil {
			return Var{}, err
		}
		rl, err := tp.ReLU(x)
		if err != nil {
			return Var{}, err
		}
		// Self-quotient x/x should have zero derivative.
		one, err := tp.Div(x, x)
		if err != nil {
			return Var{}, err
		}
		// x^0 has zero derivative.
		z0, err := tp.PowConst(x, 0)
		if err != nil {
			return Var{}, err
		}
		// x^1 has unit derivative.
		z1, err := tp.PowConst(x, 1)
		if err != nil {
			return Var{}, err
		}
		sumv, err := tp.Sum([]Var{e, p, sq, s1, c1, ex, lnv, th, rl, one, z0, z1})
		if err != nil {
			return Var{}, err
		}
		dotv, err := tp.Dot([]Var{x, y, z}, []Var{z, x, y})
		if err != nil {
			return Var{}, err
		}
		n2, err := tp.Norm2([]Var{x, y, z})
		if err != nil {
			return Var{}, err
		}
		return tp.Sum([]Var{sumv, dotv, n2})
	}

	x := []float64{1.2, 2.3, 0.8}
	_, grad, gradDims, err := RevGrad(fn, x, nil)
	if err != nil {
		t.Fatalf("RevGrad failed: %v", err)
	}
	fd := centralFDGrad(t, fn, x, nil, 1e-6)
	for i := range x {
		if !approxEqual(grad[i], fd[i], 1e-8) {
			t.Errorf("grad[%d] mismatch: revad=%.12g fd=%.12g", i, grad[i], fd[i])
		}
		if !gradDims[i].IsDimensionless() {
			t.Errorf("gradDims[%d] expected dimensionless, got %s", i, gradDims[i])
		}
	}

	// Verify ReLU negative branch has zero gradient.
	reluFn := func(tp *Tape, xs []Var) (Var, error) {
		return tp.ReLU(xs[0])
	}
	v, g, _, err := RevGrad(reluFn, []float64{-2.5}, nil)
	if err != nil {
		t.Fatal(err)
	}
	if v != 0 || g[0] != 0 {
		t.Fatalf("ReLU(-2.5): got val=%g grad=%g, want 0, 0", v, g[0])
	}
}

func TestRosenbrockParityWithAnalyticAndSymDiff(t *testing.T) {
	const (
		a = 1.0
		b = 100.0
	)
	rosenTape := func(tp *Tape, xs []Var) (Var, error) {
		x, y := xs[0], xs[1]
		ca := tp.Const(a, dim.Dimensionless())
		cb := tp.Const(b, dim.Dimensionless())
		amx, err := tp.Sub(ca, x)
		if err != nil {
			return Var{}, err
		}
		t1, err := tp.PowConst(amx, 2)
		if err != nil {
			return Var{}, err
		}
		x2, err := tp.Mul(x, x)
		if err != nil {
			return Var{}, err
		}
		ymx2, err := tp.Sub(y, x2)
		if err != nil {
			return Var{}, err
		}
		ymx2sq, err := tp.PowConst(ymx2, 2)
		if err != nil {
			return Var{}, err
		}
		t2, err := tp.Mul(cb, ymx2sq)
		if err != nil {
			return Var{}, err
		}
		return tp.Add(t1, t2)
	}

	// Symbolic Rosenbrock via sym.Diff / sym.Grad / sym.Hessian.
	sx, sy := sym.Var("x"), sym.Var("y")
	sExpr := sym.Add(
		sym.PowInt(sym.Sub(sym.ConstInt(1), sx), 2),
		sym.Mul(sym.ConstInt(100), sym.PowInt(sym.Sub(sy, sym.PowInt(sx, 2)), 2)),
	)
	sVars := []string{"x", "y"}
	sGrad := sym.Grad(sExpr, sVars)
	sHess := sym.Hessian(sExpr, sVars)

	points := [][2]float64{
		{1.0, 1.0},  // global minimum
		{-1.2, 1.0}, // classic starting point
		{0.3, -0.7}, // arbitrary off-valley point
		{2.5, 5.1},  // steep region
	}

	for _, pt := range points {
		xv := []float64{pt[0], pt[1]}
		val, grad, _, err := RevGrad(rosenTape, xv, nil)
		if err != nil {
			t.Fatalf("RevGrad(%v) failed: %v", pt, err)
		}
		env := map[string]float64{"x": pt[0], "y": pt[1]}
		wantVal := math.Pow(a-pt[0], 2) + b*math.Pow(pt[1]-pt[0]*pt[0], 2)
		if !approxEqual(val, wantVal, 1e-12) {
			t.Errorf("pt=%v val: got %.12g want %.12g", pt, val, wantVal)
		}
		wantGx := -2*(a-pt[0]) - 4*b*pt[0]*(pt[1]-pt[0]*pt[0])
		wantGy := 2 * b * (pt[1] - pt[0]*pt[0])
		symGx, _ := sym.EvalFloat(sGrad[0], env)
		symGy, _ := sym.EvalFloat(sGrad[1], env)
		if !approxEqual(grad[0], wantGx, 1e-11) || !approxEqual(grad[0], symGx, 1e-11) {
			t.Errorf("pt=%v dx: revad=%.12g analytic=%.12g sym=%.12g", pt, grad[0], wantGx, symGx)
		}
		if !approxEqual(grad[1], wantGy, 1e-11) || !approxEqual(grad[1], symGy, 1e-11) {
			t.Errorf("pt=%v dy: revad=%.12g analytic=%.12g sym=%.12g", pt, grad[1], wantGy, symGy)
		}

		hess, status, err := RevHessian(rosenTape, xv, nil)
		if err != nil {
			t.Fatalf("RevHessian(%v) failed: %v", pt, err)
		}
		if status != "CHECKED" {
			t.Errorf("RevHessian status: got %q, want CHECKED", status)
		}
		wantH := [2][2]float64{
			{2 - 4*b*pt[1] + 12*b*pt[0]*pt[0], -4 * b * pt[0]},
			{-4 * b * pt[0], 2 * b},
		}
		for i := 0; i < 2; i++ {
			for j := 0; j < 2; j++ {
				symHij, _ := sym.EvalFloat(sHess[i][j], env)
				if !approxEqual(hess[i][j], wantH[i][j], 1e-6) {
					t.Errorf("pt=%v H[%d][%d]: revad=%.10g analytic=%.10g", pt, i, j, hess[i][j], wantH[i][j])
				}
				if !approxEqual(hess[i][j], symHij, 1e-6) {
					t.Errorf("pt=%v H[%d][%d]: revad=%.10g sym=%.10g", pt, i, j, hess[i][j], symHij)
				}
			}
		}
	}
}

func TestUnitPreservingADAndBackwardMaps(t *testing.T) {
	dimM := dim.BaseSI(dim.M)
	dimL := dim.BaseSI(dim.L)
	dimT := dim.BaseSI(dim.T)
	dimV := dimL.Sub(dimT)           // L T^-1
	dimE := dimM.Add(dimV).Add(dimV) // M L^2 T^-2
	dimP := dimM.Add(dimV)           // M L T^-1
	dimV2 := dimV.Add(dimV)          // L^2 T^-2

	// Kinetic energy E = 0.5 * m * v^2
	keFn := func(tp *Tape, xs []Var) (Var, error) {
		half := tp.Const(0.5, dim.Dimensionless())
		m, v := xs[0], xs[1]
		v2, err := tp.PowConst(v, 2)
		if err != nil {
			return Var{}, err
		}
		mv2, err := tp.Mul(m, v2)
		if err != nil {
			return Var{}, err
		}
		return tp.Mul(half, mv2)
	}

	mVal, vVal := 3.0, 4.0
	val, grad, gradDims, err := RevGrad(keFn, []float64{mVal, vVal}, []dim.Vec{dimM, dimV})
	if err != nil {
		t.Fatalf("RevGrad(KE) failed: %v", err)
	}
	if !approxEqual(val, 24.0, 1e-12) {
		t.Fatalf("KE val = %g, want 24", val)
	}
	if !approxEqual(grad[0], 8.0, 1e-12) {
		t.Fatalf("dE/dm = %g, want 8 (0.5*v^2)", grad[0])
	}
	if !approxEqual(grad[1], 12.0, 1e-12) {
		t.Fatalf("dE/dv = %g, want 12 (m*v)", grad[1])
	}
	if !gradDims[0].Equal(dimV2) {
		t.Fatalf("dim(dE/dm) = %s, want %s (L^2 T^-2)", gradDims[0], dimV2)
	}
	if !gradDims[1].Equal(dimP) {
		t.Fatalf("dim(dE/dv) = %s, want %s (M L T^-1)", gradDims[1], dimP)
	}

	// Verify Backward map API on the same kinetic energy graph.
	tp := NewTape()
	m := tp.Param(mVal, dimM)
	v := tp.Param(vVal, dimV)
	loss, err := keFn(tp, []Var{m, v})
	if err != nil {
		t.Fatal(err)
	}
	if !loss.Dim.Equal(dimE) {
		t.Fatalf("dim(E) = %s, want %s", loss.Dim, dimE)
	}
	gm, gdm, err := tp.Backward(loss)
	if err != nil {
		t.Fatal(err)
	}
	if !approxEqual(gm[m.ID], 8.0, 1e-12) || !gdm[m.ID].Equal(dimV2) {
		t.Fatalf("Backward map dE/dm mismatch: %g [%s]", gm[m.ID], gdm[m.ID])
	}
	if !approxEqual(gm[v.ID], 12.0, 1e-12) || !gdm[v.ID].Equal(dimP) {
		t.Fatalf("Backward map dE/dv mismatch: %g [%s]", gm[v.ID], gdm[v.ID])
	}
	if !approxEqual(gm[loss.ID], 1.0, 1e-12) || !gdm[loss.ID].IsDimensionless() {
		t.Fatalf("Backward map dE/dE mismatch: %g [%s]", gm[loss.ID], gdm[loss.ID])
	}

	// Fractional rational exponent on dimensioned quantity: (8 [L^3])^(1/3) = 2 [L^1].
	dimL3 := dimL.Scale(big.NewRat(3, 1))
	tp.Reset()
	vol := tp.Param(8.0, dimL3)
	side, err := tp.PowConst(vol, 1.0/3.0)
	if err != nil {
		t.Fatalf("cube root of L^3 failed: %v", err)
	}
	if !approxEqual(tp.Value(side), 2.0, 1e-12) || !side.Dim.Equal(dimL) {
		t.Fatalf("cube root: val=%g dim=%s, want 2 [%s]", tp.Value(side), side.Dim, dimL)
	}
	gs, gds, err := tp.BackwardSlice(side)
	if err != nil {
		t.Fatal(err)
	}
	wantDL := dimL.Sub(dimL3) // L^-2
	if !approxEqual(gs[vol.ID], 1.0/12.0, 1e-12) || !gds[vol.ID].Equal(wantDL) {
		t.Fatalf("d(V^(1/3))/dV: got %g [%s], want %g [%s]", gs[vol.ID], gds[vol.ID], 1.0/12.0, wantDL)
	}

	// Dimensioned transcendental errors.
	tp.Reset()
	xLen := tp.Param(1.0, dimL)
	for name, op := range map[string]func(Var) (Var, error){
		"sin":  tp.Sin,
		"cos":  tp.Cos,
		"exp":  tp.Exp,
		"ln":   tp.Ln,
		"tanh": tp.Tanh,
	} {
		if _, err := op(xLen); err == nil {
			t.Errorf("%s(1 [m]) should have failed", name)
		} else {
			assertRevadErrCode(t, err, "E_DIM_NOT_DIMENSIONLESS")
		}
	}

	// Dimension mismatch on Add / Sub / Sum / Dot / Norm2.
	xTime := tp.Param(2.0, dimT)
	re := assertRevadErrCode(t, func() error { _, e := tp.Add(xLen, xTime); return e }(), "E_DIM_MISMATCH")
	if len(re.Diag.DimDiff) == 0 {
		t.Errorf("expected non-empty DimDiff on E_DIM_MISMATCH")
	}
	assertRevadErrCode(t, func() error { _, e := tp.Sub(xLen, xTime); return e }(), "E_DIM_MISMATCH")
	assertRevadErrCode(t, func() error { _, e := tp.Sum([]Var{xLen, xTime}); return e }(), "E_DIM_MISMATCH")
	assertRevadErrCode(t, func() error { _, e := tp.Norm2([]Var{xLen, xTime}); return e }(), "E_DIM_MISMATCH")
	assertRevadErrCode(t, func() error { _, e := tp.Dot([]Var{xLen, xLen}, []Var{xLen, xTime}); return e }(), "E_DIM_MISMATCH")
	assertRevadErrCode(t, func() error { _, e := tp.PowConst(xLen, math.Pi); return e }(), "E_DIM_NONCONST_EXP")

	// Domain / invalid-var errors.
	xZero := tp.Const(0.0, dim.Dimensionless())
	xNeg := tp.Const(-1.0, dim.Dimensionless())
	assertRevadErrCode(t, func() error { _, e := tp.Div(xZero, xZero); return e }(), "E_DIV_BY_ZERO")
	assertRevadErrCode(t, func() error { _, e := tp.Ln(xZero); return e }(), "E_RUNTIME_DOMAIN")
	assertRevadErrCode(t, func() error { _, e := tp.Ln(xNeg); return e }(), "E_RUNTIME_DOMAIN")
	assertRevadErrCode(t, func() error { _, e := tp.Sqrt(xNeg); return e }(), "E_RUNTIME_DOMAIN")
	assertRevadErrCode(t, func() error { _, _, e := tp.Backward(Var{ID: 999}); return e }(), "E_REVAD_INVALID_VAR")
}

func TestRevJacobianWithDims(t *testing.T) {
	dimM := dim.BaseSI(dim.M)
	dimL := dim.BaseSI(dim.L)
	dimT := dim.BaseSI(dim.T)
	dimV := dimL.Sub(dimT)
	dimV2 := dimV.Add(dimV)
	dimP := dimM.Add(dimV)

	// (m, v) -> (E = 0.5*m*v^2, p = m*v)
	fn := func(tp *Tape, xs []Var) ([]Var, error) {
		m, v := xs[0], xs[1]
		half := tp.Const(0.5, dim.Dimensionless())
		p, err := tp.Mul(m, v)
		if err != nil {
			return nil, err
		}
		pv, err := tp.Mul(p, v)
		if err != nil {
			return nil, err
		}
		e, err := tp.Mul(half, pv)
		if err != nil {
			return nil, err
		}
		return []Var{e, p}, nil
	}

	vals, jac, jDims, err := RevJacobianWithDims(fn, []float64{2.0, 5.0}, []dim.Vec{dimM, dimV})
	if err != nil {
		t.Fatalf("RevJacobianWithDims failed: %v", err)
	}
	if !approxEqual(vals[0], 25.0, 1e-12) || !approxEqual(vals[1], 10.0, 1e-12) {
		t.Fatalf("vals = %v, want [25, 10]", vals)
	}
	wantJ := [][]float64{
		{12.5, 10.0},
		{5.0, 2.0},
	}
	wantD := [][]dim.Vec{
		{dimV2, dimP},
		{dimV, dimM},
	}
	for i := 0; i < 2; i++ {
		for j := 0; j < 2; j++ {
			if !approxEqual(jac[i][j], wantJ[i][j], 1e-12) {
				t.Errorf("J[%d][%d] = %g, want %g", i, j, jac[i][j], wantJ[i][j])
			}
			if !jDims[i][j].Equal(wantD[i][j]) {
				t.Errorf("dim(J[%d][%d]) = %s, want %s", i, j, jDims[i][j], wantD[i][j])
			}
		}
	}

	// Also verify RevJacobian wrapper works identically.
	vals2, jac2, err := RevJacobian(fn, []float64{2.0, 5.0}, []dim.Vec{dimM, dimV})
	if err != nil || !approxEqual(vals2[0], 25.0, 1e-12) || !approxEqual(jac2[1][0], 5.0, 1e-12) {
		t.Fatalf("RevJacobian mismatch: vals=%v jac=%v err=%v", vals2, jac2, err)
	}
}

// exactCycloidTime solves x_f/y_f = (theta - sin(theta))/(1 - cos(theta)) for theta in (0, 2*pi)
// and returns the exact analytical brachistochrone travel time T* = sqrt(r/g) * theta.
func exactCycloidTime(xf, yf, g float64) float64 {
	ratio := xf / yf
	lo, hi := 1e-9, 2*math.Pi-1e-9
	for i := 0; i < 100; i++ {
		mid := 0.5 * (lo + hi)
		r := (mid - math.Sin(mid)) / (1.0 - math.Cos(mid))
		if r < ratio {
			lo = mid
		} else {
			hi = mid
		}
	}
	theta := 0.5 * (lo + hi)
	rad := yf / (1.0 - math.Cos(theta))
	return math.Sqrt(rad/g) * theta
}

func TestDiscreteBrachistochrone(t *testing.T) {
	const (
		nSeg = 20      // number of horizontal segments
		xf   = 1.0     // [m]
		yf   = 0.5     // [m]
		gVal = 9.80665 // [m/s^2]
		y0   = 0.0     // fixed start depth [m]
		yEnd = yf      // fixed end depth [m]
		dx   = xf / nSeg
	)
	nInt := nSeg - 1

	dimL := dim.BaseSI(dim.L)
	dimT := dim.BaseSI(dim.T)
	dimAccel := dimL.Sub(dimT).Sub(dimT) // L T^-2
	dimGrad := dimT.Sub(dimL)            // T L^-1

	// T(y) = sum_{k=0}^{nSeg-1} sqrt((dx^2 + (y_{k+1}-y_k)^2) / (2 * g * y_avg_k))
	brach := func(tp *Tape, yInt []Var) (Var, error) {
		dxV := tp.Const(dx, dimL)
		dx2, err := tp.Mul(dxV, dxV)
		if err != nil {
			return Var{}, err
		}
		two := tp.Const(2.0, dim.Dimensionless())
		half := tp.Const(0.5, dim.Dimensionless())
		gV := tp.Const(gVal, dimAccel)
		twoG, err := tp.Mul(two, gV)
		if err != nil {
			return Var{}, err
		}
		prev := tp.Const(y0, dimL)
		endV := tp.Const(yEnd, dimL)

		terms := make([]Var, nSeg)
		for k := 0; k < nSeg; k++ {
			var cur Var
			if k < nInt {
				cur = yInt[k]
			} else {
				cur = endV
			}
			dy, err := tp.Sub(cur, prev)
			if err != nil {
				return Var{}, err
			}
			dy2, err := tp.Mul(dy, dy)
			if err != nil {
				return Var{}, err
			}
			ds2, err := tp.Add(dx2, dy2)
			if err != nil {
				return Var{}, err
			}
			ySum, err := tp.Add(prev, cur)
			if err != nil {
				return Var{}, err
			}
			yAvg, err := tp.Mul(half, ySum)
			if err != nil {
				return Var{}, err
			}
			denom, err := tp.Mul(twoG, yAvg)
			if err != nil {
				return Var{}, err
			}
			frac, err := tp.Div(ds2, denom)
			if err != nil {
				return Var{}, err
			}
			dt, err := tp.Sqrt(frac)
			if err != nil {
				return Var{}, err
			}
			terms[k] = dt
			prev = cur
		}
		return tp.Sum(terms)
	}

	// Initial straight-line path from (0, 0) to (xf, yf).
	y := make([]float64, nInt)
	dims := make([]dim.Vec, nInt)
	for i := 0; i < nInt; i++ {
		y[i] = yf * float64(i+1) / float64(nSeg)
		dims[i] = dimL
	}

	// 1. Verify RevGrad matches central FD to < 1e-8 and [∂T/∂y_i] = T L^-1.
	tInit, grad, gradDims, err := RevGrad(brach, y, dims)
	if err != nil {
		t.Fatalf("RevGrad(brach) failed: %v", err)
	}
	fd := centralFDGrad(t, brach, y, dims, 1e-6)
	maxErr := 0.0
	for i := range y {
		diff := math.Abs(grad[i] - fd[i])
		if diff > maxErr {
			maxErr = diff
		}
		if !approxEqual(grad[i], fd[i], 1e-8) {
			t.Errorf("brach grad[%d]: revad=%.12g fd=%.12g (diff=%.3e)", i, grad[i], fd[i], diff)
		}
		if !gradDims[i].Equal(dimGrad) {
			t.Errorf("brach gradDims[%d] = %s, want %s (T L^-1)", i, gradDims[i], dimGrad)
		}
	}

	// Sample exact cycloid at the same horizontal grid points x_i.
	cycloidY := func() []float64 {
		ratio := xf / yf
		lo, hi := 1e-9, 2*math.Pi-1e-9
		for i := 0; i < 100; i++ {
			m := 0.5 * (lo + hi)
			if (m-math.Sin(m))/(1.0-math.Cos(m)) < ratio {
				lo = m
			} else {
				hi = m
			}
		}
		thEnd := 0.5 * (lo + hi)
		rad := yf / (1.0 - math.Cos(thEnd))
		ys := make([]float64, nInt)
		for i := 0; i < nInt; i++ {
			xi := float64(i+1) * dx
			a, b := 0.0, thEnd
			for k := 0; k < 100; k++ {
				m := 0.5 * (a + b)
				if rad*(m-math.Sin(m)) < xi {
					a = m
				} else {
					b = m
				}
			}
			th := 0.5 * (a + b)
			ys[i] = rad * (1.0 - math.Cos(th))
		}
		return ys
	}()
	tCycMid, _, _, err := RevGrad(brach, cycloidY, dims)
	if err != nil {
		t.Fatalf("RevGrad(brach cycloid) failed: %v", err)
	}

	// 2. Gradient descent with backtracking line search lowers T significantly.
	tExact := exactCycloidTime(xf, yf, gVal)
	curT := tInit
	curG := grad
	step := 0.2
	for iter := 0; iter < 600; iter++ {
		// Backtracking line search keeping y_i strictly positive.
		accepted := false
		for ls := 0; ls < 30; ls++ {
			cand := make([]float64, nInt)
			okPos := true
			for i := range y {
				cand[i] = y[i] - step*curG[i]
				if cand[i] <= 1e-6 {
					okPos = false
					break
				}
			}
			if !okPos {
				step *= 0.5
				continue
			}
			nextT, nextG, _, err := RevGrad(brach, cand, dims)
			if err != nil {
				step *= 0.5
				continue
			}
			if nextT < curT {
				y = cand
				curT = nextT
				curG = nextG
				step *= 1.15
				accepted = true
				break
			}
			step *= 0.5
		}
		if !accepted {
			break
		}
	}

	maxGradNorm := 0.0
	for _, gi := range curG {
		if math.Abs(gi) > maxGradNorm {
			maxGradNorm = math.Abs(gi)
		}
	}

	t.Logf("Brachistochrone midpoint (N=%d): T_line=%.6f s -> T_gd=%.6f s (T_cyc_mid=%.6f s, max|grad-fd|=%.2e, max|g_final|=%.2e)",
		nSeg, tInit, curT, tCycMid, maxErr, maxGradNorm)

	// Midpoint rule strictly underestimates the integrable singularity at y0=0,
	// so its discrete minimizer achieves T_gd <= T_cyc_mid < T_line.
	if curT >= tInit-0.10 {
		t.Fatalf("expected GD to lower travel time significantly: init=%.6f final=%.6f", tInit, curT)
	}
	if curT > tCycMid+1e-4 {
		t.Fatalf("expected discrete minimizer <= sampled cycloid under midpoint rule: gd=%.6f cyc_mid=%.6f", curT, tCycMid)
	}
	if maxGradNorm > 1e-3 {
		t.Fatalf("expected GD to approach stationary point: max|g_final|=%.3e", maxGradNorm)
	}

	// 3. Exact piecewise-linear integral ΔT_k = 2*ds / (sqrt(2g y_k) + sqrt(2g y_{k+1}))
	// removes the y0=0 midpoint underestimation and converges tightly to exact cycloid T*.
	brachExactSeg := func(tp *Tape, yInt []Var) (Var, error) {
		dxV := tp.Const(dx, dimL)
		dx2, err := tp.Mul(dxV, dxV)
		if err != nil {
			return Var{}, err
		}
		two := tp.Const(2.0, dim.Dimensionless())
		gV := tp.Const(gVal, dimAccel)
		twoG, err := tp.Mul(two, gV)
		if err != nil {
			return Var{}, err
		}
		prev := tp.Const(y0, dimL)
		endV := tp.Const(yEnd, dimL)
		terms := make([]Var, nSeg)
		for k := 0; k < nSeg; k++ {
			var cur Var
			if k < nInt {
				cur = yInt[k]
			} else {
				cur = endV
			}
			dy, err := tp.Sub(cur, prev)
			if err != nil {
				return Var{}, err
			}
			dy2, err := tp.Mul(dy, dy)
			if err != nil {
				return Var{}, err
			}
			ds2, err := tp.Add(dx2, dy2)
			if err != nil {
				return Var{}, err
			}
			ds, err := tp.Sqrt(ds2)
			if err != nil {
				return Var{}, err
			}
			num, err := tp.Mul(two, ds)
			if err != nil {
				return Var{}, err
			}
			var vPrev Var
			if k == 0 {
				vPrev = tp.Const(0.0, dimL.Sub(dimT))
			} else {
				vPrev2, err := tp.Mul(twoG, prev)
				if err != nil {
					return Var{}, err
				}
				vPrev, err = tp.Sqrt(vPrev2)
				if err != nil {
					return Var{}, err
				}
			}
			vCur2, err := tp.Mul(twoG, cur)
			if err != nil {
				return Var{}, err
			}
			vCur, err := tp.Sqrt(vCur2)
			if err != nil {
				return Var{}, err
			}
			vSum, err := tp.Add(vPrev, vCur)
			if err != nil {
				return Var{}, err
			}
			dt, err := tp.Div(num, vSum)
			if err != nil {
				return Var{}, err
			}
			terms[k] = dt
			prev = cur
		}
		return tp.Sum(terms)
	}

	ye := make([]float64, nInt)
	for i := 0; i < nInt; i++ {
		ye[i] = yf * float64(i+1) / float64(nSeg)
	}
	teInit, ge, geDims, err := RevGrad(brachExactSeg, ye, dims)
	if err != nil {
		t.Fatalf("RevGrad(brachExactSeg) failed: %v", err)
	}
	for i, d := range geDims {
		if !d.Equal(dimGrad) {
			t.Fatalf("brachExactSeg gradDims[%d] = %s, want %s", i, d, dimGrad)
		}
	}
	// Verify GD converges directly to continuous exact cycloid T*.
	teCur := teInit
	step = 0.2
	for iter := 0; iter < 600; iter++ {
		accepted := false
		for ls := 0; ls < 30; ls++ {
			cand := make([]float64, nInt)
			okPos := true
			for i := range ye {
				cand[i] = ye[i] - step*ge[i]
				if cand[i] <= 1e-6 {
					okPos = false
					break
				}
			}
			if !okPos {
				step *= 0.5
				continue
			}
			nt, ng, _, err := RevGrad(brachExactSeg, cand, dims)
			if err != nil {
				step *= 0.5
				continue
			}
			if nt < teCur {
				ye = cand
				teCur = nt
				ge = ng
				step *= 1.15
				accepted = true
				break
			}
			step *= 0.5
		}
		if !accepted {
			break
		}
	}
	t.Logf("Brachistochrone exact-seg (N=%d): T_line=%.6f s -> T_gd=%.6f s (T_exact_cycloid=%.6f s, err=%.2e)",
		nSeg, teInit, teCur, tExact, math.Abs(teCur-tExact))
	if math.Abs(teCur-tExact) > 0.005 {
		t.Fatalf("expected exact-seg GD to match cycloid within 5ms: gd=%.6f exact=%.6f", teCur, tExact)
	}
}

func TestTensorVJPAndRevGradMatMul(t *testing.T) {
	dimF := dim.BaseSI(dim.M).Add(dim.BaseSI(dim.L)).Sub(dim.BaseSI(dim.T)).Sub(dim.BaseSI(dim.T))
	dimL := dim.BaseSI(dim.L)
	dimE := dimF.Add(dimL) // M L^2 T^-2

	A := &tensor.Tensor{
		Shape:   []int{2, 3},
		Strides: []int{3, 1},
		Data:    []float64{1, -2, 3, 4, 0.5, -1.5},
		Dim:     dimF,
	}
	B := &tensor.Tensor{
		Shape:   []int{3, 2},
		Strides: []int{2, 1},
		Data:    []float64{2, 1, -1, 3, 0.5, -2},
		Dim:     dimL,
	}
	upstream := &tensor.Tensor{
		Shape:   []int{2, 2},
		Strides: []int{2, 1},
		Data:    []float64{1.5, -0.5, 2.0, 1.0},
		Dim:     dim.Dimensionless(),
	}

	gA, gB, err := RevGradMatMul(A, B, upstream)
	if err != nil {
		t.Fatalf("RevGradMatMul failed: %v", err)
	}
	if !gA.Dim.Equal(dimL) {
		t.Fatalf("dim(gradA) = %s, want %s", gA.Dim, dimL)
	}
	if !gB.Dim.Equal(dimF) {
		t.Fatalf("dim(gradB) = %s, want %s", gB.Dim, dimF)
	}

	// Cross-check against TapeTensor MatMul + elementwise upstream weighted sum.
	tp := NewTape()
	ta, err := tp.ParamTensor(A)
	if err != nil {
		t.Fatal(err)
	}
	tb, err := tp.ParamTensor(B)
	if err != nil {
		t.Fatal(err)
	}
	tc, err := tp.TensorMatMul(ta, tb)
	if err != nil {
		t.Fatal(err)
	}
	if !tc.Dim.Equal(dimE) {
		t.Fatalf("dim(A@B) = %s, want %s", tc.Dim, dimE)
	}
	tu, err := tp.ConstTensor(upstream)
	if err != nil {
		t.Fatal(err)
	}
	weighted, err := tp.TensorMul(tc, tu)
	if err != nil {
		t.Fatal(err)
	}
	loss, err := tp.TensorSum(weighted)
	if err != nil {
		t.Fatal(err)
	}
	grads, gDims, err := tp.BackwardSlice(loss)
	if err != nil {
		t.Fatal(err)
	}
	for i, v := range ta.Vars {
		if !approxEqual(grads[v.ID], gA.Data[i], 1e-12) {
			t.Errorf("gradA[%d]: analytic=%.12g tape=%.12g", i, gA.Data[i], grads[v.ID])
		}
		if !gDims[v.ID].Equal(gA.Dim) {
			t.Errorf("gradA dim[%d]: %s vs %s", i, gDims[v.ID], gA.Dim)
		}
	}
	for i, v := range tb.Vars {
		if !approxEqual(grads[v.ID], gB.Data[i], 1e-12) {
			t.Errorf("gradB[%d]: analytic=%.12g tape=%.12g", i, gB.Data[i], grads[v.ID])
		}
		if !gDims[v.ID].Equal(gB.Dim) {
			t.Errorf("gradB dim[%d]: %s vs %s", i, gDims[v.ID], gB.Dim)
		}
	}
}

func TestArenaZeroAllocsOnReuse(t *testing.T) {
	tp := NewTapeCap(16)
	grads := make([]float64, 16)
	gDims := make([]dim.Vec, 16)
	dl := dim.Dimensionless()

	allocs := testing.AllocsPerRun(100, func() {
		tp.Reset()
		x := tp.Param(2.0, dl)
		y := tp.Param(3.0, dl)
		xy, _ := tp.Mul(x, y)
		s, _ := tp.Sin(x)
		l, _ := tp.Add(xy, s)
		if err := tp.BackwardInto(l, grads, gDims); err != nil {
			t.Fatal(err)
		}
	})
	if allocs != 0 {
		t.Fatalf("expected 0 heap allocs on reused tape arena, got %g", allocs)
	}
}

func TestRevGradMatMulStridesAndDims(t *testing.T) {
	// Transposed 2x2 view of A = [[1, 3], [2, 4]] backed by [1, 2, 3, 4] with strides [1, 2].
	aStrided := &tensor.Tensor{
		Shape:   []int{2, 2},
		Strides: []int{1, 2},
		Data:    []float64{1, 2, 3, 4},
	}
	// Transposed 2x2 view of B = [[5, 7], [6, 8]] backed by [5, 6, 7, 8] with strides [1, 2].
	bStrided := &tensor.Tensor{
		Shape:   []int{2, 2},
		Strides: []int{1, 2},
		Data:    []float64{5, 6, 7, 8},
	}
	// Transposed 2x2 view of U = [[1, 3], [2, 4]] (or use identity first, then general).
	uStrided := &tensor.Tensor{
		Shape:   []int{2, 2},
		Strides: []int{1, 2},
		Data:    []float64{2, -1, 0.5, 3}, // logical [[2, 0.5], [-1, 3]]
	}
	eye, err := tensor.Eye(2)
	if err != nil {
		t.Fatal(err)
	}
	gA1, gB1, err := RevGradMatMul(aStrided, eye, eye)
	if err != nil {
		t.Fatalf("RevGradMatMul(aStrided, I, I) failed: %v", err)
	}
	wantGA1 := []float64{1, 0, 0, 1}
	wantGB1 := []float64{1, 2, 3, 4} // A^T = [[1, 2], [3, 4]]
	for i := range wantGA1 {
		if gA1.Data[i] != wantGA1[i] {
			t.Errorf("gA1[%d]=%v want %v", i, gA1.Data[i], wantGA1[i])
		}
		if gB1.Data[i] != wantGB1[i] {
			t.Errorf("gB1[%d]=%v want %v", i, gB1.Data[i], wantGB1[i])
		}
	}

	// Cross-check all-strided case against contiguous equivalents.
	aContig := &tensor.Tensor{Shape: []int{2, 2}, Strides: []int{2, 1}, Data: []float64{1, 3, 2, 4}}
	bContig := &tensor.Tensor{Shape: []int{2, 2}, Strides: []int{2, 1}, Data: []float64{5, 7, 6, 8}}
	uContig := &tensor.Tensor{Shape: []int{2, 2}, Strides: []int{2, 1}, Data: []float64{2, 0.5, -1, 3}}
	gAS, gBS, err := RevGradMatMul(aStrided, bStrided, uStrided)
	if err != nil {
		t.Fatalf("RevGradMatMul all-strided failed: %v", err)
	}
	gAC, gBC, err := RevGradMatMul(aContig, bContig, uContig)
	if err != nil {
		t.Fatalf("RevGradMatMul contig failed: %v", err)
	}
	for i := range gAC.Data {
		if !approxEqual(gAS.Data[i], gAC.Data[i], 1e-12) {
			t.Errorf("gAS[%d]=%v want %v", i, gAS.Data[i], gAC.Data[i])
		}
		if !approxEqual(gBS.Data[i], gBC.Data[i], 1e-12) {
			t.Errorf("gBS[%d]=%v want %v", i, gBS.Data[i], gBC.Data[i])
		}
	}

	// Uniform Tensor.Dims must propagate accurately.
	dimM := dim.BaseSI(dim.M)
	dimL := dim.BaseSI(dim.L)
	aUniformDims := &tensor.Tensor{
		Shape:   []int{2, 2},
		Strides: []int{2, 1},
		Data:    []float64{1, 2, 3, 4},
		Dims:    []dim.Vec{dimM, dimM, dimM, dimM},
	}
	bUniformDims := &tensor.Tensor{
		Shape:   []int{2, 2},
		Strides: []int{2, 1},
		Data:    []float64{1, 0, 0, 1},
		Dims:    []dim.Vec{dimL, dimL, dimL, dimL},
	}
	gAU, gBU, err := RevGradMatMul(aUniformDims, bUniformDims, eye)
	if err != nil {
		t.Fatalf("uniform Dims RevGradMatMul failed: %v", err)
	}
	if !gAU.Dim.Equal(dimL) || !gBU.Dim.Equal(dimM) {
		t.Fatalf("uniform Dims mismatch: gA=%s gB=%s want %s, %s", gAU.Dim, gBU.Dim, dimL, dimM)
	}

	// Heterogeneous Tensor.Dims must return E_DIM_MISMATCH.
	aHet := &tensor.Tensor{
		Shape:   []int{2, 2},
		Strides: []int{2, 1},
		Data:    []float64{1, 2, 3, 4},
		Dims:    []dim.Vec{dimM, dimL, dimM, dimM},
	}
	_, _, err = RevGradMatMul(aHet, eye, eye)
	assertRevadErrCode(t, err, "E_DIM_MISMATCH")
	// Out-of-bounds stride must return shape mismatch error without panicking.
	aOOB := &tensor.Tensor{
		Shape:   []int{2, 2},
		Strides: []int{1, 10},
		Data:    []float64{1, 2, 3, 4},
	}
	if _, _, err := RevGradMatMul(aOOB, eye, eye); err == nil {
		t.Fatalf("out-of-bounds strides must fail")
	}
}
