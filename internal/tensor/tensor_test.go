package tensor

import (
	"errors"
	"math"
	"testing"

	"noether/internal/diag"
	"noether/internal/dim"
)

func assertErrCode(t *testing.T, err error, want string) {
	t.Helper()
	if err == nil {
		t.Fatalf("expected error %s, got nil", want)
	}
	var re *diag.RuntimeError
	if !errors.As(err, &re) {
		t.Fatalf("expected *diag.RuntimeError(%s), got %T: %v", want, err, err)
	}
	if re.Diag.Code != want {
		t.Fatalf("expected error code %s, got %s (%s)", want, re.Diag.Code, re.Diag.Message)
	}
}

func assertNear(t *testing.T, got, want, tol float64, label string) {
	t.Helper()
	if math.Abs(got-want) > tol {
		t.Fatalf("%s: got %.15g, want %.15g (diff %.3e > %.3e)", label, got, want, math.Abs(got-want), tol)
	}
}

func assertShape(t *testing.T, got, want []int, label string) {
	t.Helper()
	if !sameShape(got, want) {
		t.Fatalf("%s: shape got %v, want %v", label, got, want)
	}
}

func TestConstructorsAndShapeOps(t *testing.T) {
	m := dim.BaseSI(dim.L)
	s := dim.BaseSI(dim.T)

	a, err := New([]int{2, 3}, []float64{1, 2, 3, 4, 5, 6}, m)
	if err != nil {
		t.Fatalf("New: %v", err)
	}
	if a.Numel() != 6 || a.Rank() != 2 {
		t.Fatalf("unexpected numel=%d rank=%d", a.Numel(), a.Rank())
	}
	// Verify defensive copy of input slice.
	src := []float64{10, 20, 30}
	v, err := FromSlice(src)
	if err != nil {
		t.Fatalf("FromSlice: %v", err)
	}
	src[0] = 999
	if got, _ := v.At(0); got != 10 {
		t.Fatalf("FromSlice aliased caller buffer: got %v", got)
	}

	z, err := Zeros([]int{2, 2}, s)
	if err != nil || z.Numel() != 4 || !z.Dim.Equal(s) {
		t.Fatalf("Zeros failed: %v %+v", err, z)
	}
	o, err := Ones([]int{3, 1})
	if err != nil || o.Numel() != 3 {
		t.Fatalf("Ones failed: %v %+v", err, o)
	}
	id, err := Eye(3, m)
	if err != nil {
		t.Fatalf("Eye failed: %v", err)
	}
	for i := 0; i < 3; i++ {
		for j := 0; j < 3; j++ {
			want := 0.0
			if i == j {
				want = 1.0
			}
			got, err := id.At(i, j)
			if err != nil || got != want {
				t.Fatalf("Eye(%d,%d) = %v, %v; want %v", i, j, got, err, want)
			}
		}
	}

	// Set & Clone independence.
	cl := a.Clone()
	if err := cl.Set(42, 1, 2); err != nil {
		t.Fatalf("Set: %v", err)
	}
	if orig, _ := a.At(1, 2); orig != 6 {
		t.Fatalf("Clone mutated original: got %v", orig)
	}
	if got, _ := cl.At(1, 2); got != 42 {
		t.Fatalf("Set failed: got %v", got)
	}

	// Reshape with inferred -1.
	r, err := a.Reshape(3, -1)
	if err != nil {
		t.Fatalf("Reshape: %v", err)
	}
	assertShape(t, r.Shape, []int{3, 2}, "Reshape")
	if !r.Dim.Equal(m) {
		t.Fatalf("Reshape lost dim: %v", r.Dim)
	}
	if got, _ := r.At(2, 1); got != 6 {
		t.Fatalf("Reshape(2,1) = %v, want 6", got)
	}
	_, err = a.Reshape(4, 2)
	assertErrCode(t, err, ErrShapeMismatch)
	_, err = a.Reshape(-1, -1)
	assertErrCode(t, err, ErrShapeMismatch)

	// Transpose 2D & N-D permutation.
	tr, err := a.Transpose()
	if err != nil {
		t.Fatalf("Transpose: %v", err)
	}
	assertShape(t, tr.Shape, []int{3, 2}, "Transpose 2D")
	for i := 0; i < 2; i++ {
		for j := 0; j < 3; j++ {
			av, _ := a.At(i, j)
			tv, _ := tr.At(j, i)
			if av != tv {
				t.Fatalf("Transpose(%d,%d) = %v, want %v", j, i, tv, av)
			}
		}
	}
	t3, err := FromSlice([]float64{
		0, 1, 2, 3,
		4, 5, 6, 7,
		8, 9, 10, 11,
		12, 13, 14, 15,
		16, 17, 18, 19,
		20, 21, 22, 23,
	}, 2, 3, 4)
	if err != nil {
		t.Fatalf("FromSlice 3D: %v", err)
	}
	tp, err := t3.Transpose(2, 0, 1)
	if err != nil {
		t.Fatalf("Transpose perm: %v", err)
	}
	assertShape(t, tp.Shape, []int{4, 2, 3}, "Transpose perm")
	for i := 0; i < 2; i++ {
		for j := 0; j < 3; j++ {
			for k := 0; k < 4; k++ {
				want, _ := t3.At(i, j, k)
				got, _ := tp.At(k, i, j)
				if got != want {
					t.Fatalf("Transpose perm(%d,%d,%d) = %v, want %v", k, i, j, got, want)
				}
			}
		}
	}
	_, err = t3.Transpose(0, 0, 1)
	assertErrCode(t, err, ErrShapeMismatch)

	// Slice leading axis.
	sl, err := t3.Slice(1, 2)
	if err != nil {
		t.Fatalf("Slice: %v", err)
	}
	assertShape(t, sl.Shape, []int{1, 3, 4}, "Slice")
	if got, _ := sl.At(0, 1, 2); got != 18 {
		t.Fatalf("Slice(0,1,2) = %v, want 18", got)
	}
	_, err = t3.Slice(1, 5)
	assertErrCode(t, err, ErrShapeMismatch)

	// Bad constructor shapes / bounds.
	_, err = New([]int{2, -1}, []float64{})
	assertErrCode(t, err, ErrShapeMismatch)
	_, err = New([]int{2, 2}, []float64{1, 2, 3})
	assertErrCode(t, err, ErrShapeMismatch)
	_, err = Eye(-2)
	assertErrCode(t, err, ErrShapeMismatch)
	_, err = a.At(0, 3)
	assertErrCode(t, err, ErrShapeMismatch)
	_, err = a.At(0)
	assertErrCode(t, err, ErrShapeMismatch)
}

func TestBroadcastAndDimChecks(t *testing.T) {
	sh, err := BroadcastShape([]int{3, 1, 5}, []int{4, 1})
	if err != nil {
		t.Fatalf("BroadcastShape: %v", err)
	}
	assertShape(t, sh, []int{3, 4, 5}, "BroadcastShape")

	sh, err = BroadcastShape([]int{0, 1}, []int{1, 3})
	if err != nil {
		t.Fatalf("BroadcastShape zero: %v", err)
	}
	assertShape(t, sh, []int{0, 3}, "BroadcastShape zero")

	_, err = BroadcastShape([]int{2, 3}, []int{4, 3})
	assertErrCode(t, err, ErrShapeMismatch)

	m := dim.BaseSI(dim.L)
	s := dim.BaseSI(dim.T)
	vel := m.Sub(s)

	a, _ := New([]int{2, 3}, []float64{10, 20, 30, 40, 50, 60}, m)
	b, _ := New([]int{3}, []float64{1, 2, 3}, m)
	c, err := a.Add(b)
	if err != nil {
		t.Fatalf("broadcast Add: %v", err)
	}
	assertShape(t, c.Shape, []int{2, 3}, "broadcast Add")
	if !c.Dim.Equal(m) {
		t.Fatalf("Add dim = %v, want %v", c.Dim, m)
	}
	wantAdd := []float64{11, 22, 33, 41, 52, 63}
	for i, w := range wantAdd {
		assertNear(t, c.Data[i], w, 1e-15, "Add")
	}

	diff, err := a.Sub(b)
	if err != nil {
		t.Fatalf("broadcast Sub: %v", err)
	}
	assertNear(t, diff.Data[4], 48, 1e-15, "Sub")

	// Time vector for division -> velocity L/T.
	tv, _ := New([]int{2, 1}, []float64{2, 5}, s)
	v, err := a.Div(tv)
	if err != nil {
		t.Fatalf("broadcast Div: %v", err)
	}
	if !v.Dim.Equal(vel) {
		t.Fatalf("Div dim = %v, want %v", v.Dim, vel)
	}
	assertNear(t, v.Data[0], 5, 1e-15, "Div(0,0)")
	assertNear(t, v.Data[5], 12, 1e-15, "Div(1,2)")

	// Multiply L/T * T -> L.
	dist, err := v.Mul(tv)
	if err != nil {
		t.Fatalf("broadcast Mul: %v", err)
	}
	if !dist.Dim.Equal(m) {
		t.Fatalf("Mul dim = %v, want %v", dist.Dim, m)
	}
	assertNear(t, dist.Data[5], 60, 1e-14, "Mul(1,2)")

	// Incompatible dimensions rejected with E_DIM_MISMATCH + DimDiff.
	bad, _ := New([]int{2, 3}, []float64{1, 2, 3, 4, 5, 6}, s)
	_, err = a.Add(bad)
	assertErrCode(t, err, ErrDimMismatch)
	var re *diag.RuntimeError
	errors.As(err, &re)
	if len(re.Diag.DimDiff) == 0 {
		t.Fatalf("expected non-empty DimDiff on E_DIM_MISMATCH")
	}
	_, err = a.Sub(bad)
	assertErrCode(t, err, ErrDimMismatch)

	// Shape mismatch on Add.
	badShape, _ := FromSlice([]float64{1, 2}, 2)
	_, err = a.Add(badShape)
	assertErrCode(t, err, ErrShapeMismatch)

	// Heterogeneous per-element dims.
	h1, err := NewWithDims([]int{2}, []float64{3, 4}, []dim.Vec{m, s})
	if err != nil {
		t.Fatalf("NewWithDims: %v", err)
	}
	h2, _ := NewWithDims([]int{2}, []float64{1, 2}, []dim.Vec{m, s})
	hs, err := h1.Add(h2)
	if err != nil {
		t.Fatalf("hetero Add: %v", err)
	}
	if d0, _ := hs.DimAt(0); !d0.Equal(m) {
		t.Fatalf("hetero Add dim[0] = %v, want %v", d0, m)
	}
	if d1, _ := hs.DimAt(1); !d1.Equal(s) {
		t.Fatalf("hetero Add dim[1] = %v, want %v", d1, s)
	}
	hBad, _ := NewWithDims([]int{2}, []float64{1, 2}, []dim.Vec{s, m})
	_, err = h1.Add(hBad)
	assertErrCode(t, err, ErrDimMismatch)
	_, err = h1.Sum()
	assertErrCode(t, err, ErrDimMismatch)
	_, err = h1.Mean()
	assertErrCode(t, err, ErrDimMismatch)
	_, err = h1.Norm()
	assertErrCode(t, err, ErrDimMismatch)
	_, err = h1.NormInf()
	assertErrCode(t, err, ErrDimMismatch)
}

func TestScaleMapAndReductions(t *testing.T) {
	m := dim.BaseSI(dim.L)
	s := dim.BaseSI(dim.T)
	t1, _ := New([]int{4}, []float64{3, -4, 0, 12}, m)

	sc := t1.Scale(2)
	assertNear(t, sc.Data[1], -8, 1e-15, "Scale")
	if !sc.Dim.Equal(m) {
		t.Fatalf("Scale altered dim: %v", sc.Dim)
	}
	sd := t1.ScaleDim(0.5, s.Neg())
	if !sd.Dim.Equal(m.Sub(s)) {
		t.Fatalf("ScaleDim dim = %v, want L T^-1", sd.Dim)
	}
	mp := t1.Map(math.Abs)
	assertNear(t, mp.Data[1], 4, 1e-15, "Map")
	if t1.Data[1] != -4 {
		t.Fatalf("Map mutated original")
	}

	sum, err := t1.Sum()
	if err != nil {
		t.Fatalf("Sum: %v", err)
	}
	assertNear(t, sum, 11, 1e-15, "Sum")
	mean, err := t1.Mean()
	if err != nil {
		t.Fatalf("Mean: %v", err)
	}
	assertNear(t, mean, 2.75, 1e-15, "Mean")
	nrm, err := t1.Norm()
	if err != nil {
		t.Fatalf("Norm: %v", err)
	}
	assertNear(t, nrm, 13, 1e-15, "Norm")
	nInf, err := t1.NormInf()
	if err != nil {
		t.Fatalf("NormInf: %v", err)
	}
	assertNear(t, nInf, 12, 1e-15, "NormInf")

	// Overflow-safe L2 norm.
	big, _ := FromSlice([]float64{3e200, 4e200})
	bigN, err := big.Norm()
	if err != nil {
		t.Fatalf("big Norm: %v", err)
	}
	assertNear(t, bigN/5e200, 1.0, 1e-15, "overflow-safe Norm")

	// Neumaier compensated sum.
	comp, _ := FromSlice([]float64{1e16, 1, -1e16, 2})
	cs, err := comp.Sum()
	if err != nil {
		t.Fatalf("compensated Sum: %v", err)
	}
	assertNear(t, cs, 3, 1e-15, "compensated Sum")

	empty, _ := Zeros([]int{0})
	_, err = empty.Mean()
	assertErrCode(t, err, ErrRuntimeDomain)
}

func TestDotMatMulAndEinsum(t *testing.T) {
	kg := dim.BaseSI(dim.M)
	mps := dim.BaseSI(dim.L).Sub(dim.BaseSI(dim.T))
	momentum := kg.Add(mps)

	u, _ := New([]int{3}, []float64{1, 2, 3}, kg)
	v, _ := New([]int{3}, []float64{4, -5, 6}, mps)
	d, dDim, err := Dot(u, v)
	if err != nil {
		t.Fatalf("Dot: %v", err)
	}
	assertNear(t, d, 1*4+2*(-5)+3*6, 1e-15, "Dot")
	if !dDim.Equal(momentum) {
		t.Fatalf("Dot dim = %v, want %v", dDim, momentum)
	}

	// Heterogeneous Dot: [m, s] · [s, m] = [m*s, s*m] OK!
	hA, _ := NewWithDims([]int{2}, []float64{2, 3}, []dim.Vec{dim.BaseSI(dim.L), dim.BaseSI(dim.T)})
	hB, _ := NewWithDims([]int{2}, []float64{4, 5}, []dim.Vec{dim.BaseSI(dim.T), dim.BaseSI(dim.L)})
	hd, hDim, err := Dot(hA, hB)
	if err != nil {
		t.Fatalf("hetero Dot: %v", err)
	}
	assertNear(t, hd, 23, 1e-15, "hetero Dot")
	if !hDim.Equal(dim.BaseSI(dim.L).Add(dim.BaseSI(dim.T))) {
		t.Fatalf("hetero Dot dim = %v", hDim)
	}
	// Mismatched hetero Dot terms.
	hBad, _ := NewWithDims([]int{2}, []float64{4, 5}, []dim.Vec{dim.BaseSI(dim.L), dim.BaseSI(dim.T)})
	_, _, err = Dot(hA, hBad)
	assertErrCode(t, err, ErrDimMismatch)

	// 2D MatMul vs direct triple loop.
	a, _ := New([]int{2, 3}, []float64{1, 2, 3, 4, 5, 6}, kg)
	b, _ := New([]int{3, 4}, []float64{
		7, 8, 9, 10,
		11, 12, 13, 14,
		15, 16, 17, 18,
	}, mps)
	c, err := MatMul(a, b)
	if err != nil {
		t.Fatalf("MatMul 2D: %v", err)
	}
	assertShape(t, c.Shape, []int{2, 4}, "MatMul 2D")
	if !c.Dim.Equal(momentum) {
		t.Fatalf("MatMul dim = %v, want %v", c.Dim, momentum)
	}
	for i := 0; i < 2; i++ {
		for j := 0; j < 4; j++ {
			want := 0.0
			for p := 0; p < 3; p++ {
				av, _ := a.At(i, p)
				bv, _ := b.At(p, j)
				want += av * bv
			}
			got, _ := c.At(i, j)
			assertNear(t, got, want, 1e-14, "MatMul direct")
		}
	}

	// Batched MatMul with batch broadcasting [2, 2, 3] x [3, 4].
	ba, _ := FromSlice([]float64{
		1, 2, 3, 4, 5, 6,
		-1, 0, 2, 3, -2, 1,
	}, 2, 2, 3)
	bb, _ := FromSlice([]float64{
		7, 8, 9, 10,
		11, 12, 13, 14,
		15, 16, 17, 18,
	}, 3, 4)
	bc, err := MatMul(ba, bb)
	if err != nil {
		t.Fatalf("MatMul batched: %v", err)
	}
	assertShape(t, bc.Shape, []int{2, 2, 4}, "MatMul batched")
	for batch := 0; batch < 2; batch++ {
		for i := 0; i < 2; i++ {
			for j := 0; j < 4; j++ {
				want := 0.0
				for p := 0; p < 3; p++ {
					av, _ := ba.At(batch, i, p)
					bv, _ := bb.At(p, j)
					want += av * bv
				}
				got, _ := bc.At(batch, i, j)
				assertNear(t, got, want, 1e-14, "MatMul batched direct")
			}
		}
	}

	// Einsum "ij,jk->ik" matches MatMul.
	ec, err := Einsum("ij,jk->ik", a, b)
	if err != nil {
		t.Fatalf("Einsum matmul: %v", err)
	}
	assertShape(t, ec.Shape, c.Shape, "Einsum matmul")
	if !ec.Dim.Equal(momentum) {
		t.Fatalf("Einsum dim = %v, want %v", ec.Dim, momentum)
	}
	for i := range c.Data {
		assertNear(t, ec.Data[i], c.Data[i], 1e-14, "Einsum matmul")
	}

	// Einsum implicit "ij,jk" matches explicit "ij,jk->ik".
	eImp, err := Einsum("ij,jk", a, b)
	if err != nil {
		t.Fatalf("Einsum implicit: %v", err)
	}
	assertShape(t, eImp.Shape, c.Shape, "Einsum implicit")
	for i := range c.Data {
		assertNear(t, eImp.Data[i], c.Data[i], 1e-14, "Einsum implicit")
	}

	// Einsum "ij->ji" matches Transpose.
	et, err := Einsum("ij->ji", a)
	if err != nil {
		t.Fatalf("Einsum transpose: %v", err)
	}
	at, _ := a.Transpose()
	assertShape(t, et.Shape, at.Shape, "Einsum transpose")
	for i := range at.Data {
		assertNear(t, et.Data[i], at.Data[i], 1e-15, "Einsum transpose")
	}

	// Einsum "ii->" computes trace.
	sq, _ := FromSlice([]float64{1, 2, 3, 4, 5, 6, 7, 8, 9}, 3, 3)
	tr, err := Einsum("ii->", sq)
	if err != nil {
		t.Fatalf("Einsum trace: %v", err)
	}
	assertShape(t, tr.Shape, []int{}, "Einsum trace")
	assertNear(t, tr.Data[0], 15, 1e-15, "Einsum trace")

	// Einsum "i,j->ij" outer product.
	outer, err := Einsum("i,j->ij", u, v)
	if err != nil {
		t.Fatalf("Einsum outer: %v", err)
	}
	assertShape(t, outer.Shape, []int{3, 3}, "Einsum outer")
	for i := 0; i < 3; i++ {
		for j := 0; j < 3; j++ {
			ui, _ := u.At(i)
			vj, _ := v.At(j)
			got, _ := outer.At(i, j)
			assertNear(t, got, ui*vj, 1e-15, "Einsum outer")
		}
	}

	// Einsum batched "bij,jk->bik".
	eb, err := Einsum("bij,jk->bik", ba, bb)
	if err != nil {
		t.Fatalf("Einsum batched: %v", err)
	}
	assertShape(t, eb.Shape, bc.Shape, "Einsum batched")
	for i := range bc.Data {
		assertNear(t, eb.Data[i], bc.Data[i], 1e-14, "Einsum batched")
	}

	// Einsum 3-operand contraction "ij,jk,kl->il".
	m1, _ := FromSlice([]float64{1, 2, 3, 4}, 2, 2)
	m2, _ := FromSlice([]float64{5, 6, 7, 8}, 2, 2)
	m3, _ := FromSlice([]float64{9, 10, 11, 12}, 2, 2)
	m12, _ := MatMul(m1, m2)
	m123, _ := MatMul(m12, m3)
	e3, err := Einsum("ij,jk,kl->il", m1, m2, m3)
	if err != nil {
		t.Fatalf("Einsum 3-op: %v", err)
	}
	for i := range m123.Data {
		assertNear(t, e3.Data[i], m123.Data[i], 1e-14, "Einsum 3-op")
	}

	// Einsum & MatMul mismatch rejections.
	_, err = MatMul(a, a)
	assertErrCode(t, err, ErrShapeMismatch)
	_, _, err = Dot(a, b)
	assertErrCode(t, err, ErrShapeMismatch)
	_, err = Einsum("ii->", a)
	assertErrCode(t, err, ErrShapeMismatch)
	_, err = Einsum("ij,jk->ik", a, a)
	assertErrCode(t, err, ErrShapeMismatch)
	_, err = Einsum("ij->kk", a)
	assertErrCode(t, err, ErrShapeMismatch)
}
