package linalg

import (
	"math/big"
	"testing"

	"noether/internal/num"
)

func hilbertMatrix(t *testing.T, n int) *RatMatrix {
	t.Helper()
	data := make([]*num.Rat, n*n)
	for i := 0; i < n; i++ {
		for j := 0; j < n; j++ {
			data[i*n+j] = num.NewRat(1, int64(i+j+1))
		}
	}
	m, err := NewRatMatrix(n, n, data)
	if err != nil {
		t.Fatalf("NewRatMatrix(hilbert %d): %v", n, err)
	}
	return m
}

func assertRREFValid(t *testing.T, A, R, E, EInv *RatMatrix, pivots []int) {
	t.Helper()
	EA, err := E.Mul(A)
	if err != nil {
		t.Fatalf("E.Mul(A): %v", err)
	}
	if !EA.Equal(R) {
		t.Fatalf("E*A != R")
	}
	I, err := EyeRat(A.Rows)
	if err != nil {
		t.Fatalf("EyeRat: %v", err)
	}
	EInvE, err := EInv.Mul(E)
	if err != nil {
		t.Fatalf("EInv.Mul(E): %v", err)
	}
	if !EInvE.Equal(I) {
		t.Fatalf("EInv*E != I")
	}
	EEInv, err := E.Mul(EInv)
	if err != nil {
		t.Fatalf("E.Mul(EInv): %v", err)
	}
	if !EEInv.Equal(I) {
		t.Fatalf("E*EInv != I")
	}

	// Verify RREF structural axioms.
	lastPivot := -1
	for r := 0; r < R.Rows; r++ {
		lead := -1
		for c := 0; c < R.Cols; c++ {
			v, _ := R.At(r, c)
			if !v.IsZero() {
				lead = c
				break
			}
		}
		if r < len(pivots) {
			if lead != pivots[r] {
				t.Fatalf("row %d: expected pivot at col %d, got %d", r, pivots[r], lead)
			}
			if lead <= lastPivot {
				t.Fatalf("pivots not strictly increasing: %v", pivots)
			}
			lastPivot = lead
			pv, _ := R.At(r, lead)
			if !pv.Equal(num.NewRat(1, 1)) {
				t.Fatalf("pivot (%d,%d) = %s != 1", r, lead, pv)
			}
			for rr := 0; rr < R.Rows; rr++ {
				if rr == r {
					continue
				}
				v, _ := R.At(rr, lead)
				if !v.IsZero() {
					t.Fatalf("non-zero entry %s in pivot col %d at row %d", v, lead, rr)
				}
			}
		} else if lead != -1 {
			t.Fatalf("expected zero row at %d, found leading col %d", r, lead)
		}
	}
}

func assertLUValid(t *testing.T, A, P, L, U *RatMatrix, sign int) {
	t.Helper()
	n := A.Rows
	if sign != 1 && sign != -1 {
		t.Fatalf("invalid permutation sign %d", sign)
	}
	// Check P is a permutation matrix.
	for i := 0; i < n; i++ {
		rowOnes, colOnes := 0, 0
		for j := 0; j < n; j++ {
			pv, _ := P.At(i, j)
			if pv.Equal(num.NewRat(1, 1)) {
				rowOnes++
			} else if !pv.IsZero() {
				t.Fatalf("P[%d,%d] = %s not in {0,1}", i, j, pv)
			}
			pc, _ := P.At(j, i)
			if pc.Equal(num.NewRat(1, 1)) {
				colOnes++
			}
		}
		if rowOnes != 1 || colOnes != 1 {
			t.Fatalf("P is not a permutation matrix at index %d (rowOnes=%d, colOnes=%d)", i, rowOnes, colOnes)
		}
	}
	// Check L is unit lower-triangular and U is upper-triangular.
	for i := 0; i < n; i++ {
		for j := 0; j < n; j++ {
			lv, _ := L.At(i, j)
			uv, _ := U.At(i, j)
			if i == j && !lv.Equal(num.NewRat(1, 1)) {
				t.Fatalf("L[%d,%d] = %s != 1", i, j, lv)
			}
			if j > i && !lv.IsZero() {
				t.Fatalf("L[%d,%d] = %s != 0", i, j, lv)
			}
			if j < i && !uv.IsZero() {
				t.Fatalf("U[%d,%d] = %s != 0", i, j, uv)
			}
		}
	}
	PA, err := P.Mul(A)
	if err != nil {
		t.Fatalf("P.Mul(A): %v", err)
	}
	LU, err := L.Mul(U)
	if err != nil {
		t.Fatalf("L.Mul(U): %v", err)
	}
	if !PA.Equal(LU) {
		t.Fatalf("P*A != L*U")
	}
}

func assertStrictKrawczyk(t *testing.T, res *KrawczykResult) {
	t.Helper()
	if !res.Unique {
		t.Fatalf("expected Unique=true")
	}
	if len(res.Box) == 0 || len(res.KBox) != len(res.Box) {
		t.Fatalf("invalid Box/KBox lengths: %d vs %d", len(res.Box), len(res.KBox))
	}
	for i := range res.Box {
		if !res.Box[i].IsFinite() || !res.KBox[i].IsFinite() {
			t.Fatalf("component %d not finite: K=%s, X=%s", i, res.KBox[i], res.Box[i])
		}
		if !res.KBox[i].IsStrictSubset(res.Box[i]) {
			t.Fatalf("component %d failed strict subset: K=%s, X=%s", i, res.KBox[i], res.Box[i])
		}
	}
}

func TestBasicMatrixOpsAndErrors(t *testing.T) {
	A, err := NewRatMatrixFromStrings(2, 2, []string{"1/2", "2", "-3", "0.25"})
	if err != nil {
		t.Fatalf("NewRatMatrixFromStrings: %v", err)
	}
	B, err := NewRatMatrixFromStrings(2, 2, []string{"3/2", "-1", "3", "3/4"})
	if err != nil {
		t.Fatalf("NewRatMatrixFromStrings: %v", err)
	}

	sum, err := A.Add(B)
	if err != nil {
		t.Fatalf("Add: %v", err)
	}
	wantSum, _ := NewRatMatrixFromStrings(2, 2, []string{"2", "1", "0", "1"})
	if !sum.Equal(wantSum) {
		t.Fatalf("Add mismatch")
	}

	diff, err := sum.Sub(B)
	if err != nil {
		t.Fatalf("Sub: %v", err)
	}
	if !diff.Equal(A) {
		t.Fatalf("Sub mismatch")
	}

	tr, err := A.Trace()
	if err != nil {
		t.Fatalf("Trace: %v", err)
	}
	if !tr.Equal(num.NewRat(3, 4)) {
		t.Fatalf("Trace = %s, want 3/4", tr)
	}

	sc := A.Scale(num.NewRat(4, 1))
	wantSc, _ := NewRatMatrixFromStrings(2, 2, []string{"2", "8", "-12", "1"})
	if !sc.Equal(wantSc) {
		t.Fatalf("Scale mismatch")
	}

	if A.IsSymmetric() {
		t.Fatalf("A should not be symmetric")
	}
	if !A.Transpose().Transpose().Equal(A) {
		t.Fatalf("(A^T)^T != A")
	}

	// Mutating a clone or returned At value must not mutate A.
	v, err := A.At(0, 0)
	if err != nil {
		t.Fatalf("At: %v", err)
	}
	v.V.SetInt64(999)
	v2, _ := A.At(0, 0)
	if !v2.Equal(num.NewRat(1, 2)) {
		t.Fatalf("At returned aliased pointer")
	}
	cl := A.Clone()
	if err := cl.Set(0, 1, num.NewRat(42, 1)); err != nil {
		t.Fatalf("Set: %v", err)
	}
	orig01, _ := A.At(0, 1)
	if !orig01.Equal(num.NewRat(2, 1)) {
		t.Fatalf("Clone mutated original")
	}

	// Error checks.
	rect, _ := NewRatMatrixFromStrings(2, 3, []string{"1", "2", "3", "4", "5", "6"})
	if _, err := NewRatMatrix(2, 2, []*num.Rat{num.NewRat(1, 1)}); err == nil {
		t.Fatalf("expected dim error on short data")
	}
	if _, err := NewRatMatrix(-1, 2, nil); err == nil {
		t.Fatalf("expected dim error on negative rows")
	}
	if _, err := NewRatMatrixFromStrings(1, 1, []string{"not-a-rat"}); err == nil {
		t.Fatalf("expected parse error")
	}
	if _, err := EyeRat(-2); err == nil {
		t.Fatalf("expected error on negative EyeRat")
	}
	if _, err := A.At(2, 0); err == nil {
		t.Fatalf("expected OOB error on At")
	}
	if err := A.Set(0, -1, num.NewRat(0, 1)); err == nil {
		t.Fatalf("expected OOB error on Set")
	}
	if _, err := A.Add(rect); err == nil {
		t.Fatalf("expected dim mismatch on Add")
	}
	if _, err := A.Sub(rect); err == nil {
		t.Fatalf("expected dim mismatch on Sub")
	}
	if _, err := rect.Mul(A); err == nil {
		t.Fatalf("expected dim mismatch on Mul")
	}
	if _, err := A.MulVec([]*num.Rat{num.NewRat(1, 1)}); err == nil {
		t.Fatalf("expected dim mismatch on MulVec")
	}
	if _, err := rect.Trace(); err == nil {
		t.Fatalf("expected non-square error on Trace")
	}
	if _, err := rect.Det(); err == nil {
		t.Fatalf("expected non-square error on Det")
	}
	if _, _, _, _, err := rect.LU(); err == nil {
		t.Fatalf("expected non-square error on LU")
	}
	if _, err := rect.Inv(); err == nil {
		t.Fatalf("expected non-square error on Inv")
	}
	if _, err := rect.Solve([]*num.Rat{num.NewRat(1, 1), num.NewRat(2, 1)}); err == nil {
		t.Fatalf("expected non-square error on Solve")
	}
	if _, err := rect.CharPoly(); err == nil {
		t.Fatalf("expected non-square error on CharPoly")
	}
	if _, err := rect.CharPolyWitness(nil); err == nil {
		t.Fatalf("expected non-square error on CharPolyWitness")
	}
	var nilM *RatMatrix
	if _, err := nilM.Det(); err == nil {
		t.Fatalf("expected nil matrix error")
	}
}

func TestHilbertExactDetInvSolveLUAndRREF(t *testing.T) {
	cases := []struct {
		n   int
		det string
	}{
		{4, "1/6048000"},
		{5, "1/266716800000"},
	}

	for _, tc := range cases {
		H := hilbertMatrix(t, tc.n)
		if !H.IsSymmetric() {
			t.Fatalf("H_%d should be symmetric", tc.n)
		}
		rank, err := H.Rank()
		if err != nil || rank != tc.n {
			t.Fatalf("Rank(H_%d) = %d, err = %v", tc.n, rank, err)
		}
		det, err := H.Det()
		if err != nil {
			t.Fatalf("Det(H_%d): %v", tc.n, err)
		}
		wantDet, _ := num.RatFromString(tc.det)
		if !det.Equal(wantDet) {
			t.Fatalf("Det(H_%d) = %s, want %s", tc.n, det, wantDet)
		}

		HInv, err := H.Inv()
		if err != nil {
			t.Fatalf("Inv(H_%d): %v", tc.n, err)
		}
		// Exact Hilbert inverses have all integer entries.
		for i := 0; i < tc.n; i++ {
			for j := 0; j < tc.n; j++ {
				v, _ := HInv.At(i, j)
				if !v.Den().Equal(num.NewInt(1)) {
					t.Fatalf("H_%d^-1[%d,%d] = %s is not integer", tc.n, i, j, v)
				}
			}
		}
		I, _ := EyeRat(tc.n)
		prod1, err := H.Mul(HInv)
		if err != nil || !prod1.Equal(I) {
			t.Fatalf("H_%d * H_%d^-1 != I", tc.n, tc.n)
		}
		prod2, err := HInv.Mul(H)
		if err != nil || !prod2.Equal(I) {
			t.Fatalf("H_%d^-1 * H_%d != I", tc.n, tc.n)
		}

		P, L, U, sign, err := H.LU()
		if err != nil {
			t.Fatalf("LU(H_%d): %v", tc.n, err)
		}
		assertLUValid(t, H, P, L, U, sign)

		R, E, EInv, pivots, err := H.RREF()
		if err != nil {
			t.Fatalf("RREF(H_%d): %v", tc.n, err)
		}
		if !R.Equal(I) {
			t.Fatalf("RREF(H_%d) != I", tc.n)
		}
		assertRREFValid(t, H, R, E, EInv, pivots)

		// Solve H_n * x = b where true x_k = k + 1.
		xTrue := make([]*num.Rat, tc.n)
		for i := 0; i < tc.n; i++ {
			xTrue[i] = num.NewRat(int64(i+1), 1)
		}
		b, err := H.MulVec(xTrue)
		if err != nil {
			t.Fatalf("MulVec: %v", err)
		}
		xSol, err := H.Solve(b)
		if err != nil {
			t.Fatalf("Solve(H_%d): %v", tc.n, err)
		}
		for i := range xTrue {
			if !xSol[i].Equal(xTrue[i]) {
				t.Fatalf("H_%d Solve x[%d] = %s, want %s", tc.n, i, xSol[i], xTrue[i])
			}
		}
	}
}

func TestSingularNullspaceSolveAndRREF(t *testing.T) {
	// Rank-2 3x4 matrix.
	A, err := NewRatMatrixFromStrings(3, 4, []string{
		"1", "2", "1", "3",
		"2", "4", "3", "7",
		"3", "6", "4", "10",
	})
	if err != nil {
		t.Fatalf("NewRatMatrixFromStrings: %v", err)
	}
	R, E, EInv, pivots, err := A.RREF()
	if err != nil {
		t.Fatalf("RREF: %v", err)
	}
	assertRREFValid(t, A, R, E, EInv, pivots)
	if len(pivots) != 2 {
		t.Fatalf("expected rank 2, got %d (%v)", len(pivots), pivots)
	}

	N, err := A.Nullspace()
	if err != nil {
		t.Fatalf("Nullspace: %v", err)
	}
	if N.Rows != 4 || N.Cols != 2 {
		t.Fatalf("expected 4x2 nullspace, got %dx%d", N.Rows, N.Cols)
	}
	AN, err := A.Mul(N)
	if err != nil {
		t.Fatalf("A.Mul(N): %v", err)
	}
	zero, _ := NewRatMatrix(3, 2, nil)
	if !AN.Equal(zero) {
		t.Fatalf("A * N != 0")
	}
	nRank, err := N.Rank()
	if err != nil || nRank != 2 {
		t.Fatalf("nullspace columns not independent: rank=%d, err=%v", nRank, err)
	}

	// Singular square matrix.
	S, _ := NewRatMatrixFromStrings(3, 3, []string{
		"1", "2", "3",
		"4", "5", "6",
		"7", "8", "9",
	})
	det, err := S.Det()
	if err != nil || !det.IsZero() {
		t.Fatalf("Det(S) = %s, err = %v; want 0", det, err)
	}
	P, L, U, sign, err := S.LU()
	if err != nil {
		t.Fatalf("LU(S): %v", err)
	}
	assertLUValid(t, S, P, L, U, sign)
	if _, err := S.Inv(); err == nil {
		t.Fatalf("expected singular error on Inv(S)")
	}
	if _, err := S.Solve([]*num.Rat{num.NewRat(1, 1), num.NewRat(2, 1), num.NewRat(3, 1)}); err == nil {
		t.Fatalf("expected singular error on Solve(S)")
	}
	NS, err := S.Nullspace()
	if err != nil || NS.Cols != 1 {
		t.Fatalf("expected 1D nullspace for S, got cols=%d err=%v", NS.Cols, err)
	}
	SNS, _ := S.Mul(NS)
	zero31, _ := NewRatMatrix(3, 1, nil)
	if !SNS.Equal(zero31) {
		t.Fatalf("S * NS != 0")
	}

	// Matrix with zero on leading diagonal requiring row permutation in LU.
	Z, _ := NewRatMatrixFromStrings(3, 3, []string{
		"0", "2", "1",
		"1", "-2", "-3",
		"-1", "1", "2",
	})
	PZ, LZ, UZ, signZ, err := Z.LU()
	if err != nil {
		t.Fatalf("LU(Z): %v", err)
	}
	assertLUValid(t, Z, PZ, LZ, UZ, signZ)
	detZ, _ := Z.Det()
	if !detZ.Equal(num.NewRat(1, 1)) {
		t.Fatalf("Det(Z) = %s, want 1", detZ)
	}
	cpZ, err := Z.CharPoly()
	if err != nil || !cpZ[0].Equal(detZ.Neg()) {
		t.Fatalf("expected CharPoly c_0 = -det(Z) = %s, got %v (err=%v)", detZ.Neg(), cpZ, err)
	}
}

func TestCharPolyAndWitness(t *testing.T) {
	// Helper: check Cayley-Hamilton p(A) == 0.
	checkCayleyHamilton := func(A *RatMatrix, coeffs []*num.Rat) {
		n := A.Rows
		acc, _ := NewRatMatrix(n, n, nil)
		pow, _ := EyeRat(n)
		for k := 0; k < len(coeffs); k++ {
			term := pow.Scale(coeffs[k])
			acc, _ = acc.Add(term)
			if k+1 < len(coeffs) {
				pow, _ = pow.Mul(A)
			}
		}
		zero, _ := NewRatMatrix(n, n, nil)
		if !acc.Equal(zero) {
			t.Fatalf("Cayley-Hamilton failed: p(A) != 0")
		}
	}

	assertCoeffs := func(name string, got []*num.Rat, want []string) {
		if len(got) != len(want) {
			t.Fatalf("%s: got %d coeffs, want %d", name, len(got), len(want))
		}
		for i, ws := range want {
			w, _ := num.RatFromString(ws)
			if !got[i].Equal(w) {
				t.Fatalf("%s: coeff[%d] = %s, want %s", name, i, got[i], w)
			}
		}
	}

	// 1. Diagonal diag(1, 2, 3): (λ-1)(λ-2)(λ-3) = -6 + 11λ - 6λ^2 + λ^3.
	D, _ := NewRatMatrixFromStrings(3, 3, []string{
		"1", "0", "0",
		"0", "2", "0",
		"0", "0", "3",
	})
	cpD, err := D.CharPoly()
	if err != nil {
		t.Fatalf("CharPoly(D): %v", err)
	}
	assertCoeffs("diag(1,2,3)", cpD, []string{"-6", "11", "-6", "1"})
	checkCayleyHamilton(D, cpD)

	// 2. Companion matrix for p(λ) = λ^4 + 2λ^3 - 3λ^2 + 5λ - 7.
	Comp, _ := NewRatMatrixFromStrings(4, 4, []string{
		"0", "0", "0", "7",
		"1", "0", "0", "-5",
		"0", "1", "0", "3",
		"0", "0", "1", "-2",
	})
	cpComp, err := Comp.CharPoly()
	if err != nil {
		t.Fatalf("CharPoly(Comp): %v", err)
	}
	assertCoeffs("companion", cpComp, []string{"-7", "5", "-3", "2", "1"})
	checkCayleyHamilton(Comp, cpComp)

	// 3. Repeated eigenvalues (Jordan block for λ=3): (λ-3)^3 = -27 + 27λ - 9λ^2 + λ^3.
	J, _ := NewRatMatrixFromStrings(3, 3, []string{
		"3", "1", "0",
		"0", "3", "1",
		"0", "0", "3",
	})
	cpJ, err := J.CharPoly()
	if err != nil {
		t.Fatalf("CharPoly(J): %v", err)
	}
	assertCoeffs("jordan3", cpJ, []string{"-27", "27", "-9", "1"})
	checkCayleyHamilton(J, cpJ)

	// 4. General 3x3 matrix with rational entries.
	M, _ := NewRatMatrixFromStrings(3, 3, []string{
		"2", "-1", "1/2",
		"0", "3", "-2",
		"1", "1", "4",
	})
	cpM, err := M.CharPoly()
	if err != nil {
		t.Fatalf("CharPoly(M): %v", err)
	}
	// Trace = 9 => c_2 = -9; det = 2*(12+2) + 1*(0+2) + 0.5*(0-3) = 28+2-1.5 = 57/2 => c_0 = -57/2.
	// Sum of 2x2 principal minors: (6-0) + (8-0.5) + (12+2) = 6 + 7.5 + 14 = 55/2 => c_1 = 55/2.
	assertCoeffs("general3x3", cpM, []string{"-57/2", "55/2", "-9", "1"})
	checkCayleyHamilton(M, cpM)

	// Verify CharPolyWitness including an actual eigenvalue (λ = 3 for J).
	lams := []*num.Int{num.NewInt(0), num.NewInt(1), num.NewInt(3), num.NewInt(-2)}
	wit, err := J.CharPolyWitness(lams)
	if err != nil {
		t.Fatalf("CharPolyWitness(J): %v", err)
	}
	assertCoeffs("witness(J)", wit.Coeffs, []string{"-27", "27", "-9", "1"})
	if len(wit.Points) != 4 {
		t.Fatalf("expected 4 witness points, got %d", len(wit.Points))
	}
	for _, pt := range wit.Points {
		// Rebuild λ*I - J and verify LU witness independently.
		lamRat := pt.Lambda.Rat()
		mat, _ := NewRatMatrix(3, 3, nil)
		for r := 0; r < 3; r++ {
			for c := 0; c < 3; c++ {
				v, _ := J.At(r, c)
				v = v.Neg()
				if r == c {
					v = lamRat.Add(v)
				}
				_ = mat.Set(r, c, v)
			}
		}
		assertLUValid(t, mat, pt.P, pt.L, pt.U, pt.Sign)
		if !pt.Value.Equal(pt.PolyVal) {
			t.Fatalf("lambda=%s: Value=%s != PolyVal=%s", pt.Lambda, pt.Value, pt.PolyVal)
		}
		if pt.Lambda.Equal(num.NewInt(3)) && !pt.Value.IsZero() {
			t.Fatalf("expected det(3I - J) == 0, got %s", pt.Value)
		}
	}

	// Default lambdas witness on M.
	witM, err := M.CharPolyWitness(nil)
	if err != nil {
		t.Fatalf("CharPolyWitness(M, nil): %v", err)
	}
	if len(witM.Points) != 4 {
		t.Fatalf("expected 4 default witness points, got %d", len(witM.Points))
	}

	// Reject duplicate or wrong-length lambdas.
	if _, err := J.CharPolyWitness([]*num.Int{num.NewInt(1), num.NewInt(1), num.NewInt(2), num.NewInt(3)}); err == nil {
		t.Fatalf("expected error for duplicate lambdas")
	}
	if _, err := J.CharPolyWitness([]*num.Int{num.NewInt(1), num.NewInt(2)}); err == nil {
		t.Fatalf("expected error for wrong lambda count")
	}

	// 0x0 and 1x1 edge cases.
	Z0, _ := NewRatMatrix(0, 0, nil)
	cp0, err := Z0.CharPoly()
	if err != nil {
		t.Fatalf("CharPoly(0x0): %v", err)
	}
	assertCoeffs("0x0", cp0, []string{"1"})

	Z1, _ := NewRatMatrixFromStrings(1, 1, []string{"5/3"})
	cp1, err := Z1.CharPoly()
	if err != nil {
		t.Fatalf("CharPoly(1x1): %v", err)
	}
	assertCoeffs("1x1", cp1, []string{"-5/3", "1"})
}

func TestKrawczykWellConditionedAndInterval(t *testing.T) {
	// 1. Exact point system: A*x = b with exact solution x = [1, 2, -3].
	AExact, _ := NewRatMatrixFromStrings(3, 3, []string{
		"4", "-1", "0",
		"-1", "4", "-1",
		"0", "-1", "4",
	})
	xTrue := []*num.Rat{num.NewRat(1, 1), num.NewRat(2, 1), num.NewRat(-3, 1)}
	bExact, _ := AExact.MulVec(xTrue)
	AIV, err := NewIVMatrixFromRat(AExact, 256)
	if err != nil {
		t.Fatalf("NewIVMatrixFromRat: %v", err)
	}
	bIV := make([]*num.Interval, 3)
	for i, r := range bExact {
		bIV[i] = num.NewIntervalFromRat(r, 256)
	}
	res, err := KrawczykSolve(AIV, bIV, 0) // default should be >= 256
	if err != nil {
		t.Fatalf("KrawczykSolve: %v", err)
	}
	if res.Prec < DefaultKrawczykPrec {
		t.Fatalf("expected Prec >= %d, got %d", DefaultKrawczykPrec, res.Prec)
	}
	assertStrictKrawczyk(t, res)
	for i, xt := range xTrue {
		if !res.Box[i].ContainsRat(xt) {
			t.Fatalf("x*[%d] = %s not in Box[%d] = %s", i, xt, i, res.Box[i])
		}
		if res.Box[i].Width() > 1e-60 {
			t.Fatalf("expected ultra-tight width for exact system, got %g", res.Box[i].Width())
		}
	}

	// 2. Non-trivial interval system: verify every corner matrix/RHS exact solution lies in Box.
	mkIV := func(lo, hi string) *num.Interval {
		lr, _ := num.RatFromString(lo)
		hr, _ := num.RatFromString(hi)
		iv, err := num.NewIntervalFromEndpoints(lr.V, hr.V, 256)
		if err != nil {
			t.Fatalf("NewIntervalFromEndpoints(%s, %s): %v", lo, hi, err)
		}
		return iv
	}
	a00 := [2]string{"9.9", "10.1"}
	a01 := [2]string{"0.9", "1.1"}
	a10 := [2]string{"1.9", "2.1"}
	a11 := [2]string{"7.9", "8.1"}
	b0 := [2]string{"10.9", "11.1"}
	b1 := [2]string{"9.9", "10.1"}

	AInt, err := NewIVMatrix(2, 2, []*num.Interval{
		mkIV(a00[0], a00[1]), mkIV(a01[0], a01[1]),
		mkIV(a10[0], a10[1]), mkIV(a11[0], a11[1]),
	}, 256)
	if err != nil {
		t.Fatalf("NewIVMatrix: %v", err)
	}
	bInt := []*num.Interval{mkIV(b0[0], b0[1]), mkIV(b1[0], b1[1])}
	resInt, err := KrawczykSolve(AInt, bInt, 256)
	if err != nil {
		t.Fatalf("KrawczykSolve(interval): %v", err)
	}
	assertStrictKrawczyk(t, resInt)

	// Test all 2^6 = 64 extreme corners of [A] x [b].
	for mask := 0; mask < 64; mask++ {
		pick := func(pair [2]string, bit int) *num.Rat {
			r, _ := num.RatFromString(pair[(mask>>bit)&1])
			return r
		}
		Ac, _ := NewRatMatrix(2, 2, []*num.Rat{
			pick(a00, 0), pick(a01, 1),
			pick(a10, 2), pick(a11, 3),
		})
		bc := []*num.Rat{pick(b0, 4), pick(b1, 5)}
		xc, err := Ac.Solve(bc)
		if err != nil {
			t.Fatalf("corner %d failed exact solve: %v", mask, err)
		}
		for i := 0; i < 2; i++ {
			if !resInt.Box[i].ContainsRat(xc[i]) {
				t.Fatalf("corner %d: x*[%d]=%s not in Box[%d]=%s", mask, i, xc[i], i, resInt.Box[i])
			}
		}
	}

	// 3. Exact zero RHS edge case: x* = [0, 0].
	bZero := []*num.Interval{
		num.NewIntervalFromInt(num.NewInt(0), 256),
		num.NewIntervalFromInt(num.NewInt(0), 256),
		num.NewIntervalFromInt(num.NewInt(0), 256),
	}
	resZero, err := KrawczykSolve(AIV, bZero, 256)
	if err != nil {
		t.Fatalf("KrawczykSolve(zero): %v", err)
	}
	assertStrictKrawczyk(t, resZero)
	for i := 0; i < 3; i++ {
		if !resZero.Box[i].ContainsZero() {
			t.Fatalf("0 not in Box[%d] = %s", i, resZero.Box[i])
		}
	}
}

func TestKrawczykHilbert(t *testing.T) {
	for _, n := range []int{4, 5} {
		H := hilbertMatrix(t, n)
		xTrue := make([]*num.Rat, n)
		for i := 0; i < n; i++ {
			xTrue[i] = num.NewRat(int64(i+1), int64(n))
		}
		bExact, err := H.MulVec(xTrue)
		if err != nil {
			t.Fatalf("H_%d MulVec: %v", n, err)
		}
		HIV, err := NewIVMatrixFromRat(H, 256)
		if err != nil {
			t.Fatalf("NewIVMatrixFromRat(H_%d): %v", n, err)
		}
		bIV := make([]*num.Interval, n)
		for i, r := range bExact {
			bIV[i] = num.NewIntervalFromRat(r, 256)
		}
		res, err := KrawczykSolve(HIV, bIV, 256)
		if err != nil {
			t.Fatalf("KrawczykSolve(H_%d): %v", n, err)
		}
		assertStrictKrawczyk(t, res)
		for i, xt := range xTrue {
			if !res.Box[i].ContainsRat(xt) {
				t.Fatalf("H_%d: x*[%d]=%s not in Box[%d]=%s", n, i, xt, i, res.Box[i])
			}
		}

		// Also verify a small interval perturbation around H_n.
		eps := big.NewRat(1, 1_000_000_000_000)
		HPert := HIV.Clone()
		for i := 0; i < n*n; i++ {
			lo := new(big.Rat).Sub(H.Data[i].V, eps)
			hi := new(big.Rat).Add(H.Data[i].V, eps)
			HPert.Data[i], _ = num.NewIntervalFromEndpoints(lo, hi, 256)
		}
		resPert, err := KrawczykSolve(HPert, bIV, 256)
		if err != nil {
			t.Fatalf("KrawczykSolve(H_%d perturbed): %v", n, err)
		}
		assertStrictKrawczyk(t, resPert)
		for i, xt := range xTrue {
			if !resPert.Box[i].ContainsRat(xt) {
				t.Fatalf("H_%d perturbed: x*[%d]=%s not in Box[%d]=%s", n, i, xt, i, resPert.Box[i])
			}
		}
	}
}

func TestKrawczykRejectsSingularAndInvalid(t *testing.T) {
	// 1. Exact singular matrix [[1, 2], [2, 4]].
	Sing, _ := NewRatMatrixFromStrings(2, 2, []string{"1", "2", "2", "4"})
	SingIV, _ := NewIVMatrixFromRat(Sing, 256)
	b2 := []*num.Interval{
		num.NewIntervalFromInt(num.NewInt(3), 256),
		num.NewIntervalFromInt(num.NewInt(6), 256),
	}
	resSing, err := KrawczykSolve(SingIV, b2, 256)
	if err != nil {
		t.Fatalf("expected nil error on singular matrix, got %v", err)
	}
	if resSing.Unique {
		t.Fatalf("expected Unique=false for exact singular matrix")
	}

	// 2. Nonsingular midpoint, but interval matrix contains singular [[1, 1], [1, 1]].
	r09, _ := num.RatFromString("0.9")
	r12, _ := num.RatFromString("1.2")
	badCell, _ := num.NewIntervalFromEndpoints(r09.V, r12.V, 256)
	one := num.NewIntervalFromInt(num.NewInt(1), 256)
	ContainSing, _ := NewIVMatrix(2, 2, []*num.Interval{one, one, one, badCell}, 256)
	b2b := []*num.Interval{
		num.NewIntervalFromInt(num.NewInt(1), 256),
		num.NewIntervalFromInt(num.NewInt(2), 256),
	}
	resCS, err := KrawczykSolve(ContainSing, b2b, 256)
	if err != nil {
		t.Fatalf("expected nil error on interval containing singular, got %v", err)
	}
	if resCS.Unique {
		t.Fatalf("expected Unique=false for interval matrix containing singular matrix")
	}

	// 2b. Exact singular rational matrix [[1, 1/3], [3, 1]] whose 256-bit midpoint
	// rounds 1/3 so mid(A) can appear barely invertible. Krawczyk MUST still reject it!
	SingThird, _ := NewRatMatrixFromStrings(2, 2, []string{"1", "1/3", "3", "1"})
	SingThirdIV, _ := NewIVMatrixFromRat(SingThird, 256)
	resST, err := KrawczykSolve(SingThirdIV, b2b, 256)
	if err != nil {
		t.Fatalf("expected nil error on [[1, 1/3], [3, 1]], got %v", err)
	}
	if resST.Unique {
		t.Fatalf("expected Unique=false for rounded-singular [[1, 1/3], [3, 1]]")
	}

	// 3. Invalid inputs return descriptive errors.
	rectIV, _ := NewIVMatrix(2, 3, nil, 256)
	if _, err := KrawczykSolve(rectIV, b2, 256); err == nil {
		t.Fatalf("expected error on non-square IVMatrix")
	}
	if _, err := KrawczykSolve(SingIV, b2[:1], 256); err == nil {
		t.Fatalf("expected error on RHS dim mismatch")
	}
	var nilIV *IVMatrix
	if _, err := KrawczykSolve(nilIV, b2, 256); err == nil {
		t.Fatalf("expected error on nil IVMatrix")
	}
	infIV, _ := num.NewInterval(big.NewFloat(0), new(big.Float).SetInf(false), 256)
	if _, err := KrawczykSolve(SingIV, []*num.Interval{one, infIV}, 256); err == nil {
		t.Fatalf("expected error on non-finite interval")
	}
}
