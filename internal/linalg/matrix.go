package linalg

import (
	"errors"
	"fmt"
	"math/big"

	"noether/internal/num"
)

var (
	errNilMatrix    = errors.New("linalg: nil matrix")
	errInvalidDim   = errors.New("linalg: invalid matrix dimensions")
	errDimMismatch  = errors.New("linalg: matrix dimension mismatch")
	errNotSquare    = errors.New("linalg: matrix must be square")
	errSingular     = errors.New("linalg: matrix is singular")
	errIndexOut     = errors.New("linalg: index out of bounds")
	errInvalidInput = errors.New("linalg: invalid input")
)

func cloneRat(r *num.Rat) *num.Rat {
	if r == nil || r.V == nil {
		return num.NewRat(0, 1)
	}
	return num.NewRatFromBig(r.V)
}

func ratComplexity(r *num.Rat) int {
	if r == nil || r.V == nil {
		return 0
	}
	return r.V.Num().BitLen() + r.V.Denom().BitLen()
}

func (m *RatMatrix) validate() error {
	if m == nil {
		return errNilMatrix
	}
	if m.Rows < 0 || m.Cols < 0 {
		return fmt.Errorf("%w: %dx%d", errInvalidDim, m.Rows, m.Cols)
	}
	if len(m.Data) != m.Rows*m.Cols {
		return fmt.Errorf("%w: expected %d elements for %dx%d matrix, got %d", errInvalidDim, m.Rows*m.Cols, m.Rows, m.Cols, len(m.Data))
	}
	return nil
}

// NewRatMatrix constructs an exact rational row-major matrix of shape rows x cols.
// A nil data slice initializes an all-zero matrix; otherwise len(data) must equal rows*cols.
// All entries are defensively copied.
func NewRatMatrix(rows, cols int, data []*num.Rat) (*RatMatrix, error) {
	if rows < 0 || cols < 0 {
		return nil, fmt.Errorf("%w: %dx%d", errInvalidDim, rows, cols)
	}
	n := rows * cols
	buf := make([]*num.Rat, n)
	if data == nil {
		for i := range buf {
			buf[i] = num.NewRat(0, 1)
		}
		return &RatMatrix{Rows: rows, Cols: cols, Data: buf}, nil
	}
	if len(data) != n {
		return nil, fmt.Errorf("%w: expected %d elements for %dx%d matrix, got %d", errInvalidDim, n, rows, cols, len(data))
	}
	for i, v := range data {
		buf[i] = cloneRat(v)
	}
	return &RatMatrix{Rows: rows, Cols: cols, Data: buf}, nil
}

// NewRatMatrixFromStrings constructs an exact rational matrix from row-major string literals
// (integers, fractions "p/q", decimals "0.1", or scientific notation "1.5e-3").
func NewRatMatrixFromStrings(rows, cols int, vals []string) (*RatMatrix, error) {
	if rows < 0 || cols < 0 {
		return nil, fmt.Errorf("%w: %dx%d", errInvalidDim, rows, cols)
	}
	n := rows * cols
	if len(vals) != n {
		return nil, fmt.Errorf("%w: expected %d elements for %dx%d matrix, got %d", errInvalidDim, n, rows, cols, len(vals))
	}
	data := make([]*num.Rat, n)
	for i, s := range vals {
		r, err := num.RatFromString(s)
		if err != nil {
			return nil, fmt.Errorf("linalg: element %d (%q): %w", i, s, err)
		}
		data[i] = r
	}
	return &RatMatrix{Rows: rows, Cols: cols, Data: data}, nil
}

// EyeRat constructs the n x n exact rational identity matrix.
func EyeRat(n int) (*RatMatrix, error) {
	if n < 0 {
		return nil, fmt.Errorf("%w: identity size %d", errInvalidDim, n)
	}
	data := make([]*num.Rat, n*n)
	for i := range data {
		data[i] = num.NewRat(0, 1)
	}
	for i := 0; i < n; i++ {
		data[i*n+i] = num.NewRat(1, 1)
	}
	return &RatMatrix{Rows: n, Cols: n, Data: data}, nil
}

// At returns a defensive copy of element (r, c).
func (m *RatMatrix) At(r, c int) (*num.Rat, error) {
	if err := m.validate(); err != nil {
		return nil, err
	}
	if r < 0 || r >= m.Rows || c < 0 || c >= m.Cols {
		return nil, fmt.Errorf("%w: (%d, %d) in %dx%d matrix", errIndexOut, r, c, m.Rows, m.Cols)
	}
	return cloneRat(m.Data[r*m.Cols+c]), nil
}

// Set assigns a defensive copy of v to element (r, c).
func (m *RatMatrix) Set(r, c int, v *num.Rat) error {
	if err := m.validate(); err != nil {
		return err
	}
	if r < 0 || r >= m.Rows || c < 0 || c >= m.Cols {
		return fmt.Errorf("%w: (%d, %d) in %dx%d matrix", errIndexOut, r, c, m.Rows, m.Cols)
	}
	m.Data[r*m.Cols+c] = cloneRat(v)
	return nil
}

// Clone returns a deep copy of m.
func (m *RatMatrix) Clone() *RatMatrix {
	if m == nil {
		return nil
	}
	data := make([]*num.Rat, len(m.Data))
	for i, v := range m.Data {
		data[i] = cloneRat(v)
	}
	return &RatMatrix{Rows: m.Rows, Cols: m.Cols, Data: data}
}

// Equal reports whether m and b have identical dimensions and exact rational entries.
func (m *RatMatrix) Equal(b *RatMatrix) bool {
	if m == nil || b == nil {
		return m == b
	}
	if m.Rows != b.Rows || m.Cols != b.Cols || len(m.Data) != len(b.Data) {
		return false
	}
	for i := range m.Data {
		if !cloneRat(m.Data[i]).Equal(cloneRat(b.Data[i])) {
			return false
		}
	}
	return true
}

// Add returns m + b.
func (m *RatMatrix) Add(b *RatMatrix) (*RatMatrix, error) {
	if err := m.validate(); err != nil {
		return nil, err
	}
	if err := b.validate(); err != nil {
		return nil, err
	}
	if m.Rows != b.Rows || m.Cols != b.Cols {
		return nil, fmt.Errorf("%w: cannot add %dx%d and %dx%d", errDimMismatch, m.Rows, m.Cols, b.Rows, b.Cols)
	}
	out := make([]*num.Rat, len(m.Data))
	for i := range out {
		out[i] = m.Data[i].Add(b.Data[i])
	}
	return &RatMatrix{Rows: m.Rows, Cols: m.Cols, Data: out}, nil
}

// Sub returns m - b.
func (m *RatMatrix) Sub(b *RatMatrix) (*RatMatrix, error) {
	if err := m.validate(); err != nil {
		return nil, err
	}
	if err := b.validate(); err != nil {
		return nil, err
	}
	if m.Rows != b.Rows || m.Cols != b.Cols {
		return nil, fmt.Errorf("%w: cannot subtract %dx%d and %dx%d", errDimMismatch, m.Rows, m.Cols, b.Rows, b.Cols)
	}
	out := make([]*num.Rat, len(m.Data))
	for i := range out {
		out[i] = m.Data[i].Sub(b.Data[i])
	}
	return &RatMatrix{Rows: m.Rows, Cols: m.Cols, Data: out}, nil
}

// Mul returns the exact matrix product m * b.
func (m *RatMatrix) Mul(b *RatMatrix) (*RatMatrix, error) {
	if err := m.validate(); err != nil {
		return nil, err
	}
	if err := b.validate(); err != nil {
		return nil, err
	}
	if m.Cols != b.Rows {
		return nil, fmt.Errorf("%w: cannot multiply %dx%d and %dx%d", errDimMismatch, m.Rows, m.Cols, b.Rows, b.Cols)
	}
	out := make([]*num.Rat, m.Rows*b.Cols)
	prod := new(big.Rat)
	for i := 0; i < m.Rows; i++ {
		for j := 0; j < b.Cols; j++ {
			sum := new(big.Rat)
			for k := 0; k < m.Cols; k++ {
				a := m.Data[i*m.Cols+k]
				c := b.Data[k*b.Cols+j]
				if a == nil || a.V == nil || c == nil || c.V == nil {
					continue
				}
				if a.V.Sign() == 0 || c.V.Sign() == 0 {
					continue
				}
				prod.Mul(a.V, c.V)
				sum.Add(sum, prod)
			}
			out[i*b.Cols+j] = &num.Rat{V: sum}
		}
	}
	return &RatMatrix{Rows: m.Rows, Cols: b.Cols, Data: out}, nil
}

// MulVec returns the exact matrix-vector product m * v.
func (m *RatMatrix) MulVec(v []*num.Rat) ([]*num.Rat, error) {
	if err := m.validate(); err != nil {
		return nil, err
	}
	if len(v) != m.Cols {
		return nil, fmt.Errorf("%w: cannot multiply %dx%d matrix by vector of length %d", errDimMismatch, m.Rows, m.Cols, len(v))
	}
	out := make([]*num.Rat, m.Rows)
	prod := new(big.Rat)
	for i := 0; i < m.Rows; i++ {
		sum := new(big.Rat)
		for k := 0; k < m.Cols; k++ {
			a := m.Data[i*m.Cols+k]
			b := v[k]
			if a == nil || a.V == nil || b == nil || b.V == nil {
				continue
			}
			if a.V.Sign() == 0 || b.V.Sign() == 0 {
				continue
			}
			prod.Mul(a.V, b.V)
			sum.Add(sum, prod)
		}
		out[i] = &num.Rat{V: sum}
	}
	return out, nil
}

// Scale returns s * m.
func (m *RatMatrix) Scale(s *num.Rat) *RatMatrix {
	if m == nil {
		return nil
	}
	sf := cloneRat(s)
	out := make([]*num.Rat, len(m.Data))
	for i, v := range m.Data {
		out[i] = cloneRat(v).Mul(sf)
	}
	return &RatMatrix{Rows: m.Rows, Cols: m.Cols, Data: out}
}

// Transpose returns m^T.
func (m *RatMatrix) Transpose() *RatMatrix {
	if m == nil {
		return nil
	}
	out := make([]*num.Rat, m.Rows*m.Cols)
	for i := 0; i < m.Rows; i++ {
		for j := 0; j < m.Cols; j++ {
			out[j*m.Rows+i] = cloneRat(m.Data[i*m.Cols+j])
		}
	}
	return &RatMatrix{Rows: m.Cols, Cols: m.Rows, Data: out}
}

// Trace returns the sum of diagonal entries of a square matrix.
func (m *RatMatrix) Trace() (*num.Rat, error) {
	if err := m.validate(); err != nil {
		return nil, err
	}
	if m.Rows != m.Cols {
		return nil, fmt.Errorf("%w: trace requires square matrix, got %dx%d", errNotSquare, m.Rows, m.Cols)
	}
	sum := new(big.Rat)
	for i := 0; i < m.Rows; i++ {
		v := m.Data[i*m.Cols+i]
		if v != nil && v.V != nil {
			sum.Add(sum, v.V)
		}
	}
	return &num.Rat{V: sum}, nil
}

// IsSymmetric reports whether m is valid, square, and satisfies m[i,j] == m[j,i].
func (m *RatMatrix) IsSymmetric() bool {
	if err := m.validate(); err != nil || m.Rows != m.Cols {
		return false
	}
	for i := 0; i < m.Rows; i++ {
		for j := i + 1; j < m.Cols; j++ {
			if !cloneRat(m.Data[i*m.Cols+j]).Equal(cloneRat(m.Data[j*m.Cols+i])) {
				return false
			}
		}
	}
	return true
}

// RREF computes the reduced row echelon form R of m along with invertible
// transformation matrices E and EInv satisfying:
//   - E * m == R
//   - EInv * E == I
// and the sorted slice of pivot column indices.
func (m *RatMatrix) RREF() (R, E, EInv *RatMatrix, pivots []int, err error) {
	if err = m.validate(); err != nil {
		return nil, nil, nil, nil, err
	}
	rows, cols := m.Rows, m.Cols
	R = m.Clone()
	E, err = EyeRat(rows)
	if err != nil {
		return nil, nil, nil, nil, err
	}
	EInv, err = EyeRat(rows)
	if err != nil {
		return nil, nil, nil, nil, err
	}

	swapRows := func(r1, r2 int) {
		if r1 == r2 {
			return
		}
		for j := 0; j < cols; j++ {
			R.Data[r1*cols+j], R.Data[r2*cols+j] = R.Data[r2*cols+j], R.Data[r1*cols+j]
		}
		for j := 0; j < rows; j++ {
			E.Data[r1*rows+j], E.Data[r2*rows+j] = E.Data[r2*rows+j], E.Data[r1*rows+j]
		}
		// Right-multiply EInv by the inverse permutation (swap columns r1, r2).
		for i := 0; i < rows; i++ {
			EInv.Data[i*rows+r1], EInv.Data[i*rows+r2] = EInv.Data[i*rows+r2], EInv.Data[i*rows+r1]
		}
	}

	scaleRow := func(r int, s *big.Rat) {
		invS := new(big.Rat).Inv(s)
		for j := 0; j < cols; j++ {
			R.Data[r*cols+j].V.Mul(R.Data[r*cols+j].V, s)
		}
		for j := 0; j < rows; j++ {
			E.Data[r*rows+j].V.Mul(E.Data[r*rows+j].V, s)
		}
		// Right-multiply EInv by diag(..., 1/s, ...): scale column r by 1/s.
		for i := 0; i < rows; i++ {
			EInv.Data[i*rows+r].V.Mul(EInv.Data[i*rows+r].V, invS)
		}
	}

	addScaledRow := func(dst, src int, factor *big.Rat) {
		if factor.Sign() == 0 {
			return
		}
		tmp := new(big.Rat)
		for j := 0; j < cols; j++ {
			if R.Data[src*cols+j].V.Sign() == 0 {
				continue
			}
			tmp.Mul(factor, R.Data[src*cols+j].V)
			R.Data[dst*cols+j].V.Add(R.Data[dst*cols+j].V, tmp)
		}
		for j := 0; j < rows; j++ {
			if E.Data[src*rows+j].V.Sign() == 0 {
				continue
			}
			tmp.Mul(factor, E.Data[src*rows+j].V)
			E.Data[dst*rows+j].V.Add(E.Data[dst*rows+j].V, tmp)
		}
		// Right-multiply EInv by (I - factor * E_{dst, src}): col(src) -= factor * col(dst).
		for i := 0; i < rows; i++ {
			if EInv.Data[i*rows+dst].V.Sign() == 0 {
				continue
			}
			tmp.Mul(factor, EInv.Data[i*rows+dst].V)
			EInv.Data[i*rows+src].V.Sub(EInv.Data[i*rows+src].V, tmp)
		}
	}

	pivotRow := 0
	for col := 0; col < cols && pivotRow < rows; col++ {
		best := -1
		bestComp := 0
		for r := pivotRow; r < rows; r++ {
			v := R.Data[r*cols+col]
			if v.V.Sign() == 0 {
				continue
			}
			c := ratComplexity(v)
			if best == -1 || c < bestComp {
				best = r
				bestComp = c
			}
		}
		if best == -1 {
			continue
		}
		swapRows(pivotRow, best)
		pivVal := R.Data[pivotRow*cols+col].V
		if pivVal.Num().Cmp(big.NewInt(1)) != 0 || pivVal.Denom().Cmp(big.NewInt(1)) != 0 {
			invPiv := new(big.Rat).Inv(pivVal)
			scaleRow(pivotRow, invPiv)
		}
		for r := 0; r < rows; r++ {
			if r == pivotRow {
				continue
			}
			entry := R.Data[r*cols+col].V
			if entry.Sign() == 0 {
				continue
			}
			negEntry := new(big.Rat).Neg(entry)
			addScaledRow(r, pivotRow, negEntry)
			// Guarantee exact zero in pivot column.
			R.Data[r*cols+col].V.SetInt64(0)
		}
		pivots = append(pivots, col)
		pivotRow++
	}
	return R, E, EInv, pivots, nil
}

// Rank returns the exact rank of m.
func (m *RatMatrix) Rank() (int, error) {
	_, _, _, pivots, err := m.RREF()
	if err != nil {
		return 0, err
	}
	return len(pivots), nil
}

// LU computes a partial-pivoting LU factorization of square matrix m satisfying:
//   - P * m == L * U
//
// where P is a permutation matrix with det(P) == sign (+1 or -1), L is unit
// lower-triangular, and U is upper-triangular. Works for both nonsingular and
// singular square matrices.
func (m *RatMatrix) LU() (P, L, U *RatMatrix, sign int, err error) {
	if err = m.validate(); err != nil {
		return nil, nil, nil, 0, err
	}
	if m.Rows != m.Cols {
		return nil, nil, nil, 0, fmt.Errorf("%w: LU requires square matrix, got %dx%d", errNotSquare, m.Rows, m.Cols)
	}
	n := m.Rows
	P, err = EyeRat(n)
	if err != nil {
		return nil, nil, nil, 0, err
	}
	L, err = EyeRat(n)
	if err != nil {
		return nil, nil, nil, 0, err
	}
	U = m.Clone()
	sign = 1
	tmp := new(big.Rat)

	for k := 0; k < n; k++ {
		best := -1
		bestComp := 0
		for i := k; i < n; i++ {
			v := U.Data[i*n+k]
			if v.V.Sign() == 0 {
				continue
			}
			c := ratComplexity(v)
			if best == -1 || c < bestComp {
				best = i
				bestComp = c
			}
		}
		if best == -1 {
			continue
		}
		if best != k {
			for j := 0; j < n; j++ {
				U.Data[k*n+j], U.Data[best*n+j] = U.Data[best*n+j], U.Data[k*n+j]
				P.Data[k*n+j], P.Data[best*n+j] = P.Data[best*n+j], P.Data[k*n+j]
			}
			for j := 0; j < k; j++ {
				L.Data[k*n+j], L.Data[best*n+j] = L.Data[best*n+j], L.Data[k*n+j]
			}
			sign = -sign
		}
		piv := U.Data[k*n+k].V
		for i := k + 1; i < n; i++ {
			if U.Data[i*n+k].V.Sign() == 0 {
				continue
			}
			factor := new(big.Rat).Quo(U.Data[i*n+k].V, piv)
			L.Data[i*n+k] = &num.Rat{V: factor}
			U.Data[i*n+k].V.SetInt64(0)
			for j := k + 1; j < n; j++ {
				if U.Data[k*n+j].V.Sign() == 0 {
					continue
				}
				tmp.Mul(factor, U.Data[k*n+j].V)
				U.Data[i*n+j].V.Sub(U.Data[i*n+j].V, tmp)
			}
		}
	}
	return P, L, U, sign, nil
}

// Det returns the exact determinant of square matrix m via LU decomposition.
func (m *RatMatrix) Det() (*num.Rat, error) {
	_, _, U, sign, err := m.LU()
	if err != nil {
		return nil, err
	}
	det := big.NewRat(int64(sign), 1)
	for i := 0; i < U.Rows; i++ {
		d := U.Data[i*U.Cols+i].V
		if d.Sign() == 0 {
			return num.NewRat(0, 1), nil
		}
		det.Mul(det, d)
	}
	return &num.Rat{V: det}, nil
}

// Inv returns the exact inverse m^-1 of a nonsingular square matrix.
func (m *RatMatrix) Inv() (*RatMatrix, error) {
	if err := m.validate(); err != nil {
		return nil, err
	}
	if m.Rows != m.Cols {
		return nil, fmt.Errorf("%w: inverse requires square matrix, got %dx%d", errNotSquare, m.Rows, m.Cols)
	}
	_, E, _, pivots, err := m.RREF()
	if err != nil {
		return nil, err
	}
	if len(pivots) != m.Rows {
		return nil, fmt.Errorf("%w: cannot invert %dx%d matrix of rank %d", errSingular, m.Rows, m.Cols, len(pivots))
	}
	return E, nil
}

// Nullspace returns a basis matrix N of shape (m.Cols x nullity) whose columns
// span ker(m), satisfying m * N == 0 with linearly independent columns.
func (m *RatMatrix) Nullspace() (*RatMatrix, error) {
	R, _, _, pivots, err := m.RREF()
	if err != nil {
		return nil, err
	}
	isPivot := make([]bool, m.Cols)
	for _, p := range pivots {
		isPivot[p] = true
	}
	var freeCols []int
	for j := 0; j < m.Cols; j++ {
		if !isPivot[j] {
			freeCols = append(freeCols, j)
		}
	}
	nullity := len(freeCols)
	N, err := NewRatMatrix(m.Cols, nullity, nil)
	if err != nil {
		return nil, err
	}
	for k, fc := range freeCols {
		N.Data[fc*nullity+k] = num.NewRat(1, 1)
		for row, pc := range pivots {
			v := R.Data[row*m.Cols+fc].V
			if v.Sign() != 0 {
				N.Data[pc*nullity+k] = &num.Rat{V: new(big.Rat).Neg(v)}
			}
		}
	}
	return N, nil
}

// Solve solves the exact square nonsingular linear system m * x == b via LU factorization.
func (m *RatMatrix) Solve(b []*num.Rat) ([]*num.Rat, error) {
	if err := m.validate(); err != nil {
		return nil, err
	}
	if m.Rows != m.Cols {
		return nil, fmt.Errorf("%w: solve requires square matrix, got %dx%d", errNotSquare, m.Rows, m.Cols)
	}
	n := m.Rows
	if len(b) != n {
		return nil, fmt.Errorf("%w: RHS length %d does not match %dx%d matrix", errDimMismatch, len(b), n, n)
	}
	P, L, U, _, err := m.LU()
	if err != nil {
		return nil, err
	}
	for i := 0; i < n; i++ {
		if U.Data[i*n+i].V.Sign() == 0 {
			return nil, fmt.Errorf("%w: cannot solve singular %dx%d system", errSingular, n, n)
		}
	}
	pb, err := P.MulVec(b)
	if err != nil {
		return nil, err
	}
	// Forward substitution: L * y = P * b (L has unit diagonal).
	y := make([]*big.Rat, n)
	tmp := new(big.Rat)
	for i := 0; i < n; i++ {
		s := cloneRat(pb[i]).V
		for j := 0; j < i; j++ {
			if L.Data[i*n+j].V.Sign() == 0 {
				continue
			}
			tmp.Mul(L.Data[i*n+j].V, y[j])
			s.Sub(s, tmp)
		}
		y[i] = s
	}
	// Back substitution: U * x = y.
	x := make([]*num.Rat, n)
	for i := n - 1; i >= 0; i-- {
		s := new(big.Rat).Set(y[i])
		for j := i + 1; j < n; j++ {
			if U.Data[i*n+j].V.Sign() == 0 {
				continue
			}
			tmp.Mul(U.Data[i*n+j].V, x[j].V)
			s.Sub(s, tmp)
		}
		s.Quo(s, U.Data[i*n+i].V)
		x[i] = &num.Rat{V: s}
	}
	return x, nil
}

// CharPoly computes the monic characteristic polynomial p(λ) = det(λI - m) using
// the Faddeev-LeVerrier algorithm, returning coefficients [c_0, c_1, ..., c_n]
// such that p(λ) = sum_{k=0}^n c_k λ^k with c_n = 1.
func (m *RatMatrix) CharPoly() ([]*num.Rat, error) {
	if err := m.validate(); err != nil {
		return nil, err
	}
	if m.Rows != m.Cols {
		return nil, fmt.Errorf("%w: charpoly requires square matrix, got %dx%d", errNotSquare, m.Rows, m.Cols)
	}
	n := m.Rows
	coeffs := make([]*num.Rat, n+1)
	coeffs[n] = num.NewRat(1, 1)
	if n == 0 {
		return coeffs, nil
	}
	eye, err := EyeRat(n)
	if err != nil {
		return nil, err
	}
	M, err := NewRatMatrix(n, n, nil)
	if err != nil {
		return nil, err
	}
	for k := 1; k <= n; k++ {
		AM, err := m.Mul(M)
		if err != nil {
			return nil, err
		}
		M, err = AM.Add(eye.Scale(coeffs[n-k+1]))
		if err != nil {
			return nil, err
		}
		AMk, err := m.Mul(M)
		if err != nil {
			return nil, err
		}
		tr, err := AMk.Trace()
		if err != nil {
			return nil, err
		}
		ck := tr.V
		ck.Neg(ck)
		ck.Quo(ck, big.NewRat(int64(k), 1))
		coeffs[n-k] = &num.Rat{V: ck}
	}
	return coeffs, nil
}

// CharPolyPoint stores a single Lagrange interpolation witness point verifying
// det(Lambda*I - A) == PolyVal with explicit LU factorization P*(Lambda*I-A) == L*U.
type CharPolyPoint struct {
	Lambda  *num.Int
	Value   *num.Rat
	P       *RatMatrix
	L       *RatMatrix
	U       *RatMatrix
	Sign    int
	PolyVal *num.Rat
}

// CharPolyWitness holds a characteristic polynomial together with n+1 distinct
// integer evaluation points and LU determinant witnesses for kernel verification.
type CharPolyWitness struct {
	Coeffs []*num.Rat
	Points []*CharPolyPoint
}

// EvalPoly evaluates a polynomial with coefficients [c_0, ..., c_n] at x via Horner's method.
func EvalPoly(coeffs []*num.Rat, x *num.Rat) *num.Rat {
	if len(coeffs) == 0 {
		return num.NewRat(0, 1)
	}
	xv := cloneRat(x).V
	acc := cloneRat(coeffs[len(coeffs)-1]).V
	for i := len(coeffs) - 2; i >= 0; i-- {
		acc.Mul(acc, xv)
		acc.Add(acc, cloneRat(coeffs[i]).V)
	}
	return &num.Rat{V: acc}
}

// CharPolyWitness computes the monic characteristic polynomial of m via Faddeev-LeVerrier
// and evaluates det(λ_i*I - m) at n+1 distinct integer points λ_i with LU witnesses.
// If lambdas is nil, uses consecutive integers 0, 1, ..., n.
func (m *RatMatrix) CharPolyWitness(lambdas []*num.Int) (*CharPolyWitness, error) {
	coeffs, err := m.CharPoly()
	if err != nil {
		return nil, err
	}
	n := m.Rows
	need := n + 1
	pts := lambdas
	if pts == nil {
		pts = make([]*num.Int, need)
		for i := 0; i < need; i++ {
			pts[i] = num.NewInt(int64(i))
		}
	} else {
		if len(pts) != need {
			return nil, fmt.Errorf("%w: charpoly witness requires %d distinct lambdas, got %d", errInvalidInput, need, len(pts))
		}
		seen := make(map[string]struct{}, need)
		for i, lam := range pts {
			if lam == nil {
				return nil, fmt.Errorf("%w: lambda[%d] is nil", errInvalidInput, i)
			}
			key := lam.String()
			if _, dup := seen[key]; dup {
				return nil, fmt.Errorf("%w: duplicate lambda %s", errInvalidInput, key)
			}
			seen[key] = struct{}{}
		}
	}

	witnessPts := make([]*CharPolyPoint, need)
	for i, lam := range pts {
		lamRat := lam.Rat()
		// Build M = λ*I - m.
		mat, err := NewRatMatrix(n, n, nil)
		if err != nil {
			return nil, err
		}
		for r := 0; r < n; r++ {
			for c := 0; c < n; c++ {
				v := cloneRat(m.Data[r*n+c]).Neg()
				if r == c {
					v = lamRat.Add(v)
				}
				mat.Data[r*n+c] = v
			}
		}
		P, L, U, sign, err := mat.LU()
		if err != nil {
			return nil, err
		}
		detVal := big.NewRat(int64(sign), 1)
		for d := 0; d < n; d++ {
			dv := U.Data[d*n+d].V
			if dv.Sign() == 0 {
				detVal.SetInt64(0)
				break
			}
			detVal.Mul(detVal, dv)
		}
		detRat := &num.Rat{V: detVal}
		polyVal := EvalPoly(coeffs, lamRat)
		if !detRat.Equal(polyVal) {
			return nil, fmt.Errorf("linalg: internal charpoly mismatch at lambda=%s: det=%s, poly=%s", lam.String(), detRat.String(), polyVal.String())
		}
		witnessPts[i] = &CharPolyPoint{
			Lambda:  num.NewIntFromBig(lam.ToBigInt()),
			Value:   detRat,
			P:       P,
			L:       L,
			U:       U,
			Sign:    sign,
			PolyVal: polyVal,
		}
	}
	return &CharPolyWitness{
		Coeffs: coeffs,
		Points: witnessPts,
	}, nil
}
