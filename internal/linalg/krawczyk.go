package linalg

import (
	"errors"
	"fmt"
	"math/big"

	"noether/internal/num"
)

// DefaultKrawczykPrec is the minimum and default bit precision for certified
// Krawczyk interval linear solves.
const DefaultKrawczykPrec uint = 256

var (
	errNonFiniteInterval = errors.New("linalg: interval must be finite")
	errNilInterval       = errors.New("linalg: nil interval")
)

// KrawczykResult holds the output of a certified interval linear solve.
// Unique is true if and only if Box is finite and K(Box) is strictly contained
// in the interior of Box (componentwise Box[i].Lo < KBox[i].Lo && KBox[i].Hi < Box[i].Hi),
// proving every A in [A] is nonsingular and there exists a unique solution x* in KBox.
type KrawczykResult struct {
	Box    []*num.Interval
	KBox   []*num.Interval
	R      *IVMatrix
	XMid   []*num.Interval
	Unique bool
	Iters  int
	Prec   uint
}

func normKrawczykPrec(prec uint) uint {
	if prec < DefaultKrawczykPrec {
		return DefaultKrawczykPrec
	}
	return prec
}

func pointInterval(x *big.Float, prec uint) (*num.Interval, error) {
	if x == nil || x.IsInf() {
		return nil, errNonFiniteInterval
	}
	return num.NewInterval(x, x, prec)
}

func newIVZero(prec uint) *num.Interval {
	return num.NewIntervalFromInt(num.NewInt(0), prec)
}

func newIVOne(prec uint) *num.Interval {
	return num.NewIntervalFromInt(num.NewInt(1), prec)
}

func (m *IVMatrix) validate() error {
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

// NewIVMatrix constructs an outward-rounded row-major interval matrix of shape rows x cols.
// A nil data slice initializes an all-zero interval matrix. All entries are cloned and
// outward-rounded to max(prec, num.MinPrec) (or num.DefaultPrec if prec == 0).
func NewIVMatrix(rows, cols int, data []*num.Interval, prec uint) (*IVMatrix, error) {
	if rows < 0 || cols < 0 {
		return nil, fmt.Errorf("%w: %dx%d", errInvalidDim, rows, cols)
	}
	if prec == 0 {
		prec = num.DefaultPrec
	} else if prec < num.MinPrec {
		prec = num.MinPrec
	}
	n := rows * cols
	buf := make([]*num.Interval, n)
	if data == nil {
		for i := range buf {
			buf[i] = newIVZero(prec)
		}
		return &IVMatrix{Rows: rows, Cols: cols, Data: buf, Prec: prec}, nil
	}
	if len(data) != n {
		return nil, fmt.Errorf("%w: expected %d elements for %dx%d matrix, got %d", errInvalidDim, n, rows, cols, len(data))
	}
	for i, iv := range data {
		if iv == nil {
			return nil, fmt.Errorf("%w: element %d", errNilInterval, i)
		}
		buf[i] = iv.RoundTo(prec)
	}
	return &IVMatrix{Rows: rows, Cols: cols, Data: buf, Prec: prec}, nil
}

// NewIVMatrixFromRat converts an exact rational matrix to an outward-rounded interval matrix.
func NewIVMatrixFromRat(m *RatMatrix, prec uint) (*IVMatrix, error) {
	if err := m.validate(); err != nil {
		return nil, err
	}
	if prec == 0 {
		prec = num.DefaultPrec
	} else if prec < num.MinPrec {
		prec = num.MinPrec
	}
	data := make([]*num.Interval, len(m.Data))
	for i, r := range m.Data {
		data[i] = num.NewIntervalFromRat(cloneRat(r), prec)
	}
	return &IVMatrix{Rows: m.Rows, Cols: m.Cols, Data: data, Prec: prec}, nil
}

// EyeIV constructs the n x n interval identity matrix at precision prec.
func EyeIV(n int, prec uint) (*IVMatrix, error) {
	if n < 0 {
		return nil, fmt.Errorf("%w: identity size %d", errInvalidDim, n)
	}
	if prec == 0 {
		prec = num.DefaultPrec
	} else if prec < num.MinPrec {
		prec = num.MinPrec
	}
	data := make([]*num.Interval, n*n)
	for i := range data {
		data[i] = newIVZero(prec)
	}
	for i := 0; i < n; i++ {
		data[i*n+i] = newIVOne(prec)
	}
	return &IVMatrix{Rows: n, Cols: n, Data: data, Prec: prec}, nil
}

// At returns a defensive copy of interval element (r, c).
func (m *IVMatrix) At(r, c int) (*num.Interval, error) {
	if err := m.validate(); err != nil {
		return nil, err
	}
	if r < 0 || r >= m.Rows || c < 0 || c >= m.Cols {
		return nil, fmt.Errorf("%w: (%d, %d) in %dx%d matrix", errIndexOut, r, c, m.Rows, m.Cols)
	}
	iv := m.Data[r*m.Cols+c]
	if iv == nil {
		return newIVZero(m.Prec), nil
	}
	return iv.Clone(), nil
}

// Set assigns a defensive copy of v to element (r, c).
func (m *IVMatrix) Set(r, c int, v *num.Interval) error {
	if err := m.validate(); err != nil {
		return err
	}
	if r < 0 || r >= m.Rows || c < 0 || c >= m.Cols {
		return fmt.Errorf("%w: (%d, %d) in %dx%d matrix", errIndexOut, r, c, m.Rows, m.Cols)
	}
	if v == nil {
		return errNilInterval
	}
	m.Data[r*m.Cols+c] = v.Clone()
	return nil
}

// Clone returns a deep copy of m.
func (m *IVMatrix) Clone() *IVMatrix {
	if m == nil {
		return nil
	}
	data := make([]*num.Interval, len(m.Data))
	for i, iv := range m.Data {
		if iv != nil {
			data[i] = iv.Clone()
		}
	}
	return &IVMatrix{Rows: m.Rows, Cols: m.Cols, Data: data, Prec: m.Prec}
}

// Mul returns the outward-rounded interval matrix product m * b.
func (m *IVMatrix) Mul(b *IVMatrix) (*IVMatrix, error) {
	if err := m.validate(); err != nil {
		return nil, err
	}
	if err := b.validate(); err != nil {
		return nil, err
	}
	if m.Cols != b.Rows {
		return nil, fmt.Errorf("%w: cannot multiply %dx%d and %dx%d", errDimMismatch, m.Rows, m.Cols, b.Rows, b.Cols)
	}
	p := m.Prec
	if b.Prec > p {
		p = b.Prec
	}
	if p == 0 {
		p = num.DefaultPrec
	}
	out := make([]*num.Interval, m.Rows*b.Cols)
	for i := 0; i < m.Rows; i++ {
		for j := 0; j < b.Cols; j++ {
			sum := newIVZero(p)
			for k := 0; k < m.Cols; k++ {
				a := m.Data[i*m.Cols+k]
				c := b.Data[k*b.Cols+j]
				if a == nil || c == nil {
					return nil, errNilInterval
				}
				sum = sum.Add(a.Mul(c))
			}
			out[i*b.Cols+j] = sum
		}
	}
	return &IVMatrix{Rows: m.Rows, Cols: b.Cols, Data: out, Prec: p}, nil
}

// MulVec returns the outward-rounded interval matrix-vector product m * v.
func (m *IVMatrix) MulVec(v []*num.Interval) ([]*num.Interval, error) {
	if err := m.validate(); err != nil {
		return nil, err
	}
	if len(v) != m.Cols {
		return nil, fmt.Errorf("%w: cannot multiply %dx%d matrix by vector of length %d", errDimMismatch, m.Rows, m.Cols, len(v))
	}
	p := m.Prec
	for _, iv := range v {
		if iv != nil && iv.Prec > p {
			p = iv.Prec
		}
	}
	if p == 0 {
		p = num.DefaultPrec
	}
	out := make([]*num.Interval, m.Rows)
	for i := 0; i < m.Rows; i++ {
		sum := newIVZero(p)
		for k := 0; k < m.Cols; k++ {
			a := m.Data[i*m.Cols+k]
			b := v[k]
			if a == nil || b == nil {
				return nil, errNilInterval
			}
			sum = sum.Add(a.Mul(b))
		}
		out[i] = sum
	}
	return out, nil
}

// invBigFloat computes an approximate inverse of an n x n row-major *big.Float
// matrix using partial-pivoting Gaussian elimination at precision prec.
// Returns (inv, true) on success, or (nil, false) if a zero pivot or non-finite value is encountered.
func invBigFloat(a []*big.Float, n int, prec uint) ([]*big.Float, bool) {
	aug := make([]*big.Float, n*2*n)
	for i := 0; i < n; i++ {
		for j := 0; j < n; j++ {
			v := a[i*n+j]
			if v == nil || v.IsInf() {
				return nil, false
			}
			aug[i*2*n+j] = new(big.Float).SetPrec(prec).Set(v)
		}
		for j := 0; j < n; j++ {
			val := float64(0)
			if i == j {
				val = 1
			}
			aug[i*2*n+n+j] = new(big.Float).SetPrec(prec).SetFloat64(val)
		}
	}

	absTmp := new(big.Float).SetPrec(prec)
	bestAbs := new(big.Float).SetPrec(prec)
	prod := new(big.Float).SetPrec(prec)

	for col := 0; col < n; col++ {
		best := col
		bestAbs.Abs(aug[col*2*n+col])
		for r := col + 1; r < n; r++ {
			absTmp.Abs(aug[r*2*n+col])
			if absTmp.Cmp(bestAbs) > 0 {
				best = r
				bestAbs.Set(absTmp)
			}
		}
		if bestAbs.Sign() == 0 || bestAbs.IsInf() {
			return nil, false
		}
		if best != col {
			for j := 0; j < 2*n; j++ {
				aug[col*2*n+j], aug[best*2*n+j] = aug[best*2*n+j], aug[col*2*n+j]
			}
		}
		piv := new(big.Float).SetPrec(prec).Set(aug[col*2*n+col])
		for j := col; j < 2*n; j++ {
			aug[col*2*n+j].Quo(aug[col*2*n+j], piv)
			if aug[col*2*n+j].IsInf() {
				return nil, false
			}
		}
		for r := 0; r < n; r++ {
			if r == col {
				continue
			}
			factor := new(big.Float).SetPrec(prec).Set(aug[r*2*n+col])
			if factor.Sign() == 0 {
				continue
			}
			for j := col; j < 2*n; j++ {
				prod.Mul(factor, aug[col*2*n+j])
				aug[r*2*n+j].Sub(aug[r*2*n+j], prod)
				if aug[r*2*n+j].IsInf() {
					return nil, false
				}
			}
		}
	}

	inv := make([]*big.Float, n*n)
	for i := 0; i < n; i++ {
		for j := 0; j < n; j++ {
			v := aug[i*2*n+n+j]
			if v.IsInf() {
				return nil, false
			}
			inv[i*n+j] = v
		}
	}
	return inv, true
}

func strictSubsetBox(k, x []*num.Interval) bool {
	if len(k) == 0 || len(k) != len(x) {
		return false
	}
	for i := range k {
		if k[i] == nil || x[i] == nil || !k[i].IsFinite() || !x[i].IsFinite() {
			return false
		}
		if !k[i].IsStrictSubset(x[i]) {
			return false
		}
	}
	return true
}

func allFiniteBox(x []*num.Interval) bool {
	for _, iv := range x {
		if iv == nil || !iv.IsFinite() {
			return false
		}
	}
	return true
}

func allFiniteIVMat(m *IVMatrix) bool {
	if m == nil {
		return false
	}
	for _, iv := range m.Data {
		if iv == nil || !iv.IsFinite() {
			return false
		}
	}
	return true
}

func cloneBox(x []*num.Interval) []*num.Interval {
	out := make([]*num.Interval, len(x))
	for i, iv := range x {
		if iv != nil {
			out[i] = iv.Clone()
		}
	}
	return out
}

func inflateBox(x []*num.Interval, factor float64, minEta []*big.Float, prec uint) []*num.Interval {
	fac := new(big.Float).SetPrec(prec).SetMode(big.ToPositiveInf).SetFloat64(factor)
	out := make([]*num.Interval, len(x))
	for i, iv := range x {
		w := iv.WidthBig()
		pad := new(big.Float).SetPrec(prec).SetMode(big.ToPositiveInf).Mul(w, fac)
		pad.Add(pad, minEta[i])
		lo := new(big.Float).SetPrec(prec).SetMode(big.ToNegativeInf).Sub(iv.Lo, pad)
		hi := new(big.Float).SetPrec(prec).SetMode(big.ToPositiveInf).Add(iv.Hi, pad)
		out[i] = &num.Interval{Lo: lo, Hi: hi, Prec: prec}
	}
	return out
}

func boxWidthSum(x []*num.Interval, prec uint) *big.Float {
	sum := new(big.Float).SetPrec(prec).SetMode(big.ToPositiveInf).SetFloat64(0)
	for _, iv := range x {
		sum.Add(sum, iv.WidthBig())
	}
	return sum
}

// KrawczykSolve computes a certified enclosure of the solution to the interval
// linear system A * x = b using the Krawczyk fixed-point operator:
//
//	K(X) = x̃ - R*(A*x̃ - b) + (I - R*A)*(X - x̃)
//
// where R ≈ mid(A)^-1 and x̃ ≈ R*mid(b) are computed at bit precision
// max(prec, DefaultKrawczykPrec) (default >= 256). All interval arithmetic is
// outward-rounded. After strict inclusion K(X) ⊆_strict X is verified, the
// enclosure is refined using iterative Krawczyk + interval Gauss-Seidel
// tightening while preserving strict self-verification.
//
// Unique is true if and only if K(Box) is strictly contained in the interior of
// a finite Box. Invalid dimensions or non-finite inputs return an error; singular
// or unverified interval systems return Unique=false with nil error.
func KrawczykSolve(A *IVMatrix, b []*num.Interval, prec uint) (*KrawczykResult, error) {
	if err := A.validate(); err != nil {
		return nil, err
	}
	if A.Rows == 0 {
		return nil, fmt.Errorf("%w: empty matrix", errInvalidDim)
	}
	if A.Rows != A.Cols {
		return nil, fmt.Errorf("%w: KrawczykSolve requires square matrix, got %dx%d", errNotSquare, A.Rows, A.Cols)
	}
	n := A.Rows
	if len(b) != n {
		return nil, fmt.Errorf("%w: RHS length %d does not match %dx%d matrix", errDimMismatch, len(b), n, n)
	}

	p := normKrawczykPrec(prec)

	// Outward-round inputs A and b to working precision p and validate finiteness.
	aData := make([]*num.Interval, n*n)
	for i, iv := range A.Data {
		if iv == nil {
			return nil, fmt.Errorf("%w: A[%d]", errNilInterval, i)
		}
		if !iv.IsFinite() {
			return nil, fmt.Errorf("%w: A[%d] = %s", errNonFiniteInterval, i, iv.String())
		}
		aData[i] = iv.RoundTo(p)
	}
	aWork := &IVMatrix{Rows: n, Cols: n, Data: aData, Prec: p}

	bWork := make([]*num.Interval, n)
	for i, iv := range b {
		if iv == nil {
			return nil, fmt.Errorf("%w: b[%d]", errNilInterval, i)
		}
		if !iv.IsFinite() {
			return nil, fmt.Errorf("%w: b[%d] = %s", errNonFiniteInterval, i, iv.String())
		}
		bWork[i] = iv.RoundTo(p)
	}

	// Build midpoint matrix mid(A) and midpoint vector mid(b).
	midA := make([]*big.Float, n*n)
	for i, iv := range aWork.Data {
		midA[i] = new(big.Float).SetPrec(p).Set(iv.Midpoint())
	}
	midB := make([]*big.Float, n)
	for i, iv := range bWork {
		midB[i] = new(big.Float).SetPrec(p).Set(iv.Midpoint())
	}

	// Preconditioner R ≈ mid(A)^-1.
	rFloats, ok := invBigFloat(midA, n, p)
	if !ok {
		return &KrawczykResult{Unique: false, Prec: p}, nil
	}

	// Approximate solution x̃ ≈ R * mid(b).
	xMidFloats := make([]*big.Float, n)
	prodTmp := new(big.Float).SetPrec(p)
	for i := 0; i < n; i++ {
		sum := new(big.Float).SetPrec(p).SetFloat64(0)
		for j := 0; j < n; j++ {
			prodTmp.Mul(rFloats[i*n+j], midB[j])
			sum.Add(sum, prodTmp)
		}
		if sum.IsInf() {
			return &KrawczykResult{Unique: false, Prec: p}, nil
		}
		xMidFloats[i] = sum
	}

	// Convert point approximations R and x̃ into exact point intervals at precision p.
	rData := make([]*num.Interval, n*n)
	for i, f := range rFloats {
		iv, err := pointInterval(f, p)
		if err != nil {
			return &KrawczykResult{Unique: false, Prec: p}, nil
		}
		rData[i] = iv
	}
	R := &IVMatrix{Rows: n, Cols: n, Data: rData, Prec: p}

	xMid := make([]*num.Interval, n)
	for i, f := range xMidFloats {
		iv, err := pointInterval(f, p)
		if err != nil {
			return &KrawczykResult{Unique: false, Prec: p}, nil
		}
		xMid[i] = iv
	}

	// Precompute certified outward-rounded quantities:
	//   axmb = A*x̃ - b
	//   y    = x̃ - R*(A*x̃ - b)
	//   M    = R*A
	//   g    = R*b
	//   C    = I - R*A
	ax, err := aWork.MulVec(xMid)
	if err != nil {
		return nil, err
	}
	axmb := make([]*num.Interval, n)
	for i := 0; i < n; i++ {
		axmb[i] = ax[i].Sub(bWork[i])
	}
	rAxmb, err := R.MulVec(axmb)
	if err != nil {
		return nil, err
	}
	y := make([]*num.Interval, n)
	for i := 0; i < n; i++ {
		y[i] = xMid[i].Sub(rAxmb[i])
	}
	M, err := R.Mul(aWork)
	if err != nil {
		return nil, err
	}
	g, err := R.MulVec(bWork)
	if err != nil {
		return nil, err
	}
	cData := make([]*num.Interval, n*n)
	zeroIV := newIVZero(p)
	oneIV := newIVOne(p)
	for i := 0; i < n; i++ {
		for j := 0; j < n; j++ {
			if i == j {
				cData[i*n+j] = oneIV.Sub(M.Data[i*n+j])
			} else {
				cData[i*n+j] = zeroIV.Sub(M.Data[i*n+j])
			}
		}
	}
	C := &IVMatrix{Rows: n, Cols: n, Data: cData, Prec: p}

	if !allFiniteBox(y) || !allFiniteBox(g) || !allFiniteIVMat(M) || !allFiniteIVMat(C) {
		return &KrawczykResult{R: R, XMid: xMid, Unique: false, Prec: p}, nil
	}

	evalKrawczyk := func(X []*num.Interval) []*num.Interval {
		dx := make([]*num.Interval, n)
		for j := 0; j < n; j++ {
			dx[j] = X[j].Sub(xMid[j])
		}
		K := make([]*num.Interval, n)
		for i := 0; i < n; i++ {
			sum := y[i]
			for j := 0; j < n; j++ {
				sum = sum.Add(C.Data[i*n+j].Mul(dx[j]))
			}
			K[i] = sum
		}
		return K
	}

	gaussSeidelTighten := func(X []*num.Interval) ([]*num.Interval, bool) {
		next := cloneBox(X)
		for i := 0; i < n; i++ {
			diag := M.Data[i*n+i]
			if diag.ContainsZero() {
				continue
			}
			s := g[i]
			for j := 0; j < n; j++ {
				if j == i {
					continue
				}
				s = s.Sub(M.Data[i*n+j].Mul(next[j]))
			}
			cand, divErr := s.Div(diag)
			if divErr != nil {
				continue
			}
			inter, ok := next[i].Intersect(cand)
			if !ok {
				return nil, false
			}
			next[i] = inter
		}
		return next, true
	}

	// Minimum inflation quantum eta_i scaled to the magnitude of x̃_i and y_i,
	// using 2^(-(p-32)) so strict containment clears rounding noise at precision p.
	etaShift := int(p) - 32
	if etaShift < 32 {
		etaShift = 32
	}
	etaRel := new(big.Float).SetPrec(p).SetMode(big.ToPositiveInf).SetMantExp(big.NewFloat(1), -etaShift)
	globalScale := new(big.Float).SetPrec(p).SetMode(big.ToPositiveInf).SetFloat64(0)
	for i := 0; i < n; i++ {
		absX := xMid[i].Abs().Hi
		if absX.Cmp(globalScale) > 0 {
			globalScale.Set(absX)
		}
		absY := y[i].Abs().Hi
		if absY.Cmp(globalScale) > 0 {
			globalScale.Set(absY)
		}
	}
	if globalScale.Sign() == 0 {
		globalScale.SetFloat64(1)
	}
	minEta := make([]*big.Float, n)
	for i := 0; i < n; i++ {
		s := new(big.Float).SetPrec(p).SetMode(big.ToPositiveInf).Set(xMid[i].Abs().Hi)
		if y[i].Abs().Hi.Cmp(s) > 0 {
			s.Set(y[i].Abs().Hi)
		}
		if s.Sign() == 0 {
			s.Set(globalScale)
		}
		minEta[i] = new(big.Float).SetPrec(p).SetMode(big.ToPositiveInf).Mul(s, etaRel)
	}

	// Phase 1: Rump epsilon-inflation until K(X) ⊆_strict X is strictly verified.
	const maxInflate = 40
	X := inflateBox(y, 0.1, minEta, p)
	var K []*num.Interval
	verified := false
	iters := 0
	lastWidth := boxWidthSum(X, p)
	maxWidthCap := new(big.Float).SetPrec(p).SetMode(big.ToPositiveInf).Mul(
		globalScale,
		new(big.Float).SetPrec(p).SetFloat64(1e80),
	)

	for it := 1; it <= maxInflate; it++ {
		iters = it
		if !allFiniteBox(X) {
			break
		}
		K = evalKrawczyk(X)
		if !allFiniteBox(K) {
			break
		}
		if strictSubsetBox(K, X) {
			verified = true
			break
		}
		// Abort early if the box blew up uncontrollably (singular / non-contractive).
		curWidth := boxWidthSum(K, p)
		if curWidth.Cmp(maxWidthCap) > 0 {
			X = K
			break
		}
		// Use Rump's epsilon-inflation from K to align with |I - R*A|.
		factor := 0.1
		if it > 10 {
			factor = 0.25
		}
		if curWidth.Cmp(lastWidth) >= 0 && it > 20 {
			factor = 0.5
		}
		lastWidth = curWidth
		X = inflateBox(K, factor, minEta, p)
	}

	if !verified {
		return &KrawczykResult{
			Box:    X,
			KBox:   K,
			R:      R,
			XMid:   xMid,
			Unique: false,
			Iters:  iters,
			Prec:   p,
		}, nil
	}

	// Phase 2: Iterative Krawczyk + interval Gauss-Seidel tightening while keeping
	// strict self-verification K(bestX) ⊆_strict bestX on the returned Box.
	bestX := X
	bestK := K
	bestW := boxWidthSum(bestX, p)
	const maxTighten = 32
	shrinkThresh := new(big.Float).SetPrec(p).SetFloat64(0.999)

	for t := 0; t < maxTighten; t++ {
		cand := make([]*num.Interval, n)
		empty := false
		for i := 0; i < n; i++ {
			inter, ok := bestX[i].Intersect(bestK[i])
			if !ok {
				empty = true
				break
			}
			cand[i] = inter
		}
		if empty {
			break
		}
		if gsCand, gsOK := gaussSeidelTighten(cand); gsOK {
			cand = gsCand
		}
		if !allFiniteBox(cand) {
			break
		}
		candK := evalKrawczyk(cand)
		if !strictSubsetBox(candK, cand) {
			break
		}
		candW := boxWidthSum(cand, p)
		prevLimit := new(big.Float).SetPrec(p).Mul(bestW, shrinkThresh)
		bestX = cand
		bestK = candK
		iters++
		if candW.Cmp(prevLimit) >= 0 {
			break
		}
		bestW = candW
	}

	// Final invariant guard: never report Unique=true without strict containment.
	unique := strictSubsetBox(bestK, bestX)
	return &KrawczykResult{
		Box:    bestX,
		KBox:   bestK,
		R:      R,
		XMid:   xMid,
		Unique: unique,
		Iters:  iters,
		Prec:   p,
	}, nil
}
