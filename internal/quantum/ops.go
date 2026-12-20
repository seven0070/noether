package quantum

import (
	"fmt"
	"math"

	"noether/internal/diag"
	"noether/internal/num"
)

// Proof/verification status badges matching the Noether lattice:
// UNKNOWN < REFUTED < CHECKED < BOUNDED < CERTIFIED < PROVED.
const (
	StatusProved    = "PROVED"
	StatusCertified = "CERTIFIED"
	StatusChecked   = "CHECKED"
	StatusRefuted   = "REFUTED"
	StatusUnknown   = "UNKNOWN"
)

// DefaultIVPrec is the default bit precision used for interval conversions.
const DefaultIVPrec uint = 256

// DefaultFloatTol is the default tolerance for float64 operator/state checks.
const DefaultFloatTol = 1e-12

// MatRat is an exact complex matrix over Q[i].
type MatRat [][]num.ComplexRat

// MatIV is a certified outward-rounded complex interval matrix.
type MatIV [][]num.ComplexIV

// MatF64 is an IEEE-754 float64 complex matrix (never yields PROVED/CERTIFIED).
type MatF64 [][]num.ComplexFloat

// HeisenbergResult holds the outcome of a Heisenberg-Robertson uncertainty check:
//
//	Var(A) * Var(B) >= (1/4) * |<[A,B]>|^2   for Hermitian A, B and ||psi||^2 == 1.
type HeisenbergResult struct {
	Status        string           // "PROVED" | "CERTIFIED" | "CHECKED" | "REFUTED" | "UNKNOWN"
	Reason        string           // diagnostic explanation when refuted or unknown
	NormSq        float64          // ||psi||^2 (approximate for Rat/IV, direct for F64)
	NormErr       float64          // | ||psi||^2 - 1 |
	VarA          float64          // Var(A)
	VarB          float64          // Var(B)
	LHS           float64          // Var(A) * Var(B)
	RHS           float64          // (1/4) * |<[A,B]>|^2
	CommExpect    num.ComplexFloat // <[A,B]>
	Tight         bool             // true when exact LHS == RHS (Rat) or both point-equal (IV)
	VarARat       *num.Rat
	VarBRat       *num.Rat
	LHSRat        *num.Rat
	RHSRat        *num.Rat
	CommExpectRat *num.ComplexRat
	NormSqRat     *num.Rat
	VarAIV        *num.Interval
	VarBIV        *num.Interval
	LHSIV         *num.Interval
	RHSIV         *num.Interval
	CommExpectIV  *num.ComplexIV
	NormSqIV      *num.Interval
}

// ToResult projects a HeisenbergResult into the common Result struct.
func (h HeisenbergResult) ToResult() Result {
	return Result{
		Status:  h.Status,
		Value:   h.LHS - h.RHS,
		NormErr: h.NormErr,
	}
}

func quantumErr(code, msg string) error {
	return &diag.RuntimeError{
		Diag: diag.Diagnostic{
			Code:     code,
			Severity: "error",
			Message:  msg,
		},
	}
}

// -----------------------------------------------------------------------------
// Local complex helpers (keeps internal/quantum decoupled from concurrent
// Wave 2A work in internal/num/complex.go).
// -----------------------------------------------------------------------------

func ratEnsure(r *num.Rat) *num.Rat {
	if r == nil || r.V == nil {
		return num.NewRat(0, 1)
	}
	return r
}

func cRat(re, im *num.Rat) num.ComplexRat {
	return num.ComplexRat{Re: ratEnsure(re), Im: ratEnsure(im)}
}

func cRatFromInt(re, im int64) num.ComplexRat {
	return num.ComplexRat{Re: num.NewRat(re, 1), Im: num.NewRat(im, 1)}
}

func cRatZero() num.ComplexRat { return cRatFromInt(0, 0) }
func cRatOne() num.ComplexRat  { return cRatFromInt(1, 0) }
func cRatI() num.ComplexRat    { return cRatFromInt(0, 1) }
func cRatNegI() num.ComplexRat { return cRatFromInt(0, -1) }

func cRatAdd(a, b num.ComplexRat) num.ComplexRat {
	return num.ComplexRat{
		Re: ratEnsure(a.Re).Add(ratEnsure(b.Re)),
		Im: ratEnsure(a.Im).Add(ratEnsure(b.Im)),
	}
}

func cRatSub(a, b num.ComplexRat) num.ComplexRat {
	return num.ComplexRat{
		Re: ratEnsure(a.Re).Sub(ratEnsure(b.Re)),
		Im: ratEnsure(a.Im).Sub(ratEnsure(b.Im)),
	}
}

func cRatMul(a, b num.ComplexRat) num.ComplexRat {
	ar, ai := ratEnsure(a.Re), ratEnsure(a.Im)
	br, bi := ratEnsure(b.Re), ratEnsure(b.Im)
	re := ar.Mul(br).Sub(ai.Mul(bi))
	im := ar.Mul(bi).Add(ai.Mul(br))
	return num.ComplexRat{Re: re, Im: im}
}

func cRatConj(a num.ComplexRat) num.ComplexRat {
	return num.ComplexRat{Re: ratEnsure(a.Re), Im: ratEnsure(a.Im).Neg()}
}

func cRatAbs2(a num.ComplexRat) *num.Rat {
	ar, ai := ratEnsure(a.Re), ratEnsure(a.Im)
	return ar.Mul(ar).Add(ai.Mul(ai))
}

func cRatEqual(a, b num.ComplexRat) bool {
	return ratEnsure(a.Re).Equal(ratEnsure(b.Re)) && ratEnsure(a.Im).Equal(ratEnsure(b.Im))
}

func ratToFloat(r *num.Rat) float64 {
	f, _ := ratEnsure(r).Float64()
	return f
}

func cRatToF64(a num.ComplexRat) num.ComplexFloat {
	return num.ComplexFloat{Re: ratToFloat(a.Re), Im: ratToFloat(a.Im)}
}

func cIVPrec(a num.ComplexIV) uint {
	var p uint = DefaultIVPrec
	if a.Re != nil && a.Re.Prec > p {
		p = a.Re.Prec
	}
	if a.Im != nil && a.Im.Prec > p {
		p = a.Im.Prec
	}
	return p
}

func cIVEnsure(a num.ComplexIV, prec uint) num.ComplexIV {
	re, im := a.Re, a.Im
	if re == nil {
		re = num.NewIntervalFromRat(num.NewRat(0, 1), prec)
	}
	if im == nil {
		im = num.NewIntervalFromRat(num.NewRat(0, 1), prec)
	}
	return num.ComplexIV{Re: re, Im: im}
}

func cIVFromRat(a num.ComplexRat, prec uint) num.ComplexIV {
	if prec == 0 {
		prec = DefaultIVPrec
	}
	return num.ComplexIV{
		Re: num.NewIntervalFromRat(ratEnsure(a.Re), prec),
		Im: num.NewIntervalFromRat(ratEnsure(a.Im), prec),
	}
}

func cIVAdd(a, b num.ComplexIV) num.ComplexIV {
	p := max(cIVPrec(a), cIVPrec(b))
	x, y := cIVEnsure(a, p), cIVEnsure(b, p)
	return num.ComplexIV{Re: x.Re.Add(y.Re), Im: x.Im.Add(y.Im)}
}

func cIVSub(a, b num.ComplexIV) num.ComplexIV {
	p := max(cIVPrec(a), cIVPrec(b))
	x, y := cIVEnsure(a, p), cIVEnsure(b, p)
	return num.ComplexIV{Re: x.Re.Sub(y.Re), Im: x.Im.Sub(y.Im)}
}

func cIVMul(a, b num.ComplexIV) num.ComplexIV {
	p := max(cIVPrec(a), cIVPrec(b))
	x, y := cIVEnsure(a, p), cIVEnsure(b, p)
	re := x.Re.Mul(y.Re).Sub(x.Im.Mul(y.Im))
	im := x.Re.Mul(y.Im).Add(x.Im.Mul(y.Re))
	return num.ComplexIV{Re: re, Im: im}
}

func cIVConj(a num.ComplexIV) num.ComplexIV {
	x := cIVEnsure(a, cIVPrec(a))
	return num.ComplexIV{Re: x.Re.Clone(), Im: x.Im.Neg()}
}

func ivSquare(x *num.Interval) *num.Interval {
	sq, err := x.PowInt(2)
	if err != nil {
		return x.Mul(x)
	}
	return sq
}

func cIVAbs2(a num.ComplexIV) *num.Interval {
	x := cIVEnsure(a, cIVPrec(a))
	return ivSquare(x.Re).Add(ivSquare(x.Im))
}

func triAnd(a, b num.TriBool) num.TriBool {
	if a == num.TriFalse || b == num.TriFalse {
		return num.TriFalse
	}
	if a == num.TriTrue && b == num.TriTrue {
		return num.TriTrue
	}
	return num.TriUnknown
}

func cIVCmpEq(a, b num.ComplexIV) num.TriBool {
	p := max(cIVPrec(a), cIVPrec(b))
	x, y := cIVEnsure(a, p), cIVEnsure(b, p)
	return triAnd(x.Re.CmpEq(y.Re), x.Im.CmpEq(y.Im))
}

func ivMidFloat(x *num.Interval) float64 {
	if x == nil {
		return 0
	}
	f, _ := x.Midpoint().Float64()
	return f
}

func cF64Add(a, b num.ComplexFloat) num.ComplexFloat {
	return num.ComplexFloat{Re: a.Re + b.Re, Im: a.Im + b.Im}
}

func cF64Sub(a, b num.ComplexFloat) num.ComplexFloat {
	return num.ComplexFloat{Re: a.Re - b.Re, Im: a.Im - b.Im}
}

func cF64Mul(a, b num.ComplexFloat) num.ComplexFloat {
	return num.ComplexFloat{
		Re: a.Re*b.Re - a.Im*b.Im,
		Im: a.Re*b.Im + a.Im*b.Re,
	}
}

func cF64Conj(a num.ComplexFloat) num.ComplexFloat {
	return num.ComplexFloat{Re: a.Re, Im: -a.Im}
}

func cF64Abs2(a num.ComplexFloat) float64 {
	return a.Re*a.Re + a.Im*a.Im
}

func cF64Abs(a num.ComplexFloat) float64 {
	return math.Hypot(a.Re, a.Im)
}

func cF64IsFinite(a num.ComplexFloat) bool {
	return !math.IsNaN(a.Re) && !math.IsInf(a.Re, 0) && !math.IsNaN(a.Im) && !math.IsInf(a.Im, 0)
}

// -----------------------------------------------------------------------------
// Standard operators and conversions
// -----------------------------------------------------------------------------

// PauliX returns the exact Pauli-X matrix [[0, 1], [1, 0]] over Q[i].
func PauliX() MatRat {
	return MatRat{
		{cRatZero(), cRatOne()},
		{cRatOne(), cRatZero()},
	}
}

// PauliY returns the exact Pauli-Y matrix [[0, -i], [i, 0]] over Q[i].
func PauliY() MatRat {
	return MatRat{
		{cRatZero(), cRatNegI()},
		{cRatI(), cRatZero()},
	}
}

// PauliZ returns the exact Pauli-Z matrix [[1, 0], [0, -1]] over Q[i].
func PauliZ() MatRat {
	return MatRat{
		{cRatOne(), cRatZero()},
		{cRatZero(), cRatFromInt(-1, 0)},
	}
}

// Identity returns the exact n x n identity matrix over Q[i].
// Returns an empty matrix if n <= 0.
func Identity(n int) MatRat {
	if n <= 0 {
		return MatRat{}
	}
	m := make(MatRat, n)
	for i := range n {
		row := make([]num.ComplexRat, n)
		for j := range n {
			if i == j {
				row[j] = cRatOne()
			} else {
				row[j] = cRatZero()
			}
		}
		m[i] = row
	}
	return m
}

// PauliXF64 returns the float64 Pauli-X matrix.
func PauliXF64() MatF64 {
	return MatF64{
		{{Re: 0, Im: 0}, {Re: 1, Im: 0}},
		{{Re: 1, Im: 0}, {Re: 0, Im: 0}},
	}
}

// PauliYF64 returns the float64 Pauli-Y matrix.
func PauliYF64() MatF64 {
	return MatF64{
		{{Re: 0, Im: 0}, {Re: 0, Im: -1}},
		{{Re: 0, Im: 1}, {Re: 0, Im: 0}},
	}
}

// PauliZF64 returns the float64 Pauli-Z matrix.
func PauliZF64() MatF64 {
	return MatF64{
		{{Re: 1, Im: 0}, {Re: 0, Im: 0}},
		{{Re: 0, Im: 0}, {Re: -1, Im: 0}},
	}
}

// IdentityF64 returns the float64 n x n identity matrix.
func IdentityF64(n int) MatF64 {
	if n <= 0 {
		return MatF64{}
	}
	m := make(MatF64, n)
	for i := range n {
		row := make([]num.ComplexFloat, n)
		row[i] = num.ComplexFloat{Re: 1, Im: 0}
		m[i] = row
	}
	return m
}

// MatRatToIV converts an exact matrix over Q[i] into an outward-rounded ComplexIV matrix.
func MatRatToIV(a MatRat, prec uint) MatIV {
	if prec == 0 {
		prec = DefaultIVPrec
	}
	out := make(MatIV, len(a))
	for i, row := range a {
		orow := make([]num.ComplexIV, len(row))
		for j, v := range row {
			orow[j] = cIVFromRat(v, prec)
		}
		out[i] = orow
	}
	return out
}

// VecRatToIV converts an exact state vector over Q[i] into an outward-rounded ComplexIV vector.
func VecRatToIV(v []num.ComplexRat, prec uint) []num.ComplexIV {
	if prec == 0 {
		prec = DefaultIVPrec
	}
	out := make([]num.ComplexIV, len(v))
	for i, x := range v {
		out[i] = cIVFromRat(x, prec)
	}
	return out
}

// MatRatToF64 converts an exact matrix over Q[i] to float64 (for numerical use only).
func MatRatToF64(a MatRat) MatF64 {
	out := make(MatF64, len(a))
	for i, row := range a {
		orow := make([]num.ComplexFloat, len(row))
		for j, v := range row {
			orow[j] = cRatToF64(v)
		}
		out[i] = orow
	}
	return out
}

// VecRatToF64 converts an exact state vector over Q[i] to float64.
func VecRatToF64(v []num.ComplexRat) []num.ComplexFloat {
	out := make([]num.ComplexFloat, len(v))
	for i, x := range v {
		out[i] = cRatToF64(x)
	}
	return out
}

// -----------------------------------------------------------------------------
// Shape validators
// -----------------------------------------------------------------------------

func shapeRat(a MatRat) (int, int, error) {
	if len(a) == 0 || len(a[0]) == 0 {
		return 0, 0, quantumErr("E_SHAPE_MISMATCH", "matrix must be non-empty")
	}
	cols := len(a[0])
	for i := 1; i < len(a); i++ {
		if len(a[i]) != cols {
			return 0, 0, quantumErr("E_SHAPE_MISMATCH", fmt.Sprintf("ragged matrix: row %d has %d cols, want %d", i, len(a[i]), cols))
		}
	}
	return len(a), cols, nil
}

func squareRat(a MatRat) (int, error) {
	r, c, err := shapeRat(a)
	if err != nil {
		return 0, err
	}
	if r != c {
		return 0, quantumErr("E_SHAPE_MISMATCH", fmt.Sprintf("matrix must be square, got %dx%d", r, c))
	}
	return r, nil
}

func shapeIV(a MatIV) (int, int, uint, error) {
	if len(a) == 0 || len(a[0]) == 0 {
		return 0, 0, DefaultIVPrec, quantumErr("E_SHAPE_MISMATCH", "matrix must be non-empty")
	}
	cols := len(a[0])
	prec := DefaultIVPrec
	for i := range a {
		if len(a[i]) != cols {
			return 0, 0, prec, quantumErr("E_SHAPE_MISMATCH", fmt.Sprintf("ragged matrix: row %d has %d cols, want %d", i, len(a[i]), cols))
		}
		for j := range a[i] {
			if p := cIVPrec(a[i][j]); p > prec {
				prec = p
			}
		}
	}
	return len(a), cols, prec, nil
}

func squareIV(a MatIV) (int, uint, error) {
	r, c, prec, err := shapeIV(a)
	if err != nil {
		return 0, prec, err
	}
	if r != c {
		return 0, prec, quantumErr("E_SHAPE_MISMATCH", fmt.Sprintf("matrix must be square, got %dx%d", r, c))
	}
	return r, prec, nil
}

func shapeF64(a MatF64) (int, int, error) {
	if len(a) == 0 || len(a[0]) == 0 {
		return 0, 0, quantumErr("E_SHAPE_MISMATCH", "matrix must be non-empty")
	}
	cols := len(a[0])
	for i := 1; i < len(a); i++ {
		if len(a[i]) != cols {
			return 0, 0, quantumErr("E_SHAPE_MISMATCH", fmt.Sprintf("ragged matrix: row %d has %d cols, want %d", i, len(a[i]), cols))
		}
	}
	return len(a), cols, nil
}

func squareF64(a MatF64) (int, error) {
	r, c, err := shapeF64(a)
	if err != nil {
		return 0, err
	}
	if r != c {
		return 0, quantumErr("E_SHAPE_MISMATCH", fmt.Sprintf("matrix must be square, got %dx%d", r, c))
	}
	return r, nil
}

func allFiniteF64(a MatF64) bool {
	for _, row := range a {
		for _, v := range row {
			if !cF64IsFinite(v) {
				return false
			}
		}
	}
	return true
}

// -----------------------------------------------------------------------------
// Kronecker product
// -----------------------------------------------------------------------------

// Kron returns the exact Kronecker (tensor) product A ⊗ B over Q[i].
func Kron(a, b MatRat) (MatRat, error) {
	ra, ca, err := shapeRat(a)
	if err != nil {
		return nil, err
	}
	rb, cb, err := shapeRat(b)
	if err != nil {
		return nil, err
	}
	out := make(MatRat, ra*rb)
	for i := range ra * rb {
		out[i] = make([]num.ComplexRat, ca*cb)
	}
	for i := range ra {
		for j := range ca {
			aij := a[i][j]
			for p := range rb {
				for q := range cb {
					out[i*rb+p][j*cb+q] = cRatMul(aij, b[p][q])
				}
			}
		}
	}
	return out, nil
}

// KronIV returns the outward-rounded Kronecker product A ⊗ B over ComplexIV.
func KronIV(a, b MatIV) (MatIV, error) {
	ra, ca, _, err := shapeIV(a)
	if err != nil {
		return nil, err
	}
	rb, cb, _, err := shapeIV(b)
	if err != nil {
		return nil, err
	}
	out := make(MatIV, ra*rb)
	for i := range ra * rb {
		out[i] = make([]num.ComplexIV, ca*cb)
	}
	for i := range ra {
		for j := range ca {
			aij := a[i][j]
			for p := range rb {
				for q := range cb {
					out[i*rb+p][j*cb+q] = cIVMul(aij, b[p][q])
				}
			}
		}
	}
	return out, nil
}

// KronF64 returns the float64 Kronecker product A ⊗ B.
func KronF64(a, b MatF64) (MatF64, error) {
	ra, ca, err := shapeF64(a)
	if err != nil {
		return nil, err
	}
	rb, cb, err := shapeF64(b)
	if err != nil {
		return nil, err
	}
	out := make(MatF64, ra*rb)
	for i := range ra * rb {
		out[i] = make([]num.ComplexFloat, ca*cb)
	}
	for i := range ra {
		for j := range ca {
			aij := a[i][j]
			for p := range rb {
				for q := range cb {
					out[i*rb+p][j*cb+q] = cF64Mul(aij, b[p][q])
				}
			}
		}
	}
	return out, nil
}

// -----------------------------------------------------------------------------
// Exact ComplexRat linear algebra & checks (Status: PROVED | REFUTED)
// -----------------------------------------------------------------------------

// MatMulRat multiplies two exact matrices over Q[i].
func MatMulRat(a, b MatRat) (MatRat, error) {
	ra, ca, err := shapeRat(a)
	if err != nil {
		return nil, err
	}
	rb, cb, err := shapeRat(b)
	if err != nil {
		return nil, err
	}
	if ca != rb {
		return nil, quantumErr("E_SHAPE_MISMATCH", fmt.Sprintf("cannot multiply %dx%d by %dx%d", ra, ca, rb, cb))
	}
	out := make(MatRat, ra)
	for i := range ra {
		row := make([]num.ComplexRat, cb)
		for j := range cb {
			acc := cRatZero()
			for k := range ca {
				acc = cRatAdd(acc, cRatMul(a[i][k], b[k][j]))
			}
			row[j] = acc
		}
		out[i] = row
	}
	return out, nil
}

// MatAddRat adds two exact matrices over Q[i].
func MatAddRat(a, b MatRat) (MatRat, error) {
	ra, ca, err := shapeRat(a)
	if err != nil {
		return nil, err
	}
	rb, cb, err := shapeRat(b)
	if err != nil {
		return nil, err
	}
	if ra != rb || ca != cb {
		return nil, quantumErr("E_SHAPE_MISMATCH", fmt.Sprintf("cannot add %dx%d and %dx%d", ra, ca, rb, cb))
	}
	out := make(MatRat, ra)
	for i := range ra {
		row := make([]num.ComplexRat, ca)
		for j := range ca {
			row[j] = cRatAdd(a[i][j], b[i][j])
		}
		out[i] = row
	}
	return out, nil
}

// MatSubRat subtracts two exact matrices over Q[i].
func MatSubRat(a, b MatRat) (MatRat, error) {
	ra, ca, err := shapeRat(a)
	if err != nil {
		return nil, err
	}
	rb, cb, err := shapeRat(b)
	if err != nil {
		return nil, err
	}
	if ra != rb || ca != cb {
		return nil, quantumErr("E_SHAPE_MISMATCH", fmt.Sprintf("cannot subtract %dx%d and %dx%d", ra, ca, rb, cb))
	}
	out := make(MatRat, ra)
	for i := range ra {
		row := make([]num.ComplexRat, ca)
		for j := range ca {
			row[j] = cRatSub(a[i][j], b[i][j])
		}
		out[i] = row
	}
	return out, nil
}

// ConjTransposeRat returns the Hermitian adjoint A† over Q[i].
func ConjTransposeRat(a MatRat) (MatRat, error) {
	r, c, err := shapeRat(a)
	if err != nil {
		return nil, err
	}
	out := make(MatRat, c)
	for i := range c {
		row := make([]num.ComplexRat, r)
		for j := range r {
			row[j] = cRatConj(a[j][i])
		}
		out[i] = row
	}
	return out, nil
}

// MatEqualRat reports whether two exact matrices over Q[i] are identically equal.
func MatEqualRat(a, b MatRat) (bool, error) {
	ra, ca, err := shapeRat(a)
	if err != nil {
		return false, err
	}
	rb, cb, err := shapeRat(b)
	if err != nil {
		return false, err
	}
	if ra != rb || ca != cb {
		return false, nil
	}
	for i := range ra {
		for j := range ca {
			if !cRatEqual(a[i][j], b[i][j]) {
				return false, nil
			}
		}
	}
	return true, nil
}

func matVecRat(a MatRat, v []num.ComplexRat) []num.ComplexRat {
	n := len(a)
	out := make([]num.ComplexRat, n)
	for i := range n {
		acc := cRatZero()
		for j := range n {
			acc = cRatAdd(acc, cRatMul(a[i][j], v[j]))
		}
		out[i] = acc
	}
	return out
}

func innerRat(bra, ket []num.ComplexRat) num.ComplexRat {
	acc := cRatZero()
	for i := range bra {
		acc = cRatAdd(acc, cRatMul(cRatConj(bra[i]), ket[i]))
	}
	return acc
}

func normSqRat(psi []num.ComplexRat) *num.Rat {
	acc := num.NewRat(0, 1)
	for _, x := range psi {
		acc = acc.Add(cRatAbs2(x))
	}
	return acc
}

// IsHermitianRat checks A† == A exactly over Q[i].
// Status is PROVED when valid, REFUTED when violated.
func IsHermitianRat(a MatRat) (Result, error) {
	n, err := squareRat(a)
	if err != nil {
		return Result{Status: StatusRefuted}, err
	}
	for i := range n {
		for j := i; j < n; j++ {
			if !cRatEqual(a[i][j], cRatConj(a[j][i])) {
				diff := cRatSub(a[i][j], cRatConj(a[j][i]))
				return Result{
					Status: StatusRefuted,
					Value:  math.Sqrt(ratToFloat(cRatAbs2(diff))),
				}, nil
			}
		}
	}
	return Result{Status: StatusProved, Value: 0}, nil
}

// IsUnitaryRat checks U† U == I (and U U† == I) exactly over Q[i].
// Status is PROVED when valid, REFUTED when violated.
func IsUnitaryRat(u MatRat) (Result, error) {
	n, err := squareRat(u)
	if err != nil {
		return Result{Status: StatusRefuted}, err
	}
	uh, err := ConjTransposeRat(u)
	if err != nil {
		return Result{Status: StatusRefuted}, err
	}
	prod, err := MatMulRat(uh, u)
	if err != nil {
		return Result{Status: StatusRefuted}, err
	}
	maxErr := 0.0
	for i := range n {
		for j := range n {
			want := cRatZero()
			if i == j {
				want = cRatOne()
			}
			if !cRatEqual(prod[i][j], want) {
				diff := cRatSub(prod[i][j], want)
				e := math.Sqrt(ratToFloat(cRatAbs2(diff)))
				if e > maxErr {
					maxErr = e
				}
			}
		}
	}
	if maxErr > 0 {
		return Result{Status: StatusRefuted, Value: maxErr, NormErr: maxErr}, nil
	}
	return Result{Status: StatusProved, Value: 0, NormErr: 0}, nil
}

// CommutatorRat computes [A, B] = A*B - B*A exactly over Q[i].
func CommutatorRat(a, b MatRat) (MatRat, error) {
	na, err := squareRat(a)
	if err != nil {
		return nil, err
	}
	nb, err := squareRat(b)
	if err != nil {
		return nil, err
	}
	if na != nb {
		return nil, quantumErr("E_SHAPE_MISMATCH", fmt.Sprintf("commutator size mismatch: %dx%d vs %dx%d", na, na, nb, nb))
	}
	ab, err := MatMulRat(a, b)
	if err != nil {
		return nil, err
	}
	ba, err := MatMulRat(b, a)
	if err != nil {
		return nil, err
	}
	return MatSubRat(ab, ba)
}

// AnticommutatorRat computes {A, B} = A*B + B*A exactly over Q[i].
func AnticommutatorRat(a, b MatRat) (MatRat, error) {
	na, err := squareRat(a)
	if err != nil {
		return nil, err
	}
	nb, err := squareRat(b)
	if err != nil {
		return nil, err
	}
	if na != nb {
		return nil, quantumErr("E_SHAPE_MISMATCH", fmt.Sprintf("anticommutator size mismatch: %dx%d vs %dx%d", na, na, nb, nb))
	}
	ab, err := MatMulRat(a, b)
	if err != nil {
		return nil, err
	}
	ba, err := MatMulRat(b, a)
	if err != nil {
		return nil, err
	}
	return MatAddRat(ab, ba)
}

// ExpectRat computes the exact expectation value <psi|A|psi> over Q[i].
func ExpectRat(a MatRat, psi []num.ComplexRat) (num.ComplexRat, error) {
	n, err := squareRat(a)
	if err != nil {
		return cRatZero(), err
	}
	if len(psi) != n {
		return cRatZero(), quantumErr("E_SHAPE_MISMATCH", fmt.Sprintf("state vector length %d does not match matrix size %d", len(psi), n))
	}
	return innerRat(psi, matVecRat(a, psi)), nil
}

// HeisenbergCheckRat proves or refutes the Heisenberg-Robertson inequality
// Var(A) * Var(B) >= (1/4) * |<[A,B]>|^2 exactly over Q[i] with ||psi||^2 == 1.
func HeisenbergCheckRat(a, b MatRat, psi []num.ComplexRat) (HeisenbergResult, error) {
	na, err := squareRat(a)
	if err != nil {
		return HeisenbergResult{Status: StatusRefuted}, err
	}
	nb, err := squareRat(b)
	if err != nil {
		return HeisenbergResult{Status: StatusRefuted}, err
	}
	if na != nb || len(psi) != na {
		return HeisenbergResult{Status: StatusRefuted}, quantumErr("E_SHAPE_MISMATCH", fmt.Sprintf("dimension mismatch: A=%dx%d, B=%dx%d, len(psi)=%d", na, na, nb, nb, len(psi)))
	}

	hA, _ := IsHermitianRat(a)
	if hA.Status != StatusProved {
		return HeisenbergResult{Status: StatusRefuted, Reason: "operator A is not Hermitian"}, nil
	}
	hB, _ := IsHermitianRat(b)
	if hB.Status != StatusProved {
		return HeisenbergResult{Status: StatusRefuted, Reason: "operator B is not Hermitian"}, nil
	}

	one := num.NewRat(1, 1)
	nsq := normSqRat(psi)
	normErr := ratToFloat(nsq.Sub(one).Abs())
	if !nsq.Equal(one) {
		return HeisenbergResult{
			Status:    StatusRefuted,
			Reason:    fmt.Sprintf("state is not normalized: ||psi||^2 = %s != 1", nsq.String()),
			NormSq:    ratToFloat(nsq),
			NormErr:   normErr,
			NormSqRat: nsq,
		}, nil
	}

	// Exact variance for Hermitian operator with ||psi||^2 = 1:
	// Var(A) = <(A - <A>I)psi | (A - <A>I)psi> = <A^2> - <A>^2.
	aPsi := matVecRat(a, psi)
	expA := innerRat(psi, aPsi)
	expA2 := innerRat(aPsi, aPsi) // <psi|A†A|psi> = <psi|A^2|psi> since A† = A
	varA := ratEnsure(expA2.Re).Sub(ratEnsure(expA.Re).Mul(ratEnsure(expA.Re)))

	bPsi := matVecRat(b, psi)
	expB := innerRat(psi, bPsi)
	expB2 := innerRat(bPsi, bPsi)
	varB := ratEnsure(expB2.Re).Sub(ratEnsure(expB.Re).Mul(ratEnsure(expB.Re)))

	comm, err := CommutatorRat(a, b)
	if err != nil {
		return HeisenbergResult{Status: StatusRefuted}, err
	}
	expComm := innerRat(psi, matVecRat(comm, psi))
	lhs := varA.Mul(varB)
	rhs := num.NewRat(1, 4).Mul(cRatAbs2(expComm))

	res := HeisenbergResult{
		NormSq:        ratToFloat(nsq),
		NormErr:       normErr,
		VarA:          ratToFloat(varA),
		VarB:          ratToFloat(varB),
		LHS:           ratToFloat(lhs),
		RHS:           ratToFloat(rhs),
		CommExpect:    cRatToF64(expComm),
		Tight:         lhs.Equal(rhs),
		VarARat:       varA,
		VarBRat:       varB,
		LHSRat:        lhs,
		RHSRat:        rhs,
		CommExpectRat: &expComm,
		NormSqRat:     nsq,
	}
	if lhs.Cmp(rhs) >= 0 {
		res.Status = StatusProved
	} else {
		res.Status = StatusRefuted
		res.Reason = fmt.Sprintf("uncertainty inequality violated: %s < %s", lhs.String(), rhs.String())
	}
	return res, nil
}

// -----------------------------------------------------------------------------
// Certified ComplexIV linear algebra & checks (CERTIFIED | REFUTED | UNKNOWN)
// -----------------------------------------------------------------------------

// MatMulIV multiplies two ComplexIV matrices with outward rounding.
func MatMulIV(a, b MatIV) (MatIV, error) {
	ra, ca, precA, err := shapeIV(a)
	if err != nil {
		return nil, err
	}
	rb, cb, precB, err := shapeIV(b)
	if err != nil {
		return nil, err
	}
	if ca != rb {
		return nil, quantumErr("E_SHAPE_MISMATCH", fmt.Sprintf("cannot multiply %dx%d by %dx%d", ra, ca, rb, cb))
	}
	prec := max(precA, precB)
	out := make(MatIV, ra)
	for i := range ra {
		row := make([]num.ComplexIV, cb)
		for j := range cb {
			acc := cIVFromRat(cRatZero(), prec)
			for k := range ca {
				acc = cIVAdd(acc, cIVMul(a[i][k], b[k][j]))
			}
			row[j] = acc
		}
		out[i] = row
	}
	return out, nil
}

// CommutatorIV computes [A, B] = A*B - B*A with outward rounding.
func CommutatorIV(a, b MatIV) (MatIV, error) {
	na, precA, err := squareIV(a)
	if err != nil {
		return nil, err
	}
	nb, precB, err := squareIV(b)
	if err != nil {
		return nil, err
	}
	if na != nb {
		return nil, quantumErr("E_SHAPE_MISMATCH", fmt.Sprintf("commutator size mismatch: %dx%d vs %dx%d", na, na, nb, nb))
	}
	_ = max(precA, precB)
	ab, err := MatMulIV(a, b)
	if err != nil {
		return nil, err
	}
	ba, err := MatMulIV(b, a)
	if err != nil {
		return nil, err
	}
	out := make(MatIV, na)
	for i := range na {
		row := make([]num.ComplexIV, na)
		for j := range na {
			row[j] = cIVSub(ab[i][j], ba[i][j])
		}
		out[i] = row
	}
	return out, nil
}

func matVecIV(a MatIV, v []num.ComplexIV, prec uint) []num.ComplexIV {
	n := len(a)
	out := make([]num.ComplexIV, n)
	for i := range n {
		acc := cIVFromRat(cRatZero(), prec)
		for j := range n {
			acc = cIVAdd(acc, cIVMul(a[i][j], v[j]))
		}
		out[i] = acc
	}
	return out
}

func innerIV(bra, ket []num.ComplexIV, prec uint) num.ComplexIV {
	acc := cIVFromRat(cRatZero(), prec)
	for i := range bra {
		acc = cIVAdd(acc, cIVMul(cIVConj(bra[i]), ket[i]))
	}
	return acc
}

// ExpectIV computes the outward-rounded expectation value <psi|A|psi>.
func ExpectIV(a MatIV, psi []num.ComplexIV) (num.ComplexIV, error) {
	n, prec, err := squareIV(a)
	if err != nil {
		return num.ComplexIV{}, err
	}
	if len(psi) != n {
		return num.ComplexIV{}, quantumErr("E_SHAPE_MISMATCH", fmt.Sprintf("state vector length %d does not match matrix size %d", len(psi), n))
	}
	for _, x := range psi {
		if p := cIVPrec(x); p > prec {
			prec = p
		}
	}
	return innerIV(psi, matVecIV(a, psi, prec), prec), nil
}

func isHermitianIVTri(a MatIV) (num.TriBool, float64, error) {
	n, _, err := squareIV(a)
	if err != nil {
		return num.TriFalse, math.Inf(1), err
	}
	status := num.TriTrue
	maxErr := 0.0
	for i := range n {
		for j := i; j < n; j++ {
			cmp := cIVCmpEq(a[i][j], cIVConj(a[j][i]))
			status = triAnd(status, cmp)
			if cmp != num.TriTrue {
				diff := cIVSub(a[i][j], cIVConj(a[j][i]))
				if e := math.Sqrt(ivMidFloat(cIVAbs2(diff))); e > maxErr {
					maxErr = e
				}
			}
		}
	}
	return status, maxErr, nil
}

// IsHermitianIV certifies or refutes A† == A via outward-rounded ComplexIV and TriBool.
// Status is CERTIFIED (all point-equal), REFUTED (some entry disjoint), or UNKNOWN.
func IsHermitianIV(a MatIV) (Result, error) {
	tri, maxErr, err := isHermitianIVTri(a)
	if err != nil {
		return Result{Status: StatusRefuted}, err
	}
	switch tri {
	case num.TriTrue:
		return Result{Status: StatusCertified, Value: 0}, nil
	case num.TriFalse:
		return Result{Status: StatusRefuted, Value: maxErr}, nil
	default:
		return Result{Status: StatusUnknown, Value: maxErr}, nil
	}
}

// IsUnitaryIV certifies or refutes U† U == I via outward-rounded ComplexIV and TriBool.
// Status is CERTIFIED (all point-equal to I), REFUTED (some entry disjoint), or UNKNOWN.
func IsUnitaryIV(u MatIV) (Result, error) {
	n, prec, err := squareIV(u)
	if err != nil {
		return Result{Status: StatusRefuted}, err
	}
	uh := make(MatIV, n)
	for i := range n {
		row := make([]num.ComplexIV, n)
		for j := range n {
			row[j] = cIVConj(u[j][i])
		}
		uh[i] = row
	}
	prod, err := MatMulIV(uh, u)
	if err != nil {
		return Result{Status: StatusRefuted}, err
	}
	zero := cIVFromRat(cRatZero(), prec)
	one := cIVFromRat(cRatOne(), prec)
	status := num.TriTrue
	maxErr := 0.0
	for i := range n {
		for j := range n {
			want := zero
			if i == j {
				want = one
			}
			cmp := cIVCmpEq(prod[i][j], want)
			status = triAnd(status, cmp)
			if cmp != num.TriTrue {
				diff := cIVSub(prod[i][j], want)
				if e := math.Sqrt(ivMidFloat(cIVAbs2(diff))); e > maxErr {
					maxErr = e
				}
			}
		}
	}
	switch status {
	case num.TriTrue:
		return Result{Status: StatusCertified, Value: 0, NormErr: 0}, nil
	case num.TriFalse:
		return Result{Status: StatusRefuted, Value: maxErr, NormErr: maxErr}, nil
	default:
		return Result{Status: StatusUnknown, Value: maxErr, NormErr: maxErr}, nil
	}
}

func varianceIV(a MatIV, psi []num.ComplexIV, prec uint, hermTri, normTri num.TriBool) *num.Interval {
	n := len(a)
	aPsi := matVecIV(a, psi, prec)
	expA := innerIV(psi, aPsi, prec)
	expA2 := innerIV(aPsi, aPsi, prec)
	var1 := expA2.Re.Sub(ivSquare(expA.Re))

	// Direct centered form ||(A - <A>.Re * I) psi||^2 is always >= 0 term-by-term.
	var2 := num.NewIntervalFromRat(num.NewRat(0, 1), prec)
	for i := range n {
		shifted := cIVSub(aPsi[i], num.ComplexIV{
			Re: expA.Re.Mul(cIVEnsure(psi[i], prec).Re),
			Im: expA.Re.Mul(cIVEnsure(psi[i], prec).Im),
		})
		var2 = var2.Add(cIVAbs2(shifted))
	}
	if hermTri == num.TriTrue && normTri == num.TriTrue {
		if inter, ok := var1.Intersect(var2); ok {
			return inter
		}
	}
	return var2
}

// HeisenbergCheckIV certifies, refutes, or reports UNKNOWN for the
// Heisenberg-Robertson uncertainty inequality using outward-rounded intervals.
func HeisenbergCheckIV(a, b MatIV, psi []num.ComplexIV) (HeisenbergResult, error) {
	na, precA, err := squareIV(a)
	if err != nil {
		return HeisenbergResult{Status: StatusRefuted}, err
	}
	nb, precB, err := squareIV(b)
	if err != nil {
		return HeisenbergResult{Status: StatusRefuted}, err
	}
	if na != nb || len(psi) != na {
		return HeisenbergResult{Status: StatusRefuted}, quantumErr("E_SHAPE_MISMATCH", fmt.Sprintf("dimension mismatch: A=%dx%d, B=%dx%d, len(psi)=%d", na, na, nb, nb, len(psi)))
	}
	prec := max(precA, precB)
	for _, x := range psi {
		if p := cIVPrec(x); p > prec {
			prec = p
		}
	}

	hermA, _, _ := isHermitianIVTri(a)
	if hermA == num.TriFalse {
		return HeisenbergResult{Status: StatusRefuted, Reason: "operator A is provably not Hermitian"}, nil
	}
	hermB, _, _ := isHermitianIVTri(b)
	if hermB == num.TriFalse {
		return HeisenbergResult{Status: StatusRefuted, Reason: "operator B is provably not Hermitian"}, nil
	}

	zeroIV := num.NewIntervalFromRat(num.NewRat(0, 1), prec)
	oneIV := num.NewIntervalFromRat(num.NewRat(1, 1), prec)
	quarterIV := num.NewIntervalFromRat(num.NewRat(1, 4), prec)

	nsq := zeroIV.Clone()
	for _, x := range psi {
		nsq = nsq.Add(cIVAbs2(x))
	}
	normTri := nsq.CmpEq(oneIV)
	normErr := math.Abs(ivMidFloat(nsq) - 1.0)
	if normTri == num.TriFalse {
		return HeisenbergResult{
			Status:   StatusRefuted,
			Reason:   fmt.Sprintf("state is provably not normalized: ||psi||^2 in %s", nsq.String()),
			NormSq:   ivMidFloat(nsq),
			NormErr:  normErr,
			NormSqIV: nsq,
		}, nil
	}

	varA := varianceIV(a, psi, prec, hermA, normTri)
	varB := varianceIV(b, psi, prec, hermB, normTri)
	comm, err := CommutatorIV(a, b)
	if err != nil {
		return HeisenbergResult{Status: StatusRefuted}, err
	}
	expComm := innerIV(psi, matVecIV(comm, psi, prec), prec)
	lhs := varA.Mul(varB)
	rhs := quarterIV.Mul(cIVAbs2(expComm))
	cmp := lhs.CmpGe(rhs)

	res := HeisenbergResult{
		NormSq:       ivMidFloat(nsq),
		NormErr:      normErr,
		VarA:         ivMidFloat(varA),
		VarB:         ivMidFloat(varB),
		LHS:          ivMidFloat(lhs),
		RHS:          ivMidFloat(rhs),
		CommExpect:   num.ComplexFloat{Re: ivMidFloat(expComm.Re), Im: ivMidFloat(expComm.Im)},
		Tight:        lhs.CmpEq(rhs) == num.TriTrue,
		VarAIV:       varA,
		VarBIV:       varB,
		LHSIV:        lhs,
		RHSIV:        rhs,
		CommExpectIV: &expComm,
		NormSqIV:     nsq,
	}
	switch {
	case cmp == num.TriFalse:
		res.Status = StatusRefuted
		res.Reason = fmt.Sprintf("uncertainty inequality refuted: %s < %s", lhs.String(), rhs.String())
	case hermA == num.TriTrue && hermB == num.TriTrue && normTri == num.TriTrue && cmp == num.TriTrue:
		res.Status = StatusCertified
	default:
		res.Status = StatusUnknown
		res.Reason = fmt.Sprintf("interval enclosure inconclusive (hermA=%s, hermB=%s, norm=%s, lhs>=rhs=%s)", hermA, hermB, normTri, cmp)
	}
	return res, nil
}

// -----------------------------------------------------------------------------
// Float64 checks (Status: CHECKED | REFUTED ONLY — NEVER PROVED / CERTIFIED!)
// -----------------------------------------------------------------------------

func normTolF64(tol float64) float64 {
	if tol <= 0 || math.IsNaN(tol) || math.IsInf(tol, 0) {
		return DefaultFloatTol
	}
	return tol
}

// MatMulF64 multiplies two float64 complex matrices.
func MatMulF64(a, b MatF64) (MatF64, error) {
	ra, ca, err := shapeF64(a)
	if err != nil {
		return nil, err
	}
	rb, cb, err := shapeF64(b)
	if err != nil {
		return nil, err
	}
	if ca != rb {
		return nil, quantumErr("E_SHAPE_MISMATCH", fmt.Sprintf("cannot multiply %dx%d by %dx%d", ra, ca, rb, cb))
	}
	out := make(MatF64, ra)
	for i := range ra {
		row := make([]num.ComplexFloat, cb)
		for j := range cb {
			var acc num.ComplexFloat
			for k := range ca {
				acc = cF64Add(acc, cF64Mul(a[i][k], b[k][j]))
			}
			row[j] = acc
		}
		out[i] = row
	}
	return out, nil
}

func matVecF64(a MatF64, v []num.ComplexFloat) []num.ComplexFloat {
	n := len(a)
	out := make([]num.ComplexFloat, n)
	for i := range n {
		var acc num.ComplexFloat
		for j := range n {
			acc = cF64Add(acc, cF64Mul(a[i][j], v[j]))
		}
		out[i] = acc
	}
	return out
}

func innerF64(bra, ket []num.ComplexFloat) num.ComplexFloat {
	var acc num.ComplexFloat
	for i := range bra {
		acc = cF64Add(acc, cF64Mul(cF64Conj(bra[i]), ket[i]))
	}
	return acc
}

// IsHermitianF64 checks A† ≈ A in float64 within tol.
// Always returns CHECKED (within tol) or REFUTED (violated); never PROVED/CERTIFIED.
func IsHermitianF64(a MatF64, tol float64) (Result, error) {
	n, err := squareF64(a)
	if err != nil {
		return Result{Status: StatusRefuted}, err
	}
	if !allFiniteF64(a) {
		return Result{Status: StatusUnknown, Value: math.NaN()}, nil
	}
	tol = normTolF64(tol)
	maxErr := 0.0
	for i := range n {
		for j := i; j < n; j++ {
			e := cF64Abs(cF64Sub(a[i][j], cF64Conj(a[j][i])))
			if e > maxErr {
				maxErr = e
			}
		}
	}
	if maxErr <= tol {
		return Result{Status: StatusChecked, Value: maxErr}, nil
	}
	return Result{Status: StatusRefuted, Value: maxErr}, nil
}

// IsUnitaryF64 checks U† U ≈ I in float64 within tol.
// Always returns CHECKED (within tol) or REFUTED (violated); never PROVED/CERTIFIED.
func IsUnitaryF64(u MatF64, tol float64) (Result, error) {
	n, err := squareF64(u)
	if err != nil {
		return Result{Status: StatusRefuted}, err
	}
	if !allFiniteF64(u) {
		return Result{Status: StatusUnknown, Value: math.NaN(), NormErr: math.NaN()}, nil
	}
	tol = normTolF64(tol)
	uh := make(MatF64, n)
	for i := range n {
		row := make([]num.ComplexFloat, n)
		for j := range n {
			row[j] = cF64Conj(u[j][i])
		}
		uh[i] = row
	}
	prod, err := MatMulF64(uh, u)
	if err != nil {
		return Result{Status: StatusRefuted}, err
	}
	maxErr := 0.0
	for i := range n {
		for j := range n {
			want := num.ComplexFloat{}
			if i == j {
				want.Re = 1
			}
			e := cF64Abs(cF64Sub(prod[i][j], want))
			if e > maxErr {
				maxErr = e
			}
		}
	}
	if maxErr <= tol {
		return Result{Status: StatusChecked, Value: maxErr, NormErr: maxErr}, nil
	}
	return Result{Status: StatusRefuted, Value: maxErr, NormErr: maxErr}, nil
}

// CommutatorF64 computes [A, B] = A*B - B*A in float64.
func CommutatorF64(a, b MatF64) (MatF64, error) {
	na, err := squareF64(a)
	if err != nil {
		return nil, err
	}
	nb, err := squareF64(b)
	if err != nil {
		return nil, err
	}
	if na != nb {
		return nil, quantumErr("E_SHAPE_MISMATCH", fmt.Sprintf("commutator size mismatch: %dx%d vs %dx%d", na, na, nb, nb))
	}
	ab, err := MatMulF64(a, b)
	if err != nil {
		return nil, err
	}
	ba, err := MatMulF64(b, a)
	if err != nil {
		return nil, err
	}
	out := make(MatF64, na)
	for i := range na {
		row := make([]num.ComplexFloat, na)
		for j := range na {
			row[j] = cF64Sub(ab[i][j], ba[i][j])
		}
		out[i] = row
	}
	return out, nil
}

// AnticommutatorF64 computes {A, B} = A*B + B*A in float64.
func AnticommutatorF64(a, b MatF64) (MatF64, error) {
	na, err := squareF64(a)
	if err != nil {
		return nil, err
	}
	nb, err := squareF64(b)
	if err != nil {
		return nil, err
	}
	if na != nb {
		return nil, quantumErr("E_SHAPE_MISMATCH", fmt.Sprintf("anticommutator size mismatch: %dx%d vs %dx%d", na, na, nb, nb))
	}
	ab, err := MatMulF64(a, b)
	if err != nil {
		return nil, err
	}
	ba, err := MatMulF64(b, a)
	if err != nil {
		return nil, err
	}
	out := make(MatF64, na)
	for i := range na {
		row := make([]num.ComplexFloat, na)
		for j := range na {
			row[j] = cF64Add(ab[i][j], ba[i][j])
		}
		out[i] = row
	}
	return out, nil
}

// ExpectF64 computes <psi|A|psi> in float64.
func ExpectF64(a MatF64, psi []num.ComplexFloat) (num.ComplexFloat, error) {
	n, err := squareF64(a)
	if err != nil {
		return num.ComplexFloat{}, err
	}
	if len(psi) != n {
		return num.ComplexFloat{}, quantumErr("E_SHAPE_MISMATCH", fmt.Sprintf("state vector length %d does not match matrix size %d", len(psi), n))
	}
	return innerF64(psi, matVecF64(a, psi)), nil
}

// HeisenbergCheckF64 numerically checks Var(A)*Var(B) >= (1/4)*|<[A,B]>|^2 in float64.
// Always returns CHECKED (within tol) or REFUTED (violated); never PROVED/CERTIFIED.
func HeisenbergCheckF64(a, b MatF64, psi []num.ComplexFloat, tol float64) (HeisenbergResult, error) {
	na, err := squareF64(a)
	if err != nil {
		return HeisenbergResult{Status: StatusRefuted}, err
	}
	nb, err := squareF64(b)
	if err != nil {
		return HeisenbergResult{Status: StatusRefuted}, err
	}
	if na != nb || len(psi) != na {
		return HeisenbergResult{Status: StatusRefuted}, quantumErr("E_SHAPE_MISMATCH", fmt.Sprintf("dimension mismatch: A=%dx%d, B=%dx%d, len(psi)=%d", na, na, nb, nb, len(psi)))
	}
	tol = normTolF64(tol)
	for _, x := range psi {
		if !cF64IsFinite(x) {
			return HeisenbergResult{Status: StatusUnknown, Reason: "non-finite entry in state vector"}, nil
		}
	}

	hA, _ := IsHermitianF64(a, tol)
	if hA.Status != StatusChecked {
		return HeisenbergResult{Status: StatusRefuted, Reason: "operator A is not Hermitian within tol"}, nil
	}
	hB, _ := IsHermitianF64(b, tol)
	if hB.Status != StatusChecked {
		return HeisenbergResult{Status: StatusRefuted, Reason: "operator B is not Hermitian within tol"}, nil
	}

	nsq := 0.0
	for _, x := range psi {
		nsq += cF64Abs2(x)
	}
	normErr := math.Abs(nsq - 1.0)
	if normErr > tol {
		return HeisenbergResult{
			Status:  StatusRefuted,
			Reason:  fmt.Sprintf("state not normalized: | ||psi||^2 - 1 | = %.3e > %.3e", normErr, tol),
			NormSq:  nsq,
			NormErr: normErr,
		}, nil
	}

	aPsi := matVecF64(a, psi)
	expA := innerF64(psi, aPsi)
	varA := 0.0
	for i := range na {
		diff := cF64Sub(aPsi[i], num.ComplexFloat{Re: expA.Re * psi[i].Re, Im: expA.Re * psi[i].Im})
		varA += cF64Abs2(diff)
	}

	bPsi := matVecF64(b, psi)
	expB := innerF64(psi, bPsi)
	varB := 0.0
	for i := range nb {
		diff := cF64Sub(bPsi[i], num.ComplexFloat{Re: expB.Re * psi[i].Re, Im: expB.Re * psi[i].Im})
		varB += cF64Abs2(diff)
	}

	comm, err := CommutatorF64(a, b)
	if err != nil {
		return HeisenbergResult{Status: StatusRefuted}, err
	}
	expComm := innerF64(psi, matVecF64(comm, psi))
	lhs := varA * varB
	rhs := 0.25 * cF64Abs2(expComm)

	res := HeisenbergResult{
		NormSq:     nsq,
		NormErr:    normErr,
		VarA:       varA,
		VarB:       varB,
		LHS:        lhs,
		RHS:        rhs,
		CommExpect: expComm,
		Tight:      math.Abs(lhs-rhs) <= tol,
	}
	if lhs+tol >= rhs {
		res.Status = StatusChecked
	} else {
		res.Status = StatusRefuted
		res.Reason = fmt.Sprintf("uncertainty inequality violated: %.6e < %.6e", lhs, rhs)
	}
	return res, nil
}
