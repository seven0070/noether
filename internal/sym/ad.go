package sym

import (
	"errors"
	"fmt"
	"math"
	"math/big"

	"noether/internal/dim"
	"noether/internal/num"
)

// NewDual constructs a forward-mode unit-preserving dual number.
// Invariant: DimDeriv() = DimVal - DimSeed.
func NewDual(val, deriv float64, dimVal, dimSeed dim.Vec) Dual {
	return Dual{
		Val:     val,
		Deriv:   deriv,
		DimVal:  dimVal,
		DimSeed: dimSeed,
	}
}

// DualConst constructs a constant dual number with derivative 0 with respect to dimSeed.
func DualConst(val float64, dimVal, dimSeed dim.Vec) Dual {
	return NewDual(val, 0, dimVal, dimSeed)
}

// DualVar constructs an independent differentiation variable (deriv = 1, DimSeed = dimVal).
func DualVar(val float64, dimVal dim.Vec) Dual {
	return NewDual(val, 1, dimVal, dimVal)
}

// DimDeriv returns the exact dimension of the derivative: DimVal - DimSeed.
func (a Dual) DimDeriv() dim.Vec {
	return a.DimVal.Sub(a.DimSeed)
}

func checkSameSeed(a, b Dual) error {
	if !a.DimSeed.Equal(b.DimSeed) {
		return fmt.Errorf("sym: dual seed dimension mismatch: %s vs %s (diff=%v)",
			a.DimSeed.String(), b.DimSeed.String(), a.DimSeed.Diff(b.DimSeed))
	}
	return nil
}

// Add returns a + b, rejecting mismatched value or seed dimensions.
func (a Dual) Add(b Dual) (Dual, error) {
	if err := checkSameSeed(a, b); err != nil {
		return Dual{}, err
	}
	if !a.DimVal.Equal(b.DimVal) {
		return Dual{}, fmt.Errorf("sym: dual add dimension mismatch: %s vs %s (diff=%v)",
			a.DimVal.String(), b.DimVal.String(), a.DimVal.Diff(b.DimVal))
	}
	return NewDual(a.Val+b.Val, a.Deriv+b.Deriv, a.DimVal, a.DimSeed), nil
}

// Sub returns a - b, rejecting mismatched value or seed dimensions.
func (a Dual) Sub(b Dual) (Dual, error) {
	if err := checkSameSeed(a, b); err != nil {
		return Dual{}, err
	}
	if !a.DimVal.Equal(b.DimVal) {
		return Dual{}, fmt.Errorf("sym: dual sub dimension mismatch: %s vs %s (diff=%v)",
			a.DimVal.String(), b.DimVal.String(), a.DimVal.Diff(b.DimVal))
	}
	return NewDual(a.Val-b.Val, a.Deriv-b.Deriv, a.DimVal, a.DimSeed), nil
}

// Mul returns a * b with DimVal = a.DimVal + b.DimVal.
func (a Dual) Mul(b Dual) (Dual, error) {
	if err := checkSameSeed(a, b); err != nil {
		return Dual{}, err
	}
	return NewDual(
		a.Val*b.Val,
		a.Deriv*b.Val+a.Val*b.Deriv,
		a.DimVal.Add(b.DimVal),
		a.DimSeed,
	), nil
}

// Div returns a / b with DimVal = a.DimVal - b.DimVal.
func (a Dual) Div(b Dual) (Dual, error) {
	if err := checkSameSeed(a, b); err != nil {
		return Dual{}, err
	}
	if b.Val == 0 {
		return Dual{}, errors.New("sym: dual division by zero")
	}
	return NewDual(
		a.Val/b.Val,
		(a.Deriv*b.Val-a.Val*b.Deriv)/(b.Val*b.Val),
		a.DimVal.Sub(b.DimVal),
		a.DimSeed,
	), nil
}

// PowRat returns a^r for exact rational exponent r, scaling DimVal by r.
func (a Dual) PowRat(r *big.Rat) (Dual, error) {
	if r == nil {
		return Dual{}, errors.New("sym: nil exponent in PowRat")
	}
	if r.Sign() == 0 {
		return NewDual(1, 0, dim.Dimensionless(), a.DimSeed), nil
	}
	rf, _ := r.Float64()
	if n, ok := isRatInt(r); ok {
		if a.Val == 0 && n < 1 {
			return Dual{}, errors.New("sym: dual power domain error at 0")
		}
		val := math.Pow(a.Val, float64(n))
		deriv := float64(n) * math.Pow(a.Val, float64(n-1)) * a.Deriv
		return NewDual(val, deriv, a.DimVal.Scale(r), a.DimSeed), nil
	}
	if a.Val <= 0 {
		return Dual{}, fmt.Errorf("sym: dual fractional power domain error at %g", a.Val)
	}
	val := math.Pow(a.Val, rf)
	deriv := rf * math.Pow(a.Val, rf-1) * a.Deriv
	return NewDual(val, deriv, a.DimVal.Scale(r), a.DimSeed), nil
}

// Sqrt returns sqrt(a), halving DimVal exponents.
func (a Dual) Sqrt() (Dual, error) {
	if a.Val <= 0 {
		return Dual{}, fmt.Errorf("sym: dual sqrt domain error at %g", a.Val)
	}
	s := math.Sqrt(a.Val)
	return NewDual(s, a.Deriv/(2*s), a.DimVal.Scale(big.NewRat(1, 2)), a.DimSeed), nil
}

func requireDimensionless(op string, d dim.Vec) error {
	if !d.IsDimensionless() {
		return fmt.Errorf("sym: %s requires dimensionless operand, got %s", op, d.String())
	}
	return nil
}

// Sin returns sin(a), requiring a dimensionless operand.
func (a Dual) Sin() (Dual, error) {
	if err := requireDimensionless("sin", a.DimVal); err != nil {
		return Dual{}, err
	}
	return NewDual(math.Sin(a.Val), math.Cos(a.Val)*a.Deriv, dim.Dimensionless(), a.DimSeed), nil
}

// Cos returns cos(a), requiring a dimensionless operand.
func (a Dual) Cos() (Dual, error) {
	if err := requireDimensionless("cos", a.DimVal); err != nil {
		return Dual{}, err
	}
	return NewDual(math.Cos(a.Val), -math.Sin(a.Val)*a.Deriv, dim.Dimensionless(), a.DimSeed), nil
}

// Exp returns exp(a), requiring a dimensionless operand.
func (a Dual) Exp() (Dual, error) {
	if err := requireDimensionless("exp", a.DimVal); err != nil {
		return Dual{}, err
	}
	e := math.Exp(a.Val)
	return NewDual(e, e*a.Deriv, dim.Dimensionless(), a.DimSeed), nil
}

// Ln returns ln(a), requiring a dimensionless positive operand.
func (a Dual) Ln() (Dual, error) {
	if err := requireDimensionless("ln", a.DimVal); err != nil {
		return Dual{}, err
	}
	if a.Val <= 0 {
		return Dual{}, fmt.Errorf("sym: dual ln domain error at %g", a.Val)
	}
	return NewDual(math.Log(a.Val), a.Deriv/a.Val, dim.Dimensionless(), a.DimSeed), nil
}

// --- Outward-Rounded Interval Dual (for Interval Newton) ---

// DualIV carries forward-mode automatic differentiation with outward-rounded
// intervals and exact physical dimensions.
type DualIV struct {
	Val     *num.Interval
	Deriv   *num.Interval
	DimVal  dim.Vec
	DimSeed dim.Vec
}

// NewDualIV constructs a DualIV with normalized precision.
func NewDualIV(val, deriv *num.Interval, dimVal, dimSeed dim.Vec) (DualIV, error) {
	v, err := copyIV(val, val.Prec)
	if err != nil {
		return DualIV{}, err
	}
	d, err := copyIV(deriv, deriv.Prec)
	if err != nil {
		return DualIV{}, err
	}
	return DualIV{Val: v, Deriv: d, DimVal: dimVal, DimSeed: dimSeed}, nil
}

// DimDeriv returns DimVal - DimSeed.
func (a DualIV) DimDeriv() dim.Vec {
	return a.DimVal.Sub(a.DimSeed)
}

func dualIVPrec(a, b DualIV) uint {
	p := normIVPrec(a.Val.Prec)
	if normIVPrec(b.Val.Prec) > p {
		p = normIVPrec(b.Val.Prec)
	}
	return p
}

// Add returns a + b for DualIV.
func (a DualIV) Add(b DualIV) (DualIV, error) {
	if !a.DimSeed.Equal(b.DimSeed) {
		return DualIV{}, fmt.Errorf("sym: dualiv seed dimension mismatch: %s vs %s", a.DimSeed.String(), b.DimSeed.String())
	}
	if !a.DimVal.Equal(b.DimVal) {
		return DualIV{}, fmt.Errorf("sym: dualiv add dimension mismatch: %s vs %s", a.DimVal.String(), b.DimVal.String())
	}
	p := dualIVPrec(a, b)
	return DualIV{
		Val:     ivAdd(a.Val, b.Val, p),
		Deriv:   ivAdd(a.Deriv, b.Deriv, p),
		DimVal:  a.DimVal,
		DimSeed: a.DimSeed,
	}, nil
}

// Sub returns a - b for DualIV.
func (a DualIV) Sub(b DualIV) (DualIV, error) {
	if !a.DimSeed.Equal(b.DimSeed) {
		return DualIV{}, fmt.Errorf("sym: dualiv seed dimension mismatch: %s vs %s", a.DimSeed.String(), b.DimSeed.String())
	}
	if !a.DimVal.Equal(b.DimVal) {
		return DualIV{}, fmt.Errorf("sym: dualiv sub dimension mismatch: %s vs %s", a.DimVal.String(), b.DimVal.String())
	}
	p := dualIVPrec(a, b)
	return DualIV{
		Val:     ivSub(a.Val, b.Val, p),
		Deriv:   ivSub(a.Deriv, b.Deriv, p),
		DimVal:  a.DimVal,
		DimSeed: a.DimSeed,
	}, nil
}

// Mul returns a * b for DualIV.
func (a DualIV) Mul(b DualIV) (DualIV, error) {
	if !a.DimSeed.Equal(b.DimSeed) {
		return DualIV{}, fmt.Errorf("sym: dualiv seed dimension mismatch: %s vs %s", a.DimSeed.String(), b.DimSeed.String())
	}
	p := dualIVPrec(a, b)
	return DualIV{
		Val:     ivMul(a.Val, b.Val, p),
		Deriv:   ivAdd(ivMul(a.Deriv, b.Val, p), ivMul(a.Val, b.Deriv, p), p),
		DimVal:  a.DimVal.Add(b.DimVal),
		DimSeed: a.DimSeed,
	}, nil
}

// Div returns a / b for DualIV.
func (a DualIV) Div(b DualIV) (DualIV, error) {
	if !a.DimSeed.Equal(b.DimSeed) {
		return DualIV{}, fmt.Errorf("sym: dualiv seed dimension mismatch: %s vs %s", a.DimSeed.String(), b.DimSeed.String())
	}
	p := dualIVPrec(a, b)
	val, err := ivDiv(a.Val, b.Val, p)
	if err != nil {
		return DualIV{}, err
	}
	numD := ivSub(ivMul(a.Deriv, b.Val, p), ivMul(a.Val, b.Deriv, p), p)
	denD := ivPowUint(b.Val, 2, p)
	deriv, err := ivDiv(numD, denD, p)
	if err != nil {
		return DualIV{}, err
	}
	return DualIV{Val: val, Deriv: deriv, DimVal: a.DimVal.Sub(b.DimVal), DimSeed: a.DimSeed}, nil
}

// PowRat returns a^r for DualIV.
func (a DualIV) PowRat(r *big.Rat) (DualIV, error) {
	if r == nil {
		return DualIV{}, errors.New("sym: nil exponent in DualIV.PowRat")
	}
	p := normIVPrec(a.Val.Prec)
	if r.Sign() == 0 {
		return DualIV{Val: ivFromInt(1, p), Deriv: ivFromInt(0, p), DimVal: dim.Dimensionless(), DimSeed: a.DimSeed}, nil
	}
	val, err := ivPowRat(a.Val, r, p)
	if err != nil {
		return DualIV{}, err
	}
	rMinus1 := new(big.Rat).Sub(r, ratOne)
	powM1, err := ivPowRat(a.Val, rMinus1, p)
	if err != nil {
		return DualIV{}, err
	}
	deriv := ivMul(ivMul(ivFromRat(r, p), powM1, p), a.Deriv, p)
	return DualIV{Val: val, Deriv: deriv, DimVal: a.DimVal.Scale(r), DimSeed: a.DimSeed}, nil
}

// Sqrt returns sqrt(a) for DualIV.
func (a DualIV) Sqrt() (DualIV, error) {
	p := normIVPrec(a.Val.Prec)
	if a.Val.Lo.Sign() <= 0 {
		return DualIV{}, errors.New("sym: dualiv sqrt domain error (lo <= 0)")
	}
	val, err := ivSqrt(a.Val, p)
	if err != nil {
		return DualIV{}, err
	}
	deriv, err := ivDiv(a.Deriv, ivMul(ivFromInt(2, p), val, p), p)
	if err != nil {
		return DualIV{}, err
	}
	return DualIV{Val: val, Deriv: deriv, DimVal: a.DimVal.Scale(big.NewRat(1, 2)), DimSeed: a.DimSeed}, nil
}

// Sin returns sin(a) for DualIV.
func (a DualIV) Sin() (DualIV, error) {
	if err := requireDimensionless("sin", a.DimVal); err != nil {
		return DualIV{}, err
	}
	p := normIVPrec(a.Val.Prec)
	return DualIV{Val: ivSin(a.Val, p), Deriv: ivMul(ivCos(a.Val, p), a.Deriv, p), DimVal: dim.Dimensionless(), DimSeed: a.DimSeed}, nil
}

// Cos returns cos(a) for DualIV.
func (a DualIV) Cos() (DualIV, error) {
	if err := requireDimensionless("cos", a.DimVal); err != nil {
		return DualIV{}, err
	}
	p := normIVPrec(a.Val.Prec)
	return DualIV{Val: ivCos(a.Val, p), Deriv: ivMul(ivNeg(ivSin(a.Val, p), p), a.Deriv, p), DimVal: dim.Dimensionless(), DimSeed: a.DimSeed}, nil
}

// Exp returns exp(a) for DualIV.
func (a DualIV) Exp() (DualIV, error) {
	if err := requireDimensionless("exp", a.DimVal); err != nil {
		return DualIV{}, err
	}
	p := normIVPrec(a.Val.Prec)
	e := ivExp(a.Val, p)
	return DualIV{Val: e, Deriv: ivMul(e, a.Deriv, p), DimVal: dim.Dimensionless(), DimSeed: a.DimSeed}, nil
}

// Ln returns ln(a) for DualIV.
func (a DualIV) Ln() (DualIV, error) {
	if err := requireDimensionless("ln", a.DimVal); err != nil {
		return DualIV{}, err
	}
	p := normIVPrec(a.Val.Prec)
	val, err := ivLn(a.Val, p)
	if err != nil {
		return DualIV{}, err
	}
	deriv, err := ivDiv(a.Deriv, a.Val, p)
	if err != nil {
		return DualIV{}, err
	}
	return DualIV{Val: val, Deriv: deriv, DimVal: dim.Dimensionless(), DimSeed: a.DimSeed}, nil
}
