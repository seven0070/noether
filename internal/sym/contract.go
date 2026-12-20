package sym

import "noether/internal/dim"

// Expr is a canonical immutable symbolic expression node.
//
// Concrete node types are *ConstExpr, *VarExpr, *AddExpr, *MulExpr, *PowExpr,
// and *CallExpr.
type Expr interface {
	String() string
	isExpr()
}

// Dual carries forward-mode automatic differentiation with exact physical dimensions.
//
// Invariant: DimDeriv() = DimVal - DimSeed.
type Dual struct {
	Val     float64
	Deriv   float64
	DimVal  dim.Vec
	DimSeed dim.Vec
}
