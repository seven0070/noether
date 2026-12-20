package linalg

import (
	_ "noether/internal/diag"
	"noether/internal/num"
)

// RatMatrix is an exact rational matrix stored in row-major order.
type RatMatrix struct {
	Rows int
	Cols int
	Data []*num.Rat
}

// IVMatrix is an outward-rounded interval matrix stored in row-major order.
type IVMatrix struct {
	Rows int
	Cols int
	Data []*num.Interval
	Prec uint
}
