package dim

import "math/big"

// Base SI dimension indices.
const (
	L = iota
	M
	T
	I
	Theta
	N
	J
	NumSI = 7
)

// ConstTag identifies an exact named irrational unit scale (kept Layer 0 stdlib-only).
type ConstTag string

const (
	ConstNone  ConstTag = ""
	ConstPi    ConstTag = "pi"
	ConstInvPi ConstTag = "1/pi"
)

// CustomDim stores a user-defined base dimension exponent.
type CustomDim struct {
	ID  uint16
	Exp *big.Rat
}

// Vec is a rational-exponent dimension vector over SI + custom base dims.
type Vec struct {
	SI     [NumSI]*big.Rat
	Custom []CustomDim
}

// Unit represents a named physical unit with an exact rational factor and optional constant tag.
type Unit struct {
	Name   string
	Dim    Vec
	Scale  *big.Rat
	Factor ConstTag
}

// PiResult holds exact rational Buckingham Pi nullspace basis vectors.
type PiResult struct {
	Rank       int
	Groups     [][]*big.Rat
	Formatted  []string
	Normalized []string
}
