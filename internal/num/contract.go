package num

import "math/big"

// TriBool is Kleene 3-valued logic for sound interval comparisons.
type TriBool uint8

const (
	TriFalse TriBool = iota
	TriTrue
	TriUnknown
)

func (t TriBool) String() string {
	switch t {
	case TriFalse:
		return "FALSE"
	case TriTrue:
		return "TRUE"
	default:
		return "UNKNOWN"
	}
}

// Int wraps an immutable arbitrary-precision integer.
type Int struct{ V *big.Int }

func NewInt(n int64) *Int { return &Int{V: big.NewInt(n)} }
func (a *Int) String() string {
	if a == nil || a.V == nil {
		return "0"
	}
	return a.V.String()
}

// Rat wraps an immutable canonical rational number.
type Rat struct{ V *big.Rat }

func NewRat(p, q int64) *Rat { return &Rat{V: big.NewRat(p, q)} }
func (a *Rat) String() string {
	if a == nil || a.V == nil {
		return "0"
	}
	return a.V.RatString()
}

// PrimeStatus explicitly distinguishes proved vs probabilistic primality.
type PrimeStatus string

const (
	ProvedPrime        PrimeStatus = "PROVED_PRIME"
	ProbabilisticPrime PrimeStatus = "PROBABILISTIC_PRIME"
	Composite          PrimeStatus = "COMPOSITE"
)

// PrimeFactorCert certifies a prime factor q (with multiplicity) of n-1.
type PrimeFactorCert struct {
	Prime string     `json:"prime"`
	Exp   int        `json:"exp"`
	Cert  *PrimeCert `json:"cert,omitempty"`
}

// PrimeCert encodes a deterministic, BPSW, Pratt, or Pocklington primality certificate.
type PrimeCert struct {
	N       string            `json:"n"`
	Kind    string            `json:"kind"` // "det_mr" | "bpsw" | "pratt" | "pocklington" | "small"
	Status  PrimeStatus       `json:"status"`
	Base    string            `json:"base,omitempty"`
	Bases   []uint64          `json:"bases,omitempty"`
	Factors []PrimeFactorCert `json:"factors,omitempty"`
}

// Interval is a sound outward-rounded closed real enclosure [Lo, Hi].
type Interval struct {
	Lo   *big.Float
	Hi   *big.Float
	Prec uint
}

// CollatzRule represents a verified mod-2^k affine contraction rule.
type CollatzRule struct {
	K       int
	Residue *Int
	Steps   int
	A       *Int
	B       *Int
}

// CollatzResult holds exhaustive bounded Collatz search output.
type CollatzResult struct {
	Lo       *Int
	Hi       *Int
	MaxSteps int
	MaxStepN *Int
	MaxPeak  *Int
	MaxPeakN *Int
}

// RootResult holds certified interval root isolation output.
type RootResult struct {
	Root     *Interval
	Width    float64
	Iters    int
	Unique   bool
	Verified bool
}

// PrimeGapResult holds prime gap scan output.
type PrimeGapResult struct {
	Count    int
	MaxGap   int64
	GapStart *Int
	GapEnd   *Int
}
