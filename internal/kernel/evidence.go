package kernel

import (
	"encoding/json"

	"noether/internal/sat/rup"
)

// ReflEvidence is the payload for RuleRefl (a == a).
type ReflEvidence struct {
	Expr string `json:"expr"`
}

// SymEvidence is the payload for RuleSym (a == b => b == a).
type SymEvidence struct{}

// TransEvidence is the payload for RuleTrans (a == b, b == c => a == c).
type TransEvidence struct{}

// CongEvidence is the payload for RuleCong (sub-terms equal => op(args) equal).
type CongEvidence struct {
	Op string `json:"op"`
}

// PolyEqEvidence is the payload for RulePolyEq (exact multivariate Poly/Frac identity or counterexample witness).
type PolyEqEvidence struct {
	LHS     string            `json:"lhs"`
	RHS     string            `json:"rhs"`
	Witness map[string]string `json:"witness,omitempty"`
}

// LinArithEvidence is the payload for RuleLinArith (exact *big.Rat Farkas UNSAT cert or feasible witness).
// Constraints are encoded as A*x <= b (or A*x < b where Strict[i] is true).
type LinArithEvidence struct {
	A       [][]string `json:"a"`
	B       []string   `json:"b"`
	Strict  []bool     `json:"strict,omitempty"`
	FarkasY []string   `json:"farkas_y,omitempty"`
	Witness []string   `json:"witness,omitempty"`
}

// IntervalBox maps each variable name to a closed rational interval [lo, hi].
type IntervalBox struct {
	Bounds map[string][2]string `json:"bounds"`
}

// IntervalBoundEvidence is the payload for RuleIntervalBound (gap-free cover + outward-rounded eval).
type IntervalBoundEvidence struct {
	Expr    string            `json:"expr"`
	Vars    []string          `json:"vars"`
	Boxes   []IntervalBox     `json:"boxes"`
	Op      string            `json:"op"` // ">=" | ">" | "<=" | "<" | "==" | "!="
	Witness map[string]string `json:"witness,omitempty"`
	Prec    uint              `json:"prec,omitempty"`
}

// SatUnsatRupEvidence is the payload for RuleSatUnsatRup (verified by internal/sat/rup.VerifyUNSAT).
type SatUnsatRupEvidence struct {
	NumVars int          `json:"num_vars"`
	Clauses []rup.Clause `json:"clauses"`
	Trace   []rup.Clause `json:"trace"`
}

// SatModelEvidence is the payload for RuleSatModel (verified by internal/sat/rup.VerifyModel).
type SatModelEvidence struct {
	NumVars int          `json:"num_vars"`
	Clauses []rup.Clause `json:"clauses"`
	Model   []bool       `json:"model"`
}

// BoundedForallEvidence is the payload for RuleBoundedForall (finite exhaustive integer range check).
// Status MUST be BOUNDED (or REFUTED with Counterexample) — never PROVED.
type BoundedForallEvidence struct {
	Var            string `json:"var"`
	Lo             string `json:"lo"`
	Hi             string `json:"hi"`
	Expr           string `json:"expr"`
	Limit          int64  `json:"limit"`
	Counterexample string `json:"counterexample,omitempty"`
}

// Induction1DEvidence is the payload for RuleInduction1D (requires both base & step SubProofs PROVED).
type Induction1DEvidence struct {
	BaseGoal string `json:"base_goal"`
	StepGoal string `json:"step_goal"`
}

// PrimeCertEvidence is the payload for RulePrimeCert.
// Probabilistic primality (e.g., BPSW / PROBABILISTIC_PRIME) is strictly forbidden from StatusProved.
type PrimeCertEvidence struct {
	N      string          `json:"n"`
	Kind   string          `json:"kind"`   // "det_mr" | "pratt" | "pocklington" | "bpsw" | "composite"
	Status string          `json:"status"` // "PROVED_PRIME" | "PROBABILISTIC_PRIME" | "COMPOSITE"
	Cert   json.RawMessage `json:"cert,omitempty"`
}

// PrattFactor encodes a distinct prime factor p of n-1 and its optional recursive Pratt certificate.
type PrattFactor struct {
	P    string     `json:"p"`
	Cert *PrattCert `json:"cert,omitempty"`
}

// PrattCert is a recursive Pratt primality certificate tree for n > 2.
type PrattCert struct {
	N       string        `json:"n"`
	G       string        `json:"g"`
	Factors []PrattFactor `json:"factors"`
}

// PocklingtonFactor encodes a prime power factor p^exp dividing F | (n-1).
type PocklingtonFactor struct {
	P    string     `json:"p"`
	Exp  int64      `json:"exp"`
	A    string     `json:"a,omitempty"`
	Cert *PrattCert `json:"cert,omitempty"`
}

// PocklingtonCert is a Pocklington primality certificate for n where F > sqrt(n).
type PocklingtonCert struct {
	N       string              `json:"n"`
	A       string              `json:"a"`
	Factors []PocklingtonFactor `json:"factors"`
}

// CompositeCert proves n is composite via a non-trivial divisor 1 < Factor < n.
type CompositeCert struct {
	Factor string `json:"factor"`
}

// SOSTerm is one weighted square c_i * q_i^2 in a rational Sum-of-Squares certificate.
type SOSTerm struct {
	Coeff string `json:"coeff"`
	Poly  string `json:"poly"`
}

// SOSEvidence is the payload for RuleSOS (exact poly - lowerBound - sum(c_i * q_i^2) == 0 with c_i >= 0).
type SOSEvidence struct {
	Poly       string    `json:"poly"`
	LowerBound string    `json:"lower_bound"`
	Terms      []SOSTerm `json:"terms"`
	Vars       []string  `json:"vars,omitempty"`
}

// BuckinghamPiEvidence is the payload for RuleBuckinghamPi (exact A * e == 0 over Q).
// Each Dims[j] corresponds to Names[j], formatted either as a DimExpr (e.g. "L*T^-2", "1")
// or as a comma-separated exponent tuple (e.g. "1,0,-2").
type BuckinghamPiEvidence struct {
	Names   []string   `json:"names"`
	Dims    []string   `json:"dims"`
	Vectors [][]string `json:"vectors"`
}

// CheckedSimEvidence is the payload for RuleCheckedSim (float64 simulation monitor).
// Status MUST be CHECKED or UNKNOWN — never CERTIFIED or PROVED.
type CheckedSimEvidence struct {
	Method string  `json:"method"`
	Steps  int     `json:"steps"`
	MaxDH  float64 `json:"max_dh"`
	Tol    float64 `json:"tol"`
}

// RuntimeCheckEvidence is the payload for RuleRuntimeCheck (runtime-guarded contract).
// Status MUST be CHECKED or REFUTED — never PROVED.
type RuntimeCheckEvidence struct {
	Contract string `json:"contract"`
	Passed   bool   `json:"passed"`
}

// CollatzRuleEvidence encodes a single mod-2^K affine contraction rule n = 2^K*t + r -> A*t + B.
type CollatzRuleEvidence struct {
	Residue string `json:"residue"`
	Steps   int    `json:"steps"`
	A       string `json:"a"`
	B       string `json:"b"`
}

// CollatzSieveEvidence is the payload for RuleCollatzSieve (verified via num.VerifyCollatzRule).
// Status MUST be BOUNDED — never PROVED.
type CollatzSieveEvidence struct {
	K     int                   `json:"k"`
	Total int64                 `json:"total"`
	Rules []CollatzRuleEvidence `json:"rules"`
}

// CollatzRangeEvidence is the payload for RuleCollatzRange (re-executed via num.CollatzRange).
// Status MUST be BOUNDED — never PROVED.
type CollatzRangeEvidence struct {
	Lo       string `json:"lo"`
	Hi       string `json:"hi"`
	Limit    int64  `json:"limit"`
	MaxSteps int    `json:"max_steps"`
	MaxStepN string `json:"max_step_n"`
	MaxPeak  string `json:"max_peak"`
	MaxPeakN string `json:"max_peak_n"`
}
