package drat

import "time"

// Step is a single ASCII DRAT proof line: either an addition or deletion of a clause.
// Literals use the 0-indexed encoding lit = (var<<1)|sign (sign=1 for negated).
type Step struct {
	Delete bool
	Clause []int32
}

// Options bounds memory, runtime, and strictness during DIMACS/DRAT verification.
type Options struct {
	MaxVars             int
	MaxClauses          int
	MaxSteps            int
	MaxPropSteps        int64
	AllowDanglingDelete bool
	Deadline            time.Time
}

// VerifyResult summarizes DRAT verification outcome.
type VerifyResult struct {
	Valid     bool
	RUPSteps  int
	RATSteps  int
	DelSteps  int
	PropSteps int64
}
