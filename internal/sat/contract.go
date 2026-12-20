package sat

import (
	"context"

	"noether/internal/drat"
	"noether/internal/sat/rup"
)

// CNF represents a propositional formula in conjunctive normal form.
type CNF struct {
	NumVars int
	Clauses []rup.Clause
}

// ProofMode distinguishes zero-trust-gap raw proofs from RAT-checked symmetry breaking.
type ProofMode string

const (
	ProofModeRaw          ProofMode = "raw"
	ProofModeSymBrokenRAT ProofMode = "sym_broken_rat"
)

// SolveOptions configures CDCL v2 (baseline) vs v3 (LBD, DB GC, Glucose EMA, 1-UIP min).
type SolveOptions struct {
	Mode         string // "v2" | "v3" (empty defaults to "v2" for baseline compatibility)
	EmitProof    bool
	EmitDRAT     bool
	Restart      string // "glucose" | "luby"
	MaxConflicts int64
	MaxDecisions int64
	Ctx          context.Context
}

// CnCOptions configures Verified Parallel Cube-and-Conquer solving.
type CnCOptions struct {
	Depth          int
	Workers        int
	ProofMode      ProofMode
	SymClauses     []rup.Clause
	Solve          SolveOptions
	Ctx            context.Context
}

// Result reports SAT/UNSAT/UNKNOWN plus verifiable evidence and solver statistics.
type Result struct {
	Status         string // "SAT" | "UNSAT" | "UNKNOWN"
	Model          []bool
	RUPTrace       []rup.Clause
	DRATTrace      []drat.Step
	Decisions      int64
	Conflicts      int64
	Propagates     int64
	Restarts       int64
	LearnedClauses int64
	DeletedClauses int64
	GlueClauses    int64
	PeakHeapBytes  uint64
	CubesTotal     int
	CubesSolved    int
	ProofMode      ProofMode
}

// Solve runs the built-in CDCL SAT solver (with PLE disabled in proof-emitting mode).
func Solve(f CNF, emitProof bool) Result {
	return SolveWithBudget(f, emitProof, 0, 0)
}
