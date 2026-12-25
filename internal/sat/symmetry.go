package sat

import (
	"runtime"

	"noether/internal/sat/rup"
)

// ColorSymmetryClauses returns canonical Restricted Growth String (RGS)
// symmetry-breaking clauses for any color-permutation-invariant coloring of
// {1..n} using variable numbering v_{i,c} = (i-1)*colors + c (matching
// SchurCNF, GeneralizedRadoCNF, and symmetric VanDerWaerdenCNF).
//
// In every canonical coloring:
//   - Element 1 has color 0: [v_{1,0}]
//   - For element i >= 2 and color c >= 1, color c may only be used if color
//     c-1 already appeared at some j < i:
//     [¬v_{i,c}, v_{1,c-1}, v_{2,c-1}, ..., v_{i-1,c-1}]
//
// Soundness: every coloring can be relabeled by assigning colors 0, 1, ... in
// order of their first appearance across 1..n, eliminating up to colors!
// symmetric copies while preserving satisfiability.
//
// Use these clauses with SolveParallelCnC in ProofModeSymBrokenRAT (or for
// equisatisfiable decision search). Do not pass them to pure RUP-only checks
// because symmetry breaking requires RAT justification.
func ColorSymmetryClauses(n, colors int) []rup.Clause {
	if n < 1 || colors < 1 {
		return nil
	}
	clauses := make([]rup.Clause, 0, 1+n*colors)
	// Fix color(1) = 0.
	clauses = append(clauses, rup.Clause{rup.Lit(colorVar(1, 0, colors), false)})
	// Forbid colors >= 1 on element 1.
	for c := 1; c < colors; c++ {
		clauses = append(clauses, rup.Clause{rup.Lit(colorVar(1, c, colors), true)})
	}
	// Canonical first-appearance ordering for elements 2..n.
	// Note: for c == 1, color 0 is already forced on element 1, so only
	// c >= 2 adds non-trivial pruning (we also only need i >= c+1 since for
	// i < c+1 color c cannot appear first).
	for i := 2; i <= n; i++ {
		for c := 1; c < colors; c++ {
			if i <= c {
				// Cannot introduce color c before c distinct earlier elements exist.
				clauses = append(clauses, rup.Clause{rup.Lit(colorVar(i, c, colors), true)})
				continue
			}
			if c == 1 {
				// color(1) = 0 already guarantees color 0 appeared earlier.
				continue
			}
			cl := make(rup.Clause, 0, i-c+1)
			// Keep ¬v_{i,c} at index 0 for deterministic pivot ordering.
			cl = append(cl, rup.Lit(colorVar(i, c, colors), true))
			for j := c; j < i; j++ {
				cl = append(cl, rup.Lit(colorVar(j, c-1, colors), false))
			}
			clauses = append(clauses, cl)
		}
	}
	return clauses
}

// GraphColorSymmetryClauses returns canonical RGS color-symmetry-breaking
// clauses for GraphColorCNF (0-indexed vertices 0..n-1, var = u*k + c).
func GraphColorSymmetryClauses(n, k int) []rup.Clause {
	return ColorSymmetryClauses(n, k)
}

// RamseyEdgeVar returns the canonical 0-indexed variable id for undirected edge
// {u, v} (u != v) of K_n using upper-triangular row-major ordering.
func RamseyEdgeVar(u, v, n int) int {
	if u > v {
		u, v = v, u
	}
	return u*(2*n-u-1)/2 + (v - u - 1)
}

// RamseyStarSymmetryClauses returns canonical star-ordering symmetry-breaking
// clauses on vertex 0 of K_n:
//
//	[¬v_{0,k}, v_{0,k+1}]   for k = 1 .. n-2
//
// Soundness: permuting vertices {1..n-1} so that all false-colored neighbors of
// vertex 0 precede all true-colored neighbors preserves every monochromatic
// clique of every size. This collapses 2^(n-1) star assignments to n.
func RamseyStarSymmetryClauses(n int) []rup.Clause {
	if n < 3 {
		return nil
	}
	clauses := make([]rup.Clause, 0, n-2)
	for k := 1; k < n-1; k++ {
		e1 := RamseyEdgeVar(0, k, n)
		e2 := RamseyEdgeVar(0, k+1, n)
		clauses = append(clauses, rup.Clause{
			rup.Lit(e1, true),
			rup.Lit(e2, false),
		})
	}
	return clauses
}

// RecommendCnCParams chooses adaptive (depth, workers) defaults for
// SolveParallelCnC based on formula size and available CPU parallelism.
func RecommendCnCParams(f CNF, maxWorkers int) (depth, workers int) {
	if maxWorkers <= 0 {
		maxWorkers = runtime.GOMAXPROCS(0)
	}
	if maxWorkers < 1 {
		maxWorkers = 1
	}
	if maxWorkers > 16 {
		maxWorkers = 16
	}
	switch {
	case f.NumVars < 24 || len(f.Clauses) < 80:
		return 1, 1
	case f.NumVars < 60:
		d := 2
		if maxWorkers >= 4 {
			d = 3
		}
		return d, min(maxWorkers, 4)
	case f.NumVars < 200:
		return 3, min(maxWorkers, 8)
	default:
		return 4, maxWorkers
	}
}

// SolveWithSymmetry runs SolveParallelCnC with adaptive defaults and optional
// symmetry-breaking clauses. When symClauses is non-empty, it selects
// ProofModeSymBrokenRAT automatically; otherwise it stays in ProofModeRaw.
func SolveWithSymmetry(f CNF, symClauses []rup.Clause, opts CnCOptions) Result {
	if opts.Depth <= 0 || opts.Workers <= 0 {
		recD, recW := RecommendCnCParams(f, opts.Workers)
		if opts.Depth <= 0 {
			opts.Depth = recD
		}
		if opts.Workers <= 0 {
			opts.Workers = recW
		}
	}
	if len(symClauses) > 0 {
		opts.ProofMode = ProofModeSymBrokenRAT
		opts.SymClauses = symClauses
	} else if opts.ProofMode == "" {
		opts.ProofMode = ProofModeRaw
	}
	return SolveParallelCnC(f, opts)
}
