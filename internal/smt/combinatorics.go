package smt

import (
	"fmt"

	"noether/internal/sat"
	"noether/internal/sat/rup"
)

// SchurCNF encodes whether {1, ..., n} can be partitioned into `colors` sum-free sets
// (no monochromatic triple x + y = z with 1 <= x <= y and x + y <= n).
// This is the raw encoding with ZERO symmetry-breaking clauses (no trust gap).
// Returns the CNF and a colorVar table where colorVar[i][c] (1 <= i <= n, 0 <= c < colors)
// is the 0-indexed SAT variable for "i receives color c".
func SchurCNF(n, colors int) (sat.CNF, [][]int) {
	if n <= 0 || colors <= 0 {
		return sat.CNF{}, nil
	}
	colorVar := make([][]int, n+1)
	numVars := 0
	for i := 1; i <= n; i++ {
		colorVar[i] = make([]int, colors)
		for c := 0; c < colors; c++ {
			colorVar[i][c] = numVars
			numVars++
		}
	}

	var clauses []rup.Clause
	// Each i has at least one color.
	for i := 1; i <= n; i++ {
		c := make(rup.Clause, colors)
		for col := 0; col < colors; col++ {
			c[col] = rup.Lit(colorVar[i][col], false)
		}
		clauses = append(clauses, c)
	}
	// Each i has at most one color.
	for i := 1; i <= n; i++ {
		for c1 := 0; c1 < colors; c1++ {
			for c2 := c1 + 1; c2 < colors; c2++ {
				clauses = append(clauses, rup.Clause{
					rup.Lit(colorVar[i][c1], true),
					rup.Lit(colorVar[i][c2], true),
				})
			}
		}
	}
	// No monochromatic Schur triple x + y = z (1 <= x <= y, z = x+y <= n).
	for x := 1; x <= n; x++ {
		for y := x; x+y <= n; y++ {
			z := x + y
			for col := 0; col < colors; col++ {
				if x == y {
					clauses = append(clauses, rup.Clause{
						rup.Lit(colorVar[x][col], true),
						rup.Lit(colorVar[z][col], true),
					})
				} else {
					clauses = append(clauses, rup.Clause{
						rup.Lit(colorVar[x][col], true),
						rup.Lit(colorVar[y][col], true),
						rup.Lit(colorVar[z][col], true),
					})
				}
			}
		}
	}
	return sat.CNF{NumVars: numVars, Clauses: clauses}, colorVar
}

// ExtractSchurColoring decodes a SAT model for SchurCNF into coloring[1..n] (coloring[0] = -1).
func ExtractSchurColoring(n, colors int, colorVar [][]int, model []bool) ([]int, error) {
	coloring := make([]int, n+1)
	coloring[0] = -1
	for i := 1; i <= n; i++ {
		found := -1
		for c := 0; c < colors; c++ {
			v := colorVar[i][c]
			if v < 0 || v >= len(model) {
				return nil, fmt.Errorf("schur: var %d out of range for model len %d", v, len(model))
			}
			if model[v] {
				if found >= 0 {
					return nil, fmt.Errorf("schur: integer %d assigned multiple colors (%d and %d)", i, found, c)
				}
				found = c
			}
		}
		if found < 0 {
			return nil, fmt.Errorf("schur: integer %d assigned no color", i)
		}
		coloring[i] = found
	}
	return coloring, nil
}

// VerifySchurColoring independently checks that coloring[1..n] is a valid sum-free colors-partition.
func VerifySchurColoring(n, colors int, coloring []int) error {
	if len(coloring) != n+1 {
		return fmt.Errorf("schur: expected coloring len %d, got %d", n+1, len(coloring))
	}
	for i := 1; i <= n; i++ {
		if coloring[i] < 0 || coloring[i] >= colors {
			return fmt.Errorf("schur: invalid color %d for %d", coloring[i], i)
		}
	}
	for x := 1; x <= n; x++ {
		for y := x; x+y <= n; y++ {
			z := x + y
			if coloring[x] == coloring[y] && coloring[y] == coloring[z] {
				return fmt.Errorf("schur: monochromatic triple %d + %d = %d (color %d)", x, y, z, coloring[x])
			}
		}
	}
	return nil
}

// RamseyCNF wraps sat.RamseyCNF (raw encoding with zero symmetry-breaking trust gap).
func RamseyCNF(n, r, s int) (sat.CNF, [][]int) {
	return sat.RamseyCNF(n, r, s)
}
