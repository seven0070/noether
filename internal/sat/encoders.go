package sat

import (
	"fmt"
	"math"
	"math/big"
	"os"
	"path/filepath"

	"noether/internal/sat/rup"
)

// colorVar returns the 0-indexed variable id for assigning 1-indexed integer i
// to 0-indexed color c out of colors total: v_{i,c} = (i-1)*colors + c.
func colorVar(i, c, colors int) int {
	return (i-1)*colors + c
}

// addColoringClauses appends totality (at least one color) and uniqueness
// (at most one color) clauses for every integer i in [1, n].
func addColoringClauses(clauses *[]rup.Clause, n, colors int) {
	for i := 1; i <= n; i++ {
		atLeast := make(rup.Clause, colors)
		for c := 0; c < colors; c++ {
			atLeast[c] = rup.Lit(colorVar(i, c, colors), false)
		}
		*clauses = append(*clauses, atLeast)
		for c1 := 0; c1 < colors; c1++ {
			l1 := rup.Lit(colorVar(i, c1, colors), true)
			for c2 := c1 + 1; c2 < colors; c2++ {
				*clauses = append(*clauses, rup.Clause{l1, rup.Lit(colorVar(i, c2, colors), true)})
			}
		}
	}
}

// PHP encodes the Pigeonhole Principle: placing pigeons into holes such that
// each pigeon occupies at least one hole and each hole holds at most one pigeon.
// UNSAT whenever pigeons > holes (and pigeons >= 1).
func PHP(pigeons, holes int) CNF {
	if pigeons <= 0 {
		return CNF{NumVars: 0}
	}
	if holes <= 0 {
		return CNF{NumVars: 0, Clauses: []rup.Clause{{}}}
	}
	v := func(p, h int) int { return p*holes + h }
	numClauses := pigeons + holes*(pigeons*(pigeons-1)/2)
	clauses := make([]rup.Clause, 0, numClauses)
	for p := 0; p < pigeons; p++ {
		c := make(rup.Clause, holes)
		for h := 0; h < holes; h++ {
			c[h] = rup.Lit(v(p, h), false)
		}
		clauses = append(clauses, c)
	}
	for h := 0; h < holes; h++ {
		for p1 := 0; p1 < pigeons; p1++ {
			l1 := rup.Lit(v(p1, h), true)
			for p2 := p1 + 1; p2 < pigeons; p2++ {
				clauses = append(clauses, rup.Clause{l1, rup.Lit(v(p2, h), true)})
			}
		}
	}
	return CNF{NumVars: pigeons * holes, Clauses: clauses}
}

// SchurCNF encodes whether {1..n} admits a coloring with colors avoiding
// monochromatic solutions to x + y = z. When weak is true, only pairwise
// distinct triples (x < y < z) are forbidden. When wlogFirstZero is true,
// the symmetry-breaking unit clause [v_{1,0}] is appended.
func SchurCNF(n, colors int, weak, wlogFirstZero bool) CNF {
	f, err := GeneralizedRadoCNF(n, colors, 1, 1, 1, 0, weak, wlogFirstZero)
	if err != nil {
		panic(fmt.Sprintf("sat: SchurCNF(%d,%d): %v", n, colors, err))
	}
	return f
}

// SchurSymClauses returns the WLOG symmetry-breaking clause [v_{1,0}]
// (color(1) = 0) for color-permutation-symmetric Schur formulas.
func SchurSymClauses(n, colors int) []rup.Clause {
	return RadoSymClauses(n, colors)
}

// RadoSymClauses returns the WLOG symmetry-breaking clause [v_{1,0}]
// (color(1) = 0) for color-permutation-symmetric Rado formulas.
func RadoSymClauses(n, colors int) []rup.Clause {
	if n < 1 || colors < 1 {
		return nil
	}
	return []rup.Clause{{rup.Lit(colorVar(1, 0, colors), false)}}
}

func bigFitsInt64(x *big.Int) bool {
	return x.IsInt64()
}

func bigLinearBounds(coeff, n int64) (minVal, maxVal *big.Int) {
	bC := big.NewInt(coeff)
	b1 := big.NewInt(coeff)
	bN := new(big.Int).Mul(bC, big.NewInt(n))
	if coeff >= 0 {
		return b1, bN
	}
	return bN, b1
}

// checkRadoOverflow verifies that all intermediate int64 values needed to
// evaluate a*x + b*y + d and c*z over 1 <= x, y, z <= n fit in int64.
func checkRadoOverflow(n, a, b, c, d int) error {
	n64 := int64(n)
	aMin, aMax := bigLinearBounds(int64(a), n64)
	bMin, bMax := bigLinearBounds(int64(b), n64)
	cMin, cMax := bigLinearBounds(int64(c), n64)

	abMin := new(big.Int).Add(aMin, bMin)
	abMax := new(big.Int).Add(aMax, bMax)
	bD := big.NewInt(int64(d))
	lhsMin := new(big.Int).Add(abMin, bD)
	lhsMax := new(big.Int).Add(abMax, bD)

	checks := []struct {
		name string
		val  *big.Int
	}{
		{"a*x min", aMin}, {"a*x max", aMax},
		{"b*y min", bMin}, {"b*y max", bMax},
		{"a*x+b*y min", abMin}, {"a*x+b*y max", abMax},
		{"a*x+b*y+d min", lhsMin}, {"a*x+b*y+d max", lhsMax},
		{"c*z min", cMin}, {"c*z max", cMax},
	}
	for _, ck := range checks {
		if !bigFitsInt64(ck.val) {
			return fmt.Errorf("sat: Rado int64 overflow in %s=%s (n=%d a=%d b=%d c=%d d=%d)", ck.name, ck.val.String(), n, a, b, c, d)
		}
	}
	return nil
}

// GeneralizedRadoCNF encodes whether {1..n} admits a coloring with colors
// avoiding monochromatic solutions to a*x + b*y + d = c*z (1 <= x, y, z <= n).
// Uses v_{i,c} = (i-1)*colors + c, deduplicates unordered forbidden triples
// (and y >= x when a == b), enforces
// pairwise distinct x, y, z when distinct is true, and optionally adds the WLOG
// unit clause [v_{1,0}]. Returns an error on invalid bounds or int64 overflow.
func GeneralizedRadoCNF(n, colors, a, b, c, d int, distinct, wlogFirstZero bool) (CNF, error) {
	if n < 0 || colors < 0 {
		return CNF{}, fmt.Errorf("sat: invalid Rado parameters n=%d colors=%d", n, colors)
	}
	if n == 0 {
		return CNF{NumVars: 0}, nil
	}
	if colors == 0 {
		return CNF{NumVars: 0, Clauses: []rup.Clause{{}}}, nil
	}
	if n > (math.MaxInt32/2)/colors {
		return CNF{}, fmt.Errorf("sat: Rado variable count overflows int32 literal encoding (n=%d colors=%d)", n, colors)
	}
	if err := checkRadoOverflow(n, a, b, c, d); err != nil {
		return CNF{}, err
	}

	numVars := n * colors
	var clauses []rup.Clause
	addColoringClauses(&clauses, n, colors)

	seen := make(map[[3]int]struct{})
	emitForbidden := func(x, y, z int) {
		if distinct && (x == y || x == z || y == z) {
			return
		}
		var uniq [3]int
		m := 0
		uniq[m] = x
		m++
		if y != x {
			uniq[m] = y
			m++
		}
		if z != x && z != y {
			uniq[m] = z
			m++
		}
		key := uniq
		if m >= 2 && key[0] > key[1] {
			key[0], key[1] = key[1], key[0]
		}
		if m == 3 {
			if key[1] > key[2] {
				key[1], key[2] = key[2], key[1]
			}
			if key[0] > key[1] {
				key[0], key[1] = key[1], key[0]
			}
		}
		if _, dup := seen[key]; dup {
			return
		}
		seen[key] = struct{}{}
		for col := 0; col < colors; col++ {
			cl := make(rup.Clause, m)
			for i := 0; i < m; i++ {
				cl[i] = rup.Lit(colorVar(uniq[i], col, colors), true)
			}
			clauses = append(clauses, cl)
		}
	}

	a64, b64, c64, d64, n64 := int64(a), int64(b), int64(c), int64(d), int64(n)
	for x := 1; x <= n; x++ {
		ax := a64 * int64(x)
		yStart := 1
		if a == b {
			yStart = x
		}
		for y := yStart; y <= n; y++ {
			lhs := ax + b64*int64(y) + d64
			if c64 == 0 {
				if lhs == 0 {
					for z := 1; z <= n; z++ {
						emitForbidden(x, y, z)
					}
				}
				continue
			}
			if lhs%c64 != 0 {
				continue
			}
			if lhs == math.MinInt64 && c64 == -1 {
				continue
			}
			z64 := lhs / c64
			if z64 < 1 || z64 > n64 {
				continue
			}
			emitForbidden(x, y, int(z64))
		}
	}

	if wlogFirstZero {
		clauses = append(clauses, RadoSymClauses(n, colors)...)
	}

	return CNF{NumVars: numVars, Clauses: clauses}, nil
}

// VanDerWaerdenCNF encodes whether {1..n} admits a coloring with colors
// avoiding monochromatic arithmetic progressions of length k.
func VanDerWaerdenCNF(n, colors, k int) CNF {
	if colors <= 0 {
		if n <= 0 {
			return CNF{NumVars: 0}
		}
		return CNF{NumVars: 0, Clauses: []rup.Clause{{}}}
	}
	ks := make([]int, colors)
	for i := range ks {
		ks[i] = k
	}
	return VanDerWaerdenAsymCNF(n, ks)
}

// VanDerWaerdenAsymCNF encodes whether {1..n} admits a len(ks)-coloring
// where color c avoids any monochromatic arithmetic progression of length ks[c].
// Variables use v_{i,c} = (i-1)*len(ks) + c.
func VanDerWaerdenAsymCNF(n int, ks []int) CNF {
	colors := len(ks)
	if n <= 0 {
		return CNF{NumVars: 0}
	}
	if colors == 0 {
		return CNF{NumVars: 0, Clauses: []rup.Clause{{}}}
	}
	var clauses []rup.Clause
	addColoringClauses(&clauses, n, colors)

	for c, k := range ks {
		if k <= 0 {
			continue
		}
		if k == 1 {
			for i := 1; i <= n; i++ {
				clauses = append(clauses, rup.Clause{rup.Lit(colorVar(i, c, colors), true)})
			}
			continue
		}
		if k > n {
			continue
		}
		span := k - 1
		for a := 1; a <= n; a++ {
			maxStep := (n - a) / span
			for step := 1; step <= maxStep; step++ {
				cl := make(rup.Clause, k)
				for j := 0; j < k; j++ {
					cl[j] = rup.Lit(colorVar(a+j*step, c, colors), true)
				}
				clauses = append(clauses, cl)
			}
		}
	}

	return CNF{NumVars: n * colors, Clauses: clauses}
}

// GraphColorCNF encodes proper k-coloring of a 0-indexed undirected graph on
// n vertices with the given edges. Panics if any edge endpoint is outside [0, n).
func GraphColorCNF(n int, edges [][2]int, k int) CNF {
	if n <= 0 {
		return CNF{NumVars: 0}
	}
	if k <= 0 {
		return CNF{NumVars: 0, Clauses: []rup.Clause{{}}}
	}
	var clauses []rup.Clause
	for u := 0; u < n; u++ {
		atLeast := make(rup.Clause, k)
		for c := 0; c < k; c++ {
			atLeast[c] = rup.Lit(u*k+c, false)
		}
		clauses = append(clauses, atLeast)
		for c1 := 0; c1 < k; c1++ {
			l1 := rup.Lit(u*k+c1, true)
			for c2 := c1 + 1; c2 < k; c2++ {
				clauses = append(clauses, rup.Clause{l1, rup.Lit(u*k+c2, true)})
			}
		}
	}
	for _, e := range edges {
		u, v := e[0], e[1]
		if u < 0 || u >= n || v < 0 || v >= n {
			panic(fmt.Sprintf("sat: GraphColorCNF edge (%d,%d) out of range for n=%d", u, v, n))
		}
		if u == v {
			for c := 0; c < k; c++ {
				clauses = append(clauses, rup.Clause{rup.Lit(u*k+c, true)})
			}
			continue
		}
		for c := 0; c < k; c++ {
			clauses = append(clauses, rup.Clause{
				rup.Lit(u*k+c, true),
				rup.Lit(v*k+c, true),
			})
		}
	}
	return CNF{NumVars: n * k, Clauses: clauses}
}

// ExportDIMACS serializes f in standard DIMACS CNF format and writes it to path,
// creating parent directories as needed.
func ExportDIMACS(f CNF, path string) error {
	if path == "" {
		return fmt.Errorf("sat: ExportDIMACS empty path")
	}
	dir := filepath.Dir(path)
	if dir != "" && dir != "." {
		if err := os.MkdirAll(dir, 0o755); err != nil {
			return fmt.Errorf("sat: ExportDIMACS mkdir %q: %w", dir, err)
		}
	}
	if err := os.WriteFile(path, []byte(FormatDIMACS(f)), 0o644); err != nil {
		return fmt.Errorf("sat: ExportDIMACS write %q: %w", path, err)
	}
	return nil
}
