package dim

import (
	"fmt"
	"math/big"
	"sort"
	"strings"
)

// BuckinghamPi computes an exact rational nullspace basis of the dimension matrix
// for the given named variables and dimension vectors using Gauss-Jordan RREF over Q.
// Each basis vector is reduced to a primitive integer vector with a positive leading
// entry and kernel-verified to satisfy A * e = 0 exactly.
func BuckinghamPi(names []string, dims []Vec) (*PiResult, error) {
	if len(names) != len(dims) {
		return nil, fmt.Errorf("dim: buckingham_pi name/dim length mismatch: %d vs %d", len(names), len(dims))
	}
	n := len(names)
	if n == 0 {
		return nil, fmt.Errorf("dim: buckingham_pi requires at least one variable")
	}
	seen := make(map[string]struct{}, n)
	for _, name := range names {
		if _, dup := seen[name]; dup {
			return nil, fmt.Errorf("dim: buckingham_pi duplicate variable name %q", name)
		}
		seen[name] = struct{}{}
	}

	canon := make([]Vec, n)
	customSet := make(map[uint16]struct{})
	var siActive [NumSI]bool
	for j, d := range dims {
		c := d.Canonical()
		canon[j] = c
		for i := 0; i < NumSI; i++ {
			if c.SI[i] != nil {
				siActive[i] = true
			}
		}
		for _, cd := range c.Custom {
			customSet[cd.ID] = struct{}{}
		}
	}

	// Collect active custom dimension IDs in sorted order.
	var customIDs []uint16
	for id := range customSet {
		customIDs = append(customIDs, id)
	}
	sort.Slice(customIDs, func(i, j int) bool { return customIDs[i] < customIDs[j] })

	// Build original exact dimension matrix A (m x n) over Q.
	var orig [][]*big.Rat
	for i := 0; i < NumSI; i++ {
		if !siActive[i] {
			continue
		}
		row := make([]*big.Rat, n)
		for j := 0; j < n; j++ {
			if canon[j].SI[i] != nil {
				row[j] = new(big.Rat).Set(canon[j].SI[i])
			} else {
				row[j] = new(big.Rat)
			}
		}
		orig = append(orig, row)
	}
	for _, cid := range customIDs {
		row := make([]*big.Rat, n)
		for j := 0; j < n; j++ {
			val := new(big.Rat)
			for _, cd := range canon[j].Custom {
				if cd.ID == cid {
					val.Set(cd.Exp)
					break
				}
			}
			row[j] = val
		}
		orig = append(orig, row)
	}

	m := len(orig)
	// Clone into working matrix R for Gauss-Jordan elimination.
	R := make([][]*big.Rat, m)
	for i := 0; i < m; i++ {
		R[i] = make([]*big.Rat, n)
		for j := 0; j < n; j++ {
			R[i][j] = new(big.Rat).Set(orig[i][j])
		}
	}

	// Exact Gauss-Jordan RREF over Q.
	pivotCols := make([]int, 0, m)
	isPivot := make([]bool, n)
	row := 0
	for col := 0; col < n && row < m; col++ {
		piv := -1
		for r := row; r < m; r++ {
			if R[r][col].Sign() != 0 {
				piv = r
				break
			}
		}
		if piv == -1 {
			continue
		}
		if piv != row {
			R[row], R[piv] = R[piv], R[row]
		}
		// Scale pivot row so pivot entry == 1.
		pivVal := new(big.Rat).Set(R[row][col])
		for c := col; c < n; c++ {
			R[row][c].Quo(R[row][c], pivVal)
		}
		// Eliminate column from all other rows.
		tmp := new(big.Rat)
		for r := 0; r < m; r++ {
			if r == row || R[r][col].Sign() == 0 {
				continue
			}
			factor := new(big.Rat).Set(R[r][col])
			for c := col; c < n; c++ {
				tmp.Mul(factor, R[row][c])
				R[r][c].Sub(R[r][c], tmp)
			}
		}
		pivotCols = append(pivotCols, col)
		isPivot[col] = true
		row++
	}

	rank := len(pivotCols)
	freeCols := make([]int, 0, n-rank)
	for col := 0; col < n; col++ {
		if !isPivot[col] {
			freeCols = append(freeCols, col)
		}
	}

	groups := make([][]*big.Rat, 0, len(freeCols))
	formatted := make([]string, 0, len(freeCols))
	normalized := make([]string, 0, len(freeCols))

	for _, fc := range freeCols {
		vec := make([]*big.Rat, n)
		for j := 0; j < n; j++ {
			vec[j] = new(big.Rat)
		}
		vec[fc].SetInt64(1)
		for pr, pc := range pivotCols {
			if R[pr][fc].Sign() != 0 {
				vec[pc].Neg(R[pr][fc])
			}
		}
		vec = normalizePrimitivePositive(vec)

		// Kernel-check A * vec == 0 exactly.
		if err := verifyNullspace(orig, vec); err != nil {
			return nil, fmt.Errorf("dim: buckingham_pi verification failed: %w", err)
		}

		groups = append(groups, vec)
		formatted = append(formatted, formatPiGroup(names, vec))
		normalized = append(normalized, formatPiGroup(names, normalizeLeadingOne(vec)))
	}

	return &PiResult{
		Rank:       rank,
		Groups:     groups,
		Formatted:  formatted,
		Normalized: normalized,
	}, nil
}

func bigLCM(a, b *big.Int) *big.Int {
	if a.Sign() == 0 || b.Sign() == 0 {
		return big.NewInt(0)
	}
	g := new(big.Int).GCD(nil, nil, a, b)
	q := new(big.Int).Quo(a, g)
	res := new(big.Int).Mul(q, b)
	if res.Sign() < 0 {
		res.Neg(res)
	}
	return res
}

func normalizePrimitivePositive(vec []*big.Rat) []*big.Rat {
	lcm := big.NewInt(1)
	for _, r := range vec {
		if r.Sign() != 0 {
			lcm = bigLCM(lcm, r.Denom())
		}
	}
	ints := make([]*big.Int, len(vec))
	gcd := big.NewInt(0)
	lcmRat := new(big.Rat).SetInt(lcm)
	tmp := new(big.Rat)
	for i, r := range vec {
		if r.Sign() == 0 {
			ints[i] = big.NewInt(0)
			continue
		}
		tmp.Mul(r, lcmRat)
		ints[i] = new(big.Int).Set(tmp.Num())
		absVal := new(big.Int).Abs(ints[i])
		if gcd.Sign() == 0 {
			gcd.Set(absVal)
		} else {
			gcd.GCD(nil, nil, gcd, absVal)
		}
	}
	if gcd.Sign() == 0 {
		gcd.SetInt64(1)
	}
	signFlip := false
	for _, v := range ints {
		if v.Sign() != 0 {
			if v.Sign() < 0 {
				signFlip = true
			}
			break
		}
	}
	out := make([]*big.Rat, len(vec))
	for i, v := range ints {
		q := new(big.Int).Quo(v, gcd)
		if signFlip {
			q.Neg(q)
		}
		out[i] = new(big.Rat).SetInt(q)
	}
	return out
}

func normalizeLeadingOne(vec []*big.Rat) []*big.Rat {
	var lead *big.Rat
	for _, r := range vec {
		if r.Sign() != 0 {
			lead = r
			break
		}
	}
	if lead == nil {
		return vec
	}
	out := make([]*big.Rat, len(vec))
	for i, r := range vec {
		out[i] = new(big.Rat).Quo(r, lead)
	}
	return out
}

func verifyNullspace(orig [][]*big.Rat, vec []*big.Rat) error {
	sum := new(big.Rat)
	prod := new(big.Rat)
	for i, row := range orig {
		sum.SetInt64(0)
		for j, entry := range row {
			if entry.Sign() == 0 || vec[j].Sign() == 0 {
				continue
			}
			prod.Mul(entry, vec[j])
			sum.Add(sum, prod)
		}
		if sum.Sign() != 0 {
			return fmt.Errorf("row %d residual = %s", i, sum.RatString())
		}
	}
	return nil
}

func formatPiGroup(names []string, exps []*big.Rat) string {
	var parts []string
	for i, e := range exps {
		if e.Sign() == 0 {
			continue
		}
		parts = append(parts, fmt.Sprintf("%s^%s", names[i], e.RatString()))
	}
	if len(parts) == 0 {
		return "1"
	}
	return strings.Join(parts, " * ")
}
