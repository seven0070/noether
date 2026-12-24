package vade

import (
	"fmt"
	"sort"
)

// MineLinearFormula inspects verified exact values (shift -> exactValue) and
// attempts to extract a clean linear law f(s) = M*s + B holding for all s >= c0.
//
// It requires at least minSupport (default 4) consecutive or verified points in
// the tail [c0..maxShift], respects FailureMemory, and reports any boundary
// counterexamples (for instance c = 0 failing a law that holds for c >= 1).
func MineLinearFormula(family string, exact map[int]int, mem *FailureMemory, minSupport int) (best *Conjecture, refuted []Counterexample) {
	if minSupport <= 0 {
		minSupport = 4
	}
	if len(exact) < minSupport {
		return nil, nil
	}
	shifts := make([]int, 0, len(exact))
	for s := range exact {
		shifts = append(shifts, s)
	}
	sort.Ints(shifts)

	// Fit line from the two largest shifts (the asymptotic tail).
	n := len(shifts)
	s1, s2 := shifts[n-2], shifts[n-1]
	y1, y2 := exact[s1], exact[s2]
	ds := s2 - s1
	dy := y2 - y1
	if ds == 0 || dy%ds != 0 {
		return nil, nil
	}
	slope := dy / ds
	intercept := y1 - slope*s1

	// Walk backwards to find the smallest c0 from which ALL points >= c0 match.
	firstMatchIdx := n - 2
	for i := n - 3; i >= 0; i-- {
		s := shifts[i]
		if slope*s+intercept == exact[s] {
			firstMatchIdx = i
		} else {
			break
		}
	}
	support := n - firstMatchIdx
	if support < minSupport {
		return nil, nil
	}
	c0 := shifts[firstMatchIdx]

	// Any point strictly below c0 that disagrees is a verified boundary counterexample
	// to extending the formula down to shifts[0].
	formulaDesc := FormatLinear(slope, intercept)
	for i := 0; i < firstMatchIdx; i++ {
		s := shifts[i]
		pred := slope*s + intercept
		act := exact[s]
		if pred != act {
			refuted = append(refuted, Counterexample{
				Family:      family,
				FormulaDesc: fmt.Sprintf("%s (for c >= %d)", formulaDesc, shifts[0]),
				Shift:       s,
				Predicted:   pred,
				Actual:      act,
				Reason:      fmt.Sprintf("boundary exception at c=%d: formula predicts %d but certified exact value is %d", s, pred, act),
			})
		}
	}

	conj := &Conjecture{
		ID:           fmt.Sprintf("%s_linear_%dc_%d_ge%d", family, slope, intercept, c0),
		Family:       family,
		FormulaType:  "linear",
		Slope:        slope,
		Intercept:    intercept,
		MinShift:     c0,
		SupportCount: support,
		Status:       "VERIFIED_FINITE",
	}
	if cx := mem.ContradictedBy(*conj); cx != nil {
		conj.Status = "REFUTED"
		conj.Counterexample = cx
		return nil, append(refuted, *cx)
	}
	return conj, refuted
}

// FormatLinear formats M*c + B nicely.
func FormatLinear(m, b int) string {
	switch {
	case b == 0:
		return fmt.Sprintf("%d*c", m)
	case b > 0:
		return fmt.Sprintf("%d*c + %d", m, b)
	default:
		return fmt.Sprintf("%d*c - %d", m, -b)
	}
}

// CanonicalizeColoring relabels colors in order of first appearance (0, 1, 2, ...).
func CanonicalizeColoring(col []int) []int {
	if len(col) == 0 {
		return nil
	}
	perm := make(map[int]int)
	next := 0
	out := make([]int, len(col))
	for i, c := range col {
		mapped, ok := perm[c]
		if !ok {
			mapped = next
			perm[c] = mapped
			next++
		}
		out[i] = mapped
	}
	return out
}

type colorBlock struct {
	color int
	lo    int // 1-indexed inclusive
	hi    int // 1-indexed inclusive
}

func compressBlocks(col []int) []colorBlock {
	if len(col) == 0 {
		return nil
	}
	canon := CanonicalizeColoring(col)
	var blocks []colorBlock
	cur := colorBlock{color: canon[0], lo: 1, hi: 1}
	for i := 1; i < len(canon); i++ {
		if canon[i] == cur.color {
			cur.hi = i + 1
		} else {
			blocks = append(blocks, cur)
			cur = colorBlock{color: canon[i], lo: i + 1, hi: i + 1}
		}
	}
	blocks = append(blocks, cur)
	return blocks
}

// ExtractAffineIntervals inspects verified SAT avoiding colorings across shifts >= minShift,
// compresses each coloring into monochrome blocks, and fits exact integer affine interval
// endpoints [lo_m*c + lo_b, hi_m*c + hi_b] matching 100% of the observed colorings.
func ExtractAffineIntervals(colorings map[int][]int, minShift int) ([]AffineInterval, bool) {
	var shifts []int
	for s, col := range colorings {
		if s >= minShift && len(col) > 0 {
			shifts = append(shifts, s)
		}
	}
	if len(shifts) < 2 {
		return nil, false
	}
	sort.Ints(shifts)

	refBlocks := compressBlocks(colorings[shifts[0]])
	if len(refBlocks) == 0 || len(refBlocks) > 16 {
		return nil, false
	}
	allBlocks := make([][]colorBlock, len(shifts))
	allBlocks[0] = refBlocks
	for idx := 1; idx < len(shifts); idx++ {
		b := compressBlocks(colorings[shifts[idx]])
		if len(b) != len(refBlocks) {
			return nil, false
		}
		for k := range b {
			if b[k].color != refBlocks[k].color {
				return nil, false
			}
		}
		allBlocks[idx] = b
	}

	s0, s1 := shifts[0], shifts[1]
	ds := s1 - s0
	if ds == 0 {
		return nil, false
	}
	intervals := make([]AffineInterval, len(refBlocks))
	for k := range refBlocks {
		dLo := allBlocks[1][k].lo - allBlocks[0][k].lo
		dHi := allBlocks[1][k].hi - allBlocks[0][k].hi
		if dLo%ds != 0 || dHi%ds != 0 {
			return nil, false
		}
		loM := dLo / ds
		loB := allBlocks[0][k].lo - loM*s0
		hiM := dHi / ds
		hiB := allBlocks[0][k].hi - hiM*s0
		// Verify fit across ALL observed shifts.
		for idx, s := range shifts {
			if loM*s+loB != allBlocks[idx][k].lo || hiM*s+hiB != allBlocks[idx][k].hi {
				return nil, false
			}
		}
		intervals[k] = AffineInterval{
			Color: refBlocks[k].color,
			LoM:   loM,
			LoB:   loB,
			HiM:   hiM,
			HiB:   hiB,
		}
	}
	return intervals, true
}
