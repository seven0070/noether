package vade

import (
	"bytes"
	"context"
	"fmt"
	"math/bits"
	"os"
	"os/exec"
	"path/filepath"
	"sort"
	"strings"
	"time"

	"noether/internal/drat"
	"noether/internal/oracle"
)

// GreedyAvoidingColoring constructs a canonical minimal-color avoiding 3-coloring
// on {1..N} for a*x + b*y + s = d*z (distinct or ordinary) by assigning each i
// the smallest color in {0..colors-1} that does not complete a monochromatic
// solution with already-colored values in {1..i-1}. Returns (coloring, true) if
// all {1..N} were colored without conflict.
func GreedyAvoidingColoring(n, colors, a, b, d, s int, distinct bool) ([]int, bool) {
	if n <= 0 || colors <= 0 || d <= 0 {
		return nil, false
	}
	col := make([]int, n+1) // 1-indexed; col[i] = -1 means unassigned
	for i := range col {
		col[i] = -1
	}
	for i := 1; i <= n; i++ {
		forbid := 0
		// Check if i can be z: a*x + b*y + s = d*i with 1 <= x, y < i.
		// Also check if i can be x or y when a*x + b*y + s = d*z with other two < i.
		// Case 1: i = z => a*x + b*y = d*i - s
		rhs := d*i - s
		for x := 1; x < i; x++ {
			rem := rhs - a*x
			if rem > 0 && rem%b == 0 {
				y := rem / b
				if y >= 1 && y < i && col[x] == col[y] {
					if !distinct || (x != y && x != i && y != i) {
						forbid |= 1 << col[x]
					}
				}
			}
		}
		// Case 2: i = x, y < i, z < i => d*z = a*i + b*y + s (only possible if d > a or s < 0)
		for y := 1; y < i; y++ {
			num := a*i + b*y + s
			if num > 0 && num%d == 0 {
				z := num / d
				if z >= 1 && z < i && col[y] == col[z] {
					if !distinct || (i != y && i != z && y != z) {
						forbid |= 1 << col[y]
					}
				}
			}
		}
		// Case 3: i = y, x < i, z < i
		for x := 1; x < i; x++ {
			num := a*x + b*i + s
			if num > 0 && num%d == 0 {
				z := num / d
				if z >= 1 && z < i && col[x] == col[z] {
					if !distinct || (x != i && x != z && i != z) {
						forbid |= 1 << col[x]
					}
				}
			}
		}
		// Case 4 (ordinary only): x = y = i, z < i or z = i
		if !distinct {
			num := (a+b)*i + s
			if num > 0 && num%d == 0 {
				z := num / d
				if z >= 1 && z < i {
					forbid |= 1 << col[z]
				} else if z == i {
					return nil, false
				}
			}
		}

		chosen := -1
		if i > 1 {
			prev := col[i-1]
			if prev >= 0 && (forbid&(1<<prev)) == 0 {
				chosen = prev
			}
		}
		if chosen < 0 {
			for c := 0; c < colors; c++ {
				if (forbid & (1 << c)) == 0 {
					chosen = c
					break
				}
			}
		}
		if chosen < 0 {
			return nil, false
		}
		col[i] = chosen
	}
	return col[1:], true
}

// VerifyIntervalsFinite checks that intervals partition {1..M*c+B-1} and avoid
// all monochromatic solutions to a*x + b*y + c = d*z for every c in [c0..c0+span].
func VerifyIntervalsFinite(ivs []AffineInterval, f FamilySpec, m, b, c0, span int) bool {
	if len(ivs) == 0 {
		return false
	}
	d := f.EffectiveD()
	for c := c0; c <= c0+span; c++ {
		n := m*c + b - 1
		if n < 1 {
			return false
		}
		col := make([]int, n+1)
		for i := range col {
			col[i] = -1
		}
		for _, iv := range ivs {
			lo, hi := iv.EvalLo(c), iv.EvalHi(c)
			if lo < 1 || hi > n || lo > hi || iv.Color < 0 || iv.Color >= f.Colors {
				return false
			}
			for i := lo; i <= hi; i++ {
				if col[i] != -1 {
					return false // overlap
				}
				col[i] = iv.Color
			}
		}
		for i := 1; i <= n; i++ {
			if col[i] == -1 {
				return false // gap
			}
		}
		for x := 1; x <= n; x++ {
			for y := 1; y <= n; y++ {
				if col[x] != col[y] {
					continue
				}
				num := f.A*x + f.B*y + f.EffectiveShiftStep()*c
				if num <= 0 || num%d != 0 {
					continue
				}
				z := num / d
				if z < 1 || z > n {
					continue
				}
				if f.Distinct && (x == y || x == z || y == z) {
					continue
				}
				if col[z] == col[x] {
					return false
				}
			}
		}
	}
	return true
}

// DiscoverAffineIntervals attempts to obtain a clean affine interval lower-bound
// coloring for {1..M*c+B-1}, first from explicit intervals, then from greedy
// canonical colorings, then from verified SAT colorings.
func DiscoverAffineIntervals(spec LiftSpec) ([]AffineInterval, bool) {
	if len(spec.Intervals) > 0 {
		if VerifyIntervalsFinite(spec.Intervals, spec.Family, spec.Slope, spec.Intercept, spec.MinShift, 6) {
			return spec.Intervals, true
		}
	}
	// Try greedy canonical colorings on c0..c0+3 (produces minimal-block palindromic colorings).
	greedy := make(map[int][]int)
	d := spec.Family.EffectiveD()
	step := spec.Family.EffectiveShiftStep()
	for c := spec.MinShift; c <= spec.MinShift+3; c++ {
		n := spec.Slope*c + spec.Intercept - 1
		if n <= 0 {
			continue
		}
		if col, ok := GreedyAvoidingColoring(n, spec.Family.Colors, spec.Family.A, spec.Family.B, d, step*c, spec.Family.Distinct); ok {
			greedy[c] = col
		}
	}
	if ivs, ok := ExtractAffineIntervals(greedy, spec.MinShift); ok {
		if VerifyIntervalsFinite(ivs, spec.Family, spec.Slope, spec.Intercept, spec.MinShift, 8) {
			return ivs, true
		}
	}
	// Fallback: try verified SAT colorings passed in spec.Colorings.
	if len(spec.Colorings) >= 2 {
		if ivs, ok := ExtractAffineIntervals(spec.Colorings, spec.MinShift); ok {
			if VerifyIntervalsFinite(ivs, spec.Family, spec.Slope, spec.Intercept, spec.MinShift, 8) {
				return ivs, true
			}
		}
	}
	return nil, false
}

// affPt represents the affine integer expression a*c + b.
type affPt struct {
	a int
	b int
}

func (p affPt) eval(c int) int { return p.a*c + p.b }

func inBoundsAlways(p affPt, m, b, c0 int) bool {
	if p.a < 0 || p.a > m {
		return false
	}
	v0 := p.eval(c0)
	max0 := m*c0 + b
	return v0 >= 1 && v0 <= max0
}

func distinctAlways(p1, p2 affPt, c0 int) bool {
	if p1.a == p2.a {
		return p1.b != p2.b
	}
	if p1.a < p2.a {
		if p1.eval(c0) < p2.eval(c0) {
			return true
		}
		if p1.b > p2.b && (p1.b-p2.b)%(p2.a-p1.a) != 0 {
			return true
		}
		return false
	}
	return distinctAlways(p2, p1, c0)
}

type symTriple struct {
	i, j, k int // indices into pts; satisfies A*pts[i] + B*pts[j] + step*c = D*pts[k] for all c >= c0
}

func buildSymbolicTriples(pts []affPt, f FamilySpec, c0 int) []symTriple {
	idx := make(map[affPt]int, len(pts))
	for i, p := range pts {
		idx[p] = i
	}
	d := f.EffectiveD()
	step := f.EffectiveShiftStep()
	seen := make(map[[3]int]struct{})
	var triples []symTriple
	for i, p1 := range pts {
		jStart := 0
		if f.A == f.B {
			jStart = i
		}
		for j := jStart; j < len(pts); j++ {
			if f.Distinct && i == j {
				continue
			}
			p2 := pts[j]
			na := f.A*p1.a + f.B*p2.a + step
			nb := f.A*p1.b + f.B*p2.b
			if na%d != 0 || nb%d != 0 {
				continue
			}
			p3 := affPt{a: na / d, b: nb / d}
			k, ok := idx[p3]
			if !ok {
				continue
			}
			if f.Distinct {
				if !distinctAlways(p1, p2, c0) || !distinctAlways(p1, p3, c0) || !distinctAlways(p2, p3, c0) {
					continue
				}
			}
			key := [3]int{i, j, k}
			if _, dup := seen[key]; dup {
				continue
			}
			seen[key] = struct{}{}
			triples = append(triples, symTriple{i: i, j: j, k: k})
		}
	}
	return triples
}

func writeSymbolicCNF(path string, numPts, colors int, triples []symTriple, wlog bool, w0, w1 int) error {
	var clauses [][]int
	// At-least-one and at-most-one color per point (1-indexed vars: i*colors + col + 1).
	for i := 0; i < numPts; i++ {
		atLeast := make([]int, colors)
		for c := 0; c < colors; c++ {
			atLeast[c] = i*colors + c + 1
		}
		clauses = append(clauses, atLeast)
		for c1 := 0; c1 < colors; c1++ {
			for c2 := c1 + 1; c2 < colors; c2++ {
				clauses = append(clauses, []int{-(i*colors + c1 + 1), -(i*colors + c2 + 1)})
			}
		}
	}
	// Forbidden monochrome triples (deduplicating repeated point indices for ordinary x=y).
	for _, tr := range triples {
		uniq := []int{tr.i}
		if tr.j != tr.i {
			uniq = append(uniq, tr.j)
		}
		if tr.k != tr.i && tr.k != tr.j {
			uniq = append(uniq, tr.k)
		}
		for c := 0; c < colors; c++ {
			cl := make([]int, len(uniq))
			for idx, p := range uniq {
				cl[idx] = -(p*colors + c + 1)
			}
			clauses = append(clauses, cl)
		}
	}
	if wlog && numPts >= 2 && colors == 3 {
		clauses = append(clauses, []int{w0*colors + 0 + 1})
		clauses = append(clauses, []int{-(w1*colors + 2 + 1)})
	}
	var sb strings.Builder
	fmt.Fprintf(&sb, "p cnf %d %d\n", numPts*colors, len(clauses))
	for _, cl := range clauses {
		for _, lit := range cl {
			fmt.Fprintf(&sb, "%d ", lit)
		}
		sb.WriteString("0\n")
	}
	return os.WriteFile(path, []byte(sb.String()), 0o644)
}

func solveSymbolicUNSAT(ctx context.Context, binPath, backendName, cnfPath, workDir string, timeout time.Duration, crossCheck bool) (bool, *oracle.SATResult, error) {
	res, err := oracle.RunExternalSAT(ctx, binPath, backendName, cnfPath, oracle.SATOptions{
		Timeout:    timeout,
		CrossCheck: crossCheck,
		WorkDir:    workDir,
	})
	if err != nil {
		return false, nil, err
	}
	return res.Status == "UNSAT" && res.VerifiedByTCB, res, nil
}

// isUnsatFast performs a proof-free exploratory UNSAT check (exit code 20)
// strictly for shrinking candidate point sets during core minimization.
// The final selected core is ALWAYS verified independently by internal/drat + drat-trim.
func isUnsatFast(ctx context.Context, binPath, backendName, cnfPath string, timeout time.Duration) bool {
	rctx, cancel := context.WithTimeout(ctx, timeout)
	defer cancel()
	lower := strings.ToLower(backendName)
	var args []string
	switch {
	case strings.Contains(lower, "kissat"):
		args = []string{"-q", "-n", cnfPath}
	case strings.Contains(lower, "cadical"):
		args = []string{"-q", "-n", cnfPath}
	default:
		args = []string{cnfPath}
	}
	cmd := exec.CommandContext(rctx, binPath, args...)
	err := cmd.Run()
	if exitErr, ok := err.(*exec.ExitError); ok {
		return exitErr.ExitCode() == 20
	}
	return false
}

func shrinkViaDratTrimCore(ctx context.Context, dtPath, cnfPath, dratPath string, pts []affPt, colors int, workDir string) []affPt {
	coreCNF := filepath.Join(workDir, "sym_core.cnf")
	_ = os.Remove(coreCNF)
	_ = exec.CommandContext(ctx, dtPath, cnfPath, dratPath, "-c", coreCNF).Run()
	data, rerr := os.ReadFile(coreCNF)
	if rerr != nil {
		return pts
	}
	usedPts := make(map[int]bool)
	for _, line := range strings.Split(string(data), "\n") {
		line = strings.TrimSpace(line)
		if line == "" || strings.HasPrefix(line, "c") || strings.HasPrefix(line, "p") {
			continue
		}
		for _, tok := range strings.Fields(line) {
			var lit int
			if _, serr := fmt.Sscanf(tok, "%d", &lit); serr == nil && lit != 0 {
				if lit < 0 {
					lit = -lit
				}
				ptIdx := (lit - 1) / colors
				if ptIdx >= 0 && ptIdx < len(pts) {
					usedPts[ptIdx] = true
				}
			}
		}
	}
	if len(usedPts) == 0 || len(usedPts) >= len(pts) {
		return pts
	}
	var shrunk []affPt
	for i, p := range pts {
		if usedPts[i] {
			shrunk = append(shrunk, p)
		}
	}
	return shrunk
}

// extractMinimalSymbolicCore builds an affine grid over [1, M*c+B] for all c >= c0,
// finds a universal UNSAT proof via external SAT + drat-trim core extraction,
// and greedily minimizes the point set until every point is essential.
func extractMinimalSymbolicCore(ctx context.Context, spec LiftSpec, binPath, backendName, workDir string) ([]affPt, []symTriple, string, string, bool, bool, error) {
	m, b, c0 := spec.Slope, spec.Intercept, spec.MinShift
	timeout := time.Duration(spec.TimeoutSec) * time.Second
	if timeout <= 0 {
		timeout = 30 * time.Second
	}

	// Build candidate affine grid: a in [0..M], b in [0..B] (plus small negative offsets if needed).
	bMin := 0
	if b < 0 {
		bMin = b
	}
	bMax := b
	if bMax < 2 {
		bMax = 2
	}
	var grid []affPt
	for a := 0; a <= m; a++ {
		for bb := bMin; bb <= bMax; bb++ {
			p := affPt{a: a, b: bb}
			if inBoundsAlways(p, m, b, c0) {
				grid = append(grid, p)
			}
		}
	}
	if len(grid) == 0 {
		return nil, nil, "", "", false, false, fmt.Errorf("vade lift: empty affine grid for M=%d B=%d c0=%d", m, b, c0)
	}

	active := grid
	initWork := filepath.Join(workDir, "init_solve")
	_ = os.MkdirAll(initWork, 0o755)
	dtPath, _ := exec.LookPath("drat-trim")

	// Round 0: verify grid is UNSAT; run up to 3 fast drat-trim -c core-extraction passes!
	for round := 0; round < 3; round++ {
		triples := buildSymbolicTriples(active, spec.Family, c0)
		roundCNF := filepath.Join(workDir, fmt.Sprintf("sym_grid_%d.cnf", round))
		if err := writeSymbolicCNF(roundCNF, len(active), spec.Family.Colors, triples, false, 0, 1); err != nil {
			return nil, nil, "", "", false, false, err
		}
		unsat, initRes, err := solveSymbolicUNSAT(ctx, binPath, backendName, roundCNF, initWork, timeout, false)
		if err != nil {
			return nil, nil, "", "", false, false, fmt.Errorf("vade lift: symbolic SAT round %d failed: %w", round, err)
		}
		if !unsat {
			return nil, nil, "", "", false, false, fmt.Errorf("vade lift: symbolic affine grid (%d pts, %d triples) is SAT — cannot lift upper bound on this grid", len(active), len(triples))
		}
		if dtPath == "" || initRes.DRATPath == "" {
			break
		}
		shrunk := shrinkViaDratTrimCore(ctx, dtPath, roundCNF, initRes.DRATPath, active, spec.Family.Colors, workDir)
		if len(shrunk) >= len(active) {
			break
		}
		active = shrunk
	}

	// Fast greedy point minimization using proof-free UNSAT probes (final core is TCB+drat-trim verified below).
	// Strictly bounded by greedyDeadline so large grids never blow past LiftSpec.TimeoutSec!
	greedyBudget := timeout / 2
	if greedyBudget < 10*time.Second {
		greedyBudget = 10 * time.Second
	}
	greedyDeadline := time.Now().Add(greedyBudget)
	tryCNF := filepath.Join(workDir, "sym_try.cnf")
	for pass := 0; pass < 2; pass++ {
		if time.Now().After(greedyDeadline) || ctx.Err() != nil {
			break
		}
		removedAny := false
		for i := len(active) - 1; i >= 0; i-- {
			if time.Now().After(greedyDeadline) || ctx.Err() != nil {
				break
			}
			cand := make([]affPt, 0, len(active)-1)
			cand = append(cand, active[:i]...)
			cand = append(cand, active[i+1:]...)
			cTriples := buildSymbolicTriples(cand, spec.Family, c0)
			if err := writeSymbolicCNF(tryCNF, len(cand), spec.Family.Colors, cTriples, false, 0, 1); err != nil {
				continue
			}
			if isUnsatFast(ctx, binPath, backendName, tryCNF, 2*time.Second) {
				active = cand
				removedAny = true
			}
		}
		if !removedAny {
			break
		}
	}

	// Sort active points canonically by (a, b).
	sort.Slice(active, func(i, j int) bool {
		if active[i].a != active[j].a {
			return active[i].a < active[j].a
		}
		return active[i].b < active[j].b
	})
	minTriples := buildSymbolicTriples(active, spec.Family, c0)

	// Produce final double-verified symmetry-free CNF + DRAT certificate of the minimal core!
	coreCNFPath := filepath.Join(spec.OutDir, "core_universal.cnf")
	coreDRATPath := filepath.Join(spec.OutDir, "core_universal.drat")
	if err := os.MkdirAll(spec.OutDir, 0o755); err != nil {
		return nil, nil, "", "", false, false, err
	}
	if err := writeSymbolicCNF(coreCNFPath, len(active), spec.Family.Colors, minTriples, false, 0, 1); err != nil {
		return nil, nil, "", "", false, false, err
	}
	finalWork := filepath.Join(workDir, "final_core")
	_ = os.MkdirAll(finalWork, 0o755)
	ok, finalRes, err := solveSymbolicUNSAT(ctx, binPath, backendName, coreCNFPath, finalWork, timeout, true)
	if err != nil || !ok {
		return nil, nil, "", "", false, false, fmt.Errorf("vade lift: final core verification failed: %v", err)
	}
	dratBytes, err := os.ReadFile(finalRes.DRATPath)
	if err != nil {
		return nil, nil, "", "", false, false, err
	}
	if err := os.WriteFile(coreDRATPath, dratBytes, 0o644); err != nil {
		return nil, nil, "", "", false, false, err
	}
	return active, minTriples, coreCNFPath, coreDRATPath, finalRes.VerifiedByTCB, finalRes.CrossCheckOK, nil
}

// ---- Direct Pure-Kernel Lean 4 Proof Tree Builder (3-color DPLL + backward pruning) ----

type proofBinding struct {
	hid  int
	kind string // "elim", "elim_diag", "force"
	tid  int
	pos  int // 0, 1, 2
	col  int
	hx   int
	hy   int
	tgt  int
}

type proofBranch struct {
	col   int
	bhid  int
	child *proofNode
}

type proofNode struct {
	kind     string // "contra", "split", "step"
	tid      int
	col      int
	ha, hb, hc int
	v        int
	mode     string // "sp01", "sp02", "sp12", "sp012"
	hexcl    int
	branches []proofBranch
	bindings []proofBinding
	child    *proofNode
}

type factMeta struct {
	isEq bool
	v    int
	col  int
}

type dpllBuilder struct {
	n       int
	triples []symTriple
	adj     [][]int
	nextHID int
	types   map[int]factMeta
}

func (b *dpllBuilder) newHID(meta factMeta) int {
	b.nextHID++
	b.types[b.nextHID] = meta
	return b.nextHID
}

func (b *dpllBuilder) propagateFast(domains []uint8) []uint8 {
	dom := make([]uint8, len(domains))
	copy(dom, domains)
	changed := true
	for changed {
		changed = false
		for _, tr := range b.triples {
			da, db, dc := dom[tr.i], dom[tr.j], dom[tr.k]
			if tr.i == tr.j {
				// Ordinary diagonal: i != k
				if (da == 1 || da == 2 || da == 4) && (dc&da) != 0 {
					dom[tr.k] &^= da
					if dom[tr.k] == 0 {
						return nil
					}
					changed = true
				}
				if (dc == 1 || dc == 2 || dc == 4) && (da&dc) != 0 {
					dom[tr.i] &^= dc
					if dom[tr.i] == 0 {
						return nil
					}
					changed = true
				}
				continue
			}
			if (da == 1 || da == 2 || da == 4) && da == db && (dc&da) != 0 {
				dom[tr.k] &^= da
				if dom[tr.k] == 0 {
					return nil
				}
				changed = true
			}
			if (da == 1 || da == 2 || da == 4) && da == dc && (db&da) != 0 {
				dom[tr.j] &^= da
				if dom[tr.j] == 0 {
					return nil
				}
				changed = true
			}
			if (db == 1 || db == 2 || db == 4) && db == dc && (da&db) != 0 {
				dom[tr.i] &^= db
				if dom[tr.i] == 0 {
					return nil
				}
				changed = true
			}
		}
	}
	return dom
}

func (b *dpllBuilder) build(domains []uint8, eqm map[int][2]int, nem map[[2]int]int) *proofNode {
	dom := make([]uint8, len(domains))
	copy(dom, domains)
	eq := make(map[int][2]int, len(eqm)+8)
	for k, v := range eqm {
		eq[k] = v
	}
	ne := make(map[[2]int]int, len(nem)+16)
	for k, v := range nem {
		ne[k] = v
	}
	var bindings []proofBinding

	ensureForced := func(v int) {
		if _, ok := eq[v]; ok {
			return
		}
		d := dom[v]
		if d == 1 || d == 2 || d == 4 {
			col := 0
			if d == 2 {
				col = 1
			} else if d == 4 {
				col = 2
			}
			var others [2]int
			oi := 0
			for c := 0; c < 3; c++ {
				if c != col {
					others[oi] = c
					oi++
				}
			}
			h1 := ne[[2]int{v, others[0]}]
			h2 := ne[[2]int{v, others[1]}]
			h := b.newHID(factMeta{isEq: true, v: v, col: col})
			bindings = append(bindings, proofBinding{hid: h, kind: "force", tgt: v, col: col, hx: h1, hy: h2})
			eq[v] = [2]int{col, h}
		}
	}

	for v := 0; v < b.n; v++ {
		ensureForced(v)
	}

	changed := true
	for changed {
		changed = false
		for tid, tr := range b.triples {
			// Check immediate contradiction
			ea, oka := eq[tr.i]
			eb, okb := eq[tr.j]
			ec, okc := eq[tr.k]
			if oka && okb && okc && ea[0] == eb[0] && eb[0] == ec[0] {
				return &proofNode{
					kind:     "step",
					bindings: bindings,
					child:    &proofNode{kind: "contra", tid: tid, col: ea[0], ha: ea[1], hb: eb[1], hc: ec[1]},
				}
			}
			if tr.i == tr.j {
				// Diagonal triple (i, i, k): i = col => k != col; k = col => i != col
				if oka {
					bit := uint8(1 << ea[0])
					if okc && ec[0] == ea[0] {
						return &proofNode{
							kind:     "step",
							bindings: bindings,
							child:    &proofNode{kind: "contra", tid: tid, col: ea[0], ha: ea[1], hb: ea[1], hc: ec[1]},
						}
					}
					if (dom[tr.k] & bit) != 0 {
						dom[tr.k] &^= bit
						h := b.newHID(factMeta{isEq: false, v: tr.k, col: ea[0]})
						bindings = append(bindings, proofBinding{hid: h, kind: "elim", tid: tid, pos: 2, col: ea[0], hx: ea[1], hy: ea[1], tgt: tr.k})
						ne[[2]int{tr.k, ea[0]}] = h
						ensureForced(tr.k)
						changed = true
					}
				}
				if ec2, okc2 := eq[tr.k]; okc2 {
					bit := uint8(1 << ec2[0])
					if ea2, oka2 := eq[tr.i]; oka2 && ea2[0] == ec2[0] {
						return &proofNode{
							kind:     "step",
							bindings: bindings,
							child:    &proofNode{kind: "contra", tid: tid, col: ec2[0], ha: ea2[1], hb: ea2[1], hc: ec2[1]},
						}
					}
					if (dom[tr.i] & bit) != 0 {
						dom[tr.i] &^= bit
						h := b.newHID(factMeta{isEq: false, v: tr.i, col: ec2[0]})
						bindings = append(bindings, proofBinding{hid: h, kind: "elim_diag", tid: tid, col: ec2[0], hx: ec2[1], tgt: tr.i})
						ne[[2]int{tr.i, ec2[0]}] = h
						ensureForced(tr.i)
						changed = true
					}
				}
				continue
			}

			checks := [3][4]int{
				{tr.i, tr.j, tr.k, 2},
				{tr.i, tr.k, tr.j, 1},
				{tr.j, tr.k, tr.i, 0},
			}
			for _, chk := range checks {
				x, y, tgt, pos := chk[0], chk[1], chk[2], chk[3]
				ex, okx := eq[x]
				ey, oky := eq[y]
				if okx && oky && ex[0] == ey[0] {
					col := ex[0]
					bit := uint8(1 << col)
					if et, okt := eq[tgt]; okt && et[0] == col {
						return &proofNode{
							kind:     "step",
							bindings: bindings,
							child:    &proofNode{kind: "contra", tid: tid, col: col, ha: eq[tr.i][1], hb: eq[tr.j][1], hc: eq[tr.k][1]},
						}
					}
					if (dom[tgt] & bit) != 0 {
						dom[tgt] &^= bit
						h := b.newHID(factMeta{isEq: false, v: tgt, col: col})
						bindings = append(bindings, proofBinding{hid: h, kind: "elim", tid: tid, pos: pos, col: col, hx: ex[1], hy: ey[1], tgt: tgt})
						ne[[2]int{tgt, col}] = h
						ensureForced(tgt)
						changed = true
						if ea3, ok1 := eq[tr.i]; ok1 {
							if eb3, ok2 := eq[tr.j]; ok2 {
								if ec3, ok3 := eq[tr.k]; ok3 && ea3[0] == eb3[0] && eb3[0] == ec3[0] {
									return &proofNode{
										kind:     "step",
										bindings: bindings,
										child:    &proofNode{kind: "contra", tid: tid, col: ea3[0], ha: ea3[1], hb: eb3[1], hc: ec3[1]},
									}
								}
							}
						}
					}
				}
			}
		}
	}

	// 1-step lookahead branching variable selection
	var s2, rest []int
	for v := 0; v < b.n; v++ {
		cnt := bits.OnesCount8(dom[v])
		if cnt == 2 {
			s2 = append(s2, v)
		} else if cnt == 3 {
			rest = append(rest, v)
		}
	}
	pool := s2
	if len(pool) == 0 {
		sort.Slice(rest, func(i, j int) bool { return len(b.adj[rest[i]]) > len(b.adj[rest[j]]) })
		if len(rest) > 10 {
			rest = rest[:10]
		}
		pool = rest
	}
	bestV := pool[0]
	bestScore := [4]int{999, 999, 999, 999}
	for _, v := range pool {
		alive, elim := 0, 0
		nBits := bits.OnesCount8(dom[v])
		for col := 0; col < 3; col++ {
			bit := uint8(1 << col)
			if (dom[v] & bit) == 0 {
				continue
			}
			d2 := make([]uint8, len(dom))
			copy(d2, dom)
			d2[v] = bit
			p2 := b.propagateFast(d2)
			if p2 != nil {
				alive++
				for u := 0; u < b.n; u++ {
					elim += bits.OnesCount8(dom[u]) - bits.OnesCount8(p2[u])
				}
			}
		}
		score := [4]int{alive, nBits, -elim, -len(b.adj[v])}
		if scoreLess(score, bestScore) {
			bestScore = score
			bestV = v
			if alive == 0 {
				break
			}
		}
	}

	var mode string
	var hexcl int
	var cols []int
	switch dom[bestV] {
	case 3:
		mode, hexcl, cols = "sp01", ne[[2]int{bestV, 2}], []int{0, 1}
	case 5:
		mode, hexcl, cols = "sp02", ne[[2]int{bestV, 1}], []int{0, 2}
	case 6:
		mode, hexcl, cols = "sp12", ne[[2]int{bestV, 0}], []int{1, 2}
	case 7:
		mode, hexcl, cols = "sp012", 0, []int{0, 1, 2}
	}
	branches := make([]proofBranch, 0, len(cols))
	for _, col := range cols {
		bh := b.newHID(factMeta{isEq: true, v: bestV, col: col})
		d2 := make([]uint8, len(dom))
		copy(d2, dom)
		d2[bestV] = uint8(1 << col)
		eq2 := make(map[int][2]int, len(eq)+1)
		for k, val := range eq {
			eq2[k] = val
		}
		eq2[bestV] = [2]int{col, bh}
		branches = append(branches, proofBranch{col: col, bhid: bh, child: b.build(d2, eq2, ne)})
	}
	return &proofNode{
		kind:     "step",
		bindings: bindings,
		child:    &proofNode{kind: "split", v: bestV, mode: mode, hexcl: hexcl, branches: branches},
	}
}

func scoreLess(a, b [4]int) bool {
	for i := 0; i < 4; i++ {
		if a[i] != b[i] {
			return a[i] < b[i]
		}
	}
	return false
}

func pruneProof(n *proofNode) (*proofNode, map[int]bool) {
	switch n.kind {
	case "contra":
		return n, map[int]bool{n.ha: true, n.hb: true, n.hc: true}
	case "split":
		used := make(map[int]bool)
		if n.hexcl != 0 {
			used[n.hexcl] = true
		}
		outBranches := make([]proofBranch, len(n.branches))
		for i, br := range n.branches {
			pc, u := pruneProof(br.child)
			for h := range u {
				if h != br.bhid {
					used[h] = true
				}
			}
			// Mark unused branch lambda variable as 0 so Lean emits `fun _ =>` with zero warnings!
			bhid := br.bhid
			if !u[bhid] {
				bhid = 0
			}
			outBranches[i] = proofBranch{col: br.col, bhid: bhid, child: pc}
		}
		return &proofNode{kind: "split", v: n.v, mode: n.mode, hexcl: n.hexcl, branches: outBranches}, used
	case "step":
		pc, used := pruneProof(n.child)
		var kept []proofBinding
		for i := len(n.bindings) - 1; i >= 0; i-- {
			bd := n.bindings[i]
			if used[bd.hid] {
				kept = append(kept, bd)
				delete(used, bd.hid)
				used[bd.hx] = true
				if bd.hy != 0 {
					used[bd.hy] = true
				}
			}
		}
		for i, j := 0, len(kept)-1; i < j; i, j = i+1, j-1 {
			kept[i], kept[j] = kept[j], kept[i]
		}
		return &proofNode{kind: "step", bindings: kept, child: pc}, used
	}
	return n, nil
}

func proofStats(n *proofNode) (leaves, splits, weight int) {
	switch n.kind {
	case "contra":
		return 1, 0, 1
	case "split":
		w := 1
		for _, br := range n.branches {
			l, s, cw := proofStats(br.child)
			leaves += l
			splits += s
			w += cw
		}
		return leaves, splits + 1, w
	case "step":
		l, s, cw := proofStats(n.child)
		return l, s, cw + len(n.bindings)
	}
	return 0, 0, 0
}

func freeVarsProof(n *proofNode) map[int]bool {
	switch n.kind {
	case "contra":
		return map[int]bool{n.ha: true, n.hb: true, n.hc: true}
	case "split":
		u := make(map[int]bool)
		if n.hexcl != 0 {
			u[n.hexcl] = true
		}
		for _, br := range n.branches {
			for h := range freeVarsProof(br.child) {
				if h != br.bhid {
					u[h] = true
				}
			}
		}
		return u
	case "step":
		u := freeVarsProof(n.child)
		for i := len(n.bindings) - 1; i >= 0; i-- {
			bd := n.bindings[i]
			delete(u, bd.hid)
			u[bd.hx] = true
			if bd.hy != 0 {
				u[bd.hy] = true
			}
		}
		return u
	}
	return nil
}

var (
	qName = [4]string{".q0", ".q1", ".q2", ".q3"}
	cName = [3]string{".c0", ".c1", ".c2"}
)

func idx3Str(n int) string {
	return fmt.Sprintf("(.i3 %s %s %s)", qName[(n>>4)&3], qName[(n>>2)&3], qName[n&3])
}

func idx4Str(n int) string {
	return fmt.Sprintf("(.i4 %s %s %s %s)", qName[(n>>6)&3], qName[(n>>4)&3], qName[(n>>2)&3], qName[n&3])
}

func buildQTreeLean(depth int, items []string, pad string) string {
	if depth == 0 {
		v := pad
		if len(items) > 0 {
			v = items[0]
		}
		return fmt.Sprintf("(.leaf %s)", v)
	}
	step := 1 << (2 * (depth - 1))
	var ch [4]string
	for k := 0; k < 4; k++ {
		lo := k * step
		hi := lo + step
		var sl []string
		if lo < len(items) {
			if hi > len(items) {
				hi = len(items)
			}
			sl = items[lo:hi]
		}
		ch[k] = buildQTreeLean(depth-1, sl, pad)
	}
	return fmt.Sprintf("(.node %s %s %s %s)", ch[0], ch[1], ch[2], ch[3])
}

func formatLinearLeanNat(m, b int, varName string) string {
	switch {
	case m == 0:
		return fmt.Sprintf("%d", b)
	case b == 0:
		if m == 1 {
			return varName
		}
		return fmt.Sprintf("%d * %s", m, varName)
	case b > 0:
		if m == 1 {
			return fmt.Sprintf("%s + %d", varName, b)
		}
		return fmt.Sprintf("%d * %s + %d", m, varName, b)
	default:
		if m == 1 {
			return fmt.Sprintf("%s - %d", varName, -b)
		}
		return fmt.Sprintf("%d * %s - %d", m, varName, -b)
	}
}

// LiftToLean4 executes the full automated finite->infinite lifting pipeline:
//  1. Extracts & verifies an affine interval lower-bound 3-coloring for {1..M*c+B-1}.
//  2. Extracts a minimal universal symbolic affine UNSAT core for {1..M*c+B} (∀ c >= c0)
//     and double-verifies its DRAT certificate via internal/drat + drat-trim.
//  3. Builds a backward-pruned 3-coloring refutation tree and emits a standalone,
//     zero-warning, direct pure-kernel Lean 4.37.1 proof (zero sorry, zero native_decide).
//  4. If spec.LeanCheck is true, runs Lean 4 and audits exact kernel axioms.
func LiftToLean4(ctx context.Context, spec LiftSpec) (*LiftResult, error) {
	t0 := time.Now()
	res := &LiftResult{
		Formula:  FormatLinear(spec.Slope, spec.Intercept),
		MinShift: spec.MinShift,
	}
	if spec.Family.Colors != 3 {
		res.Error = fmt.Sprintf("automated Lean 4 lifter currently supports 3-color families (got %d)", spec.Family.Colors)
		return res, fmt.Errorf("%s", res.Error)
	}
	if spec.Family.EffectiveD() != 1 {
		res.Error = fmt.Sprintf("automated Lean 4 lifter currently supports d=1 shifted families (got d=%d)", spec.Family.EffectiveD())
		return res, fmt.Errorf("%s", res.Error)
	}

	// Step 1: Lower-bound affine interval coloring.
	ivs, ok := DiscoverAffineIntervals(spec)
	if !ok {
		res.Error = "could not extract verified affine interval lower-bound coloring"
		return res, fmt.Errorf("%s", res.Error)
	}
	res.Intervals = ivs

	// Step 2: Resolve external SAT backend for symbolic core extraction.
	liftBackend := spec.Backend
	if strings.EqualFold(strings.TrimSpace(liftBackend), "portfolio") {
		liftBackend = "auto"
	}
	backendName, binPath, err := oracle.ResolveSATBackend(liftBackend)
	if err != nil || binPath == "" {
		res.Error = fmt.Sprintf("external SAT backend required for symbolic core extraction (%v)", err)
		return res, fmt.Errorf("%s", res.Error)
	}
	workDir, err := os.MkdirTemp("", "noether-vade-lift-*")
	if err != nil {
		res.Error = err.Error()
		return res, err
	}
	defer os.RemoveAll(workDir)

	pts, triples, cnfPath, dratPath, dratOK, crossOK, err := extractMinimalSymbolicCore(ctx, spec, binPath, backendName, workDir)
	if err != nil {
		res.Error = err.Error()
		return res, err
	}
	res.CorePoints = len(pts)
	res.CoreTriples = len(triples)
	res.CoreCNFPath = cnfPath
	res.CoreDRATPath = dratPath
	res.DRATVerified = dratOK
	res.CrossCheckOK = crossOK

	ns := spec.Namespace
	if ns == "" {
		ns = "NoetherVADE"
	}
	thmBase := spec.TheoremName
	if thmBase == "" {
		thmBase = sanitizeIdent(spec.Family.Name)
	}

	var leanSrc string
	if spec.UseLRAT || len(pts) > 64 || len(triples) > 256 {
		// Phase 3: Break the 64-point DPLL ceiling using constructive CPS LRAT-to-Lean4!
		res.ProofEngine = "cps_lrat"
		src, lemmaCount, lerr := liftUpperViaLRAT(ctx, spec, ns, thmBase, ivs, pts, triples, binPath, backendName, workDir)
		if lerr != nil {
			res.Error = lerr.Error()
			return res, lerr
		}
		res.LRATLemmas = lemmaCount
		leanSrc = src
	} else {
		// Fast direct pure-kernel DPLL proof tree for compact cores (<= 64 pts, <= 256 triples).
		res.ProofEngine = "direct_dpll"
		adj := make([][]int, len(pts))
		for tid, tr := range triples {
			adj[tr.i] = append(adj[tr.i], tid)
			adj[tr.j] = append(adj[tr.j], tid)
			adj[tr.k] = append(adj[tr.k], tid)
		}
		builder := &dpllBuilder{
			n:       len(pts),
			triples: triples,
			adj:     adj,
			types:   make(map[int]factMeta),
		}
		hInit0 := builder.newHID(factMeta{isEq: true, v: 0, col: 0})
		hInit1 := builder.newHID(factMeta{isEq: false, v: 1, col: 2})
		dom0 := make([]uint8, len(pts))
		for i := range dom0 {
			dom0[i] = 7
		}
		dom0[0] = 1
		dom0[1] = 3
		rawTree := builder.build(dom0, map[int][2]int{0: {0, hInit0}}, map[[2]int]int{{1, 2}: hInit1})
		pruned, _ := pruneProof(rawTree)
		leaves, splits, _ := proofStats(pruned)
		res.ProofLeaves = leaves
		res.ProofSplits = splits
		leanSrc = emitInfiniteLean4(spec, ns, thmBase, ivs, pts, triples, builder, pruned, hInit0, hInit1, &res.SubTheorems)
	}
	leanPath := filepath.Join(spec.OutDir, thmBase+"_exact.lean")
	if err := os.WriteFile(leanPath, []byte(leanSrc), 0o644); err != nil {
		res.Error = err.Error()
		return res, err
	}
	res.LeanPath = leanPath

	// Step 5: Independently verify in Lean 4 pure kernel & audit axioms.
	if spec.LeanCheck {
		leanBin := spec.LeanBin
		if leanBin == "" {
			if p, lerr := exec.LookPath("lean"); lerr == nil {
				leanBin = p
			} else if _, serr := os.Stat(filepath.Join(os.Getenv("HOME"), ".elan", "bin", "lean")); serr == nil {
				leanBin = filepath.Join(os.Getenv("HOME"), ".elan", "bin", "lean")
			}
		}
		if leanBin == "" {
			res.Error = "lean binary not found on PATH"
			return res, fmt.Errorf("%s", res.Error)
		}
		fullSym := ns + "." + thmBase + "_exact"
		axOut, lerr := RunLeanCheck(leanBin, leanPath, fullSym)
		res.LeanAxioms = axOut
		if lerr != nil {
			res.Error = lerr.Error()
			return res, lerr
		}
		res.LeanVerified = true
	}

	res.Success = true
	res.ElapsedMs = time.Since(t0).Milliseconds()
	return res, nil
}

func sanitizeIdent(s string) string {
	var b strings.Builder
	for _, r := range s {
		if (r >= 'a' && r <= 'z') || (r >= 'A' && r <= 'Z') || (r >= '0' && r <= '9') || r == '_' {
			b.WriteRune(r)
		} else {
			b.WriteByte('_')
		}
	}
	out := strings.Trim(b.String(), "_")
	if out == "" {
		return "vade_thm"
	}
	return out
}

func emitInfiniteLean4(
	spec LiftSpec, ns, thmBase string,
	ivs []AffineInterval, pts []affPt, triples []symTriple,
	builder *dpllBuilder, pruned *proofNode, hInit0, hInit1 int,
	subCount *int,
) string {
	f := spec.Family
	m, b, c0 := spec.Slope, spec.Intercept, spec.MinShift
	upperExpr := formatLinearLeanNat(m, b, "c")
	lowerExpr := formatLinearLeanNat(m, b-1, "c")

	// Emit color function wsColor and per-color interval characterization lemmas.
	var colFn strings.Builder
	colFn.WriteString("def lowerColor (c i : Nat) : Fin 3 :=\n")
	for idx, iv := range ivs {
		if idx < len(ivs)-1 {
			kw := "if"
			if idx > 0 {
				kw = "else if"
			}
			fmt.Fprintf(&colFn, "  %s i ≤ %s then ⟨%d, by omega⟩\n", kw, formatLinearLeanNat(iv.HiM, iv.HiB, "c"), iv.Color)
		} else {
			fmt.Fprintf(&colFn, "  else ⟨%d, by omega⟩\n", iv.Color)
		}
	}

	emitColorLemma := func(targetCol int) (string, int) {
		var disj []string
		for _, iv := range ivs {
			if iv.Color == targetCol {
				disj = append(disj, fmt.Sprintf("(%s ≤ i ∧ i ≤ %s)", formatLinearLeanNat(iv.LoM, iv.LoB, "c"), formatLinearLeanNat(iv.HiM, iv.HiB, "c")))
			}
		}
		var sb strings.Builder
		fmt.Fprintf(&sb, "private theorem lower_c%d {c i : Nat} (_hc0 : c ≥ %d) (_h1 : 1 ≤ i) (_hN : i ≤ %s)\n", targetCol, c0, lowerExpr)
		fmt.Fprintf(&sb, "    (hc : lowerColor c i = ⟨%d, by omega⟩) :\n", targetCol)
		if len(disj) == 0 {
			sb.WriteString("    False := by\n")
		} else {
			fmt.Fprintf(&sb, "    %s := by\n", strings.Join(disj, " ∨\n    "))
		}
		sb.WriteString("  unfold lowerColor at hc\n")
		for idx, iv := range ivs {
			if idx < len(ivs)-1 {
				if iv.Color == targetCol {
					sb.WriteString("  split at hc; · omega\n")
				} else {
					sb.WriteString("  split at hc; · have hval := congrArg Fin.val hc; simp at hval\n")
				}
			} else {
				if iv.Color == targetCol {
					sb.WriteString("  omega\n")
				} else {
					sb.WriteString("  have hval := congrArg Fin.val hc; simp at hval\n")
				}
			}
		}
		return sb.String(), len(disj)
	}
	lem0, n0 := emitColorLemma(0)
	lem1, n1 := emitColorLemma(1)
	lem2, n2 := emitColorLemma(2)

	rcasesChain := func(name string, count int) string {
		if count <= 1 {
			return ""
		}
		parts := make([]string, count)
		for i := range parts {
			parts[i] = name
		}
		return fmt.Sprintf("rcases %s with %s <;>", name, strings.Join(parts, " | "))
	}

	buildBranchOmega := func(colIdx, count int) string {
		var sb strings.Builder
		fmt.Fprintf(&sb, "  | ⟨%d, _⟩ =>\n", colIdx)
		fmt.Fprintf(&sb, "    have hx' := lower_c%d hc0 hx1 hxN hcx\n", colIdx)
		fmt.Fprintf(&sb, "    have hy' := lower_c%d hc0 hy1 hyN (hcol1.symm.trans hcx)\n", colIdx)
		fmt.Fprintf(&sb, "    have hz' := lower_c%d hc0 hz1 hzN ((hcol1.trans hcol2).symm.trans hcx)\n", colIdx)
		if count == 0 {
			sb.WriteString("    exact hx'\n")
		} else {
			r1 := rcasesChain("hx'", count)
			r2 := rcasesChain("hy'", count)
			r3 := rcasesChain("hz'", count)
			chain := strings.TrimSpace(strings.Join([]string{r1, r2, r3}, "\n    "))
			if chain != "" {
				fmt.Fprintf(&sb, "    %s omega\n", chain)
			} else {
				sb.WriteString("    omega\n")
			}
		}
		return sb.String()
	}

	// Build tripleTree QTree 4
	tripleTerms := make([]string, 0, 256)
	for _, tr := range triples {
		tripleTerms = append(tripleTerms, fmt.Sprintf("(%s, %s, %s)", idx3Str(tr.i), idx3Str(tr.j), idx3Str(tr.k)))
	}
	for len(tripleTerms) < 256 {
		tripleTerms = append(tripleTerms, tripleTerms[0])
	}
	ttreeExpr := buildQTreeLean(4, tripleTerms, tripleTerms[0])

	// Build corePts list
	ptLines := make([]string, len(pts))
	for i, p := range pts {
		ptLines[i] = fmt.Sprintf("(%d, %d)", p.a, p.b)
	}

	// Emit factored sub-theorems + root refutation term
	var subTheorems []string
	factType := func(h int) string {
		meta := builder.types[h]
		op := "≠"
		if meta.isEq {
			op = "="
		}
		return fmt.Sprintf("f %s %s %s", idx3Str(meta.v), op, cName[meta.col])
	}
	var emitNode func(n *proofNode, allowFactor bool) string
	emitNode = func(n *proofNode, allowFactor bool) string {
		_, _, w := proofStats(n)
		if allowFactor && w >= 180 && w <= 900 {
			fvsMap := freeVarsProof(n)
			fvs := make([]int, 0, len(fvsMap))
			for h := range fvsMap {
				fvs = append(fvs, h)
			}
			sort.Ints(fvs)
			name := fmt.Sprintf("refSub_%d", len(subTheorems))
			params := make([]string, len(fvs))
			args := make([]string, len(fvs))
			for i, h := range fvs {
				params[i] = fmt.Sprintf("(h%d : %s)", h, factType(h))
				args[i] = fmt.Sprintf("h%d", h)
			}
			body := emitNode(n, false)
			subTheorems = append(subTheorems, fmt.Sprintf(
				"private theorem %s (f : Idx3 → Col)\n    (hT : ∀ tid : Idx4, let (a, b, k) := tripleTree.get4 tid; ¬ (f a = f b ∧ f b = f k))\n    %s : False :=\n  %s",
				name, strings.Join(params, " "), body,
			))
			return fmt.Sprintf("(%s f hT %s)", name, strings.Join(args, " "))
		}
		switch n.kind {
		case "contra":
			return fmt.Sprintf("(contra (hT %s) h%d h%d h%d)", idx4Str(n.tid), n.ha, n.hb, n.hc)
		case "split":
			bStrs := make([]string, len(n.branches))
			for i, br := range n.branches {
				lamVar := "_"
				if br.bhid != 0 {
					lamVar = fmt.Sprintf("h%d", br.bhid)
				}
				bStrs[i] = fmt.Sprintf("(fun %s => %s)", lamVar, emitNode(br.child, allowFactor))
			}
			if n.hexcl != 0 {
				return fmt.Sprintf("(%s h%d %s)", n.mode, n.hexcl, strings.Join(bStrs, " "))
			}
			return fmt.Sprintf("(%s (f %s) %s)", n.mode, idx3Str(n.v), strings.Join(bStrs, " "))
		case "step":
			if len(n.bindings) == 0 {
				return emitNode(n.child, allowFactor)
			}
			parts := make([]string, 0, len(n.bindings)+1)
			for _, bd := range n.bindings {
				switch bd.kind {
				case "elim":
					parts = append(parts, fmt.Sprintf("let h%d := elim%d (hT %s) h%d h%d", bd.hid, bd.pos, idx4Str(bd.tid), bd.hx, bd.hy))
				case "elim_diag":
					parts = append(parts, fmt.Sprintf("let h%d := elimDiag (hT %s) h%d", bd.hid, idx4Str(bd.tid), bd.hx))
				case "force":
					parts = append(parts, fmt.Sprintf("let h%d := force%d h%d h%d", bd.hid, bd.col, bd.hx, bd.hy))
				}
			}
			parts = append(parts, emitNode(n.child, allowFactor))
			return "(" + strings.Join(parts, "; ") + ")"
		}
		return ""
	}
	rootBody := emitNode(pruned, true)
	*subCount = len(subTheorems)

	distinctPred := ""
	distinctIntro := ""
	distinctCheckSpec := ""
	distinctApply := ""
	if f.Distinct {
		distinctPred = "    x ≠ y → x ≠ z → y ≠ z →\n"
		distinctIntro = " hxy hxz hyz"
		distinctCheckSpec = " &&\n  distinctAlwaysSpec pi pj && distinctAlwaysSpec pi pk && distinctAlwaysSpec pj pk"
		distinctApply = " hij hik hjk"
	}

	step := f.EffectiveShiftStep()
	shiftTerm := "c"
	if step > 1 {
		shiftTerm = fmt.Sprintf("%d * c", step)
	}
	eqExpr := fmt.Sprintf("%d * x + %d * y + %s = z", f.A, f.B, shiftTerm)
	var sb strings.Builder
	fmt.Fprintf(&sb, `/-
  AUTOMATICALLY GENERATED BY NOETHER VADE (internal/vade/lifter.go)
  PURE-KERNEL LEAN 4.37.1 COMPLETE EXACT INFINITE THEOREM:

    Family:   %s
    Equation: %d*x + %d*y + %s = z   (colors = %d, distinct = %v)
    Theorem:  ∀ c ≥ %d,  R = %s

  Literature note: %s
  Minimal universal symbolic core: %d affine points, %d triples.
  Zero sorry, zero native_decide, zero external dependencies.
  Kernel axioms strictly [propext, Classical.choice, Quot.sound].
-/

namespace %s

def NoMonoShift (c N : Nat) (col : Nat → Fin 3) : Prop :=
  ∀ x y z : Nat,
    1 ≤ x → x ≤ N →
    1 ≤ y → y ≤ N →
    1 ≤ z → z ≤ N →
%s    %s →
    ¬ (col x = col y ∧ col y = col z)

/- ============================================================================
   PART 1: INFINITE LOWER BOUND — ∀ c ≥ %d, avoiding 3-coloring on {1..%s}
   ============================================================================ -/

%s
%s
%s
%s
theorem %s_lower (c : Nat) (hc0 : c ≥ %d) :
    ∃ col : Nat → Fin 3, NoMonoShift c (%s) col := by
  refine ⟨lowerColor c, ?_⟩
  intro x y z hx1 hxN hy1 hyN hz1 hzN%s heq ⟨hcol1, hcol2⟩
  match hcx : lowerColor c x with
%s%s%s
/- ============================================================================
   PART 2: INFINITE UPPER BOUND — ∀ c ≥ %d, forced solution on {1..%s}
   Minimal universal core: %d affine points, %d triples.
   ============================================================================ -/

def corePts : List (Nat × Nat) := [
  %s
]

def evalPt (p : Nat × Nat) (c : Nat) : Nat :=
  p.1 * c + p.2

def getPt (i : Nat) : Nat × Nat :=
  corePts.getD i (0, 1)

def ptInBoundsSpec (p : Nat × Nat) : Bool :=
  p.1 ≤ %d && 1 ≤ p.1 * %d + p.2 && p.1 * %d + p.2 ≤ %d * %d + %d

private theorem ptInBounds_sound (p : Nat × Nat) (c : Nat) (hc : c ≥ %d)
    (h : ptInBoundsSpec p = true) :
    1 ≤ evalPt p c ∧ evalPt p c ≤ %s := by
  unfold ptInBoundsSpec at h
  unfold evalPt
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  constructor
  · have : p.1 * %d ≤ p.1 * c := Nat.mul_le_mul_left p.1 hc
    omega
  · have hmul : (%d - p.1) * %d ≤ (%d - p.1) * c := Nat.mul_le_mul_left (%d - p.1) hc
    have hmul2 : p.1 * c + (%d - p.1) * c = %d * c := by
      rw [← Nat.add_mul]; congr 1; omega
    have hmul3 : p.1 * %d + (%d - p.1) * %d = %d * %d := by
      rw [← Nat.add_mul]; congr 1; omega
    omega
`,
		f.Name, f.A, f.B, shiftTerm, f.Colors, f.Distinct, c0, upperExpr,
		nonEmpty(f.LiteratureNote, "Automated VADE symbolic lifting; verify literature attribution separately."),
		len(pts), len(triples),
		ns,
		distinctPred, eqExpr,
		c0, lowerExpr,
		colFn.String(), lem0, lem1, lem2,
		thmBase, c0, lowerExpr, distinctIntro,
		buildBranchOmega(0, n0), buildBranchOmega(1, n1), buildBranchOmega(2, n2),
		c0, upperExpr, len(pts), len(triples),
		strings.Join(ptLines, ",\n  "),
		m, c0, c0, m, c0, b,
		c0, upperExpr,
		c0,
		m, c0, m, m,
		m, m,
		c0, m, c0, m, c0,
	)

	if f.Distinct {
		fmt.Fprintf(&sb, `
def distinctAlwaysSpec (p1 p2 : Nat × Nat) : Bool :=
  if p1.1 == p2.1 then p1.2 != p2.2
  else if p1.1 < p2.1 then
    p1.1 * %d + p1.2 < p2.1 * %d + p2.2 || (p1.2 > p2.2 && (p1.2 - p2.2) %% (p2.1 - p1.1) != 0)
  else
    p2.1 * %d + p2.2 < p1.1 * %d + p1.2 || (p2.2 > p1.2 && (p2.2 - p1.2) %% (p1.1 - p2.1) != 0)

private theorem distinct_lt_aux {a1 b1 a2 b2 c : Nat} (hc : c ≥ %d) (ha : a1 < a2)
    (h : a1 * %d + b1 < a2 * %d + b2 ∨ (b1 > b2 ∧ (b1 - b2) %% (a2 - a1) ≠ 0)) :
    a1 * c + b1 ≠ a2 * c + b2 := by
  have hsplit : a2 * c = a1 * c + (a2 - a1) * c := by
    rw [← Nat.add_mul]; congr 1; omega
  have hsplit0 : a2 * %d = a1 * %d + (a2 - a1) * %d := by
    rw [← Nat.add_mul]; congr 1; omega
  rcases h with hlt | ⟨hgt, hmod⟩
  · intro heq
    have hmul : (a2 - a1) * %d ≤ (a2 - a1) * c := Nat.mul_le_mul_left _ hc
    omega
  · intro heq
    have hmul : (a2 - a1) * c = b1 - b2 := by omega
    have hzero : (b1 - b2) %% (a2 - a1) = 0 := by
      rw [← hmul]; exact Nat.mul_mod_right (a2 - a1) c
    exact hmod hzero

private theorem distinctAlways_sound (p1 p2 : Nat × Nat) (c : Nat) (hc : c ≥ %d)
    (h : distinctAlwaysSpec p1 p2 = true) :
    evalPt p1 c ≠ evalPt p2 c := by
  unfold distinctAlwaysSpec at h
  unfold evalPt
  split at h
  · rename_i heq
    simp only [beq_iff_eq, bne_iff_ne] at heq h
    rw [heq]; omega
  · split at h
    · rename_i _ hlt
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at h
      exact distinct_lt_aux hc hlt h
    · rename_i hne hnotlt
      simp only [beq_iff_eq] at hne
      have hgt : p2.1 < p1.1 := by omega
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at h
      exact Ne.symm (distinct_lt_aux hc hgt h)
`, c0, c0, c0, c0, c0, c0, c0, c0, c0, c0, c0, c0)
	}

	tripleUnpack := "obtain ⟨⟨⟨⟨hbi, hbj⟩, hbk⟩, ha⟩, hb⟩ := hvalid"
	distinctProofLines := ""
	if f.Distinct {
		tripleUnpack = "obtain ⟨⟨⟨⟨⟨⟨⟨hbi, hbj⟩, hbk⟩, ha⟩, hb⟩, hdij⟩, hdik⟩, hdjk⟩ := hvalid"
		distinctProofLines = `  have hij := distinctAlways_sound (getPt i.toNat) (getPt j.toNat) c hc hdij
  have hik := distinctAlways_sound (getPt i.toNat) (getPt k.toNat) c hc hdik
  have hjk := distinctAlways_sound (getPt j.toNat) (getPt k.toNat) c hc hdjk
`
	}

	extraSimp := ""
	if f.A > 1 || f.B > 1 {
		extraSimp += ", Nat.mul_assoc"
	}
	if f.A == 1 || f.B == 1 || step == 1 {
		extraSimp += ", Nat.one_mul"
	}

	fmt.Fprintf(&sb, `
inductive Q4 where | q0 | q1 | q2 | q3 deriving DecidableEq
inductive Col where | c0 | c1 | c2 deriving DecidableEq
inductive Idx3 where | i3 (a b c : Q4) deriving DecidableEq
inductive Idx4 where | i4 (a b c d : Q4) deriving DecidableEq

def Q4.toNat : Q4 → Nat | .q0 => 0 | .q1 => 1 | .q2 => 2 | .q3 => 3
def Idx3.toNat : Idx3 → Nat | .i3 a b c => a.toNat * 16 + b.toNat * 4 + c.toNat

inductive QTree (α : Type) : Nat → Type where
  | leaf (v : α) : QTree α 0
  | node {d : Nat} (t0 t1 t2 t3 : QTree α d) : QTree α (d + 1)

def QTree.get1 {α : Type} {d : Nat} (t : QTree α (d + 1)) (q : Q4) : QTree α d :=
  match t, q with
  | .node t0 _ _ _, .q0 => t0
  | .node _ t1 _ _, .q1 => t1
  | .node _ _ t2 _, .q2 => t2
  | .node _ _ _ t3, .q3 => t3

def QTree.get4 {α : Type} (t : QTree α 4) (i : Idx4) : α :=
  match i with
  | .i4 a b c d => match (((t.get1 a).get1 b).get1 c).get1 d with | .leaf v => v

def QTree.all {α : Type} : {d : Nat} → QTree α d → (α → Bool) → Bool
  | 0, .leaf v, p => p v
  | _ + 1, .node t0 t1 t2 t3, p => t0.all p && t1.all p && t2.all p && t3.all p

private theorem QTree.all_get1 {α : Type} {d : Nat} (t : QTree α (d + 1)) (p : α → Bool) (q : Q4)
    (h : t.all p = true) : (t.get1 q).all p = true := by
  cases t
  simp only [QTree.all, Bool.and_eq_true] at h
  cases q <;> simp [QTree.get1, h]

private theorem QTree.all_get4 {α : Type} (t : QTree α 4) (p : α → Bool) (i : Idx4)
    (h : t.all p = true) : p (t.get4 i) = true := by
  rcases i with ⟨a, b, c, d⟩
  have h1 := QTree.all_get1 t p a h
  have h2 := QTree.all_get1 _ p b h1
  have h3 := QTree.all_get1 _ p c h2
  have h4 := QTree.all_get1 _ p d h3
  dsimp only [QTree.get4]
  cases hleaf : (((t.get1 a).get1 b).get1 c).get1 d with
  | leaf v => rw [hleaf] at h4; exact h4

def tripleValidQ (t : Idx3 × Idx3 × Idx3) : Bool :=
  let (i, j, k) := t
  let pi := getPt i.toNat
  let pj := getPt j.toNat
  let pk := getPt k.toNat
  ptInBoundsSpec pi && ptInBoundsSpec pj && ptInBoundsSpec pk &&
  (%d * pi.1 + %d * pj.1 + %d == pk.1) && (%d * pi.2 + %d * pj.2 == pk.2)%s

def tripleTree : QTree (Idx3 × Idx3 × Idx3) 4 :=
  %s

theorem tripleTree_valid : tripleTree.all tripleValidQ = true := by decide

private theorem tripleTree_no_mono (c : Nat) (hc : c ≥ %d) (col : Nat → Fin 3)
    (hAvoid : NoMonoShift c (%s) col) (tid : Idx4) :
    let (i, j, k) := tripleTree.get4 tid
    ¬ (col (evalPt (getPt i.toNat) c) = col (evalPt (getPt j.toNat) c) ∧
       col (evalPt (getPt j.toNat) c) = col (evalPt (getPt k.toNat) c)) := by
  have hvalid := QTree.all_get4 tripleTree tripleValidQ tid tripleTree_valid
  rcases ht : tripleTree.get4 tid with ⟨i, j, k⟩
  rw [ht] at hvalid
  unfold tripleValidQ at hvalid
  simp only [Bool.and_eq_true, beq_iff_eq] at hvalid
  %s
  have hxi := ptInBounds_sound (getPt i.toNat) c hc hbi
  have hxj := ptInBounds_sound (getPt j.toNat) c hc hbj
  have hxk := ptInBounds_sound (getPt k.toNat) c hc hbk
%s  have hsum : %d * evalPt (getPt i.toNat) c + %d * evalPt (getPt j.toNat) c + %s = evalPt (getPt k.toNat) c := by
    unfold evalPt
    have hmul : (%d * (getPt i.toNat).1 + %d * (getPt j.toNat).1 + %d) * c = (getPt k.toNat).1 * c := by
      rw [ha]
    simp only [Nat.add_mul, Nat.mul_add%s] at hmul ⊢
    omega
  exact hAvoid _ _ _ hxi.1 hxi.2 hxj.1 hxj.2 hxk.1 hxk.2%s hsum

private theorem elim2 {x y z k : Col} (h : ¬ (x = y ∧ y = z)) (hx : x = k) (hy : y = k) : z ≠ k :=
  fun hz => h ⟨hx.trans hy.symm, hy.trans hz.symm⟩

private theorem elim1 {x y z k : Col} (h : ¬ (x = y ∧ y = z)) (hx : x = k) (hz : z = k) : y ≠ k :=
  fun hy => h ⟨hx.trans hy.symm, hy.trans hz.symm⟩

private theorem elim0 {x y z k : Col} (h : ¬ (x = y ∧ y = z)) (hy : y = k) (hz : z = k) : x ≠ k :=
  fun hx => h ⟨hx.trans hy.symm, hy.trans hz.symm⟩

private theorem elimDiag {x z k : Col} (h : ¬ (x = x ∧ x = z)) (hz : z = k) : x ≠ k :=
  fun hx => h ⟨rfl, hx.trans hz.symm⟩

private theorem contra {x y z k : Col} (h : ¬ (x = y ∧ y = z)) (hx : x = k) (hy : y = k) (hz : z = k) : False :=
  h ⟨hx.trans hy.symm, hy.trans hz.symm⟩

private theorem force0 {x : Col} (h1 : x ≠ .c1) (h2 : x ≠ .c2) : x = .c0 := by
  cases x with | c0 => rfl | c1 => exact absurd rfl h1 | c2 => exact absurd rfl h2

private theorem force1 {x : Col} (h0 : x ≠ .c0) (h2 : x ≠ .c2) : x = .c1 := by
  cases x with | c0 => exact absurd rfl h0 | c1 => rfl | c2 => exact absurd rfl h2

private theorem force2 {x : Col} (h0 : x ≠ .c0) (h1 : x ≠ .c1) : x = .c2 := by
  cases x with | c0 => exact absurd rfl h0 | c1 => exact absurd rfl h1 | c2 => rfl

private theorem sp01 {x : Col} (h2 : x ≠ .c2) (b0 : x = .c0 → False) (b1 : x = .c1 → False) : False := by
  cases x with | c0 => exact b0 rfl | c1 => exact b1 rfl | c2 => exact h2 rfl

private theorem sp02 {x : Col} (h1 : x ≠ .c1) (b0 : x = .c0 → False) (b2 : x = .c2 → False) : False := by
  cases x with | c0 => exact b0 rfl | c1 => exact h1 rfl | c2 => exact b2 rfl

private theorem sp12 {x : Col} (h0 : x ≠ .c0) (b1 : x = .c1 → False) (b2 : x = .c2 → False) : False := by
  cases x with | c0 => exact h0 rfl | c1 => exact b1 rfl | c2 => exact b2 rfl

private theorem sp012 (x : Col) (b0 : x = .c0 → False) (b1 : x = .c1 → False) (b2 : x = .c2 → False) : False := by
  cases x with | c0 => exact b0 rfl | c1 => exact b1 rfl | c2 => exact b2 rfl

%s

private theorem refutation_main (f : Idx3 → Col)
    (hT : ∀ tid : Idx4, let (a, b, k) := tripleTree.get4 tid; ¬ (f a = f b ∧ f b = f k))
    (h%d : f (.i3 .q0 .q0 .q0) = .c0)
    (h%d : f (.i3 .q0 .q0 .q1) ≠ .c2) : False :=
  %s

def finToCol (x : Fin 3) : Col :=
  match x.val with | 0 => .c0 | 1 => .c1 | _ => .c2

private theorem finToCol_inj {x y : Fin 3} (h : finToCol x = finToCol y) : x = y := by
  rcases x with ⟨a, ha⟩; rcases y with ⟨b, hb⟩
  match a, b with
  | 0,0 | 1,1 | 2,2 => rfl
  | 0,1 | 0,2 | 1,0 | 1,2 | 2,0 | 2,1 => simp [finToCol] at h

private theorem exists_wlog_perm (v1 v2 : Fin 3) :
    ∃ σ : Fin 3 → Fin 3,
      (∀ x y, σ x = σ y → x = y) ∧
      σ v1 = ⟨0, by omega⟩ ∧
      (σ v2).val ≠ 2 := by
  rcases v1 with ⟨a1, ha1⟩
  rcases v2 with ⟨a2, ha2⟩
  match a1, a2 with
  | 0, 0 | 0, 1 =>
    refine ⟨id, fun _ _ h => h, ?_, ?_⟩ <;> simp
  | 0, 2 =>
    refine ⟨fun x => match x.val with | 0 => ⟨0, by omega⟩ | 1 => ⟨2, by omega⟩ | _ => ⟨1, by omega⟩, ?_, ?_, ?_⟩
    · intro ⟨a, ha⟩ ⟨b, hb⟩ h; match a, b with | 0,0 | 1,1 | 2,2 => rfl | 0,1 | 0,2 | 1,0 | 1,2 | 2,0 | 2,1 => simp at h
    · simp
    · simp
  | 1, 0 | 1, 1 =>
    refine ⟨fun x => match x.val with | 0 => ⟨1, by omega⟩ | 1 => ⟨0, by omega⟩ | _ => ⟨2, by omega⟩, ?_, ?_, ?_⟩
    · intro ⟨a, ha⟩ ⟨b, hb⟩ h; match a, b with | 0,0 | 1,1 | 2,2 => rfl | 0,1 | 0,2 | 1,0 | 1,2 | 2,0 | 2,1 => simp at h
    · simp
    · simp
  | 1, 2 =>
    refine ⟨fun x => match x.val with | 0 => ⟨2, by omega⟩ | 1 => ⟨0, by omega⟩ | _ => ⟨1, by omega⟩, ?_, ?_, ?_⟩
    · intro ⟨a, ha⟩ ⟨b, hb⟩ h; match a, b with | 0,0 | 1,1 | 2,2 => rfl | 0,1 | 0,2 | 1,0 | 1,2 | 2,0 | 2,1 => simp at h
    · simp
    · simp
  | 2, 0 | 2, 2 =>
    refine ⟨fun x => match x.val with | 0 => ⟨1, by omega⟩ | 1 => ⟨2, by omega⟩ | _ => ⟨0, by omega⟩, ?_, ?_, ?_⟩
    · intro ⟨a, ha⟩ ⟨b, hb⟩ h; match a, b with | 0,0 | 1,1 | 2,2 => rfl | 0,1 | 0,2 | 1,0 | 1,2 | 2,0 | 2,1 => simp at h
    · simp
    · simp
  | 2, 1 =>
    refine ⟨fun x => match x.val with | 0 => ⟨2, by omega⟩ | 1 => ⟨1, by omega⟩ | _ => ⟨0, by omega⟩, ?_, ?_, ?_⟩
    · intro ⟨a, ha⟩ ⟨b, hb⟩ h; match a, b with | 0,0 | 1,1 | 2,2 => rfl | 0,1 | 0,2 | 1,0 | 1,2 | 2,0 | 2,1 => simp at h
    · simp
    · simp

theorem %s_upper (c : Nat) (hc : c ≥ %d) :
    ∀ col : Nat → Fin 3, ¬ NoMonoShift c (%s) col := by
  intro col hAvoid
  obtain ⟨σ, hInj, h0, h1ne2⟩ := exists_wlog_perm (col (evalPt (getPt 0) c)) (col (evalPt (getPt 1) c))
  let col' : Nat → Fin 3 := fun n => σ (col n)
  have hAvoid' : NoMonoShift c (%s) col' := by
    intro x y z hx1 hxN hy1 hyN hz1 hzN%s heq ⟨hc1, hc2⟩
    exact hAvoid x y z hx1 hxN hy1 hyN hz1 hzN%s heq ⟨hInj _ _ hc1, hInj _ _ hc2⟩
  let f : Idx3 → Col := fun i => finToCol (col' (evalPt (getPt i.toNat) c))
  have hNoMono : ∀ tid : Idx4, let (a, b, k) := tripleTree.get4 tid; ¬ (f a = f b ∧ f b = f k) := by
    intro tid
    have h := tripleTree_no_mono c hc col' hAvoid' tid
    rcases ht : tripleTree.get4 tid with ⟨a, b, k⟩
    rw [ht] at h
    intro ⟨hab, hbk⟩
    exact h ⟨finToCol_inj hab, finToCol_inj hbk⟩
  have hf0 : f (.i3 .q0 .q0 .q0) = .c0 := by
    change finToCol (col' (evalPt (getPt 0) c)) = .c0
    have : col' (evalPt (getPt 0) c) = ⟨0, by omega⟩ := h0
    rw [this]; rfl
  have hf1 : f (.i3 .q0 .q0 .q1) ≠ .c2 := by
    change finToCol (col' (evalPt (getPt 1) c)) ≠ .c2
    rcases hcol2 : col' (evalPt (getPt 1) c) with ⟨v2, hv2⟩
    have hne2 : v2 ≠ 2 := by
      have : (col' (evalPt (getPt 1) c)).val = v2 := by rw [hcol2]
      rw [← this]; exact h1ne2
    match v2, hv2 with
    | 0, _ | 1, _ => intro h; cases h
    | 2, _ => exact absurd rfl hne2
  exact refutation_main f hNoMono hf0 hf1

/-- MASTER EXACT INFINITE THEOREM (VADE Automated Pure-Kernel Proof). -/
theorem %s_exact (c : Nat) (hc : c ≥ %d) :
    (∃ col : Nat → Fin 3, NoMonoShift c (%s) col) ∧
    (∀ col : Nat → Fin 3, ¬ NoMonoShift c (%s) col) :=
  ⟨%s_lower c hc, %s_upper c hc⟩

end %s
`,
		f.A, f.B, step, f.A, f.B, distinctCheckSpec,
		ttreeExpr,
		c0, upperExpr,
		tripleUnpack,
		distinctProofLines,
		f.A, f.B, shiftTerm, f.A, f.B, step, extraSimp, distinctApply,
		strings.Join(subTheorems, "\n\n"),
		hInit0, hInit1, rootBody,
		thmBase, c0, upperExpr, upperExpr, distinctIntro, distinctIntro,
		thmBase, c0, lowerExpr, upperExpr, thmBase, thmBase, ns,
	)

	return sb.String()
}

func nonEmpty(s, fallback string) string {
	if strings.TrimSpace(s) != "" {
		return s
	}
	return fallback
}

// VerifyModelTCB checks a DIMACS CNF + boolean model using frozen internal/drat.
func VerifyModelTCB(cnfBytes []byte, model []bool) error {
	nv, cls, err := drat.ParseDIMACS(bytes.NewReader(cnfBytes), drat.Options{})
	if err != nil {
		return err
	}
	return drat.VerifyModel(nv, cls, model)
}
