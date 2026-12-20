package sat

import (
	"context"
	"runtime"
	"slices"
	"sync"
	"sync/atomic"

	"noether/internal/drat"
	"noether/internal/sat/rup"
)

const maxCnCDepth = 16

type cncNode struct {
	cube     []int32 // path assumption literals from root to this node (distinct vars)
	splitVar int     // -1 for leaf
	left     *cncNode
	right    *cncNode
	leafIdx  int // index into leaves (>=0 iff leaf)
}

type cncLeaf struct {
	node         *cncNode
	inlineClosed bool // true iff BCP already conflicted on cube assumptions at build time
}

type cncLeafResult struct {
	res    Result
	lifted []rup.Clause
}

// SolveParallelCnC solves f using deterministic complete binary Cube-and-Conquer.
//
// In ProofModeRaw (default), every leaf solves f ∪ {[l] | l ∈ cube} in append-only
// RUP mode, lifts each non-tautological learned clause L to dedup(¬cube ∨ L), emits
// ¬cube on leaf conflict, concatenates leaves in deterministic DFS order, and emits
// internal binary resolvents in post-order ending at []. The resulting RUPTrace is
// verified without trust gaps by rup.VerifyUNSAT and (when requested) DRATTrace is
// verified by internal/drat.Verify.
//
// In ProofModeSymBrokenRAT, opts.SymClauses are prepended to DRATTrace as explicit
// DRAT additions and included in the working formula; RUPTrace is intentionally left
// empty because symmetry-breaking clauses require RAT rather than pure RUP checking.
func SolveParallelCnC(f CNF, opts CnCOptions) Result {
	mode := opts.ProofMode
	if mode == "" {
		mode = ProofModeRaw
	}
	if mode != ProofModeRaw && mode != ProofModeSymBrokenRAT {
		return Result{Status: "UNKNOWN", ProofMode: mode}
	}
	if f.NumVars < 0 {
		return Result{Status: "UNKNOWN", ProofMode: mode}
	}
	if !validClauses(f.NumVars, f.Clauses) {
		return Result{Status: "UNKNOWN", ProofMode: mode}
	}
	if mode == ProofModeSymBrokenRAT && !validClauses(f.NumVars, opts.SymClauses) {
		return Result{Status: "UNKNOWN", ProofMode: mode}
	}

	parentCtx := opts.Ctx
	if parentCtx == nil {
		parentCtx = opts.Solve.Ctx
	}
	if parentCtx == nil {
		parentCtx = context.Background()
	}
	if parentCtx.Err() != nil {
		return Result{Status: "UNKNOWN", ProofMode: mode}
	}

	emitRUP := mode == ProofModeRaw && opts.Solve.EmitProof
	emitDRAT := mode == ProofModeSymBrokenRAT || opts.Solve.EmitDRAT
	needProof := emitRUP || emitDRAT

	// Normalize working clauses once (never mutate caller slices).
	// For SymClauses, preserve C[0] order because DRAT RAT checks pivot on C[0]!
	var symClauses []rup.Clause
	if mode == ProofModeSymBrokenRAT {
		symClauses = make([]rup.Clause, 0, len(opts.SymClauses))
		for _, sc := range opts.SymClauses {
			c, taut := dedupPreserveOrder(sc)
			if !taut {
				symClauses = append(symClauses, c)
			}
		}
	}

	workClauses := make([]rup.Clause, 0, len(f.Clauses)+len(symClauses))
	hasEmptyOrig := false
	for _, raw := range f.Clauses {
		c, taut := normalizeClause(raw)
		if taut {
			continue
		}
		if len(c) == 0 {
			hasEmptyOrig = true
		}
		workClauses = append(workClauses, c)
	}
	if mode == ProofModeSymBrokenRAT && !hasEmptyOrig {
		for _, sc := range symClauses {
			if len(sc) == 0 {
				hasEmptyOrig = true
			}
			workClauses = append(workClauses, sc)
		}
	}

	// Fast-path: immediate empty clause in formula.
	if hasEmptyOrig {
		res := Result{
			Status:      "UNSAT",
			CubesTotal:  1,
			CubesSolved: 1,
			ProofMode:   mode,
		}
		if emitRUP {
			res.RUPTrace = []rup.Clause{{}}
		}
		if emitDRAT {
			// If f already contains [], empty clause alone is immediately RUP/DRAT;
			// otherwise symClauses contributed to deriving the empty clause.
			var prefix []rup.Clause
			if mode == ProofModeSymBrokenRAT && slices.ContainsFunc(symClauses, func(c rup.Clause) bool { return len(c) == 0 }) {
				prefix = symClauses
			}
			res.DRATTrace = buildDRATTrace(prefix, []rup.Clause{{}})
		}
		return res
	}

	// Fast-path: zero-variable formula with no empty clause.
	if f.NumVars == 0 {
		return Result{
			Status:      "SAT",
			Model:       []bool{},
			CubesTotal:  1,
			CubesSolved: 1,
			ProofMode:   mode,
		}
	}

	depth := opts.Depth
	if depth < 0 {
		depth = 0
	}
	if depth > maxCnCDepth {
		depth = maxCnCDepth
	}

	// Build complete deterministic binary cube tree up to depth d.
	var leaves []cncLeaf
	var earlyModel []bool
	var buildTree func(cube []int32, remDepth int) *cncNode
	buildTree = func(cube []int32, remDepth int) *cncNode {
		node := &cncNode{
			cube:     cube,
			splitVar: -1,
			leafIdx:  -1,
		}
		if earlyModel != nil {
			return node
		}
		if remDepth == 0 {
			node.leafIdx = len(leaves)
			leaves = append(leaves, cncLeaf{node: node})
			return node
		}
		splitVar, conflict, satModel := analyzeCubeAndPickSplit(f.NumVars, workClauses, cube)
		if conflict {
			node.leafIdx = len(leaves)
			leaves = append(leaves, cncLeaf{node: node, inlineClosed: true})
			return node
		}
		if satModel != nil {
			if err := rup.VerifyModel(f.NumVars, f.Clauses, satModel); err == nil {
				earlyModel = satModel
				return node
			}
		}
		if splitVar < 0 {
			node.leafIdx = len(leaves)
			leaves = append(leaves, cncLeaf{node: node})
			return node
		}

		node.splitVar = splitVar
		leftCube := make([]int32, len(cube)+1)
		copy(leftCube, cube)
		leftCube[len(cube)] = rup.Lit(splitVar, false)
		rightCube := make([]int32, len(cube)+1)
		copy(rightCube, cube)
		rightCube[len(cube)] = rup.Lit(splitVar, true)

		node.left = buildTree(leftCube, remDepth-1)
		node.right = buildTree(rightCube, remDepth-1)
		return node
	}

	root := buildTree(nil, depth)
	if earlyModel != nil {
		return Result{
			Status:      "SAT",
			Model:       earlyModel,
			CubesTotal:  1,
			CubesSolved: 1,
			ProofMode:   mode,
		}
	}

	// Clamp worker count to [1, min(GOMAXPROCS, 64)] and no more than len(leaves).
	maxWorkers := runtime.GOMAXPROCS(0)
	if maxWorkers > 64 {
		maxWorkers = 64
	}
	if maxWorkers < 1 {
		maxWorkers = 1
	}
	workers := opts.Workers
	if workers < 1 {
		workers = 1
	}
	if workers > maxWorkers {
		workers = maxWorkers
	}
	if workers > len(leaves) {
		workers = len(leaves)
	}

	leafResults := make([]cncLeafResult, len(leaves))
	ctx, cancel := context.WithCancel(parentCtx)
	defer cancel()

	// Build leaf solver options: default to v3 and force append-only RUP mode inside leaves
	// so clause lifting is strictly monotonic and sound without multiset deletion drift.
	baseSolveOpts := opts.Solve
	if baseSolveOpts.Mode == "" {
		baseSolveOpts.Mode = "v3"
	}
	baseSolveOpts.Ctx = ctx
	if needProof {
		baseSolveOpts.EmitProof = true
		baseSolveOpts.EmitDRAT = false
	} else {
		baseSolveOpts.EmitProof = false
		baseSolveOpts.EmitDRAT = false
	}

	var satFound atomic.Bool
	jobs := make(chan int, len(leaves))
	for i := range leaves {
		if leaves[i].inlineClosed {
			leafResults[i] = cncLeafResult{
				res: Result{
					Status:    "UNSAT",
					ProofMode: mode,
				},
			}
			continue
		}
		jobs <- i
	}
	close(jobs)

	var wg sync.WaitGroup
	for w := 0; w < workers; w++ {
		wg.Add(1)
		go func() {
			defer wg.Done()
			for idx := range jobs {
				if satFound.Load() || ctx.Err() != nil {
					return
				}
				leaf := leaves[idx]
				cube := leaf.node.cube

				leafClauses := make([]rup.Clause, len(workClauses), len(workClauses)+len(cube))
				copy(leafClauses, workClauses)
				for _, lit := range cube {
					leafClauses = append(leafClauses, rup.Clause{lit})
				}

				res := SolveWithOptions(CNF{NumVars: f.NumVars, Clauses: leafClauses}, nil, baseSolveOpts)
				if res.Status == "SAT" {
					if err := rup.VerifyModel(f.NumVars, f.Clauses, res.Model); err == nil {
						leafResults[idx] = cncLeafResult{res: res}
						satFound.Store(true)
						cancel()
						return
					}
					res.Status = "UNKNOWN"
					res.Model = nil
				}

				var lifted []rup.Clause
				if res.Status == "UNSAT" && needProof {
					lifted = liftLeafTrace(cube, res.RUPTrace)
					// Release unlifted trace promptly to limit peak memory.
					res.RUPTrace = nil
				}
				leafResults[idx] = cncLeafResult{
					res:    res,
					lifted: lifted,
				}
			}
		}()
	}
	wg.Wait()

	// Aggregate solver statistics across all leaves.
	var agg Result
	agg.CubesTotal = len(leaves)
	agg.ProofMode = mode
	firstSAT := -1
	allUNSAT := true

	for i, lr := range leafResults {
		agg.Decisions += lr.res.Decisions
		agg.Conflicts += lr.res.Conflicts
		agg.Propagates += lr.res.Propagates
		agg.Restarts += lr.res.Restarts
		agg.LearnedClauses += lr.res.LearnedClauses
		agg.DeletedClauses += lr.res.DeletedClauses
		agg.GlueClauses += lr.res.GlueClauses
		if lr.res.PeakHeapBytes > agg.PeakHeapBytes {
			agg.PeakHeapBytes = lr.res.PeakHeapBytes
		}
		switch lr.res.Status {
		case "SAT":
			agg.CubesSolved++
			allUNSAT = false
			if firstSAT < 0 {
				firstSAT = i
			}
		case "UNSAT":
			agg.CubesSolved++
		default:
			allUNSAT = false
		}
	}

	var ms runtime.MemStats
	runtime.ReadMemStats(&ms)
	if ms.HeapAlloc > agg.PeakHeapBytes {
		agg.PeakHeapBytes = ms.HeapAlloc
	}

	if firstSAT >= 0 {
		agg.Status = "SAT"
		agg.Model = slices.Clone(leafResults[firstSAT].res.Model)
		return agg
	}
	if !allUNSAT {
		agg.Status = "UNKNOWN"
		return agg
	}

	agg.Status = "UNSAT"
	if needProof {
		var unified []rup.Clause
		var emitNode func(n *cncNode)
		emitNode = func(n *cncNode) {
			if n.splitVar < 0 {
				leaf := leaves[n.leafIdx]
				if leaf.inlineClosed {
					unified = append(unified, negateCube(n.cube))
					return
				}
				unified = append(unified, leafResults[n.leafIdx].lifted...)
				return
			}
			emitNode(n.left)
			emitNode(n.right)
			// Both children derived ¬(cube ∧ v) and ¬(cube ∧ ¬v), so ¬cube is 1-step RUP.
			unified = append(unified, negateCube(n.cube))
		}
		emitNode(root)

		if emitRUP {
			agg.RUPTrace = unified
		}
		if emitDRAT {
			agg.DRATTrace = buildDRATTrace(symClauses, unified)
		}
	}

	return agg
}

func validClauses(numVars int, clauses []rup.Clause) bool {
	for _, c := range clauses {
		for _, l := range c {
			if l < 0 || rup.LitVar(l) >= numVars {
				return false
			}
		}
	}
	return true
}

func dedupPreserveOrder(raw rup.Clause) (rup.Clause, bool) {
	if len(raw) <= 1 {
		return slices.Clone(raw), false
	}
	out := make(rup.Clause, 0, len(raw))
	for _, l := range raw {
		if slices.Contains(out, l^1) {
			return nil, true
		}
		if !slices.Contains(out, l) {
			out = append(out, l)
		}
	}
	return out, false
}

func negateCube(cube []int32) rup.Clause {
	if len(cube) == 0 {
		return rup.Clause{}
	}
	out := make(rup.Clause, len(cube))
	for i, l := range cube {
		out[i] = rup.Neg(l)
	}
	return out
}

// liftLeafTrace lifts an append-only RUP trace from (F ∪ cube) to F by prefixing every
// non-tautological learned clause L with ¬cube, deduplicating literals, and guaranteeing
// the lifted trace ends with ¬cube.
func liftLeafTrace(cube []int32, trace []rup.Clause) []rup.Clause {
	negCube := negateCube(cube)
	out := make([]rup.Clause, 0, len(trace)+1)
	emittedNegCube := false

	for _, raw := range trace {
		lifted, taut := liftClause(negCube, raw)
		if taut {
			continue
		}
		if len(lifted) == len(negCube) {
			emittedNegCube = true
		}
		out = append(out, lifted)
	}
	if !emittedNegCube {
		out = append(out, slices.Clone(negCube))
	}
	return out
}

// liftClause computes dedup(negCube ∨ raw), returning taut=true if the result is tautological.
// Precondition: negCube contains literals on strictly distinct variables.
func liftClause(negCube []int32, raw rup.Clause) (rup.Clause, bool) {
	if len(raw) == 0 {
		return slices.Clone(negCube), false
	}
	if len(negCube) == 0 {
		c, taut := normalizeClause(raw)
		return c, taut
	}

	buf := make(rup.Clause, len(negCube), len(negCube)+len(raw))
	copy(buf, negCube)

	for _, l := range raw {
		negL := l ^ 1
		dup := false
		for _, nc := range negCube {
			if nc == negL {
				return nil, true
			}
			if nc == l {
				dup = true
				break
			}
		}
		if dup {
			continue
		}
		// Guard against duplicates or tautologies within raw itself.
		for _, prev := range buf[len(negCube):] {
			if prev == negL {
				return nil, true
			}
			if prev == l {
				dup = true
				break
			}
		}
		if !dup {
			buf = append(buf, l)
		}
	}
	return buf, false
}

func buildDRATTrace(symClauses, unified []rup.Clause) []drat.Step {
	steps := make([]drat.Step, 0, len(symClauses)+len(unified))
	for _, sc := range symClauses {
		steps = append(steps, drat.Step{
			Delete: false,
			Clause: slices.Clone(sc),
		})
	}
	for _, c := range unified {
		steps = append(steps, drat.Step{
			Delete: false,
			Clause: slices.Clone(c),
		})
	}
	return steps
}

// analyzeCubeAndPickSplit runs unit propagation on clauses augmented with cube assumptions.
// It returns:
//   - conflict=true if BCP derives a contradiction (cube is already UNSAT),
//   - satModel!=nil if all clauses are satisfied (early SAT witness),
//   - splitVar>=0 chosen deterministically by Jeroslow-Wang weight on unsatisfied clauses.
func analyzeCubeAndPickSplit(numVars int, clauses []rup.Clause, cube []int32) (splitVar int, conflict bool, satModel []bool) {
	assign := make([]int8, numVars)
	enq := func(l int32) bool {
		v := l >> 1
		want := int8(1 - 2*int8(l&1))
		if cur := assign[v]; cur != 0 {
			return cur == want
		}
		assign[v] = want
		return true
	}

	// Apply cube assumptions first.
	for _, l := range cube {
		if !enq(l) {
			return -1, true, nil
		}
	}
	// Apply original unit clauses.
	for _, c := range clauses {
		if len(c) == 1 && !enq(c[0]) {
			return -1, true, nil
		}
	}

	// Propagate to fixpoint.
	for {
		changed := false
		for _, c := range clauses {
			if len(c) <= 1 {
				continue
			}
			sat := false
			unassigned := 0
			lastU := int32(-1)
			for _, l := range c {
				val := assign[l>>1] * (1 - 2*int8(l&1))
				if val > 0 {
					sat = true
					break
				}
				if val == 0 {
					unassigned++
					lastU = l
					if unassigned > 1 {
						break
					}
				}
			}
			if sat {
				continue
			}
			if unassigned == 0 {
				return -1, true, nil
			}
			if unassigned == 1 {
				if !enq(lastU) {
					return -1, true, nil
				}
				changed = true
			}
		}
		if !changed {
			break
		}
	}

	// Score unassigned variables in unsatisfied clauses via Jeroslow-Wang heuristic.
	scores := make([]float64, numVars)
	anyUnsat := false
	for _, c := range clauses {
		sat := false
		uCount := 0
		for _, l := range c {
			val := assign[l>>1] * (1 - 2*int8(l&1))
			if val > 0 {
				sat = true
				break
			}
			if val == 0 {
				uCount++
			}
		}
		if sat {
			continue
		}
		anyUnsat = true
		shift := uCount
		if shift > 20 {
			shift = 20
		}
		w := 1.0 / float64(uint64(1)<<shift)
		for _, l := range c {
			v := int(l >> 1)
			if assign[v] == 0 {
				scores[v] += w
			}
		}
	}

	if !anyUnsat {
		model := make([]bool, numVars)
		for v := 0; v < numVars; v++ {
			model[v] = assign[v] > 0
		}
		return -1, false, model
	}

	bestVar := -1
	bestScore := -1.0
	for v := 0; v < numVars; v++ {
		if assign[v] != 0 {
			continue
		}
		if scores[v] > bestScore {
			bestScore = scores[v]
			bestVar = v
		}
	}
	return bestVar, false, nil
}
