package sat

import (
	"context"
	"encoding/binary"
	"math"
	"runtime"
	"slices"

	"noether/internal/drat"
	"noether/internal/sat/rup"
)

const (
	evsiDecayBase   = 0.95
	evsiDecayStart  = 0.80
	evsiDecayStep   = 0.01
	evsiDecayEvery  = 500
	evsiRescale     = 1e100
	evsiScale       = 1e-100
	lubyBase        = 100
	initReduceLimit = 2000
	reduceGrow      = 1.5
	emaFastAlpha    = 1.0 / 32.0
	emaSlowAlpha    = 1.0 / 16384.0
	emaTrailAlpha   = 1.0 / 5000.0
	emaMinConflicts = 100
	emaRestartMult  = 0.8
	emaTrailBlock   = 1.4
	bcpCtxMask      = 4095
	minMaxDepth     = 512
	bcpCanceledCID  = int32(-2)
)

type watchEntry struct {
	cid     int32
	blocker int32
}

type binEntry struct {
	other int32
	cid   int32
}

type varHeap struct {
	heap     []int
	pos      []int
	activity []float64
}

func newVarHeap(numVars int, activity []float64) *varHeap {
	h := &varHeap{
		heap:     make([]int, numVars),
		pos:      make([]int, numVars),
		activity: activity,
	}
	for v := 0; v < numVars; v++ {
		h.heap[v] = v
		h.pos[v] = v
	}
	return h
}

func (h *varHeap) less(i, j int) bool {
	return h.activity[h.heap[i]] > h.activity[h.heap[j]]
}

func (h *varHeap) swap(i, j int) {
	h.heap[i], h.heap[j] = h.heap[j], h.heap[i]
	h.pos[h.heap[i]] = i
	h.pos[h.heap[j]] = j
}

func (h *varHeap) siftUp(i int) {
	for i > 0 {
		p := (i - 1) >> 1
		if !h.less(i, p) {
			break
		}
		h.swap(i, p)
		i = p
	}
}

func (h *varHeap) siftDown(i int) {
	n := len(h.heap)
	for {
		l := (i << 1) + 1
		if l >= n {
			break
		}
		best := l
		if r := l + 1; r < n && h.less(r, l) {
			best = r
		}
		if !h.less(best, i) {
			break
		}
		h.swap(i, best)
		i = best
	}
}

func (h *varHeap) push(v int) {
	if h.pos[v] >= 0 {
		return
	}
	h.pos[v] = len(h.heap)
	h.heap = append(h.heap, v)
	h.siftUp(h.pos[v])
}

func (h *varHeap) pop() int {
	if len(h.heap) == 0 {
		return -1
	}
	top := h.heap[0]
	last := h.heap[len(h.heap)-1]
	h.heap = h.heap[:len(h.heap)-1]
	h.pos[top] = -1
	if len(h.heap) > 0 {
		h.heap[0] = last
		h.pos[last] = 0
		h.siftDown(0)
	}
	return top
}

func (h *varHeap) increase(v int) {
	if h.pos[v] >= 0 {
		h.siftUp(h.pos[v])
	}
}

// Theory is an optional CDCL(T) theory solver callback invoked during SAT solving.
//
// Contract:
//   - Push records a backtracking point matching the solver's new decision level.
//   - Pop(level) restores theory state back to the given decision level.
//   - Assert(lit) notifies the theory that lit was assigned true on the trail.
//     It may return a falsified theory conflict clause confl and/or a unit theory
//     propagation lemma prop (implied literal at index 0, false justification
//     literals at indices 1..).
//   - Check runs when the Boolean assignment is complete (before reporting SAT).
//     It may return a theory conflict/splitting lemma clause confl.
type Theory interface {
	Push()
	Pop(level int)
	Assert(lit int32) (confl, prop []int32)
	Check() (confl []int32)
}

type cdclSolver struct {
	numVars     int
	v3          bool
	restartMode string // "glucose" | "luby"
	emitProof   bool
	emitDRAT    bool
	ctx         context.Context
	th          Theory

	clauses    [][]int32
	learned    []bool
	lbd        []int
	used       []uint8
	lockSeen   []uint32
	lockTag    uint32
	watches    [][]int32      // v2 watch lists
	watchesV3  [][]watchEntry // v3 blocking-literal watch lists (len > 2)
	binWatches [][]binEntry   // v3 binary direct-enqueue watch lists (len == 2)

	assign    []int8 // 0=unassigned, 1=true, -1=false
	level     []int
	reason    []int32 // clause ID or -1
	phase     []bool
	bestPhase []bool
	bestTrail int
	activity  []float64
	varInc    float64
	varDecay  float64
	heap      *varHeap

	trail    []int32
	trailLim []int
	qhead    int
	thQhead  int

	seenTag []uint32
	curTag  uint32

	// v3 LBD & recursive 1-UIP minimization scratch arrays.
	lbdSeen []uint32
	lbdTag  uint32
	minSeen []uint32
	minTag  uint32

	// v3 Glucose EMA restart state.
	emaInit      bool
	fastAvg      float64
	slowAvg      float64
	trailSlowAvg float64

	// v3 tiered clause DB GC & rephasing state.
	activeLearned int
	reduceLimit   int
	nextRephase   int64
	rephaseCount  int
	nextDecayBump int64

	// Proof traces and ref-counted canonical live set for strict multiset DRAT.
	trace     []rup.Clause
	dratTrace []drat.Step
	dratLive  map[string]int

	decisions      int64
	conflicts      int64
	propagates     int64
	restarts       int64
	learnedClauses int64
	deletedClauses int64
	glueClauses    int64
	peakHeapBytes  uint64

	maxConflicts int64
	maxDecisions int64
}

func luby(y int64) int64 {
	size, seq := int64(1), int64(0)
	for size < y+1 {
		seq++
		size = 2*size + 1
	}
	for size-1 != y {
		size = (size - 1) >> 1
		seq--
		y %= size
	}
	return int64(1) << seq
}

// SolveWithBudget runs CDCL v2 with optional conflict/decision budgets (<=0 means unlimited).
// Pure-literal elimination is intentionally never performed so every learned clause and the
// final empty clause form a strict RUP trace when emitProof is true.
func SolveWithBudget(f CNF, emitProof bool, maxConflicts, maxDecisions int64) Result {
	return SolveWithTheory(f, nil, emitProof, maxConflicts, maxDecisions)
}

// SolveWithTheory runs CDCL v2 with an optional Theory solver hook and optional
// conflict/decision budgets (<=0 means unlimited). When th is nil it behaves
// identically to SolveWithBudget. Pure-literal elimination is never performed
// so proof traces stay strict RUP with respect to original clauses plus any
// theory lemmas returned by th.
func SolveWithTheory(f CNF, th Theory, emitProof bool, maxConflicts, maxDecisions int64) Result {
	return SolveWithOptions(f, th, SolveOptions{
		Mode:         "v2",
		EmitProof:    emitProof,
		MaxConflicts: maxConflicts,
		MaxDecisions: maxDecisions,
	})
}

// SolveWithOptions runs the built-in CDCL solver in "v2" (default baseline) or "v3"
// (Glucose LBD, tiered DB GC with DRAT deletions, Glucose EMA restarts, recursive 1-UIP
// minimization, blocking-literal/binary BCP, EVSIDS decay ramp, and periodic rephasing).
// Pure-literal elimination is never performed when EmitProof or EmitDRAT is enabled.
func SolveWithOptions(f CNF, th Theory, opts SolveOptions) Result {
	if opts.Ctx != nil && opts.Ctx.Err() != nil {
		return Result{Status: "UNKNOWN"}
	}
	mode := opts.Mode
	if mode == "" {
		mode = "v2"
	}
	if mode != "v2" && mode != "v3" {
		return Result{Status: "UNKNOWN"}
	}
	isV3 := mode == "v3"
	restartMode := opts.Restart
	if restartMode == "" {
		if isV3 {
			restartMode = "glucose"
		} else {
			restartMode = "luby"
		}
	}
	if restartMode != "glucose" && restartMode != "luby" {
		return Result{Status: "UNKNOWN"}
	}
	if f.NumVars < 0 {
		return Result{Status: "UNKNOWN"}
	}
	for _, c := range f.Clauses {
		for _, l := range c {
			if l < 0 || rup.LitVar(l) >= f.NumVars {
				return Result{Status: "UNKNOWN"}
			}
		}
	}

	s := &cdclSolver{
		numVars:      f.NumVars,
		v3:           isV3,
		restartMode:  restartMode,
		emitProof:    opts.EmitProof,
		emitDRAT:     opts.EmitDRAT,
		ctx:          opts.Ctx,
		th:           th,
		assign:       make([]int8, f.NumVars),
		level:        make([]int, f.NumVars),
		reason:       make([]int32, f.NumVars),
		phase:        make([]bool, f.NumVars),
		activity:     make([]float64, f.NumVars),
		varInc:       1.0,
		varDecay:     evsiDecayBase,
		seenTag:      make([]uint32, f.NumVars),
		reduceLimit:  initReduceLimit,
		nextRephase:  1000,
		nextDecayBump: evsiDecayEvery,
		maxConflicts: opts.MaxConflicts,
		maxDecisions: opts.MaxDecisions,
	}
	if isV3 {
		s.watchesV3 = make([][]watchEntry, 2*f.NumVars)
		s.binWatches = make([][]binEntry, 2*f.NumVars)
		s.bestPhase = make([]bool, f.NumVars)
		s.lbdSeen = make([]uint32, f.NumVars+1)
		s.minSeen = make([]uint32, f.NumVars)
		s.varDecay = evsiDecayStart
	} else {
		s.watches = make([][]int32, 2*f.NumVars)
	}
	if opts.EmitDRAT {
		s.dratLive = make(map[string]int, len(f.Clauses))
	}
	s.heap = newVarHeap(f.NumVars, s.activity)
	for i := range s.reason {
		s.reason[i] = -1
	}

	// Load original clauses (deduplicate and drop tautologies; preserve unit clauses).
	for _, raw := range f.Clauses {
		c, taut := normalizeClause(raw)
		if taut {
			continue
		}
		if len(c) == 0 {
			return s.unsatResult()
		}
		if s.emitDRAT {
			s.dratLive[canonClauseKey(c)]++
		}
		if len(c) == 1 {
			if !s.enqueue(c[0], -1) {
				return s.unsatResult()
			}
			continue
		}
		s.attachClause(c, false, 0)
	}

	if confl := s.propagate(); confl == bcpCanceledCID {
		return s.unknownResult()
	} else if confl >= 0 {
		return s.unsatResult()
	}

	var restartIdx int64
	var conflictsSinceRestart int64
	nextRestart := luby(restartIdx) * lubyBase

	handleConflict := func(confl int32) (done bool, res Result) {
		s.conflicts++
		conflictsSinceRestart++
		if s.decisionLevel() == 0 {
			return true, s.unsatResult()
		}
		if s.maxConflicts > 0 && s.conflicts >= s.maxConflicts {
			return true, s.unknownResult()
		}

		if s.v3 && len(s.trail) > s.bestTrail {
			s.bestTrail = len(s.trail)
			for _, l := range s.trail {
				s.bestPhase[l>>1] = (l & 1) == 0
			}
		}

		learned, btLevel := s.analyze(confl)
		if s.v3 && len(learned) > 1 {
			learned = s.minimizeClause(learned)
			btLevel = s.selectSecondWatch(learned)
		}

		s.learnedClauses++
		lbdVal := 1
		if s.v3 {
			lbdVal = s.computeLBD(learned)
			if lbdVal <= 2 {
				s.glueClauses++
			}
			s.updateEMA(lbdVal)
		}

		if s.emitProof {
			s.trace = append(s.trace, slices.Clone(learned))
		}
		if s.emitDRAT {
			s.recordDRATAdd(learned)
		}

		s.backtrack(btLevel)
		if len(learned) == 1 {
			if !s.enqueue(learned[0], -1) {
				return true, s.unsatResult()
			}
		} else {
			cid := s.attachClause(learned, true, lbdVal)
			if s.v3 {
				s.activeLearned++
			}
			if !s.enqueue(learned[0], cid) {
				return true, s.unsatResult()
			}
		}
		s.decayVars()
		return false, Result{}
	}

	for {
		if s.ctx != nil && s.ctx.Err() != nil {
			return s.unknownResult()
		}

		confl := s.propagate()
		if confl == bcpCanceledCID {
			return s.unknownResult()
		}
		if confl >= 0 {
			if done, res := handleConflict(confl); done {
				return res
			}
			continue
		}

		if s.th != nil {
			thConfl, unsat, needBCP := s.propagateTheory()
			if unsat {
				return s.unsatResult()
			}
			if thConfl >= 0 {
				if done, res := handleConflict(thConfl); done {
					return res
				}
				continue
			}
			if needBCP {
				continue
			}
		}

		// Restart policy check (Glucose EMA or Luby).
		doRestart := false
		if s.restartMode == "glucose" {
			if s.decisionLevel() > 0 && conflictsSinceRestart >= emaMinConflicts && s.emaInit {
				if float64(len(s.trail)) <= emaTrailBlock*s.trailSlowAvg && s.fastAvg*emaRestartMult > s.slowAvg {
					doRestart = true
				}
			}
		} else {
			if conflictsSinceRestart >= nextRestart {
				restartIdx++
				nextRestart = luby(restartIdx) * lubyBase
				doRestart = true
			}
		}
		if doRestart {
			conflictsSinceRestart = 0
			s.restarts++
			if s.restartMode == "glucose" {
				s.fastAvg = s.slowAvg
			}
			s.backtrack(0)
			if s.v3 && s.conflicts >= s.nextRephase {
				s.rephase()
			}
			if s.v3 && s.activeLearned > s.reduceLimit {
				s.reduceDB()
			}
			if s.th != nil {
				continue
			}
		} else if s.v3 && s.decisionLevel() == 0 && s.activeLearned > s.reduceLimit {
			s.reduceDB()
		}

		v := s.pickBranchVar()
		if v < 0 {
			if s.th != nil {
				lemma := s.th.Check()
				if len(lemma) > 0 {
					thConfl, unsat, needLoop := s.addTheoryClause(lemma)
					if unsat {
						return s.unsatResult()
					}
					if thConfl >= 0 {
						if done, res := handleConflict(thConfl); done {
							return res
						}
						continue
					}
					if needLoop {
						continue
					}
					// Non-falsified theory lemma (e.g., splitting clause) added; check if new vars remain.
					if s.pickBranchVar() >= 0 {
						continue
					}
				}
			}
			model := make([]bool, s.numVars)
			for i := 0; i < s.numVars; i++ {
				model[i] = s.assign[i] > 0
			}
			s.updatePeakHeap()
			res := Result{
				Status:         "SAT",
				Model:          model,
				Decisions:      s.decisions,
				Conflicts:      s.conflicts,
				Propagates:     s.propagates,
				Restarts:       s.restarts,
				LearnedClauses: s.learnedClauses,
				DeletedClauses: s.deletedClauses,
				GlueClauses:    s.glueClauses,
				PeakHeapBytes:  s.peakHeapBytes,
			}
			if s.emitProof || s.emitDRAT {
				res.ProofMode = ProofModeRaw
			}
			return res
		}

		if s.maxDecisions > 0 && s.decisions >= s.maxDecisions {
			return s.unknownResult()
		}
		s.decisions++
		s.newDecisionLevel()
		lit := rup.Lit(v, !s.phase[v])
		s.enqueue(lit, -1)
	}
}

func (s *cdclSolver) updatePeakHeap() {
	var ms runtime.MemStats
	runtime.ReadMemStats(&ms)
	if ms.HeapAlloc > s.peakHeapBytes {
		s.peakHeapBytes = ms.HeapAlloc
	}
}

func (s *cdclSolver) unsatResult() Result {
	if s.emitProof {
		s.trace = append(s.trace, rup.Clause{})
	}
	if s.emitDRAT {
		s.dratTrace = append(s.dratTrace, drat.Step{Delete: false, Clause: nil})
	}
	s.updatePeakHeap()
	res := Result{
		Status:         "UNSAT",
		RUPTrace:       s.trace,
		DRATTrace:      s.dratTrace,
		Decisions:      s.decisions,
		Conflicts:      s.conflicts,
		Propagates:     s.propagates,
		Restarts:       s.restarts,
		LearnedClauses: s.learnedClauses,
		DeletedClauses: s.deletedClauses,
		GlueClauses:    s.glueClauses,
		PeakHeapBytes:  s.peakHeapBytes,
	}
	if s.emitProof || s.emitDRAT {
		res.ProofMode = ProofModeRaw
	}
	return res
}

func (s *cdclSolver) unknownResult() Result {
	s.updatePeakHeap()
	res := Result{
		Status:         "UNKNOWN",
		Decisions:      s.decisions,
		Conflicts:      s.conflicts,
		Propagates:     s.propagates,
		Restarts:       s.restarts,
		LearnedClauses: s.learnedClauses,
		DeletedClauses: s.deletedClauses,
		GlueClauses:    s.glueClauses,
		PeakHeapBytes:  s.peakHeapBytes,
	}
	if s.emitProof || s.emitDRAT {
		res.ProofMode = ProofModeRaw
	}
	return res
}

func normalizeClause(raw rup.Clause) ([]int32, bool) {
	if len(raw) <= 1 {
		return slices.Clone(raw), false
	}
	c := slices.Clone(raw)
	slices.Sort(c)
	out := c[:0]
	for _, l := range c {
		if len(out) > 0 {
			prev := out[len(out)-1]
			if prev == l {
				continue
			}
			if prev == (l ^ 1) {
				return nil, true
			}
		}
		out = append(out, l)
	}
	return out, false
}

func canonClauseKey(c []int32) string {
	if len(c) == 0 {
		return ""
	}
	sorted := make([]int32, len(c))
	copy(sorted, c)
	slices.Sort(sorted)
	buf := make([]byte, len(sorted)*4)
	for i, l := range sorted {
		binary.LittleEndian.PutUint32(buf[i*4:], uint32(l))
	}
	return string(buf)
}

func (s *cdclSolver) recordDRATAdd(c []int32) {
	key := canonClauseKey(c)
	if s.dratLive[key] == 0 {
		s.dratTrace = append(s.dratTrace, drat.Step{
			Delete: false,
			Clause: slices.Clone(c),
		})
	}
	s.dratLive[key]++
}

func (s *cdclSolver) attachClause(c []int32, isLearned bool, lbdVal int) int32 {
	cid := int32(len(s.clauses))
	s.clauses = append(s.clauses, c)
	s.learned = append(s.learned, isLearned)
	s.lbd = append(s.lbd, lbdVal)
	s.used = append(s.used, 0)
	s.lockSeen = append(s.lockSeen, 0)
	if s.v3 {
		if len(c) == 2 {
			s.binWatches[c[0]] = append(s.binWatches[c[0]], binEntry{other: c[1], cid: cid})
			s.binWatches[c[1]] = append(s.binWatches[c[1]], binEntry{other: c[0], cid: cid})
		} else {
			s.watchesV3[c[0]] = append(s.watchesV3[c[0]], watchEntry{cid: cid, blocker: c[1]})
			s.watchesV3[c[1]] = append(s.watchesV3[c[1]], watchEntry{cid: cid, blocker: c[0]})
		}
	} else {
		s.watches[c[0]] = append(s.watches[c[0]], cid)
		s.watches[c[1]] = append(s.watches[c[1]], cid)
	}
	return cid
}

func (s *cdclSolver) computeLBD(c []int32) int {
	if len(c) <= 1 {
		return 1
	}
	s.lbdTag++
	if s.lbdTag == 0 {
		clear(s.lbdSeen)
		s.lbdTag = 1
	}
	tag := s.lbdTag
	count := 0
	for _, l := range c {
		lvl := s.level[l>>1]
		if s.lbdSeen[lvl] != tag {
			s.lbdSeen[lvl] = tag
			count++
		}
	}
	return count
}

func (s *cdclSolver) updateEMA(lbdVal int) {
	if !s.emaInit {
		s.fastAvg = float64(lbdVal)
		s.slowAvg = float64(lbdVal)
		s.trailSlowAvg = float64(len(s.trail))
		s.emaInit = true
		return
	}
	s.fastAvg += (float64(lbdVal) - s.fastAvg) * emaFastAlpha
	s.slowAvg += (float64(lbdVal) - s.slowAvg) * emaSlowAlpha
	s.trailSlowAvg += (float64(len(s.trail)) - s.trailSlowAvg) * emaTrailAlpha
}

func (s *cdclSolver) rephase() {
	s.rephaseCount++
	s.nextRephase = s.conflicts + 1000 + int64(s.rephaseCount)*500
	switch s.rephaseCount % 4 {
	case 0:
		if s.bestTrail > 0 {
			copy(s.phase, s.bestPhase)
		}
	case 1:
		for i := range s.phase {
			s.phase[i] = !s.phase[i]
		}
	case 2:
		clear(s.phase)
	case 3:
		for i := range s.phase {
			s.phase[i] = true
		}
	}
}

func (s *cdclSolver) reduceDB() {
	s.updatePeakHeap()
	s.reduceLimit = int(float64(s.reduceLimit) * reduceGrow)

	// Mark currently locked reason clauses on the trail (must never be deleted).
	s.lockTag++
	if s.lockTag == 0 {
		clear(s.lockSeen)
		s.lockTag = 1
	}
	for _, l := range s.trail {
		if r := s.reason[l>>1]; r >= 0 {
			s.lockSeen[r] = s.lockTag
		}
	}

	var cands []int32
	for cid, c := range s.clauses {
		if c == nil || !s.learned[cid] || len(c) <= 2 || s.lbd[cid] <= 2 {
			continue
		}
		if s.lockSeen[cid] == s.lockTag {
			continue
		}
		// Tier-2 (3 <= lbd <= 6): protect for one GC cycle if recently used.
		if s.lbd[cid] <= 6 && s.used[cid] > 0 {
			s.used[cid] = 0
			continue
		}
		cands = append(cands, int32(cid))
	}

	numDel := len(cands) / 2
	if numDel == 0 {
		return
	}

	// Sort weaker clauses first: higher LBD, then longer length, then older cid.
	slices.SortFunc(cands, func(a, b int32) int {
		if s.lbd[a] != s.lbd[b] {
			if s.lbd[a] > s.lbd[b] {
				return -1
			}
			return 1
		}
		la, lb := len(s.clauses[a]), len(s.clauses[b])
		if la != lb {
			if la > lb {
				return -1
			}
			return 1
		}
		if a < b {
			return -1
		}
		if a > b {
			return 1
		}
		return 0
	})

	for i := 0; i < numDel; i++ {
		cid := cands[i]
		c := s.clauses[cid]
		if s.emitDRAT {
			key := canonClauseKey(c)
			if cnt := s.dratLive[key]; cnt > 0 {
				cnt--
				if cnt == 0 {
					s.dratTrace = append(s.dratTrace, drat.Step{
						Delete: true,
						Clause: slices.Clone(c),
					})
					delete(s.dratLive, key)
				} else {
					s.dratLive[key] = cnt
				}
			}
		}
		s.clauses[cid] = nil
		s.activeLearned--
		s.deletedClauses++
	}

	// Compact non-binary watch lists so tombstoned clauses are never dereferenced.
	for lit := range s.watchesV3 {
		ws := s.watchesV3[lit]
		j := 0
		for i := range ws {
			if s.clauses[ws[i].cid] != nil {
				ws[j] = ws[i]
				j++
			}
		}
		s.watchesV3[lit] = ws[:j]
	}
}

func (s *cdclSolver) decisionLevel() int {
	return len(s.trailLim)
}

func (s *cdclSolver) newDecisionLevel() {
	s.trailLim = append(s.trailLim, len(s.trail))
	if s.th != nil {
		s.th.Push()
	}
}

func (s *cdclSolver) litVal(l int32) int8 {
	return s.assign[l>>1] * (1 - 2*int8(l&1))
}

func (s *cdclSolver) enqueue(l int32, reason int32) bool {
	if v := s.litVal(l); v != 0 {
		return v > 0
	}
	vr := l >> 1
	s.assign[vr] = 1 - 2*int8(l&1)
	s.level[vr] = s.decisionLevel()
	s.reason[vr] = reason
	s.trail = append(s.trail, l)
	return true
}

func (s *cdclSolver) backtrack(lvl int) {
	if s.decisionLevel() <= lvl {
		return
	}
	limit := s.trailLim[lvl]
	for i := len(s.trail) - 1; i >= limit; i-- {
		l := s.trail[i]
		v := int(l >> 1)
		s.phase[v] = (l & 1) == 0
		s.assign[v] = 0
		s.reason[v] = -1
		s.heap.push(v)
	}
	s.trail = s.trail[:limit]
	s.qhead = limit
	if s.thQhead > limit {
		s.thQhead = limit
	}
	s.trailLim = s.trailLim[:lvl]
	if s.th != nil {
		s.th.Pop(lvl)
	}
}

func (s *cdclSolver) ensureVar(v int) {
	for s.numVars <= v {
		nv := s.numVars
		s.numVars++
		if s.v3 {
			s.watchesV3 = append(s.watchesV3, nil, nil)
			s.binWatches = append(s.binWatches, nil, nil)
			s.bestPhase = append(s.bestPhase, false)
			s.lbdSeen = append(s.lbdSeen, 0)
			s.minSeen = append(s.minSeen, 0)
		} else {
			s.watches = append(s.watches, nil, nil)
		}
		s.assign = append(s.assign, 0)
		s.level = append(s.level, 0)
		s.reason = append(s.reason, -1)
		s.phase = append(s.phase, false)
		s.activity = append(s.activity, 0)
		s.seenTag = append(s.seenTag, 0)
		s.heap.activity = s.activity
		s.heap.pos = append(s.heap.pos, -1)
		s.heap.push(nv)
	}
}

// propagateTheory notifies the theory solver of newly assigned trail literals.
// Returns (conflCID, unsat, needBCP).
func (s *cdclSolver) propagateTheory() (int32, bool, bool) {
	for s.thQhead < len(s.trail) {
		lit := s.trail[s.thQhead]
		s.thQhead++
		confl, prop := s.th.Assert(lit)
		if len(confl) > 0 {
			return s.addTheoryClause(confl)
		}
		if len(prop) > 0 {
			return s.addTheoryClause(prop)
		}
	}
	return -1, false, false
}

// addTheoryClause installs a theory lemma (conflict, propagation, or splitting clause)
// into the clause database while preserving the 2-watched-literal and 1-UIP invariants.
// Returns (conflCID, unsat, needLoop).
func (s *cdclSolver) addTheoryClause(raw []int32) (int32, bool, bool) {
	c, taut := normalizeClause(raw)
	if taut {
		return -1, false, false
	}
	if len(c) == 0 {
		return -1, true, false
	}
	for _, l := range c {
		if l >= 0 {
			s.ensureVar(int(l >> 1))
		}
	}
	if s.emitDRAT {
		s.dratLive[canonClauseKey(c)]++
	}
	if len(c) == 1 {
		v := s.litVal(c[0])
		if v > 0 {
			return -1, false, false
		}
		if s.decisionLevel() == 0 {
			if !s.enqueue(c[0], -1) {
				return -1, true, false
			}
			return -1, false, true
		}
		// Globally valid unit theory lemma: assert at decision level 0.
		s.backtrack(0)
		if !s.enqueue(c[0], -1) {
			return -1, true, false
		}
		return -1, false, true
	}

	// Partition literals into unassigned/true vs false, tracking highest false levels.
	numUnassigned := 0
	numTrue := 0
	unassignedIdx := -1
	maxFalseLvl := -1
	bestFalseIdx := -1
	secondFalseIdx := -1
	secondFalseLvl := -1

	for i, l := range c {
		val := s.litVal(l)
		if val > 0 {
			numTrue++
		} else if val == 0 {
			numUnassigned++
			unassignedIdx = i
		} else {
			lv := s.level[l>>1]
			if lv >= maxFalseLvl {
				secondFalseLvl = maxFalseLvl
				secondFalseIdx = bestFalseIdx
				maxFalseLvl = lv
				bestFalseIdx = i
			} else if lv > secondFalseLvl {
				secondFalseLvl = lv
				secondFalseIdx = i
			}
		}
	}

	if numTrue > 0 {
		// Place a satisfied literal at index 0 to keep 2WL satisfied.
		for i, l := range c {
			if s.litVal(l) > 0 {
				c[0], c[i] = c[i], c[0]
				break
			}
		}
		s.attachClause(c, false, 0)
		return -1, false, false
	}

	if numUnassigned == 0 {
		// All literals are false: theory conflict.
		if maxFalseLvl == 0 {
			return -1, true, false
		}
		// Place highest-level literal at [0] and second-highest at [1].
		if bestFalseIdx != 0 {
			c[0], c[bestFalseIdx] = c[bestFalseIdx], c[0]
			if secondFalseIdx == 0 {
				secondFalseIdx = bestFalseIdx
			}
		}
		if secondFalseIdx >= 0 && secondFalseIdx != 1 {
			c[1], c[secondFalseIdx] = c[secondFalseIdx], c[1]
		}
		cid := s.attachClause(c, false, 0)
		if maxFalseLvl < s.decisionLevel() {
			s.backtrack(maxFalseLvl)
		}
		return cid, false, false
	}

	if numUnassigned == 1 {
		// Unit clause under current assignment: propagate c[0] with explanation.
		if unassignedIdx != 0 {
			c[0], c[unassignedIdx] = c[unassignedIdx], c[0]
			if bestFalseIdx == 0 {
				bestFalseIdx = unassignedIdx
			}
		}
		if bestFalseIdx >= 0 && bestFalseIdx != 1 {
			c[1], c[bestFalseIdx] = c[bestFalseIdx], c[1]
		}
		cid := s.attachClause(c, false, 0)
		if maxFalseLvl < s.decisionLevel() {
			s.backtrack(maxFalseLvl)
		}
		if !s.enqueue(c[0], cid) {
			return cid, false, false
		}
		return -1, false, true
	}

	// >= 2 unassigned literals (e.g., lazy splitting lemma or axiom clause).
	firstU, secondU := -1, -1
	for i, l := range c {
		if s.litVal(l) == 0 {
			if firstU < 0 {
				firstU = i
			} else {
				secondU = i
				break
			}
		}
	}
	if firstU != 0 {
		c[0], c[firstU] = c[firstU], c[0]
		if secondU == 0 {
			secondU = firstU
		}
	}
	if secondU != 1 {
		c[1], c[secondU] = c[secondU], c[1]
	}
	s.attachClause(c, false, 0)
	return -1, false, true
}

func (s *cdclSolver) pickBranchVar() int {
	for {
		v := s.heap.pop()
		if v < 0 {
			return -1
		}
		if s.assign[v] == 0 {
			return v
		}
	}
}

func (s *cdclSolver) bumpVar(v int) {
	s.activity[v] += s.varInc
	if s.activity[v] > evsiRescale {
		for i := range s.activity {
			s.activity[i] *= evsiScale
		}
		s.varInc *= evsiScale
	}
	s.heap.increase(v)
}

func (s *cdclSolver) decayVars() {
	if s.v3 && s.varDecay < evsiDecayBase && s.conflicts >= s.nextDecayBump {
		s.nextDecayBump += evsiDecayEvery
		s.varDecay += evsiDecayStep
		if s.varDecay > evsiDecayBase {
			s.varDecay = evsiDecayBase
		}
	}
	s.varInc /= s.varDecay
}

func (s *cdclSolver) propagate() int32 {
	if s.v3 {
		return s.propagateV3()
	}
	for s.qhead < len(s.trail) {
		p := s.trail[s.qhead]
		s.qhead++
		s.propagates++
		if s.ctx != nil && (s.propagates&bcpCtxMask) == 0 && s.ctx.Err() != nil {
			return bcpCanceledCID
		}
		fp := p ^ 1

		ws := s.watches[fp]
		j := 0
		for i := 0; i < len(ws); i++ {
			cid := ws[i]
			c := s.clauses[cid]
			if c[0] == fp {
				c[0], c[1] = c[1], c[0]
			}
			if s.litVal(c[0]) > 0 {
				ws[j] = cid
				j++
				continue
			}
			moved := false
			for k := 2; k < len(c); k++ {
				if s.litVal(c[k]) >= 0 {
					c[1], c[k] = c[k], c[1]
					s.watches[c[1]] = append(s.watches[c[1]], cid)
					moved = true
					break
				}
			}
			if moved {
				continue
			}
			ws[j] = cid
			j++
			if !s.enqueue(c[0], cid) {
				j += copy(ws[j:], ws[i+1:])
				s.watches[fp] = ws[:j]
				return cid
			}
		}
		s.watches[fp] = ws[:j]
	}
	return -1
}

func (s *cdclSolver) propagateV3() int32 {
	for s.qhead < len(s.trail) {
		p := s.trail[s.qhead]
		s.qhead++
		s.propagates++
		if s.ctx != nil && (s.propagates&bcpCtxMask) == 0 && s.ctx.Err() != nil {
			return bcpCanceledCID
		}
		fp := p ^ 1

		// Fast-path: binary clauses directly inspect/enqueue without dereferencing s.clauses.
		for _, bw := range s.binWatches[fp] {
			val := s.litVal(bw.other)
			if val > 0 {
				continue
			}
			if val < 0 {
				return bw.cid
			}
			vr := bw.other >> 1
			s.assign[vr] = 1 - 2*int8(bw.other&1)
			s.level[vr] = s.decisionLevel()
			s.reason[vr] = bw.cid
			s.trail = append(s.trail, bw.other)
		}

		// Non-binary clauses with blocking literals.
		ws := s.watchesV3[fp]
		j := 0
		for i := 0; i < len(ws); i++ {
			w := ws[i]
			if s.litVal(w.blocker) > 0 {
				ws[j] = w
				j++
				continue
			}
			cid := w.cid
			c := s.clauses[cid]
			if c[0] == fp {
				c[0], c[1] = c[1], c[0]
			}
			first := c[0]
			if first != w.blocker && s.litVal(first) > 0 {
				ws[j] = watchEntry{cid: cid, blocker: first}
				j++
				continue
			}
			moved := false
			for k := 2; k < len(c); k++ {
				if s.litVal(c[k]) >= 0 {
					c[1], c[k] = c[k], c[1]
					s.watchesV3[c[1]] = append(s.watchesV3[c[1]], watchEntry{cid: cid, blocker: first})
					moved = true
					break
				}
			}
			if moved {
				continue
			}
			ws[j] = watchEntry{cid: cid, blocker: first}
			j++
			if !s.enqueue(first, cid) {
				j += copy(ws[j:], ws[i+1:])
				s.watchesV3[fp] = ws[:j]
				return cid
			}
		}
		s.watchesV3[fp] = ws[:j]
	}
	return -1
}

func (s *cdclSolver) touchClause(cid int32, c []int32) {
	if s.v3 && cid >= 0 && s.learned[cid] && len(c) > 2 && s.lbd[cid] > 2 {
		s.used[cid] = 1
		if nl := s.computeLBD(c); nl < s.lbd[cid] {
			s.lbd[cid] = nl
		}
	}
}

// analyze performs 1-UIP conflict analysis returning the learned clause (with the asserting
// literal at index 0 and second-highest-level literal at index 1) and the backtrack level.
func (s *cdclSolver) analyze(confl int32) ([]int32, int) {
	s.curTag++
	if s.curTag == 0 {
		clear(s.seenTag)
		s.curTag = 1
	}
	tag := s.curTag
	curLvl := s.decisionLevel()

	learned := make([]int32, 1, 8)
	pathC := 0
	p := int32(-1)
	idx := len(s.trail) - 1

	for {
		var cid int32
		var c []int32
		if p < 0 {
			cid = confl
			c = s.clauses[confl]
		} else {
			cid = s.reason[p>>1]
			c = s.clauses[cid]
		}
		s.touchClause(cid, c)
		for _, q := range c {
			v := int(q >> 1)
			if p >= 0 && v == int(p>>1) {
				continue
			}
			if s.seenTag[v] == tag {
				continue
			}
			if s.level[v] > 0 {
				s.seenTag[v] = tag
				s.bumpVar(v)
				if s.level[v] == curLvl {
					pathC++
				} else {
					learned = append(learned, q)
				}
			}
		}
		for s.seenTag[s.trail[idx]>>1] != tag {
			idx--
		}
		p = s.trail[idx]
		s.seenTag[p>>1] = 0
		pathC--
		idx--
		if pathC == 0 {
			break
		}
	}

	learned[0] = p ^ 1
	if len(learned) == 1 {
		return learned, 0
	}

	btLevel := s.selectSecondWatch(learned)
	return learned, btLevel
}

// selectSecondWatch places a literal with maximum decision level in learned[1:] at index 1
// for 2-watched literals and returns its decision level as the backtrack level.
func (s *cdclSolver) selectSecondWatch(learned []int32) int {
	if len(learned) <= 1 {
		return 0
	}
	bestIdx := 1
	btLevel := s.level[learned[1]>>1]
	for i := 2; i < len(learned); i++ {
		if l := s.level[learned[i]>>1]; l > btLevel {
			btLevel = l
			bestIdx = i
		}
	}
	learned[1], learned[bestIdx] = learned[bestIdx], learned[1]
	return btLevel
}

// minimizeClause performs recursive 1-UIP conflict clause minimization using minSeen
// and a 64-bit level abstraction mask. learned[0] is always retained; any literal in
// learned[1:] whose reason literals are all DL 0, in learned, or recursively redundant
// is pruned while keeping the resulting clause strictly RUP-sound.
func (s *cdclSolver) minimizeClause(learned []int32) []int32 {
	if len(learned) <= 1 {
		return learned
	}
	if s.minTag > math.MaxUint32-8 {
		clear(s.minSeen)
		s.minTag = 0
	}
	s.minTag += 4
	tagIn := s.minTag
	tagRem := s.minTag + 1
	tagKeep := s.minTag + 2

	var abstractMask uint64
	for i := 1; i < len(learned); i++ {
		v := int(learned[i] >> 1)
		s.minSeen[v] = tagIn
		abstractMask |= uint64(1) << (uint(s.level[v]) & 63)
	}

	var check func(v int, isRoot bool, depth int) bool
	check = func(v int, isRoot bool, depth int) bool {
		if s.level[v] == 0 {
			return true
		}
		if depth > minMaxDepth {
			return false
		}
		if !isRoot {
			st := s.minSeen[v]
			if st == tagIn || st == tagRem {
				return true
			}
			if st == tagKeep {
				return false
			}
			if (abstractMask & (uint64(1) << (uint(s.level[v]) & 63))) == 0 {
				s.minSeen[v] = tagKeep
				return false
			}
		}
		r := s.reason[v]
		if r < 0 {
			if !isRoot {
				s.minSeen[v] = tagKeep
			}
			return false
		}
		c := s.clauses[r]
		for _, q := range c {
			w := int(q >> 1)
			if w == v {
				continue
			}
			if !check(w, false, depth+1) {
				if !isRoot {
					s.minSeen[v] = tagKeep
				}
				return false
			}
		}
		s.minSeen[v] = tagRem
		return true
	}

	out := learned[:1]
	for i := 1; i < len(learned); i++ {
		v := int(learned[i] >> 1)
		if check(v, true, 0) {
			continue
		}
		out = append(out, learned[i])
	}
	return out
}
