package codegen

const runtimeSatSource = `
type noeRamseyCNFRec struct {
	vars        []string
	clauses     [][]int64
	num_vars    int64
	num_clauses int64
}

type noeSchurCNFRec struct {
	vars        int64
	num_vars    int64
	num_clauses int64
	clauses     [][]int64
}

type noeSatResultRec struct {
	sat         bool
	status      noeStatus
	decisions   int64
	conflicts   int64
	rup_clauses int64
	model       *noeMapVal[string, bool]
	cert        noeCert
}

func noeRamseyCNF(n, r, s int64) noeRamseyCNFRec {
	if n <= 0 || r <= 0 || s <= 0 {
		return noeRamseyCNFRec{vars: []string{}, clauses: [][]int64{}, num_vars: 0, num_clauses: 0}
	}
	ni, ri, si := int(n), int(r), int(s)
	edgeVar := make([][]int, ni)
	for i := 0; i < ni; i++ {
		edgeVar[i] = make([]int, ni)
		for j := 0; j < ni; j++ {
			edgeVar[i][j] = -1
		}
	}
	numVars := 0
	for i := 0; i < ni; i++ {
		for j := i + 1; j < ni; j++ {
			numVars++
			edgeVar[i][j] = numVars
			edgeVar[j][i] = numVars
		}
	}
	var clauses [][]int64
	var comb []int
	var emitCliques func(start, k int, neg bool)
	emitCliques = func(start, k int, neg bool) {
		if len(comb) == k {
			cl := make([]int64, 0, k*(k-1)/2)
			for i := 0; i < k; i++ {
				for j := i + 1; j < k; j++ {
					v := int64(edgeVar[comb[i]][comb[j]])
					if neg {
						cl = append(cl, -v)
					} else {
						cl = append(cl, v)
					}
				}
			}
			clauses = append(clauses, cl)
			return
		}
		need := k - len(comb)
		for v := start; v <= ni-need; v++ {
			comb = append(comb, v)
			emitCliques(v+1, k, neg)
			comb = comb[:len(comb)-1]
		}
	}
	if ri <= ni {
		emitCliques(0, ri, false)
	}
	if si <= ni {
		emitCliques(0, si, true)
	}
	vars := make([]string, numVars)
	for i := 0; i < numVars; i++ {
		vars[i] = "e" + strconv.Itoa(i+1)
	}
	return noeRamseyCNFRec{
		vars:        vars,
		clauses:     clauses,
		num_vars:    int64(numVars),
		num_clauses: int64(len(clauses)),
	}
}

func noeSchurCNF(n, colors int64) noeSchurCNFRec {
	if n < 0 || colors <= 0 {
		noeFail("E_RUNTIME_DOMAIN", "schur_cnf() requires n >= 0 and colors >= 1")
	}
	ni, ci := int(n), int(colors)
	numVars := ni * ci
	cvar := func(x, c int) int64 { return int64((x-1)*ci + c + 1) }
	var clauses [][]int64
	for x := 1; x <= ni; x++ {
		alo := make([]int64, ci)
		for c := 0; c < ci; c++ {
			alo[c] = cvar(x, c)
		}
		clauses = append(clauses, alo)
		for c1 := 0; c1 < ci; c1++ {
			for c2 := c1 + 1; c2 < ci; c2++ {
				clauses = append(clauses, []int64{-cvar(x, c1), -cvar(x, c2)})
			}
		}
	}
	for x := 1; x <= ni; x++ {
		for y := x; x+y <= ni; y++ {
			z := x + y
			for c := 0; c < ci; c++ {
				if x == y {
					clauses = append(clauses, []int64{-cvar(x, c), -cvar(z, c)})
				} else {
					clauses = append(clauses, []int64{-cvar(x, c), -cvar(y, c), -cvar(z, c)})
				}
			}
		}
	}
	return noeSchurCNFRec{
		vars:        int64(numVars),
		num_vars:    int64(numVars),
		num_clauses: int64(len(clauses)),
		clauses:     clauses,
	}
}

// ---- CDCL SAT solver: faithful port of internal/sat (v2 / Luby baseline, proof emission on) ----
// Decision/conflict counts are printed by programs, so every heuristic below (EVSIDS heap, phase
// saving, Luby restarts, 1-UIP analysis, watch-list order) mirrors the interpreter's solver exactly.

type noeVarHeap struct {
	heap     []int
	pos      []int
	activity []float64
}

func noeNewVarHeap(numVars int, activity []float64) *noeVarHeap {
	h := &noeVarHeap{heap: make([]int, numVars), pos: make([]int, numVars), activity: activity}
	for v := 0; v < numVars; v++ {
		h.heap[v] = v
		h.pos[v] = v
	}
	return h
}

func (h *noeVarHeap) less(i, j int) bool { return h.activity[h.heap[i]] > h.activity[h.heap[j]] }

func (h *noeVarHeap) swap(i, j int) {
	h.heap[i], h.heap[j] = h.heap[j], h.heap[i]
	h.pos[h.heap[i]] = i
	h.pos[h.heap[j]] = j
}

func (h *noeVarHeap) siftUp(i int) {
	for i > 0 {
		p := (i - 1) >> 1
		if !h.less(i, p) {
			break
		}
		h.swap(i, p)
		i = p
	}
}

func (h *noeVarHeap) siftDown(i int) {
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

func (h *noeVarHeap) push(v int) {
	if h.pos[v] >= 0 {
		return
	}
	h.pos[v] = len(h.heap)
	h.heap = append(h.heap, v)
	h.siftUp(h.pos[v])
}

func (h *noeVarHeap) pop() int {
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

func (h *noeVarHeap) increase(v int) {
	if h.pos[v] >= 0 {
		h.siftUp(h.pos[v])
	}
}

type noeSatSolver struct {
	numVars   int
	clauses   [][]int32
	watches   [][]int32
	assign    []int8
	level     []int
	reason    []int32
	phase     []bool
	activity  []float64
	varInc    float64
	varDecay  float64
	heap      *noeVarHeap
	trail     []int32
	trailLim  []int
	qhead     int
	seenTag   []uint32
	curTag    uint32
	trace     [][]int32
	decisions int64
	conflicts int64
}

func noeLuby(y int64) int64 {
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

func noeDimacsToLit(d int64) int32 {
	if d > 0 {
		return int32(2 * (d - 1))
	}
	return int32(2*(-d-1) + 1)
}

func noeNormalizeClause(raw []int32) ([]int32, bool) {
	if len(raw) <= 1 {
		return append([]int32(nil), raw...), false
	}
	c := append([]int32(nil), raw...)
	for i := 1; i < len(c); i++ {
		for j := i; j > 0 && c[j] < c[j-1]; j-- {
			c[j], c[j-1] = c[j-1], c[j]
		}
	}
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

func (s *noeSatSolver) litVal(l int32) int8 { return s.assign[l>>1] * (1 - 2*int8(l&1)) }

func (s *noeSatSolver) decisionLevel() int { return len(s.trailLim) }

func (s *noeSatSolver) enqueue(l int32, reason int32) bool {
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

func (s *noeSatSolver) attachClause(c []int32) int32 {
	cid := int32(len(s.clauses))
	s.clauses = append(s.clauses, c)
	s.watches[c[0]] = append(s.watches[c[0]], cid)
	s.watches[c[1]] = append(s.watches[c[1]], cid)
	return cid
}

func (s *noeSatSolver) backtrack(lvl int) {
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
	s.trailLim = s.trailLim[:lvl]
}

func (s *noeSatSolver) pickBranchVar() int {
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

func (s *noeSatSolver) bumpVar(v int) {
	s.activity[v] += s.varInc
	if s.activity[v] > 1e100 {
		for i := range s.activity {
			s.activity[i] *= 1e-100
		}
		s.varInc *= 1e-100
	}
	s.heap.increase(v)
}

func (s *noeSatSolver) propagate() int32 {
	for s.qhead < len(s.trail) {
		p := s.trail[s.qhead]
		s.qhead++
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

func (s *noeSatSolver) selectSecondWatch(learned []int32) int {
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

func (s *noeSatSolver) analyze(confl int32) ([]int32, int) {
	s.curTag++
	if s.curTag == 0 {
		for i := range s.seenTag {
			s.seenTag[i] = 0
		}
		s.curTag = 1
	}
	tag := s.curTag
	curLvl := s.decisionLevel()
	learned := make([]int32, 1, 8)
	pathC := 0
	p := int32(-1)
	idx := len(s.trail) - 1
	for {
		var c []int32
		if p < 0 {
			c = s.clauses[confl]
		} else {
			c = s.clauses[s.reason[p>>1]]
		}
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
	return learned, s.selectSecondWatch(learned)
}

type noeSatRun struct {
	sat       bool
	model     []bool
	trace     [][]int32
	decisions int64
	conflicts int64
}

func noeCdclSolve(numVars int, clauses [][]int32) noeSatRun {
	s := &noeSatSolver{
		numVars:  numVars,
		assign:   make([]int8, numVars),
		level:    make([]int, numVars),
		reason:   make([]int32, numVars),
		phase:    make([]bool, numVars),
		activity: make([]float64, numVars),
		varInc:   1.0,
		varDecay: 0.95,
		seenTag:  make([]uint32, numVars),
		watches:  make([][]int32, 2*numVars),
	}
	s.heap = noeNewVarHeap(numVars, s.activity)
	for i := range s.reason {
		s.reason[i] = -1
	}
	unsat := func() noeSatRun {
		s.trace = append(s.trace, []int32{})
		return noeSatRun{sat: false, trace: s.trace, decisions: s.decisions, conflicts: s.conflicts}
	}
	for _, raw := range clauses {
		c, taut := noeNormalizeClause(raw)
		if taut {
			continue
		}
		if len(c) == 0 {
			return unsat()
		}
		if len(c) == 1 {
			if !s.enqueue(c[0], -1) {
				return unsat()
			}
			continue
		}
		s.attachClause(c)
	}
	if confl := s.propagate(); confl >= 0 {
		return unsat()
	}
	var restartIdx, conflictsSinceRestart int64
	nextRestart := noeLuby(restartIdx) * 100
	for {
		if confl := s.propagate(); confl >= 0 {
			s.conflicts++
			conflictsSinceRestart++
			if s.decisionLevel() == 0 {
				return unsat()
			}
			learned, btLevel := s.analyze(confl)
			s.trace = append(s.trace, append([]int32(nil), learned...))
			s.backtrack(btLevel)
			if len(learned) == 1 {
				if !s.enqueue(learned[0], -1) {
					return unsat()
				}
			} else {
				cid := s.attachClause(learned)
				if !s.enqueue(learned[0], cid) {
					return unsat()
				}
			}
			s.varInc /= s.varDecay
			continue
		}
		if conflictsSinceRestart >= nextRestart {
			restartIdx++
			nextRestart = noeLuby(restartIdx) * 100
			conflictsSinceRestart = 0
			s.backtrack(0)
		}
		v := s.pickBranchVar()
		if v < 0 {
			model := make([]bool, numVars)
			for i := 0; i < numVars; i++ {
				model[i] = s.assign[i] > 0
			}
			return noeSatRun{sat: true, model: model, decisions: s.decisions, conflicts: s.conflicts}
		}
		s.decisions++
		s.trailLim = append(s.trailLim, len(s.trail))
		l := int32(v << 1)
		if !s.phase[v] {
			l |= 1
		}
		s.enqueue(l, -1)
	}
}

func noeVerifySatModel(nVars int, orig [][]int32, model []bool) bool {
	if len(model) < nVars {
		return false
	}
	for _, cl := range orig {
		sat := false
		for _, l := range cl {
			v := int(l >> 1)
			if v < 0 || v >= len(model) {
				return false
			}
			m := model[v]
			if l&1 == 1 {
				m = !m
			}
			if m {
				sat = true
				break
			}
		}
		if !sat {
			return false
		}
	}
	return true
}

func noeVerifySatRUP(nVars int, orig [][]int32, proof [][]int32) bool {
	if len(proof) == 0 || len(proof[len(proof)-1]) != 0 {
		return false
	}
	db := make([][]int32, 0, len(orig)+len(proof))
	for _, cl := range orig {
		c := make([]int32, len(cl))
		copy(c, cl)
		db = append(db, c)
	}
	val := make([]int8, nVars)
	var trail []int32
	assign := func(l int32) bool {
		v := l >> 1
		cur := val[v]
		if l&1 == 1 {
			cur = -cur
		}
		if cur != 0 {
			return cur > 0
		}
		if l&1 == 0 {
			val[v] = 1
		} else {
			val[v] = -1
		}
		trail = append(trail, l)
		return true
	}
	reset := func() {
		for _, l := range trail {
			val[l>>1] = 0
		}
		trail = trail[:0]
	}
	for _, step := range proof {
		reset()
		conflict := false
		for _, l := range step {
			if !assign(l ^ 1) {
				conflict = true
				break
			}
		}
		if !conflict {
			changed := true
			for changed && !conflict {
				changed = false
				for _, cl := range db {
					sat := false
					unassigned := 0
					unitLit := int32(-1)
					for _, l := range cl {
						v := val[l>>1]
						if l&1 == 1 {
							v = -v
						}
						if v > 0 {
							sat = true
							break
						}
						if v == 0 {
							unassigned++
							unitLit = l
							if unassigned > 1 {
								break
							}
						}
					}
					if sat {
						continue
					}
					if unassigned == 0 {
						conflict = true
						break
					}
					if unassigned == 1 {
						if !assign(unitLit) {
							conflict = true
							break
						}
						changed = true
					}
				}
			}
		}
		if !conflict {
			return false
		}
		c := make([]int32, len(step))
		copy(c, step)
		db = append(db, c)
	}
	return true
}

func noeSolveCNF(numVars int64, rawClauses [][]int64, varNames []string) noeSatResultRec {
	nv := int(numVars)
	if nv < 0 {
		noeFail("E_RUNTIME_DOMAIN", "solve_cnf num_vars must be non-negative")
	}
	orig := make([][]int32, len(rawClauses))
	outOfRange := false
	for i, rc := range rawClauses {
		cl := make([]int32, len(rc))
		for j, d := range rc {
			if d == 0 {
				noeFail("E_RUNTIME_DOMAIN", "DIMACS literal must be nonzero")
			}
			cl[j] = noeDimacsToLit(d)
			if int(cl[j]>>1) >= nv {
				outOfRange = true
			}
		}
		orig[i] = cl
	}
	m := noeNewMap[string, bool]()
	if outOfRange {
		// The interpreter's solver answers UNKNOWN for a literal beyond num_vars.
		cert := noeCert{kind: "sat_unsat_rup", verify: func() bool { return false }}
		return noeSatResultRec{sat: false, status: noeStatus("UNKNOWN"), model: m, cert: cert}
	}
	res := noeCdclSolve(nv, orig)
	if res.sat {
		model := res.model
		if len(varNames) > 0 {
			// Sorted by name, matching the interpreter (which inserts the named model in sorted order).
			idx := make([]int, 0, len(varNames))
			for i := range varNames {
				if i < nv {
					idx = append(idx, i)
				}
			}
			for a := 1; a < len(idx); a++ {
				for b := a; b > 0 && varNames[idx[b]] < varNames[idx[b-1]]; b-- {
					idx[b], idx[b-1] = idx[b-1], idx[b]
				}
			}
			for _, i := range idx {
				m.Set(varNames[i], model[i])
			}
		} else {
			for i := 0; i < nv; i++ {
				m.Set("v"+strconv.Itoa(i+1), model[i])
			}
		}
		cert := noeCert{
			kind:   "sat_model",
			verify: func() bool { return noeVerifySatModel(nv, orig, model) },
		}
		st := noeStatus("PROVED")
		if !noeVerifyCert(cert) {
			st = noeStatus("UNKNOWN")
		}
		return noeSatResultRec{sat: true, status: st, decisions: res.decisions, conflicts: res.conflicts, model: m, cert: cert}
	}
	proof := res.trace
	cert := noeCert{
		kind:   "sat_unsat_rup",
		verify: func() bool { return noeVerifySatRUP(nv, orig, proof) },
	}
	st := noeStatus("REFUTED")
	if !noeVerifyCert(cert) {
		st = noeStatus("UNKNOWN")
	}
	return noeSatResultRec{sat: false, status: st, decisions: res.decisions, conflicts: res.conflicts, rup_clauses: int64(len(proof)), model: m, cert: cert}
}
`
