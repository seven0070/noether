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

// ---- Standalone CDCL SAT solver + independent RUP verifier ----

type noeSatSolver struct {
	nVars     int
	clauses   [][]int32 // internal lit: 2*v (pos), 2*v+1 (neg)
	watches   [][]int
	val       []int8 // 0=unassigned, 1=true, -1=false
	level     []int
	reason    []int
	trail     []int32
	trailLim  []int
	qhead     int
	activity  []float64
	varInc    float64
	decisions int64
	conflicts int64
	rupTrace  [][]int32
}

func noeDimacsToLit(d int64) int32 {
	if d > 0 {
		return int32(2 * (d - 1))
	}
	return int32(2*(-d-1) + 1)
}

func (s *noeSatSolver) litVal(l int32) int8 {
	v := s.val[l>>1]
	if l&1 == 1 {
		return -v
	}
	return v
}

func (s *noeSatSolver) enqueue(l int32, r int) bool {
	cur := s.litVal(l)
	if cur != 0 {
		return cur > 0
	}
	v := l >> 1
	if l&1 == 0 {
		s.val[v] = 1
	} else {
		s.val[v] = -1
	}
	s.level[v] = len(s.trailLim)
	s.reason[v] = r
	s.trail = append(s.trail, l)
	return true
}

func (s *noeSatSolver) propagate() int {
	for s.qhead < len(s.trail) {
		p := s.trail[s.qhead]
		s.qhead++
		fp := p ^ 1
		ws := s.watches[fp]
		keep := 0
		confl := -1
		for i := 0; i < len(ws); i++ {
			cid := ws[i]
			cl := s.clauses[cid]
			if cl[0] == fp {
				cl[0], cl[1] = cl[1], cl[0]
			}
			if s.litVal(cl[0]) > 0 {
				ws[keep] = cid
				keep++
				continue
			}
			found := false
			for k := 2; k < len(cl); k++ {
				if s.litVal(cl[k]) >= 0 {
					cl[1], cl[k] = cl[k], cl[1]
					s.watches[cl[1]] = append(s.watches[cl[1]], cid)
					found = true
					break
				}
			}
			if found {
				continue
			}
			ws[keep] = cid
			keep++
			if s.litVal(cl[0]) < 0 {
				confl = cid
				for j := i + 1; j < len(ws); j++ {
					ws[keep] = ws[j]
					keep++
				}
				break
			}
			s.enqueue(cl[0], cid)
		}
		s.watches[fp] = ws[:keep]
		if confl >= 0 {
			s.qhead = len(s.trail)
			return confl
		}
	}
	return -1
}

func (s *noeSatSolver) backtrack(lvl int) {
	if len(s.trailLim) <= lvl {
		return
	}
	cut := s.trailLim[lvl]
	for i := len(s.trail) - 1; i >= cut; i-- {
		v := s.trail[i] >> 1
		s.val[v] = 0
		s.reason[v] = -1
	}
	s.trail = s.trail[:cut]
	s.trailLim = s.trailLim[:lvl]
	s.qhead = cut
}

func (s *noeSatSolver) bumpVar(v int32) {
	s.activity[v] += s.varInc
	if s.activity[v] > 1e100 {
		for i := range s.activity {
			s.activity[i] *= 1e-100
		}
		s.varInc *= 1e-100
	}
}

func (s *noeSatSolver) analyze(confl int) ([]int32, int) {
	curLvl := len(s.trailLim)
	seen := make([]bool, s.nVars)
	learnt := []int32{0}
	pathC := 0
	p := int32(-1)
	idx := len(s.trail) - 1
	cid := confl
	for {
		cl := s.clauses[cid]
		start := 0
		if p >= 0 {
			start = 1
		}
		for i := start; i < len(cl); i++ {
			q := cl[i]
			v := q >> 1
			if !seen[v] && s.level[v] > 0 {
				seen[v] = true
				s.bumpVar(v)
				if s.level[v] == curLvl {
					pathC++
				} else {
					learnt = append(learnt, q)
				}
			}
		}
		for !seen[s.trail[idx]>>1] {
			idx--
		}
		p = s.trail[idx]
		idx--
		seen[p>>1] = false
		pathC--
		if pathC == 0 {
			break
		}
		cid = s.reason[p>>1]
	}
	learnt[0] = p ^ 1
	btLvl := 0
	if len(learnt) > 1 {
		maxI := 1
		for i := 2; i < len(learnt); i++ {
			if s.level[learnt[i]>>1] > s.level[learnt[maxI]>>1] {
				maxI = i
			}
		}
		learnt[1], learnt[maxI] = learnt[maxI], learnt[1]
		btLvl = s.level[learnt[1]>>1]
	}
	s.varInc /= 0.95
	return learnt, btLvl
}

func (s *noeSatSolver) pickBranchVar() int {
	best := -1
	bestAct := -1.0
	for v := 0; v < s.nVars; v++ {
		if s.val[v] == 0 && s.activity[v] > bestAct {
			bestAct = s.activity[v]
			best = v
		}
	}
	return best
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
	for i, rc := range rawClauses {
		cl := make([]int32, len(rc))
		for j, d := range rc {
			if d == 0 {
				noeFail("E_RUNTIME_DOMAIN", "DIMACS literal must be nonzero")
			}
			v := d
			if v < 0 {
				v = -v
			}
			if int(v) > nv {
				nv = int(v)
			}
			cl[j] = noeDimacsToLit(d)
		}
		orig[i] = cl
	}
	s := &noeSatSolver{
		nVars:    nv,
		watches:  make([][]int, 2*nv),
		val:      make([]int8, nv),
		level:    make([]int, nv),
		reason:   make([]int, nv),
		activity: make([]float64, nv),
		varInc:   1.0,
	}
	for i := 0; i < nv; i++ {
		s.reason[i] = -1
	}
	unsat := false
	for _, cl := range orig {
		if len(cl) == 0 {
			unsat = true
			s.rupTrace = append(s.rupTrace, []int32{})
			break
		}
		if len(cl) == 1 {
			if !s.enqueue(cl[0], -1) {
				unsat = true
				s.rupTrace = append(s.rupTrace, []int32{})
				break
			}
			continue
		}
		c := make([]int32, len(cl))
		copy(c, cl)
		cid := len(s.clauses)
		s.clauses = append(s.clauses, c)
		s.watches[c[0]] = append(s.watches[c[0]], cid)
		s.watches[c[1]] = append(s.watches[c[1]], cid)
	}
	if !unsat && s.propagate() >= 0 {
		unsat = true
		s.rupTrace = append(s.rupTrace, []int32{})
	}
	for !unsat {
		v := s.pickBranchVar()
		if v < 0 {
			break
		}
		s.decisions++
		s.trailLim = append(s.trailLim, len(s.trail))
		s.enqueue(int32(2*v), -1)
		for {
			confl := s.propagate()
			if confl < 0 {
				break
			}
			s.conflicts++
			if len(s.trailLim) == 0 {
				unsat = true
				s.rupTrace = append(s.rupTrace, []int32{})
				break
			}
			learnt, btLvl := s.analyze(confl)
			cp := make([]int32, len(learnt))
			copy(cp, learnt)
			s.rupTrace = append(s.rupTrace, cp)
			s.backtrack(btLvl)
			if len(learnt) == 1 {
				if !s.enqueue(learnt[0], -1) {
					unsat = true
					s.rupTrace = append(s.rupTrace, []int32{})
					break
				}
			} else {
				cid := len(s.clauses)
				s.clauses = append(s.clauses, learnt)
				s.watches[learnt[0]] = append(s.watches[learnt[0]], cid)
				s.watches[learnt[1]] = append(s.watches[learnt[1]], cid)
				s.enqueue(learnt[0], cid)
			}
		}
	}
	m := noeNewMap[string, bool]()
	if !unsat {
		model := make([]bool, nv)
		for i := 0; i < nv; i++ {
			model[i] = s.val[i] > 0
		}
		if len(varNames) > 0 {
			for i, vn := range varNames {
				if i < nv {
					m.Set(vn, model[i])
				}
			}
		} else {
			for i := 0; i < nv; i++ {
				m.Set("x"+strconv.Itoa(i+1), model[i])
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
		return noeSatResultRec{
			sat:         true,
			status:      st,
			decisions:   s.decisions,
			conflicts:   s.conflicts,
			rup_clauses: 0,
			model:       m,
			cert:        cert,
		}
	}
	proof := s.rupTrace
	cert := noeCert{
		kind:   "sat_unsat_rup",
		verify: func() bool { return noeVerifySatRUP(nv, orig, proof) },
	}
	st := noeStatus("REFUTED")
	if !noeVerifyCert(cert) {
		st = noeStatus("UNKNOWN")
	}
	return noeSatResultRec{
		sat:         false,
		status:      st,
		decisions:   s.decisions,
		conflicts:   s.conflicts,
		rup_clauses: int64(len(proof)),
		model:       m,
		cert:        cert,
	}
}
`
