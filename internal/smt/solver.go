package smt

import (
	"fmt"
	"math/big"
	"slices"
	"sort"

	"noether/internal/sat"
	"noether/internal/sat/rup"
)

type atomKind uint8

const (
	atomEUFEq atomKind = iota + 1
	atomEUFNeq
	atomArith
)

type atomBinding struct {
	kind   atomKind
	u, v   TermID
	arith  LinearConstraint
}

// Solver is a lazy CDCL(T) SMT solver combining propositional CNF, EUF
// congruence closure, exact *big.Rat Dual Simplex (LRA), Branch-and-Bound +
// Chvátal-Gomory cuts (LIA), and ground array / sorted(a) E-matching axioms.
type Solver struct {
	EUF    *EUFSolver
	Arrays *ArrayHelper

	numVars int
	clauses []rup.Clause

	atoms      map[int32]atomBinding
	boolNames  map[string]int32
	eufAtomKey map[string]int32
	ariAtomKey map[string]int32

	intVars  map[string]bool
	termExpr map[TermID]LinearExpr

	axiomLemmas []TLemma

	MaxConflicts int64
	MaxDecisions int64
	LIAConfig    LIAConfig
}

// NewSolver creates an empty lazy CDCL(T) SMT solver.
func NewSolver() *Solver {
	euf := NewEUFSolver()
	return &Solver{
		EUF:        euf,
		Arrays:     NewArrayHelper(euf),
		atoms:      make(map[int32]atomBinding),
		boolNames:  make(map[string]int32),
		eufAtomKey: make(map[string]int32),
		ariAtomKey: make(map[string]int32),
		intVars:    make(map[string]bool),
		termExpr:   make(map[TermID]LinearExpr),
	}
}

// NewBoolVar allocates a fresh Boolean literal (positive polarity).
func (s *Solver) NewBoolVar() int32 {
	v := s.numVars
	s.numVars++
	return rup.Lit(v, false)
}

// BoolVar returns a named Boolean literal, creating it if absent.
func (s *Solver) BoolVar(name string) int32 {
	if l, ok := s.boolNames[name]; ok {
		return l
	}
	l := s.NewBoolVar()
	s.boolNames[name] = l
	return l
}

// AddClause adds a propositional/theory clause (disjunction of literals).
func (s *Solver) AddClause(lits ...int32) {
	s.clauses = append(s.clauses, rup.Clause(slices.Clone(lits)))
}

// DeclareInt marks arithmetic variable name as integer-valued.
func (s *Solver) DeclareInt(name string) {
	s.intVars[name] = true
}

// Term interns a constant or function application in the EUF DAG.
func (s *Solver) Term(sym string, args ...TermID) TermID {
	return s.EUF.Intern(sym, args...)
}

// BindTermExpr associates an EUF term (e.g., an index or select term) with a linear expression
// so sorted(a) ground E-matching and arithmetic reasoning share the same variable.
func (s *Solver) BindTermExpr(t TermID, expr LinearExpr) {
	s.termExpr[t] = expr.Clone()
}

// SelectTerm interns select(arr, idx), binds idx -> idxExpr, and binds the select result
// to a canonical linear variable (returning both the TermID and its variable name).
func (s *Solver) SelectTerm(arr, idx TermID, idxExpr LinearExpr) (TermID, string) {
	sel := s.Arrays.Select(arr, idx)
	s.BindTermExpr(idx, idxExpr)
	name := fmt.Sprintf("__sel_%d", sel)
	if _, ok := s.termExpr[sel]; !ok {
		s.termExpr[sel] = LinearExpr{name: big.NewRat(1, 1)}
	} else {
		for k := range s.termExpr[sel] {
			name = k
			break
		}
	}
	return sel, name
}

// AssertSorted asserts sorted(arr) for ground E-matching instantiation on Solve.
func (s *Solver) AssertSorted(arr TermID) {
	s.Arrays.MarkSorted(arr)
}

// Eq returns the Boolean literal representing the EUF equality u == v.
func (s *Solver) Eq(u, v TermID) int32 {
	if u > v {
		u, v = v, u
	}
	key := fmt.Sprintf("%d=%d", u, v)
	if l, ok := s.eufAtomKey[key]; ok {
		return l
	}
	l := s.NewBoolVar()
	s.eufAtomKey[key] = l
	s.atoms[l] = atomBinding{kind: atomEUFEq, u: u, v: v}
	s.atoms[l^1] = atomBinding{kind: atomEUFNeq, u: u, v: v}
	return l
}

// Neq returns the Boolean literal representing the EUF disequality u != v.
func (s *Solver) Neq(u, v TermID) int32 {
	return s.Eq(u, v) ^ 1
}

// Arith returns the Boolean literal representing the linear constraint c.
// Equalities (OpEQ) are lowered cleanly via definitional clauses over OpLE and OpGE.
func (s *Solver) Arith(c LinearConstraint) int32 {
	rhs := new(big.Rat)
	if c.RHS != nil {
		rhs.Set(c.RHS)
	}
	norm := LinearConstraint{
		Coeffs: c.Coeffs.Clone(),
		Op:     c.Op,
		RHS:    rhs,
	}
	if norm.Op == OpEQ {
		key := "==" + canonicalExprKey(norm.Coeffs) + ":" + norm.RHS.RatString()
		if l, ok := s.ariAtomKey[key]; ok {
			return l
		}
		le := s.Arith(LinearConstraint{Coeffs: norm.Coeffs, Op: OpLE, RHS: norm.RHS})
		ge := s.Arith(LinearConstraint{Coeffs: norm.Coeffs, Op: OpGE, RHS: norm.RHS})
		eq := s.NewBoolVar()
		s.ariAtomKey[key] = eq
		s.AddClause(eq^1, le)
		s.AddClause(eq^1, ge)
		s.AddClause(eq, le^1, ge^1)
		return eq
	}

	key := norm.Op.String() + ":" + canonicalExprKey(norm.Coeffs) + ":" + norm.RHS.RatString()
	if l, ok := s.ariAtomKey[key]; ok {
		return l
	}
	l := s.NewBoolVar()
	s.ariAtomKey[key] = l
	s.atoms[l] = atomBinding{kind: atomArith, arith: norm}
	s.atoms[l^1] = atomBinding{
		kind: atomArith,
		arith: LinearConstraint{
			Coeffs: norm.Coeffs.Clone(),
			Op:     norm.Op.Negate(),
			RHS:    new(big.Rat).Set(norm.RHS),
		},
	}
	return l
}

// AssertEq asserts u == v at top level.
func (s *Solver) AssertEq(u, v TermID) {
	s.AddClause(s.Eq(u, v))
}

// AssertNeq asserts u != v at top level.
func (s *Solver) AssertNeq(u, v TermID) {
	s.AddClause(s.Neq(u, v))
}

// AssertArith asserts linear constraint c at top level.
func (s *Solver) AssertArith(c LinearConstraint) {
	s.AddClause(s.Arith(c))
}

func (s *Solver) recordAxiomLemma(kind string, clause []int32, note string) {
	s.axiomLemmas = append(s.axiomLemmas, TLemma{
		Kind:   kind,
		Clause: rup.Clause(slices.Clone(clause)),
		Note:   note,
	})
}

type activeArithEntry struct {
	lit int32
	c   LinearConstraint
}

type cdclTheory struct {
	s          *Solver
	lra        *LRASolver
	lemmas     []TLemma
	lastRatEnv map[string]*big.Rat
	lastBBTree *BBProofNode
	hitUnknown bool

	arithTrail  []activeArithEntry
	arithFrames []int

	// Deduplicate lemmas so the same clause isn't emitted repeatedly.
	emitted map[string]bool
	cuts    int
	bbNodes int
}

func newCDCLTheory(s *Solver) *cdclTheory {
	return &cdclTheory{
		s:       s,
		lra:     NewLRASolver(),
		emitted: make(map[string]bool),
	}
}

func clauseKey(c []int32) string {
	cp := slices.Clone(c)
	sort.Slice(cp, func(i, j int) bool { return cp[i] < cp[j] })
	return fmt.Sprint(cp)
}

func (t *cdclTheory) recordLemma(lem TLemma) {
	k := clauseKey(lem.Clause)
	if !t.emitted[k] {
		t.emitted[k] = true
		t.lemmas = append(t.lemmas, lem)
	}
}

func (t *cdclTheory) Push() {
	t.s.EUF.Push()
	t.lra.Push()
	t.arithFrames = append(t.arithFrames, len(t.arithTrail))
}

func (t *cdclTheory) Pop(level int) {
	t.s.EUF.Pop(level)
	t.lra.Pop(level)
	if level < 0 {
		level = 0
	}
	if level < len(t.arithFrames) {
		mark := t.arithFrames[level]
		t.arithFrames = t.arithFrames[:level]
		t.arithTrail = t.arithTrail[:mark]
	}
}

func (t *cdclTheory) Assert(lit int32) (confl, prop []int32) {
	b, ok := t.s.atoms[lit]
	if !ok {
		return nil, nil
	}
	switch b.kind {
	case atomEUFEq:
		c, cert := t.s.EUF.AssertEq(b.u, b.v, lit)
		if len(c) > 0 {
			t.recordLemma(TLemma{Kind: "euf", Clause: rup.Clause(slices.Clone(c)), EUF: cert})
			return c, nil
		}
	case atomEUFNeq:
		c, cert := t.s.EUF.AssertNeq(b.u, b.v, lit)
		if len(c) > 0 {
			t.recordLemma(TLemma{Kind: "euf", Clause: rup.Clause(slices.Clone(c)), EUF: cert})
			return c, nil
		}
	case atomArith:
		t.arithTrail = append(t.arithTrail, activeArithEntry{lit: lit, c: b.arith})
		c, cert := t.lra.Assert(b.arith, lit)
		if len(c) > 0 {
			t.recordLemma(TLemma{Kind: "farkas", Clause: rup.Clause(slices.Clone(c)), Farkas: cert})
			return c, nil
		}
	}
	return nil, nil
}

func (t *cdclTheory) Check() (confl []int32) {
	// 1. Check EUF consistency.
	if c, cert := t.s.EUF.Check(); len(c) > 0 {
		t.recordLemma(TLemma{Kind: "euf", Clause: rup.Clause(slices.Clone(c)), EUF: cert})
		return c
	}

	// 2. Check LRA relaxation via Dual Simplex.
	c, cert, err := t.lra.CheckWithErr()
	if err != nil {
		t.hitUnknown = true
		return nil
	}
	if len(c) > 0 {
		t.recordLemma(TLemma{Kind: "farkas", Clause: rup.Clause(slices.Clone(c)), Farkas: cert})
		return c
	}

	model := t.lra.Model()

	// 3. If no integer variables exist, LRA model is final!
	if len(t.s.intVars) == 0 {
		t.lastRatEnv = model
		return nil
	}

	// Check if relaxation already satisfies all integrality constraints.
	allInt := true
	for name, isInt := range t.s.intVars {
		if !isInt {
			continue
		}
		if v, ok := model[name]; ok && !v.IsInt() {
			allInt = false
			break
		}
	}
	if allInt {
		t.lastRatEnv = model
		return nil
	}

	// 4. Run full LIA (Chvátal-Gomory cuts + Branch-and-Bound) on active arithmetic constraints.
	cs := make([]LinearConstraint, len(t.arithTrail))
	lits := make([]int32, len(t.arithTrail))
	for i, e := range t.arithTrail {
		cs[i] = e.c
		lits[i] = e.lit
	}
	liaRes := SolveLIA(cs, lits, t.s.intVars, t.s.LIAConfig)
	t.cuts += liaRes.Cuts
	t.bbNodes += liaRes.Nodes

	switch liaRes.Status {
	case SAT:
		t.lastRatEnv = liaRes.Model
		return nil
	case UNSAT:
		clause := make([]int32, 0, len(liaRes.Core))
		for _, lit := range liaRes.Core {
			clause = append(clause, lit^1)
		}
		kind := "bb_split"
		var cgCut *CGCutCert
		if liaRes.Proof != nil && liaRes.Proof.Kind == "cg_cut" {
			kind = "cg_cut"
			cgCut = liaRes.Proof.Cut
		}
		t.lastBBTree = liaRes.Proof
		t.recordLemma(TLemma{
			Kind:    kind,
			Clause:  rup.Clause(slices.Clone(clause)),
			BBSplit: liaRes.Proof,
			CGCut:   cgCut,
		})
		return clause
	default:
		t.hitUnknown = true
		return nil
	}
}

// Solve runs lazy CDCL(T) over the asserted CNF clauses, EUF atoms, LRA/LIA atoms,
// and ground array/sorted axioms. When emitProof is true, RUPTrace is verified
// against Result.AllClauses() (original clauses + recorded theory lemmas).
func (s *Solver) Solve(emitProof bool) Result {
	// Snapshot original user clauses BEFORE axiom instantiation if we want separation,
	// or include axioms as explicit lemmas recorded in s.axiomLemmas.
	origCount := len(s.clauses)
	origCNF := make([]rup.Clause, origCount)
	for i := 0; i < origCount; i++ {
		origCNF[i] = slices.Clone(s.clauses[i])
	}

	s.axiomLemmas = nil
	s.Arrays.InstantiateROWAxioms(s)
	s.Arrays.InstantiateSortedAxioms(s)

	cnf := sat.CNF{
		NumVars: s.numVars,
		Clauses: s.clauses,
	}

	th := newCDCLTheory(s)
	satRes := sat.SolveWithTheory(cnf, th, emitProof, s.MaxConflicts, s.MaxDecisions)

	// Restore s.clauses to user clauses (avoid duplicate axiom clauses on repeated Solve).
	s.clauses = origCNF

	lemmas := make([]TLemma, 0, len(s.axiomLemmas)+len(th.lemmas))
	lemmas = append(lemmas, s.axiomLemmas...)
	lemmas = append(lemmas, th.lemmas...)

	intNames := make([]string, 0, len(s.intVars))
	for name, isInt := range s.intVars {
		if isInt {
			intNames = append(intNames, name)
		}
	}
	sort.Strings(intNames)

	if satRes.Status == "SAT" && th.hitUnknown {
		return Result{
			Status:  UNKNOWN,
			NumVars: s.numVars,
			OrigCNF: origCNF,
			Lemmas:  lemmas,
			IntVars: intNames,
			Stats: Stats{
				Decisions:  satRes.Decisions,
				Conflicts:  satRes.Conflicts,
				Propagates: satRes.Propagates,
				Lemmas:     len(lemmas),
				BBNodes:    th.bbNodes,
				Cuts:       th.cuts,
			},
		}
	}

	switch satRes.Status {
	case "SAT":
		ratEnvStr := make(map[string]string, len(th.lastRatEnv))
		for k, v := range th.lastRatEnv {
			ratEnvStr[k] = v.RatString()
		}
		return Result{
			Status:     SAT,
			BoolModel:  satRes.Model,
			RatEnv:     th.lastRatEnv,
			RatEnvStr:  ratEnvStr,
			IntVars:    intNames,
			EUFClasses: s.EUF.ClassesStr(),
			Lemmas:     lemmas,
			NumVars:    len(satRes.Model),
			OrigCNF:    origCNF,
			Stats: Stats{
				Decisions:  satRes.Decisions,
				Conflicts:  satRes.Conflicts,
				Propagates: satRes.Propagates,
				Lemmas:     len(lemmas),
				BBNodes:    th.bbNodes,
				Cuts:       th.cuts,
			},
		}
	case "UNSAT":
		return Result{
			Status:   UNSAT,
			IntVars:  intNames,
			Lemmas:   lemmas,
			RUPTrace: satRes.RUPTrace,
			NumVars:  s.numVars,
			OrigCNF:  origCNF,
			BBTree:   th.lastBBTree,
			Stats: Stats{
				Decisions:  satRes.Decisions,
				Conflicts:  satRes.Conflicts,
				Propagates: satRes.Propagates,
				Lemmas:     len(lemmas),
				BBNodes:    th.bbNodes,
				Cuts:       th.cuts,
			},
		}
	default:
		return Result{
			Status:  UNKNOWN,
			IntVars: intNames,
			Lemmas:  lemmas,
			NumVars: s.numVars,
			OrigCNF: origCNF,
			Stats: Stats{
				Decisions:  satRes.Decisions,
				Conflicts:  satRes.Conflicts,
				Propagates: satRes.Propagates,
				Lemmas:     len(lemmas),
				BBNodes:    th.bbNodes,
				Cuts:       th.cuts,
			},
		}
	}
}
