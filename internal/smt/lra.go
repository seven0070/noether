package smt

import (
	"errors"
	"fmt"
	"math/big"
	"slices"
	"sort"
	"strings"
)

// ErrPivotBudgetExhausted is returned by LRASolver.CheckWithErr when Dual Simplex
// exhausts its pivot budget without proving SAT or UNSAT.
var ErrPivotBudgetExhausted = errors.New("smt: LRA dual simplex pivot budget exhausted")

// CmpOp identifies a linear comparison operator.
type CmpOp uint8

const (
	OpLE CmpOp = iota // <=
	OpLT              // <
	OpGE              // >=
	OpGT              // >
	OpEQ              // ==
)

func (op CmpOp) String() string {
	switch op {
	case OpLE:
		return "<="
	case OpLT:
		return "<"
	case OpGE:
		return ">="
	case OpGT:
		return ">"
	case OpEQ:
		return "=="
	default:
		return "?"
	}
}

// Negate returns the logical negation of a strict/non-strict inequality operator.
func (op CmpOp) Negate() CmpOp {
	switch op {
	case OpLE:
		return OpGT
	case OpLT:
		return OpGE
	case OpGE:
		return OpLT
	case OpGT:
		return OpLE
	default:
		return op
	}
}

// LinearExpr maps variable names to non-zero rational coefficients.
type LinearExpr map[string]*big.Rat

// Clone returns a deep copy with zero entries dropped.
func (e LinearExpr) Clone() LinearExpr {
	out := make(LinearExpr, len(e))
	for k, v := range e {
		if v != nil && v.Sign() != 0 {
			out[k] = new(big.Rat).Set(v)
		}
	}
	return out
}

// Scale returns c * e.
func (e LinearExpr) Scale(c *big.Rat) LinearExpr {
	if c == nil || c.Sign() == 0 {
		return LinearExpr{}
	}
	out := make(LinearExpr, len(e))
	for k, v := range e {
		if v != nil && v.Sign() != 0 {
			out[k] = new(big.Rat).Mul(v, c)
		}
	}
	return out
}

// Add returns e + other.
func (e LinearExpr) Add(other LinearExpr) LinearExpr {
	out := e.Clone()
	for k, v := range other {
		if v == nil || v.Sign() == 0 {
			continue
		}
		if cur, ok := out[k]; ok {
			cur.Add(cur, v)
			if cur.Sign() == 0 {
				delete(out, k)
			}
		} else {
			out[k] = new(big.Rat).Set(v)
		}
	}
	return out
}

// Sub returns e - other.
func (e LinearExpr) Sub(other LinearExpr) LinearExpr {
	out := e.Clone()
	for k, v := range other {
		if v == nil || v.Sign() == 0 {
			continue
		}
		if cur, ok := out[k]; ok {
			cur.Sub(cur, v)
			if cur.Sign() == 0 {
				delete(out, k)
			}
		} else {
			out[k] = new(big.Rat).Neg(v)
		}
	}
	return out
}

// Eval evaluates e under env (missing variables default to 0).
func (e LinearExpr) Eval(env map[string]*big.Rat) *big.Rat {
	sum := new(big.Rat)
	for k, c := range e {
		if v, ok := env[k]; ok && v != nil {
			sum.Add(sum, new(big.Rat).Mul(c, v))
		}
	}
	return sum
}

// LinearConstraint represents (sum Coeffs[x]*x) Op RHS.
type LinearConstraint struct {
	Coeffs LinearExpr
	Op     CmpOp
	RHS    *big.Rat
}

// NormalizeLE converts a non-equality constraint into the canonical <= form:
// (sum normCoeffs[x]*x) <= normRHS (strict if strict==true).
func (c LinearConstraint) NormalizeLE() (normCoeffs LinearExpr, normRHS *big.Rat, strict bool, err error) {
	rhs := new(big.Rat)
	if c.RHS != nil {
		rhs.Set(c.RHS)
	}
	switch c.Op {
	case OpLE:
		return c.Coeffs.Clone(), rhs, false, nil
	case OpLT:
		return c.Coeffs.Clone(), rhs, true, nil
	case OpGE:
		return c.Coeffs.Scale(big.NewRat(-1, 1)), rhs.Neg(rhs), false, nil
	case OpGT:
		return c.Coeffs.Scale(big.NewRat(-1, 1)), rhs.Neg(rhs), true, nil
	default:
		return nil, nil, false, fmt.Errorf("smt: cannot normalize op %s as single <=", c.Op)
	}
}

// Eval returns true if c holds under env.
func (c LinearConstraint) Eval(env map[string]*big.Rat) bool {
	lhs := c.Coeffs.Eval(env)
	rhs := new(big.Rat)
	if c.RHS != nil {
		rhs.Set(c.RHS)
	}
	cmp := lhs.Cmp(rhs)
	switch c.Op {
	case OpLE:
		return cmp <= 0
	case OpLT:
		return cmp < 0
	case OpGE:
		return cmp >= 0
	case OpGT:
		return cmp > 0
	case OpEQ:
		return cmp == 0
	default:
		return false
	}
}

// infRat represents r + d*epsilon where epsilon > 0 is an infinitesimal.
type infRat struct {
	r *big.Rat
	d *big.Rat
}

func zeroInf() infRat {
	return infRat{r: new(big.Rat), d: new(big.Rat)}
}

func newInf(r, d *big.Rat) infRat {
	rv := new(big.Rat)
	if r != nil {
		rv.Set(r)
	}
	dv := new(big.Rat)
	if d != nil {
		dv.Set(d)
	}
	return infRat{r: rv, d: dv}
}

func (a infRat) clone() infRat {
	return infRat{r: new(big.Rat).Set(a.r), d: new(big.Rat).Set(a.d)}
}

func (a infRat) cmp(b infRat) int {
	if c := a.r.Cmp(b.r); c != 0 {
		return c
	}
	return a.d.Cmp(b.d)
}

func (a infRat) add(b infRat) infRat {
	return infRat{
		r: new(big.Rat).Add(a.r, b.r),
		d: new(big.Rat).Add(a.d, b.d),
	}
}

func (a infRat) sub(b infRat) infRat {
	return infRat{
		r: new(big.Rat).Sub(a.r, b.r),
		d: new(big.Rat).Sub(a.d, b.d),
	}
}

func (a infRat) mulRat(c *big.Rat) infRat {
	return infRat{
		r: new(big.Rat).Mul(a.r, c),
		d: new(big.Rat).Mul(a.d, c),
	}
}

// boundRec stores an active lower or upper bound on a tableau variable along with
// the original normalized <= constraint that justifies it for Farkas extraction.
type boundRec struct {
	val        infRat
	lit        int32
	strict     bool
	isUpper    bool
	normCoeffs LinearExpr // original <= constraint coeffs
	normRHS    *big.Rat   // original <= constraint rhs
	scale      *big.Rat   // positive factor converting normCoeffs*x <= normRHS to (+/-)var <= b
}

type boundUndo struct {
	varID   int
	isUpper bool
	prev    *boundRec
}

// lraRow represents basicVar = sum coeffs[nb]*x_nb (sparse map from varID -> non-zero *big.Rat).
type lraRow struct {
	basicVar int
	coeffs   map[int]*big.Rat
}

// LRASolver is an incremental exact *big.Rat Dual Simplex solver with strict
// inequality support (via infinitesimal numbers), Bland's anti-cycling rule,
// and exact sparse Farkas certificate extraction.
type LRASolver struct {
	varNames []string
	varIndex map[string]int
	isSlack  []bool
	numOrig  int

	// Slack definitions: slackKey -> slack varID
	slackIndex map[string]int
	slackDefs  map[int]LinearExpr

	// Tableau: rows[r] defines basicVar = sum coeffs[nb]*x_nb.
	// basicRow[v] is the row index where v is basic, or -1 if non-basic.
	rows     []*lraRow
	basicRow []int
	// colRows[v] maps row index -> struct{} for rows containing non-basic var v.
	colRows []map[int]bool

	val []infRat
	lo  []*boundRec
	hi  []*boundRec

	boundTrail []boundUndo
	frames     []int

	// Active asserted constraints (for direct inspection, CG cuts, and core extraction).
	active []activeConstraint
	actFrames []int

	// Cached trivial conflict (e.g., 0 <= -1) at current decision level.
	trivialConfl    []int32
	trivialCert     *FarkasCert
	trivialConflLvl int

	// Optional pivot limit (defaults to 100000 when <= 0) and last budget error.
	maxPivots int
	lastErr   error
}

// SetMaxPivots overrides the Dual Simplex pivot budget (<= 0 uses default 100000).
func (s *LRASolver) SetMaxPivots(n int) {
	s.maxPivots = n
}

// Err returns any error (such as ErrPivotBudgetExhausted) from the last Check call.
func (s *LRASolver) Err() error {
	return s.lastErr
}

type activeConstraint struct {
	lit        int32
	normCoeffs LinearExpr
	normRHS    *big.Rat
	strict     bool
}

// NewLRASolver creates an empty incremental LRA solver.
func NewLRASolver() *LRASolver {
	return &LRASolver{
		varIndex:        make(map[string]int),
		slackIndex:      make(map[string]int),
		slackDefs:       make(map[int]LinearExpr),
		trivialConflLvl: -1,
	}
}

func (s *LRASolver) addVar(name string, slack bool) int {
	id := len(s.varNames)
	s.varNames = append(s.varNames, name)
	s.isSlack = append(s.isSlack, slack)
	s.basicRow = append(s.basicRow, -1)
	s.colRows = append(s.colRows, make(map[int]bool))
	s.val = append(s.val, zeroInf())
	s.lo = append(s.lo, nil)
	s.hi = append(s.hi, nil)
	if !slack {
		s.varIndex[name] = id
		s.numOrig++
	}
	return id
}

// EnsureVar returns the internal ID for original variable name, creating it if absent.
func (s *LRASolver) EnsureVar(name string) int {
	if id, ok := s.varIndex[name]; ok {
		return id
	}
	return s.addVar(name, false)
}

// VarNames returns all original (non-slack) variable names.
func (s *LRASolver) VarNames() []string {
	out := make([]string, 0, s.numOrig)
	for i, name := range s.varNames {
		if !s.isSlack[i] {
			out = append(out, name)
		}
	}
	return out
}

func canonicalExprKey(e LinearExpr) string {
	keys := make([]string, 0, len(e))
	for k := range e {
		keys = append(keys, k)
	}
	sort.Strings(keys)
	var b strings.Builder
	for i, k := range keys {
		if i > 0 {
			b.WriteByte('+')
		}
		b.WriteString(e[k].RatString())
		b.WriteByte('*')
		b.WriteString(k)
	}
	return b.String()
}

// getOrCreateSlack returns a variable ID representing expr (and its scaling factor
// k > 0 such that k * expr == var). Single-variable expressions reuse the original var directly.
func (s *LRASolver) getOrCreateSlack(expr LinearExpr) (varID int, scale *big.Rat) {
	if len(expr) == 1 {
		for name, coeff := range expr {
			id := s.EnsureVar(name)
			// Divide by |coeff| so (+/-)var corresponds to expr.
			absC := new(big.Rat).Abs(coeff)
			sc := new(big.Rat).Inv(absC)
			return id, sc
		}
	}
	key := canonicalExprKey(expr)
	if id, ok := s.slackIndex[key]; ok {
		return id, big.NewRat(1, 1)
	}
	// Ensure all original variables exist first.
	for name := range expr {
		s.EnsureVar(name)
	}
	id := s.addVar(fmt.Sprintf("__s%d", len(s.slackIndex)), true)
	s.slackIndex[key] = id
	s.slackDefs[id] = expr.Clone()

	// Express expr in terms of current non-basic variables by substituting basic vars.
	coeffs := make(map[int]*big.Rat)
	addTerm := func(v int, c *big.Rat) {
		if c.Sign() == 0 {
			return
		}
		if cur, ok := coeffs[v]; ok {
			cur.Add(cur, c)
			if cur.Sign() == 0 {
				delete(coeffs, v)
			}
		} else {
			coeffs[v] = new(big.Rat).Set(c)
		}
	}
	for name, c := range expr {
		v := s.varIndex[name]
		if rIdx := s.basicRow[v]; rIdx >= 0 {
			row := s.rows[rIdx]
			for nb, a := range row.coeffs {
				addTerm(nb, new(big.Rat).Mul(c, a))
			}
		} else {
			addTerm(v, c)
		}
	}

	rIdx := len(s.rows)
	row := &lraRow{basicVar: id, coeffs: coeffs}
	s.rows = append(s.rows, row)
	s.basicRow[id] = rIdx
	for nb := range coeffs {
		s.colRows[nb][rIdx] = true
	}

	// Evaluate initial value of slack from current non-basic assignments.
	v0 := zeroInf()
	for nb, a := range coeffs {
		v0 = v0.add(s.val[nb].mulRat(a))
	}
	s.val[id] = v0
	return id, big.NewRat(1, 1)
}

// Push records a backtracking checkpoint.
func (s *LRASolver) Push() {
	s.frames = append(s.frames, len(s.boundTrail))
	s.actFrames = append(s.actFrames, len(s.active))
}

// Pop restores bounds and active constraints back to the given decision level.
// Tableau pivots preserve the exact solution set, so no pivot rollback is needed.
func (s *LRASolver) Pop(level int) {
	if level < 0 {
		level = 0
	}
	if level >= len(s.frames) {
		return
	}
	mark := s.frames[level]
	s.frames = s.frames[:level]
	for i := len(s.boundTrail) - 1; i >= mark; i-- {
		u := s.boundTrail[i]
		if u.isUpper {
			s.hi[u.varID] = u.prev
		} else {
			s.lo[u.varID] = u.prev
		}
	}
	s.boundTrail = s.boundTrail[:mark]

	actMark := s.actFrames[level]
	s.actFrames = s.actFrames[:level]
	s.active = s.active[:actMark]

	if s.trivialConflLvl > level {
		s.trivialConfl = nil
		s.trivialCert = nil
		s.trivialConflLvl = -1
	}
	s.lastErr = nil
}

// Assert adds a linear constraint justified by literal lit.
// Equalities (OpEQ) are split into OpLE and OpGE both justified by lit.
// If the constraint immediately contradicts an opposite bound on the same variable
// (or is trivially false like 0 <= -1), returns the minimal conflict clause and FarkasCert.
func (s *LRASolver) Assert(c LinearConstraint, lit int32) ([]int32, *FarkasCert) {
	if c.Op == OpEQ {
		if confl, cert := s.Assert(LinearConstraint{Coeffs: c.Coeffs, Op: OpLE, RHS: c.RHS}, lit); confl != nil {
			return confl, cert
		}
		return s.Assert(LinearConstraint{Coeffs: c.Coeffs, Op: OpGE, RHS: c.RHS}, lit)
	}
	normCoeffs, normRHS, strict, err := c.NormalizeLE()
	if err != nil {
		panic(err)
	}
	s.active = append(s.active, activeConstraint{
		lit:        lit,
		normCoeffs: normCoeffs.Clone(),
		normRHS:    new(big.Rat).Set(normRHS),
		strict:     strict,
	})

	// Constant constraint: 0 <= normRHS (or 0 < normRHS).
	if len(normCoeffs) == 0 {
		sgn := normRHS.Sign()
		if sgn < 0 || (sgn == 0 && strict) {
			cert := &FarkasCert{
				Rows: []FarkasRow{{
					Lit:    lit,
					Weight: "1",
					Coeffs: map[string]string{},
					RHS:    normRHS.RatString(),
					Strict: strict,
				}},
				SumRHS: normRHS.RatString(),
				Strict: strict,
			}
			confl := []int32{lit ^ 1}
			if s.trivialConflLvl < 0 {
				s.trivialConfl = confl
				s.trivialCert = cert
				s.trivialConflLvl = len(s.frames)
			}
			return confl, cert
		}
		return nil, nil
	}

	// Single variable: scale so (+/-)x <= rhs.
	if len(normCoeffs) == 1 {
		for name, coeff := range normCoeffs {
			id := s.EnsureVar(name)
			absC := new(big.Rat).Abs(coeff)
			sc := new(big.Rat).Inv(absC)
			rhsScaled := new(big.Rat).Mul(normRHS, sc)
			if coeff.Sign() > 0 {
				b := infRat{r: rhsScaled, d: new(big.Rat)}
				if strict {
					b.d = big.NewRat(-1, 1)
				}
				return s.setBound(id, true, &boundRec{
					val: b, lit: lit, strict: strict, isUpper: true,
					normCoeffs: normCoeffs, normRHS: normRHS, scale: sc,
				})
			}
			// coeff < 0: -|c|*x <= normRHS  <=>  x >= -normRHS/|c|
			loRHS := new(big.Rat).Neg(rhsScaled)
			b := infRat{r: loRHS, d: new(big.Rat)}
			if strict {
				b.d = big.NewRat(1, 1)
			}
			return s.setBound(id, false, &boundRec{
				val: b, lit: lit, strict: strict, isUpper: false,
				normCoeffs: normCoeffs, normRHS: normRHS, scale: sc,
			})
		}
	}

	// Multi-term constraint: introduce/reuse slack s = normCoeffs*x, assert s <= normRHS.
	id, sc := s.getOrCreateSlack(normCoeffs)
	b := infRat{r: new(big.Rat).Set(normRHS), d: new(big.Rat)}
	if strict {
		b.d = big.NewRat(-1, 1)
	}
	return s.setBound(id, true, &boundRec{
		val: b, lit: lit, strict: strict, isUpper: true,
		normCoeffs: normCoeffs, normRHS: normRHS, scale: sc,
	})
}

func (s *LRASolver) setBound(v int, isUpper bool, rec *boundRec) ([]int32, *FarkasCert) {
	if isUpper {
		if cur := s.hi[v]; cur != nil && rec.val.cmp(cur.val) >= 0 {
			return nil, nil
		}
		// Check immediate contradiction against lower bound.
		if lo := s.lo[v]; lo != nil && lo.val.cmp(rec.val) > 0 {
			cert := s.buildFarkas([]weightedBound{
				{b: lo, mult: big.NewRat(1, 1)},
				{b: rec, mult: big.NewRat(1, 1)},
			})
			confl := farkasConflictClause(cert)
			if s.trivialConflLvl < 0 {
				s.trivialConfl = confl
				s.trivialCert = cert
				s.trivialConflLvl = len(s.frames)
			}
			return confl, cert
		}
		s.boundTrail = append(s.boundTrail, boundUndo{varID: v, isUpper: true, prev: s.hi[v]})
		s.hi[v] = rec
		if s.basicRow[v] < 0 && s.val[v].cmp(rec.val) > 0 {
			s.updateNonBasic(v, rec.val)
		}
		return nil, nil
	}

	if cur := s.lo[v]; cur != nil && rec.val.cmp(cur.val) <= 0 {
		return nil, nil
	}
	if hi := s.hi[v]; hi != nil && rec.val.cmp(hi.val) > 0 {
		cert := s.buildFarkas([]weightedBound{
			{b: rec, mult: big.NewRat(1, 1)},
			{b: hi, mult: big.NewRat(1, 1)},
		})
		confl := farkasConflictClause(cert)
		if s.trivialConflLvl < 0 {
			s.trivialConfl = confl
			s.trivialCert = cert
			s.trivialConflLvl = len(s.frames)
		}
		return confl, cert
	}
	s.boundTrail = append(s.boundTrail, boundUndo{varID: v, isUpper: false, prev: s.lo[v]})
	s.lo[v] = rec
	if s.basicRow[v] < 0 && s.val[v].cmp(rec.val) < 0 {
		s.updateNonBasic(v, rec.val)
	}
	return nil, nil
}

func (s *LRASolver) updateNonBasic(nb int, newVal infRat) {
	diff := newVal.sub(s.val[nb])
	if diff.r.Sign() == 0 && diff.d.Sign() == 0 {
		return
	}
	s.val[nb] = newVal.clone()
	for rIdx := range s.colRows[nb] {
		row := s.rows[rIdx]
		a := row.coeffs[nb]
		s.val[row.basicVar] = s.val[row.basicVar].add(diff.mulRat(a))
	}
}

// pivot swaps basic variable row.basicVar with non-basic variable nb.
func (s *LRASolver) pivot(rIdx, nb int) {
	row := s.rows[rIdx]
	oldBasic := row.basicVar
	aPivot := new(big.Rat).Set(row.coeffs[nb])

	// Remove oldBasic from row mapping and nb from colRows[nb][rIdx].
	delete(row.coeffs, nb)
	delete(s.colRows[nb], rIdx)

	// New row: nb = (1/aPivot)*oldBasic + sum_{k!=nb} (-a_k/aPivot)*k
	invP := new(big.Rat).Inv(aPivot)
	newCoeffs := make(map[int]*big.Rat, len(row.coeffs)+1)
	newCoeffs[oldBasic] = invP
	for k, ak := range row.coeffs {
		neg := new(big.Rat).Mul(ak, invP)
		neg.Neg(neg)
		newCoeffs[k] = neg
	}
	row.basicVar = nb
	row.coeffs = newCoeffs

	s.basicRow[oldBasic] = -1
	s.basicRow[nb] = rIdx
	s.colRows[oldBasic][rIdx] = true

	// Substitute nb into every other row r2 containing nb.
	var otherRows []int
	for r2 := range s.colRows[nb] {
		otherRows = append(otherRows, r2)
	}
	for _, r2 := range otherRows {
		row2 := s.rows[r2]
		coeff := row2.coeffs[nb]
		delete(row2.coeffs, nb)
		delete(s.colRows[nb], r2)
		for k, ak := range newCoeffs {
			add := new(big.Rat).Mul(coeff, ak)
			if cur, ok := row2.coeffs[k]; ok {
				cur.Add(cur, add)
				if cur.Sign() == 0 {
					delete(row2.coeffs, k)
					delete(s.colRows[k], r2)
				}
			} else if add.Sign() != 0 {
				row2.coeffs[k] = add
				s.colRows[k][r2] = true
			}
		}
	}
}

func (s *LRASolver) pivotAndUpdate(rIdx, nb int, target infRat) {
	bVar := s.rows[rIdx].basicVar
	aPivot := new(big.Rat).Set(s.rows[rIdx].coeffs[nb])
	theta := target.sub(s.val[bVar]).mulRat(new(big.Rat).Inv(aPivot))
	s.val[bVar] = target.clone()
	s.val[nb] = s.val[nb].add(theta)
	s.pivot(rIdx, nb)
	// Update all other basic variables containing oldBasic (now non-basic).
	for r2 := range s.colRows[bVar] {
		if r2 == rIdx {
			continue
		}
		row2 := s.rows[r2]
		// Compute exact row2 value from its non-basic terms (avoiding drift).
		nv := zeroInf()
		for k, ak := range row2.coeffs {
			nv = nv.add(s.val[k].mulRat(ak))
		}
		s.val[row2.basicVar] = nv
	}
}

// Check runs Dual Simplex with Bland's anti-cycling rule.
// Returns (nil, nil) if satisfiable; otherwise returns the minimal conflict clause
// and exact sparse Farkas certificate.
// If the pivot budget is exhausted, Check panics with ErrPivotBudgetExhausted so
// callers never mistake exhaustion for SAT; use CheckWithErr to handle budget errors.
func (s *LRASolver) Check() ([]int32, *FarkasCert) {
	confl, cert, err := s.CheckWithErr()
	if err != nil {
		panic(err)
	}
	return confl, cert
}

// CheckWithErr runs Dual Simplex with Bland's anti-cycling rule.
// Returns (nil, nil, nil) if satisfiable, (confl, cert, nil) if unsatisfiable,
// or (nil, nil, ErrPivotBudgetExhausted) if the pivot budget is exhausted.
func (s *LRASolver) CheckWithErr() ([]int32, *FarkasCert, error) {
	s.lastErr = nil
	if s.trivialConflLvl >= 0 {
		return slices.Clone(s.trivialConfl), s.trivialCert, nil
	}

	maxPivots := s.maxPivots
	if maxPivots <= 0 {
		maxPivots = 100000
	}
	for iter := 0; iter < maxPivots; iter++ {
		// Bland's rule: pick the smallest-index basic variable violating a bound.
		bestVar := -1
		bestRow := -1
		violateLo := false
		for v := 0; v < len(s.varNames); v++ {
			rIdx := s.basicRow[v]
			if rIdx < 0 {
				continue
			}
			if lo := s.lo[v]; lo != nil && s.val[v].cmp(lo.val) < 0 {
				bestVar = v
				bestRow = rIdx
				violateLo = true
				break
			}
			if hi := s.hi[v]; hi != nil && s.val[v].cmp(hi.val) > 0 {
				bestVar = v
				bestRow = rIdx
				violateLo = false
				break
			}
		}
		if bestVar < 0 {
			return nil, nil, nil
		}

		row := s.rows[bestRow]
		// Collect non-basic candidates sorted by index (Bland's rule).
		nbs := make([]int, 0, len(row.coeffs))
		for nb := range row.coeffs {
			nbs = append(nbs, nb)
		}
		sort.Ints(nbs)

		if violateLo {
			target := s.lo[bestVar].val
			chosen := -1
			for _, nb := range nbs {
				a := row.coeffs[nb]
				if a.Sign() > 0 && (s.hi[nb] == nil || s.val[nb].cmp(s.hi[nb].val) < 0) {
					chosen = nb
					break
				}
				if a.Sign() < 0 && (s.lo[nb] == nil || s.val[nb].cmp(s.lo[nb].val) > 0) {
					chosen = nb
					break
				}
			}
			if chosen < 0 {
				// UNSAT: -x_i + sum a_ij x_j = 0
				terms := make([]weightedBound, 0, len(nbs)+1)
				terms = append(terms, weightedBound{b: s.lo[bestVar], mult: big.NewRat(1, 1)})
				for _, nb := range nbs {
					a := row.coeffs[nb]
					if a.Sign() > 0 {
						terms = append(terms, weightedBound{b: s.hi[nb], mult: new(big.Rat).Set(a)})
					} else {
						terms = append(terms, weightedBound{b: s.lo[nb], mult: new(big.Rat).Neg(a)})
					}
				}
				cert := s.buildFarkas(terms)
				return farkasConflictClause(cert), cert, nil
			}
			s.pivotAndUpdate(bestRow, chosen, target)
		} else {
			target := s.hi[bestVar].val
			chosen := -1
			for _, nb := range nbs {
				a := row.coeffs[nb]
				if a.Sign() < 0 && (s.hi[nb] == nil || s.val[nb].cmp(s.hi[nb].val) < 0) {
					chosen = nb
					break
				}
				if a.Sign() > 0 && (s.lo[nb] == nil || s.val[nb].cmp(s.lo[nb].val) > 0) {
					chosen = nb
					break
				}
			}
			if chosen < 0 {
				// UNSAT: +x_i - sum a_ij x_j = 0
				terms := make([]weightedBound, 0, len(nbs)+1)
				terms = append(terms, weightedBound{b: s.hi[bestVar], mult: big.NewRat(1, 1)})
				for _, nb := range nbs {
					a := row.coeffs[nb]
					if a.Sign() < 0 {
						terms = append(terms, weightedBound{b: s.hi[nb], mult: new(big.Rat).Neg(a)})
					} else {
						terms = append(terms, weightedBound{b: s.lo[nb], mult: new(big.Rat).Set(a)})
					}
				}
				cert := s.buildFarkas(terms)
				return farkasConflictClause(cert), cert, nil
			}
			s.pivotAndUpdate(bestRow, chosen, target)
		}
	}
	s.lastErr = ErrPivotBudgetExhausted
	return nil, nil, ErrPivotBudgetExhausted
}

type weightedBound struct {
	b    *boundRec
	mult *big.Rat
}

func (s *LRASolver) buildFarkas(terms []weightedBound) *FarkasCert {
	rows := make([]FarkasRow, 0, len(terms))
	sumRHS := new(big.Rat)
	anyStrict := false

	// Merge identical normalized constraints to keep the certificate sparse.
	type keyT struct {
		lit    int32
		strict bool
		rhs    string
		coeffs string
	}
	mergedIdx := make(map[keyT]int)
	mergedW := make([]*big.Rat, 0, len(terms))

	for _, t := range terms {
		if t.b == nil || t.mult == nil || t.mult.Sign() <= 0 {
			continue
		}
		w := new(big.Rat).Mul(t.mult, t.b.scale)
		if w.Sign() <= 0 {
			continue
		}
		key := keyT{
			lit:    t.b.lit,
			strict: t.b.strict,
			rhs:    t.b.normRHS.RatString(),
			coeffs: canonicalExprKey(t.b.normCoeffs),
		}
		if idx, ok := mergedIdx[key]; ok {
			mergedW[idx].Add(mergedW[idx], w)
			continue
		}
		cMap := make(map[string]string, len(t.b.normCoeffs))
		for k, v := range t.b.normCoeffs {
			cMap[k] = v.RatString()
		}
		mergedIdx[key] = len(rows)
		mergedW = append(mergedW, w)
		rows = append(rows, FarkasRow{
			Lit:    t.b.lit,
			Coeffs: cMap,
			RHS:    t.b.normRHS.RatString(),
			Strict: t.b.strict,
		})
	}

	for i := range rows {
		rows[i].Weight = mergedW[i].RatString()
		rhs, _ := new(big.Rat).SetString(rows[i].RHS)
		sumRHS.Add(sumRHS, new(big.Rat).Mul(mergedW[i], rhs))
		if rows[i].Strict {
			anyStrict = true
		}
	}

	cert := &FarkasCert{
		Rows:   rows,
		SumRHS: sumRHS.RatString(),
		Strict: anyStrict,
	}
	if err := VerifyFarkas(cert); err != nil {
		panic(fmt.Sprintf("smt: internal Farkas verification failure: %v", err))
	}
	return cert
}

func farkasConflictClause(cert *FarkasCert) []int32 {
	seen := make(map[int32]bool, len(cert.Rows))
	out := make([]int32, 0, len(cert.Rows))
	for _, r := range cert.Rows {
		if r.Lit < 0 {
			continue
		}
		neg := r.Lit ^ 1
		if !seen[neg] {
			seen[neg] = true
			out = append(out, neg)
		}
	}
	return out
}

// VerifyFarkas independently checks a FarkasCert:
// all weights > 0, sum(y_r * A_r) == 0, and sum(y_r * b_r) < 0 (or == 0 with a strict row).
func VerifyFarkas(cert *FarkasCert) error {
	if cert == nil || len(cert.Rows) == 0 {
		return fmt.Errorf("farkas: empty certificate")
	}
	colSum := make(map[string]*big.Rat)
	rhsSum := new(big.Rat)
	anyStrict := false

	for i, r := range cert.Rows {
		w, ok := new(big.Rat).SetString(r.Weight)
		if !ok || w.Sign() <= 0 {
			return fmt.Errorf("farkas: row %d invalid non-positive weight %q", i, r.Weight)
		}
		rhs, ok := new(big.Rat).SetString(r.RHS)
		if !ok {
			return fmt.Errorf("farkas: row %d invalid rhs %q", i, r.RHS)
		}
		for v, cs := range r.Coeffs {
			c, ok := new(big.Rat).SetString(cs)
			if !ok {
				return fmt.Errorf("farkas: row %d var %s invalid coeff %q", i, v, cs)
			}
			if cur, exists := colSum[v]; exists {
				cur.Add(cur, new(big.Rat).Mul(w, c))
			} else {
				colSum[v] = new(big.Rat).Mul(w, c)
			}
		}
		rhsSum.Add(rhsSum, new(big.Rat).Mul(w, rhs))
		if r.Strict {
			anyStrict = true
		}
	}
	for v, s := range colSum {
		if s.Sign() != 0 {
			return fmt.Errorf("farkas: non-zero combined coefficient %s for var %s", s.RatString(), v)
		}
	}
	if rhsSum.Sign() > 0 || (rhsSum.Sign() == 0 && !anyStrict) {
		return fmt.Errorf("farkas: combined rhs %s is not contradictory (strict=%v)", rhsSum.RatString(), anyStrict)
	}
	if cert.SumRHS != "" {
		declared, ok := new(big.Rat).SetString(cert.SumRHS)
		if !ok || declared.Cmp(rhsSum) != 0 {
			return fmt.Errorf("farkas: declared sum_rhs %q does not match %s", cert.SumRHS, rhsSum.RatString())
		}
	}
	return nil
}

// Model materializes an exact *big.Rat assignment for all original variables
// satisfying every active strict and non-strict inequality.
// Must only be called after Check() returns (nil, nil).
func (s *LRASolver) Model() map[string]*big.Rat {
	// Pick delta > 0 small enough so v.r + delta*v.d satisfies all non-tight bounds.
	delta := big.NewRat(1, 1)
	hasPos := false
	tighten := func(cand *big.Rat) {
		if cand.Sign() <= 0 {
			return
		}
		if !hasPos || cand.Cmp(delta) < 0 {
			delta.Set(cand)
			hasPos = true
		}
	}

	for v := 0; v < len(s.varNames); v++ {
		if lo := s.lo[v]; lo != nil {
			dr := new(big.Rat).Sub(s.val[v].r, lo.val.r)
			dd := new(big.Rat).Sub(lo.val.d, s.val[v].d)
			if dr.Sign() > 0 && dd.Sign() > 0 {
				tighten(new(big.Rat).Quo(dr, dd))
			}
		}
		if hi := s.hi[v]; hi != nil {
			dr := new(big.Rat).Sub(hi.val.r, s.val[v].r)
			dd := new(big.Rat).Sub(s.val[v].d, hi.val.d)
			if dr.Sign() > 0 && dd.Sign() > 0 {
				tighten(new(big.Rat).Quo(dr, dd))
			}
		}
	}
	if hasPos {
		// Halve delta to stay strictly interior where possible.
		delta.Mul(delta, big.NewRat(1, 2))
	}

	env := make(map[string]*big.Rat, s.numOrig)
	for i, name := range s.varNames {
		if s.isSlack[i] {
			continue
		}
		val := new(big.Rat).Set(s.val[i].r)
		if s.val[i].d.Sign() != 0 {
			val.Add(val, new(big.Rat).Mul(delta, s.val[i].d))
		}
		env[name] = val
	}
	return env
}
