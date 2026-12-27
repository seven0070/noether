package vade

import (
	"fmt"
	"math/big"
	"strconv"
	"strings"
)

type callArith struct {
	fn   string
	args []arithNode
}

func evalNoetherFib(n int64) *big.Int {
	if n <= 0 {
		return big.NewInt(0)
	}
	if n == 1 {
		return big.NewInt(1)
	}
	a, b := big.NewInt(0), big.NewInt(1)
	for i := int64(2); i <= n; i++ {
		next := new(big.Int).Add(a, b)
		a, b = b, next
	}
	return b
}

func evalNoetherFact(n int64) *big.Int {
	res := big.NewInt(1)
	for i := int64(2); i <= n; i++ {
		res.Mul(res, big.NewInt(i))
	}
	return res
}

func evalNoetherChoose(n, k int64) *big.Int {
	if k < 0 || k > n {
		return big.NewInt(0)
	}
	return new(big.Int).Binomial(n, k)
}

func (c callArith) eval(env map[string]*big.Int) (*big.Int, error) {
	vals := make([]*big.Int, len(c.args))
	for i, a := range c.args {
		v, err := a.eval(env)
		if err != nil {
			return nil, err
		}
		if v.Sign() < 0 || !v.IsInt64() {
			return nil, errCexUnsupported
		}
		vals[i] = v
	}
	switch c.fn {
	case "noetherFib":
		n := vals[0].Int64()
		if n > 1024 {
			return nil, errCexOverflow
		}
		return evalNoetherFib(n), nil
	case "noetherFact":
		n := vals[0].Int64()
		if n > 15 {
			return nil, errCexOverflow
		}
		return evalNoetherFact(n), nil
	case "noetherChoose":
		n, k := vals[0].Int64(), vals[1].Int64()
		if n > 25 || k > 25 {
			return nil, errCexOverflow
		}
		return evalNoetherChoose(n, k), nil
	case "Nat.gcd":
		return new(big.Int).GCD(nil, nil, vals[0], vals[1]), nil
	default:
		return nil, errCexUnsupported
	}
}

// recArm represents a single pattern-matching arm of an inline `let rec` function:
// either a base case (`| k => expr`, isStep == false) or a recursive step
// (`| v + k => expr`, isStep == true, varName == v, offset == k).
type recArm struct {
	isStep  bool
	baseVal int64
	varName string
	offset  int64
	body    arithNode
}

// recFuncDef stores a parsed inline `let rec f : Nat → Nat/Int` definition with
// memoized evaluation state and cycle/magnitude guards.
type recFuncDef struct {
	name       string
	retIsInt   bool
	arms       []recArm
	memo       map[int64]*big.Int
	inProgress map[int64]bool
}

const (
	cexMaxRecArg  = 200
	cexMaxRecBits = 1024
)

func (fn *recFuncDef) evalAt(n int64) (*big.Int, error) {
	if n < 0 {
		return nil, errCexUnsupported
	}
	if n > cexMaxRecArg {
		return nil, errCexOverflow
	}
	if cached, ok := fn.memo[n]; ok {
		return new(big.Int).Set(cached), nil
	}
	if fn.inProgress[n] {
		return nil, errCexOverflow
	}
	fn.inProgress[n] = true
	defer delete(fn.inProgress, n)

	// Match explicit base cases first (in declaration order).
	for _, arm := range fn.arms {
		if !arm.isStep && arm.baseVal == n {
			val, err := arm.body.eval(map[string]*big.Int{})
			if err != nil {
				return nil, err
			}
			if val.BitLen() > cexMaxRecBits {
				return nil, errCexOverflow
			}
			fn.memo[n] = new(big.Int).Set(val)
			return val, nil
		}
	}
	// Match step arm `| v + k => body` (or catch-all `| v => body` with offset 0).
	for _, arm := range fn.arms {
		if arm.isStep && n >= arm.offset {
			localEnv := map[string]*big.Int{}
			if arm.varName != "" && arm.varName != "_" {
				localEnv[arm.varName] = big.NewInt(n - arm.offset)
			}
			val, err := arm.body.eval(localEnv)
			if err != nil {
				return nil, err
			}
			if val.BitLen() > cexMaxRecBits {
				return nil, errCexOverflow
			}
			fn.memo[n] = new(big.Int).Set(val)
			return val, nil
		}
	}
	return nil, errCexUnsupported
}

// recCallArith evaluates a call to an inline `let rec` function.
type recCallArith struct {
	fn  *recFuncDef
	arg arithNode
}

func (r recCallArith) eval(env map[string]*big.Int) (*big.Int, error) {
	v, err := r.arg.eval(env)
	if err != nil {
		return nil, err
	}
	if v.Sign() < 0 {
		return nil, errCexUnsupported
	}
	if !v.IsInt64() {
		return nil, errCexOverflow
	}
	return r.fn.evalAt(v.Int64())
}

// parseLeadingLetRecs parses zero or more leading `let rec f : Nat → Nat/Int | ... => ...`
// blocks (either multi-line or `;`-terminated single-line) and registers them in p.recDefs.
func (p *cexParser) parseLeadingLetRecs() error {
	for p.peek().kind == tokIdent && p.peek().text == "let" {
		if p.pos+1 >= len(p.toks) || p.toks[p.pos+1].kind != tokIdent || p.toks[p.pos+1].text != "rec" {
			return errCexUnsupported
		}
		p.next() // let
		p.next() // rec

		nameTok := p.next()
		if nameTok.kind != tokIdent {
			return errCexUnsupported
		}
		if p.next().kind != tokColon {
			return errCexUnsupported
		}
		argTyp := p.next()
		if argTyp.kind != tokIdent || argTyp.text != "Nat" {
			return errCexUnsupported
		}
		if p.next().kind != tokArrow {
			return errCexUnsupported
		}
		retTyp := p.next()
		if retTyp.kind != tokIdent || (retTyp.text != "Nat" && retTyp.text != "Int") {
			return errCexUnsupported
		}

		def := &recFuncDef{
			name:       nameTok.text,
			retIsInt:   retTyp.text == "Int",
			memo:       make(map[int64]*big.Int),
			inProgress: make(map[int64]bool),
		}
		if p.recDefs == nil {
			p.recDefs = make(map[string]*recFuncDef)
		}
		p.recDefs[def.name] = def

		if p.peek().kind != tokPipe {
			return errCexUnsupported
		}

		// Save parser state while parsing arms in the return type's arithmetic mode.
		savedSigned := p.signed
		savedVars := p.vars
		savedVarTypes := p.varTypes

		for p.peek().kind == tokPipe {
			p.next() // |
			var arm recArm
			t := p.peek()
			switch t.kind {
			case tokInt:
				p.next()
				v, ok := new(big.Int).SetString(t.text, 10)
				if !ok || !v.IsInt64() || v.Sign() < 0 {
					return errCexUnsupported
				}
				arm = recArm{isStep: false, baseVal: v.Int64()}
			case tokIdent:
				p.next()
				arm = recArm{isStep: true, varName: t.text, offset: 0}
				if p.peek().kind == tokPlus {
					p.next() // +
					offTok := p.next()
					if offTok.kind != tokInt {
						return errCexUnsupported
					}
					ov, ok := new(big.Int).SetString(offTok.text, 10)
					if !ok || !ov.IsInt64() || ov.Sign() < 0 {
						return errCexUnsupported
					}
					arm.offset = ov.Int64()
				}
			default:
				return errCexUnsupported
			}
			if p.next().kind != tokFatArrow {
				return errCexUnsupported
			}

			p.signed = def.retIsInt
			armVars := make(map[string]bool)
			armVarTypes := make(map[string]bool)
			if arm.isStep && arm.varName != "" && arm.varName != "_" {
				armVars[arm.varName] = true
				armVarTypes[arm.varName] = false // pattern variable is Nat
			}
			p.vars = armVars
			p.varTypes = armVarTypes

			bodyExpr, err := p.parseAdd()
			if err != nil {
				p.signed = savedSigned
				p.vars = savedVars
				p.varTypes = savedVarTypes
				return err
			}
			arm.body = bodyExpr
			def.arms = append(def.arms, arm)
		}

		p.signed = savedSigned
		p.vars = savedVars
		p.varTypes = savedVarTypes

		if p.peek().kind == tokSemi {
			p.next()
		}
	}
	return nil
}

// ---------------------------------------------------------------------------
// General 0-1 Binary Linear-Inequality Packing Counterexample Solver
// Handles high-arity (4..64 var) bounded binary claims of the form:
//   ∀ (x1 ... xn : Nat), x_i ≤ 1 → (∑ a_j x_j ≤ b_k) → (∑ c_j x_j ≤ target)
// (e.g., Turan K_r-free graph edge bounds, set-packing caps, weighted knapsacks)
// using fast deterministic local search + bounded branch-and-bound.
// ---------------------------------------------------------------------------

type binaryLinearConstraint struct {
	coeffs map[int]int64
	cap    int64
	isGoal bool
}

func extractNonNegLinearNat(n arithNode, varIdx map[string]int, out map[int]int64) (constOff int64, ok bool) {
	switch x := n.(type) {
	case intLit:
		if !x.val.IsInt64() || x.val.Sign() < 0 {
			return 0, false
		}
		return x.val.Int64(), true
	case varRef:
		if x.isInt {
			return 0, false
		}
		idx, exists := varIdx[x.name]
		if !exists {
			return 0, false
		}
		out[idx]++
		return 0, true
	case binArith:
		if x.signed {
			return 0, false
		}
		switch x.op {
		case tokPlus:
			c1, ok1 := extractNonNegLinearNat(x.left, varIdx, out)
			if !ok1 {
				return 0, false
			}
			c2, ok2 := extractNonNegLinearNat(x.right, varIdx, out)
			if !ok2 {
				return 0, false
			}
			return c1 + c2, true
		case tokStar:
			if lit, okL := x.left.(intLit); okL && lit.val.IsInt64() && lit.val.Sign() >= 0 {
				sub := make(map[int]int64)
				subC, okS := extractNonNegLinearNat(x.right, varIdx, sub)
				if !okS {
					return 0, false
				}
				k := lit.val.Int64()
				for idx, v := range sub {
					out[idx] += k * v
				}
				return k * subC, true
			}
			if lit, okR := x.right.(intLit); okR && lit.val.IsInt64() && lit.val.Sign() >= 0 {
				sub := make(map[int]int64)
				subC, okS := extractNonNegLinearNat(x.left, varIdx, sub)
				if !okS {
					return 0, false
				}
				k := lit.val.Int64()
				for idx, v := range sub {
					out[idx] += k * v
				}
				return k * subC, true
			}
		}
	}
	return 0, false
}

func extractLinCapCmp(p propNode, varIdx map[string]int) (coeffs map[int]int64, capVal int64, ok bool) {
	cmp, isCmp := p.(cmpProp)
	if !isCmp {
		return nil, 0, false
	}
	var lhs arithNode
	var rhs *big.Int
	switch cmp.op {
	case tokLe:
		if lit, isL := cmp.right.(intLit); isL {
			lhs, rhs = cmp.left, lit.val
		}
	case tokLt:
		if lit, isL := cmp.right.(intLit); isL && lit.val.Sign() > 0 {
			lhs, rhs = cmp.left, new(big.Int).Sub(lit.val, big.NewInt(1))
		}
	case tokGe:
		if lit, isL := cmp.left.(intLit); isL {
			lhs, rhs = cmp.right, lit.val
		}
	case tokGt:
		if lit, isL := cmp.left.(intLit); isL && lit.val.Sign() > 0 {
			lhs, rhs = cmp.right, new(big.Int).Sub(lit.val, big.NewInt(1))
		}
	}
	if lhs == nil || rhs == nil || !rhs.IsInt64() || rhs.Sign() < 0 {
		return nil, 0, false
	}
	m := make(map[int]int64)
	off, okE := extractNonNegLinearNat(lhs, varIdx, m)
	if !okE || len(m) == 0 || off > rhs.Int64() {
		return nil, 0, false
	}
	return m, rhs.Int64() - off, true
}

func huntBinaryLinearCapCounterexample(body propNode, order []string) CounterexampleResult {
	n := len(order)
	if n < 4 || n > 64 {
		return CounterexampleResult{Supported: false}
	}
	varIdx := make(map[string]int, n)
	for i, name := range order {
		varIdx[name] = i
	}
	hyps, concl := extractHypotheses(body)
	if len(hyps) < n {
		return CounterexampleResult{Supported: false}
	}

	goalCoeffs, goalCap, okG := extractLinCapCmp(concl, varIdx)
	if !okG {
		return CounterexampleResult{Supported: false}
	}

	isBinary := make([]bool, n)
	var constraints []binaryLinearConstraint
	for _, h := range hyps {
		cm, capV, okC := extractLinCapCmp(h, varIdx)
		if !okC {
			return CounterexampleResult{Supported: false}
		}
		if len(cm) == 1 {
			for idx, coef := range cm {
				if coef == 1 && capV == 1 {
					isBinary[idx] = true
				}
			}
		}
		constraints = append(constraints, binaryLinearConstraint{coeffs: cm, cap: capV})
	}
	for i := 0; i < n; i++ {
		if !isBinary[i] {
			return CounterexampleResult{Supported: false}
		}
	}

	// Compact multi-variable packing constraints and build incidence lists.
	type term struct {
		idx  int
		coef int64
	}
	type packCon struct {
		terms []term
		cap   int64
	}
	var cons []packCon
	varToCons := make([][]int, n)
	for _, c := range constraints {
		if len(c.coeffs) <= 1 {
			continue
		}
		var ts []term
		for idx, coef := range c.coeffs {
			ts = append(ts, term{idx: idx, coef: coef})
		}
		ci := len(cons)
		cons = append(cons, packCon{terms: ts, cap: c.cap})
		for _, t := range ts {
			varToCons[t.idx] = append(varToCons[t.idx], ci)
		}
	}
	if len(cons) == 0 {
		return CounterexampleResult{Supported: false}
	}

	goalCoefSlice := make([]int64, n)
	for idx, coef := range goalCoeffs {
		goalCoefSlice[idx] = coef
	}

	evalObj := func(x []int64) int64 {
		var s int64
		for i := 0; i < n; i++ {
			s += goalCoefSlice[i] * x[i]
		}
		return s
	}
	isFeasible := func(x []int64) bool {
		for _, c := range cons {
			var s int64
			for _, t := range c.terms {
				s += t.coef * x[t.idx]
			}
			if s > c.cap {
				return false
			}
		}
		return true
	}

	// Phase 1: Deterministic seeded peeling + greedy re-addition + 1-out/2-in local search.
	seed := uint64(0xd1b54a32d192ed03)
	nextRand := func(bound int) int {
		seed = seed*6364136223846793005 + 1442695040888963407
		return int((seed >> 33) % uint64(bound))
	}

	x := make([]int64, n)
	conSum := make([]int64, len(cons))
	var winner []int64

	for restart := 0; restart < 128 && winner == nil; restart++ {
		for i := 0; i < n; i++ {
			x[i] = 1
		}
		for ci, c := range cons {
			var s int64
			for _, t := range c.terms {
				s += t.coef
			}
			conSum[ci] = s
		}
		// Peel variables from violated constraints (prefer highest violation participation, random tie-break).
		for {
			var viol []int
			for ci, c := range cons {
				if conSum[ci] > c.cap {
					viol = append(viol, ci)
				}
			}
			if len(viol) == 0 {
				break
			}
			// Pick variable appearing in the most violated constraints (with noise for diversity).
			bestVar := -1
			bestScore := int64(-1 << 60)
			vMark := make([]bool, len(cons))
			for _, ci := range viol {
				vMark[ci] = true
			}
			for i := 0; i < n; i++ {
				if x[i] == 0 {
					continue
				}
				var hits int64
				for _, ci := range varToCons[i] {
					if vMark[ci] {
						hits++
					}
				}
				if hits == 0 {
					continue
				}
				score := hits*100 - goalCoefSlice[i]*15 + int64(nextRand(40))
				if score > bestScore {
					bestScore = score
					bestVar = i
				}
			}
			if bestVar == -1 {
				break
			}
			x[bestVar] = 0
			for _, ci := range varToCons[bestVar] {
				for _, t := range cons[ci].terms {
					if t.idx == bestVar {
						conSum[ci] -= t.coef
					}
				}
			}
		}

		// Greedy re-add in shuffled order.
		perm := make([]int, n)
		for i := 0; i < n; i++ {
			perm[i] = i
		}
		for i := n - 1; i > 0; i-- {
			j := nextRand(i + 1)
			perm[i], perm[j] = perm[j], perm[i]
		}
		canAdd := func(v int) bool {
			if x[v] == 1 {
				return false
			}
			for _, ci := range varToCons[v] {
				var add int64
				for _, t := range cons[ci].terms {
					if t.idx == v {
						add = t.coef
					}
				}
				if conSum[ci]+add > cons[ci].cap {
					return false
				}
			}
			return true
		}
		setVar := func(v int, val int64) {
			delta := val - x[v]
			if delta == 0 {
				return
			}
			x[v] = val
			for _, ci := range varToCons[v] {
				for _, t := range cons[ci].terms {
					if t.idx == v {
						conSum[ci] += delta * t.coef
					}
				}
			}
		}
		for _, v := range perm {
			if canAdd(v) {
				setVar(v, 1)
			}
		}
		if evalObj(x) > goalCap && isFeasible(x) {
			winner = append([]int64(nil), x...)
			break
		}
		// 1-drop, greedy re-add improvement step.
		for step := 0; step < 32 && winner == nil; step++ {
			dropIdx := nextRand(n)
			if x[dropIdx] == 0 {
				continue
			}
			prevObj := evalObj(x)
			saved := append([]int64(nil), x...)
			setVar(dropIdx, 0)
			for i := n - 1; i > 0; i-- {
				j := nextRand(i + 1)
				perm[i], perm[j] = perm[j], perm[i]
			}
			for _, v := range perm {
				if v != dropIdx && canAdd(v) {
					setVar(v, 1)
				}
			}
			if evalObj(x) > goalCap && isFeasible(x) {
				winner = append([]int64(nil), x...)
				break
			}
			if evalObj(x) < prevObj {
				for i := 0; i < n; i++ {
					setVar(i, saved[i])
				}
			}
		}
	}

	// Phase 2: Bounded branch-and-bound fallback (max 15,000 nodes).
	if winner == nil {
		cur := make([]int64, n)
		remGoal := make([]int64, n+1)
		for i := n - 1; i >= 0; i-- {
			remGoal[i] = remGoal[i+1] + goalCoefSlice[i]
		}
		varSum := make([]int64, len(cons))
		nodes := 0
		const maxNodes = 15000
		var bnb func(idx int, obj int64)
		bnb = func(idx int, obj int64) {
			if winner != nil || nodes >= maxNodes {
				return
			}
			nodes++
			if obj+remGoal[idx] <= goalCap {
				return
			}
			if idx == n {
				if obj > goalCap {
					winner = append([]int64(nil), cur...)
				}
				return
			}
			// Try 1 first to maximize objective early.
			cur[idx] = 1
			ok := true
			for _, ci := range varToCons[idx] {
				for _, t := range cons[ci].terms {
					if t.idx == idx {
						varSum[ci] += t.coef
						if varSum[ci] > cons[ci].cap {
							ok = false
						}
					}
				}
			}
			if ok {
				bnb(idx+1, obj+goalCoefSlice[idx])
			}
			for _, ci := range varToCons[idx] {
				for _, t := range cons[ci].terms {
					if t.idx == idx {
						varSum[ci] -= t.coef
					}
				}
			}
			if winner != nil || nodes >= maxNodes {
				return
			}
			cur[idx] = 0
			bnb(idx+1, obj)
		}
		bnb(0, 0)
	}

	if winner == nil {
		return CounterexampleResult{Supported: false}
	}

	assign := make(map[string]uint64, n)
	valStrs := make([]string, n)
	var sumParts []string
	for i, name := range order {
		assign[name] = uint64(winner[i])
		valStrs[i] = strconv.FormatInt(winner[i], 10)
		if winner[i] == 0 {
			sumParts = append(sumParts, name+"=0")
		}
	}
	summary := fmt.Sprintf("zeros=%s", strings.Join(sumParts, ","))
	if len(sumParts) == 0 {
		summary = "all-1"
	} else if len(sumParts) > 6 {
		summary = fmt.Sprintf("%d/%d set to 1", n-len(sumParts), n)
	}
	hypArgs := make([]string, len(hyps))
	for i := range hyps {
		hypArgs[i] = "(by decide)"
	}
	app := "h " + strings.Join(valStrs, " ") + " " + strings.Join(hypArgs, " ")
	return CounterexampleResult{
		Supported:   true,
		Found:       true,
		Assignments: assign,
		Order:       order,
		Summary:     summary,
		CustomTactics: []string{
			fmt.Sprintf("intro h\nexact absurd (%s) (by decide)\n", app),
		},
	}
}

// ===========================================================================
// Generic Pure-Functional AST Parser & Evaluator for Hoisted `inductive` ADTs,
// `let`/`let rec`, `match`, `Option`, `List`, `Fin`, `Nat`, `Int`, `Rat`, Tuples
// ===========================================================================

type fvalKind int

const (
	fvInt fvalKind = iota
	fvBool
	fvRat
	fvFin
	fvPair
	fvList
	fvOption
	fvCtor
	fvClosure
	fvGraph // Fin N → Fin N → Bool backed by [][]bool
)

type fval struct {
	kind     fvalKind
	iv       *big.Int
	isInt    bool // distinguishes Int vs Nat rendering
	bv       bool
	rv       *big.Rat
	finVal   int64
	finBound int64
	fst, snd *fval
	list     []fval
	optHas   bool
	optVal   *fval
	typeName string
	ctorName string
	ctorArgs []fval
	params   []string
	body     fexpr
	env      map[string]fval
	graph    [][]bool
}

func fvNat(n int64) fval { return fval{kind: fvInt, iv: big.NewInt(n), isInt: false} }
func fvSigned(n int64) fval {
	return fval{kind: fvInt, iv: big.NewInt(n), isInt: true}
}
func fvBig(n *big.Int, isInt bool) fval {
	return fval{kind: fvInt, iv: new(big.Int).Set(n), isInt: isInt}
}
func fvB(b bool) fval        { return fval{kind: fvBool, bv: b} }
func fvNone() fval           { return fval{kind: fvOption, optHas: false} }
func fvSome(v fval) fval     { cp := v; return fval{kind: fvOption, optHas: true, optVal: &cp} }
func fvFinV(v, b int64) fval { return fval{kind: fvFin, finVal: v, finBound: b} }
func fvPairV(a, b fval) fval { cpA, cpB := a, b; return fval{kind: fvPair, fst: &cpA, snd: &cpB} }
func fvListV(xs []fval) fval { return fval{kind: fvList, list: xs} }

func fvalEqual(a, b fval) bool {
	if a.kind != b.kind {
		return false
	}
	switch a.kind {
	case fvInt:
		return a.iv.Cmp(b.iv) == 0
	case fvBool:
		return a.bv == b.bv
	case fvRat:
		return a.rv.Cmp(b.rv) == 0
	case fvFin:
		return a.finVal == b.finVal
	case fvPair:
		return fvalEqual(*a.fst, *b.fst) && fvalEqual(*a.snd, *b.snd)
	case fvList:
		if len(a.list) != len(b.list) {
			return false
		}
		for i := range a.list {
			if !fvalEqual(a.list[i], b.list[i]) {
				return false
			}
		}
		return true
	case fvOption:
		if a.optHas != b.optHas {
			return false
		}
		return !a.optHas || fvalEqual(*a.optVal, *b.optVal)
	case fvCtor:
		if a.ctorName != b.ctorName || len(a.ctorArgs) != len(b.ctorArgs) {
			return false
		}
		for i := range a.ctorArgs {
			if !fvalEqual(a.ctorArgs[i], b.ctorArgs[i]) {
				return false
			}
		}
		return true
	default:
		return false
	}
}

func fvalKey(v fval) (string, bool) {
	switch v.kind {
	case fvInt:
		return "i:" + v.iv.String(), true
	case fvBool:
		if v.bv {
			return "b:1", true
		}
		return "b:0", true
	case fvFin:
		return "f:" + strconv.FormatInt(v.finVal, 10), true
	case fvPair:
		k1, ok1 := fvalKey(*v.fst)
		k2, ok2 := fvalKey(*v.snd)
		if !ok1 || !ok2 {
			return "", false
		}
		return "(" + k1 + "," + k2 + ")", true
	default:
		return "", false
	}
}

func fvalRenderLean(v fval) (string, bool) {
	switch v.kind {
	case fvInt:
		if v.isInt {
			if v.iv.Sign() < 0 {
				return fmt.Sprintf("(%s : Int)", v.iv.String()), true
			}
			return fmt.Sprintf("(%s : Int)", v.iv.String()), true
		}
		return v.iv.String(), true
	case fvBool:
		if v.bv {
			return "true", true
		}
		return "false", true
	case fvFin:
		return fmt.Sprintf("(⟨%d, by decide⟩ : Fin %d)", v.finVal, v.finBound), true
	case fvPair:
		a, ok1 := fvalRenderLean(*v.fst)
		b, ok2 := fvalRenderLean(*v.snd)
		if !ok1 || !ok2 {
			return "", false
		}
		return fmt.Sprintf("(%s, %s)", a, b), true
	case fvList:
		parts := make([]string, len(v.list))
		for i, el := range v.list {
			s, ok := fvalRenderLean(el)
			if !ok {
				return "", false
			}
			parts[i] = s
		}
		return "[" + strings.Join(parts, ", ") + "]", true
	case fvOption:
		if !v.optHas {
			return "none", true
		}
		s, ok := fvalRenderLean(*v.optVal)
		if !ok {
			return "", false
		}
		return "(some " + s + ")", true
	case fvCtor:
		fullName := v.ctorName
		if v.typeName != "" && !strings.Contains(fullName, ".") {
			fullName = v.typeName + "." + fullName
		}
		if len(v.ctorArgs) == 0 {
			return fullName, true
		}
		parts := make([]string, len(v.ctorArgs)+1)
		parts[0] = fullName
		for i, a := range v.ctorArgs {
			s, ok := fvalRenderLean(a)
			if !ok {
				return "", false
			}
			if strings.ContainsAny(s, " :") && !(strings.HasPrefix(s, "(") && strings.HasSuffix(s, ")")) && !(strings.HasPrefix(s, "[") && strings.HasSuffix(s, "]")) {
				s = "(" + s + ")"
			}
			parts[i+1] = s
		}
		return "(" + strings.Join(parts, " ") + ")", true
	default:
		return "", false
	}
}

// ---------------------------------------------------------------------------
// Generic Mini-Lean Lexer & Expression/Pattern AST
// ---------------------------------------------------------------------------

type flTokKind int

const (
	flEOF flTokKind = iota
	flIdent
	flInt
	flLParen
	flRParen
	flLBracket
	flRBracket
	flLAngle
	flRAngle
	flColon
	flComma
	flSemi
	flDot
	flPipe
	flAssign
	flArrow
	flFatArrow
	flIff
	flForall
	flExists
	flAnd
	flOr
	flNot
	flBoolAnd
	flBoolOr
	flBoolEq
	flBoolNeq
	flEq
	flNeq
	flLt
	flLe
	flGt
	flGe
	flDvd
	flPlus
	flMinus
	flStar
	flSlash
	flPercent
	flCaret
	flCons
	flAppend
)

type flTok struct {
	kind flTokKind
	text string
	line int
}

func lexFL(src string) ([]flTok, error) {
	var toks []flTok
	line := 1
	for i := 0; i < len(src); {
		r := rune(src[i])
		if r == '\n' {
			line++
			i++
			continue
		}
		if r == ' ' || r == '\t' || r == '\r' {
			i++
			continue
		}
		rest := src[i:]
		// Unicode multi-byte symbols.
		switch {
		case strings.HasPrefix(rest, "∀"):
			toks = append(toks, flTok{flForall, "∀", line})
			i += len("∀")
			continue
		case strings.HasPrefix(rest, "∃"):
			toks = append(toks, flTok{flExists, "∃", line})
			i += len("∃")
			continue
		case strings.HasPrefix(rest, "→"):
			toks = append(toks, flTok{flArrow, "→", line})
			i += len("→")
			continue
		case strings.HasPrefix(rest, "↔"):
			toks = append(toks, flTok{flIff, "↔", line})
			i += len("↔")
			continue
		case strings.HasPrefix(rest, "∧"):
			toks = append(toks, flTok{flAnd, "∧", line})
			i += len("∧")
			continue
		case strings.HasPrefix(rest, "∨"):
			toks = append(toks, flTok{flOr, "∨", line})
			i += len("∨")
			continue
		case strings.HasPrefix(rest, "¬"):
			toks = append(toks, flTok{flNot, "¬", line})
			i += len("¬")
			continue
		case strings.HasPrefix(rest, "≠"):
			toks = append(toks, flTok{flNeq, "≠", line})
			i += len("≠")
			continue
		case strings.HasPrefix(rest, "≤"):
			toks = append(toks, flTok{flLe, "≤", line})
			i += len("≤")
			continue
		case strings.HasPrefix(rest, "≥"):
			toks = append(toks, flTok{flGe, "≥", line})
			i += len("≥")
			continue
		case strings.HasPrefix(rest, "∣"):
			toks = append(toks, flTok{flDvd, "∣", line})
			i += len("∣")
			continue
		case strings.HasPrefix(rest, "⟨"):
			toks = append(toks, flTok{flLAngle, "⟨", line})
			i += len("⟨")
			continue
		case strings.HasPrefix(rest, "⟩"):
			toks = append(toks, flTok{flRAngle, "⟩", line})
			i += len("⟩")
			continue
		case strings.HasPrefix(rest, "×"):
			toks = append(toks, flTok{flStar, "×", line})
			i += len("×")
			continue
		case strings.HasPrefix(rest, "<->"):
			toks = append(toks, flTok{flIff, "<->", line})
			i += 3
			continue
		case strings.HasPrefix(rest, "->"):
			toks = append(toks, flTok{flArrow, "->", line})
			i += 2
			continue
		case strings.HasPrefix(rest, "=>"):
			toks = append(toks, flTok{flFatArrow, "=>", line})
			i += 2
			continue
		case strings.HasPrefix(rest, ":="):
			toks = append(toks, flTok{flAssign, ":=", line})
			i += 2
			continue
		case strings.HasPrefix(rest, "::"):
			toks = append(toks, flTok{flCons, "::", line})
			i += 2
			continue
		case strings.HasPrefix(rest, "++"):
			toks = append(toks, flTok{flAppend, "++", line})
			i += 2
			continue
		case strings.HasPrefix(rest, "&&"):
			toks = append(toks, flTok{flBoolAnd, "&&", line})
			i += 2
			continue
		case strings.HasPrefix(rest, "||"):
			toks = append(toks, flTok{flBoolOr, "||", line})
			i += 2
			continue
		case strings.HasPrefix(rest, "=="):
			toks = append(toks, flTok{flBoolEq, "==", line})
			i += 2
			continue
		case strings.HasPrefix(rest, "!="):
			toks = append(toks, flTok{flBoolNeq, "!=", line})
			i += 2
			continue
		case strings.HasPrefix(rest, "<="):
			toks = append(toks, flTok{flLe, "<=", line})
			i += 2
			continue
		case strings.HasPrefix(rest, ">="):
			toks = append(toks, flTok{flGe, ">=", line})
			i += 2
			continue
		case strings.HasPrefix(rest, `/\`):
			toks = append(toks, flTok{flAnd, `/\`, line})
			i += 2
			continue
		case strings.HasPrefix(rest, `\/`):
			toks = append(toks, flTok{flOr, `\/`, line})
			i += 2
			continue
		}
		// Single-byte tokens.
		switch src[i] {
		case '(':
			toks = append(toks, flTok{flLParen, "(", line})
			i++
		case ')':
			toks = append(toks, flTok{flRParen, ")", line})
			i++
		case '[':
			toks = append(toks, flTok{flLBracket, "[", line})
			i++
		case ']':
			toks = append(toks, flTok{flRBracket, "]", line})
			i++
		case ':':
			toks = append(toks, flTok{flColon, ":", line})
			i++
		case ',':
			toks = append(toks, flTok{flComma, ",", line})
			i++
		case ';':
			toks = append(toks, flTok{flSemi, ";", line})
			i++
		case '.':
			toks = append(toks, flTok{flDot, ".", line})
			i++
		case '|':
			toks = append(toks, flTok{flPipe, "|", line})
			i++
		case '=':
			toks = append(toks, flTok{flEq, "=", line})
			i++
		case '<':
			toks = append(toks, flTok{flLt, "<", line})
			i++
		case '>':
			toks = append(toks, flTok{flGt, ">", line})
			i++
		case '!':
			toks = append(toks, flTok{flNot, "!", line})
			i++
		case '+':
			toks = append(toks, flTok{flPlus, "+", line})
			i++
		case '-':
			toks = append(toks, flTok{flMinus, "-", line})
			i++
		case '*':
			toks = append(toks, flTok{flStar, "*", line})
			i++
		case '/':
			toks = append(toks, flTok{flSlash, "/", line})
			i++
		case '%':
			toks = append(toks, flTok{flPercent, "%", line})
			i++
		case '^':
			toks = append(toks, flTok{flCaret, "^", line})
			i++
		default:
			c := src[i]
			if c >= '0' && c <= '9' {
				st := i
				for i < len(src) && src[i] >= '0' && src[i] <= '9' {
					i++
				}
				toks = append(toks, flTok{flInt, src[st:i], line})
				continue
			}
			if (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || c == '_' {
				st := i
				for i < len(src) && (isIdentChar(src[i]) || (src[i] == '.' && i+1 < len(src) && ((src[i+1] >= 'a' && src[i+1] <= 'z') || (src[i+1] >= 'A' && src[i+1] <= 'Z')))) {
					i++
				}
				w := src[st:i]
				if w == "forall" {
					toks = append(toks, flTok{flForall, w, line})
				} else if w == "exists" {
					toks = append(toks, flTok{flExists, w, line})
				} else {
					toks = append(toks, flTok{flIdent, w, line})
				}
				continue
			}
			return nil, errCexUnsupported
		}
	}
	toks = append(toks, flTok{flEOF, "", line})
	return toks, nil
}

type flPatKind int

const (
	fpWild flPatKind = iota
	fpVar
	fpInt
	fpBool
	fpSucc // v + k
	fpNil  // []
	fpCons // hd :: tl
	fpCtor // .name p1 p2 / Ctor p1 p2 / some p / none
)

type flPat struct {
	kind   flPatKind
	name   string
	ival   int64
	bval   bool
	sub    []flPat
	offset int64
}

func matchFLPat(p flPat, v fval, bindings map[string]fval) bool {
	switch p.kind {
	case fpWild:
		return true
	case fpVar:
		bindings[p.name] = v
		return true
	case fpInt:
		return v.kind == fvInt && v.iv.IsInt64() && v.iv.Int64() == p.ival
	case fpBool:
		return v.kind == fvBool && v.bv == p.bval
	case fpSucc:
		if v.kind != fvInt || v.isInt || !v.iv.IsInt64() || v.iv.Int64() < p.offset {
			return false
		}
		if p.name != "" && p.name != "_" {
			bindings[p.name] = fvNat(v.iv.Int64() - p.offset)
		}
		return true
	case fpNil:
		return v.kind == fvList && len(v.list) == 0
	case fpCons:
		if v.kind != fvList || len(v.list) == 0 {
			return false
		}
		if !matchFLPat(p.sub[0], v.list[0], bindings) {
			return false
		}
		return matchFLPat(p.sub[1], fvListV(v.list[1:]), bindings)
	case fpCtor:
		if p.name == "none" {
			return v.kind == fvOption && !v.optHas
		}
		if p.name == "some" {
			if v.kind != fvOption || !v.optHas || len(p.sub) != 1 {
				return false
			}
			return matchFLPat(p.sub[0], *v.optVal, bindings)
		}
		if v.kind != fvCtor {
			return false
		}
		if v.ctorName != p.name && v.typeName+"."+v.ctorName != p.name {
			return false
		}
		if len(v.ctorArgs) != len(p.sub) {
			return false
		}
		for i := range p.sub {
			if !matchFLPat(p.sub[i], v.ctorArgs[i], bindings) {
				return false
			}
		}
		return true
	}
	return false
}

type fexpr interface {
	eval(env map[string]fval, st *flState) (fval, error)
}

type flRecArm struct {
	pats []flPat
	body fexpr
}

type flRecDef struct {
	name     string
	retIsInt bool
	arity    int
	arms     []flRecArm
	memo     map[string]fval
}

type flADTDef struct {
	name  string
	ctors []flCtorDef
}

type flCtorDef struct {
	name     string
	argTypes []string
}

type flState struct {
	recs     map[string]*flRecDef
	funs     map[string]fval
	ctorType map[string]string
	adts     map[string]*flADTDef
	steps    int
	maxSteps int
	depth    int
	maxDepth int
	finBound int64
}

func (st *flState) tick() error {
	st.steps++
	if st.steps > st.maxSteps || st.depth > st.maxDepth {
		return errCexOverflow
	}
	return nil
}

type feInt struct {
	v     *big.Int
	isInt bool
}

func (e feInt) eval(_ map[string]fval, _ *flState) (fval, error) {
	return fvBig(e.v, e.isInt), nil
}

type feBool struct{ b bool }

func (e feBool) eval(_ map[string]fval, _ *flState) (fval, error) { return fvB(e.b), nil }

type feNone struct{}

func (e feNone) eval(_ map[string]fval, _ *flState) (fval, error) { return fvNone(), nil }

type feVar struct{ name string }

func (e feVar) eval(env map[string]fval, st *flState) (fval, error) {
	if v, ok := env[e.name]; ok {
		return v, nil
	}
	if strings.HasSuffix(e.name, ".val") {
		base := strings.TrimSuffix(e.name, ".val")
		if v, ok := env[base]; ok && v.kind == fvFin {
			return fvNat(v.finVal), nil
		}
	}
	if v, ok := st.funs[e.name]; ok {
		return v, nil
	}
	if _, ok := st.ctorType[e.name]; ok {
		return fval{kind: fvCtor, typeName: st.ctorType[e.name], ctorName: e.name}, nil
	}
	if e.name == "none" {
		return fvNone(), nil
	}
	return fval{}, errCexUnsupported
}

type feList struct{ elems []fexpr }

func (e feList) eval(env map[string]fval, st *flState) (fval, error) {
	out := make([]fval, len(e.elems))
	for i, el := range e.elems {
		v, err := el.eval(env, st)
		if err != nil {
			return fval{}, err
		}
		out[i] = v
	}
	return fvListV(out), nil
}

type fePair struct{ a, b fexpr }

func (e fePair) eval(env map[string]fval, st *flState) (fval, error) {
	av, err := e.a.eval(env, st)
	if err != nil {
		return fval{}, err
	}
	bv, err := e.b.eval(env, st)
	if err != nil {
		return fval{}, err
	}
	return fvPairV(av, bv), nil
}

type feFinLit struct {
	valExpr fexpr
	bound   int64
}

func (e feFinLit) eval(env map[string]fval, st *flState) (fval, error) {
	v, err := e.valExpr.eval(env, st)
	if err != nil {
		return fval{}, err
	}
	if v.kind != fvInt || !v.iv.IsInt64() {
		return fval{}, errCexUnsupported
	}
	b := e.bound
	if b <= 0 {
		b = st.finBound
	}
	return fvFinV(v.iv.Int64(), b), nil
}

type feProj struct {
	sub   fexpr
	field string // "1", "2", "val"
}

func (e feProj) eval(env map[string]fval, st *flState) (fval, error) {
	v, err := e.sub.eval(env, st)
	if err != nil {
		return fval{}, err
	}
	switch e.field {
	case "1":
		if v.kind != fvPair {
			return fval{}, errCexUnsupported
		}
		return *v.fst, nil
	case "2":
		if v.kind != fvPair {
			return fval{}, errCexUnsupported
		}
		return *v.snd, nil
	case "val":
		if v.kind != fvFin {
			return fval{}, errCexUnsupported
		}
		return fvNat(v.finVal), nil
	}
	return fval{}, errCexUnsupported
}

type feUn struct {
	op  flTokKind
	sub fexpr
}

func (e feUn) eval(env map[string]fval, st *flState) (fval, error) {
	v, err := e.sub.eval(env, st)
	if err != nil {
		return fval{}, err
	}
	switch e.op {
	case flMinus:
		if v.kind != fvInt {
			return fval{}, errCexUnsupported
		}
		return fvBig(new(big.Int).Neg(v.iv), true), nil
	case flNot:
		if v.kind != fvBool {
			return fval{}, errCexUnsupported
		}
		return fvB(!v.bv), nil
	}
	return fval{}, errCexUnsupported
}

type feBin struct {
	op   flTokKind
	l, r fexpr
}

func (e feBin) eval(env map[string]fval, st *flState) (fval, error) {
	if err := st.tick(); err != nil {
		return fval{}, err
	}
	if e.op == flBoolAnd {
		lv, err := e.l.eval(env, st)
		if err != nil {
			return fval{}, err
		}
		if lv.kind != fvBool {
			return fval{}, errCexUnsupported
		}
		if !lv.bv {
			return fvB(false), nil
		}
		return e.r.eval(env, st)
	}
	if e.op == flBoolOr {
		lv, err := e.l.eval(env, st)
		if err != nil {
			return fval{}, err
		}
		if lv.kind != fvBool {
			return fval{}, errCexUnsupported
		}
		if lv.bv {
			return fvB(true), nil
		}
		return e.r.eval(env, st)
	}
	if e.op == flAnd {
		lv, err := e.l.eval(env, st)
		if err != nil {
			return fval{}, err
		}
		if !lv.bv {
			return fvB(false), nil
		}
		return e.r.eval(env, st)
	}
	if e.op == flOr {
		lv, err := e.l.eval(env, st)
		if err != nil {
			return fval{}, err
		}
		if lv.bv {
			return fvB(true), nil
		}
		return e.r.eval(env, st)
	}
	lv, err := e.l.eval(env, st)
	if err != nil {
		return fval{}, err
	}
	rv, err := e.r.eval(env, st)
	if err != nil {
		return fval{}, err
	}
	switch e.op {
	case flCons:
		if rv.kind != fvList {
			return fval{}, errCexUnsupported
		}
		out := make([]fval, 1+len(rv.list))
		out[0] = lv
		copy(out[1:], rv.list)
		return fvListV(out), nil
	case flAppend:
		if lv.kind != fvList || rv.kind != fvList {
			return fval{}, errCexUnsupported
		}
		out := make([]fval, len(lv.list)+len(rv.list))
		copy(out, lv.list)
		copy(out[len(lv.list):], rv.list)
		return fvListV(out), nil
	case flBoolEq, flEq:
		return fvB(fvalEqual(lv, rv)), nil
	case flBoolNeq, flNeq:
		return fvB(!fvalEqual(lv, rv)), nil
	case flDvd:
		if lv.kind != fvInt || rv.kind != fvInt {
			return fval{}, errCexUnsupported
		}
		if lv.iv.Sign() == 0 {
			return fvB(rv.iv.Sign() == 0), nil
		}
		return fvB(new(big.Int).Rem(rv.iv, lv.iv).Sign() == 0), nil
	case flLt, flLe, flGt, flGe:
		if lv.kind != fvInt || rv.kind != fvInt {
			return fval{}, errCexUnsupported
		}
		c := lv.iv.Cmp(rv.iv)
		switch e.op {
		case flLt:
			return fvB(c < 0), nil
		case flLe:
			return fvB(c <= 0), nil
		case flGt:
			return fvB(c > 0), nil
		case flGe:
			return fvB(c >= 0), nil
		}
	case flPlus, flMinus, flStar, flSlash, flPercent, flCaret:
		if lv.kind != fvInt || rv.kind != fvInt {
			return fval{}, errCexUnsupported
		}
		signed := lv.isInt || rv.isInt
		out := new(big.Int)
		switch e.op {
		case flPlus:
			out.Add(lv.iv, rv.iv)
		case flMinus:
			if !signed && lv.iv.Cmp(rv.iv) <= 0 {
				return fvNat(0), nil
			}
			out.Sub(lv.iv, rv.iv)
		case flStar:
			out.Mul(lv.iv, rv.iv)
		case flSlash:
			if rv.iv.Sign() == 0 {
				return fvBig(big.NewInt(0), signed), nil
			}
			out.Quo(lv.iv, rv.iv)
		case flPercent:
			if rv.iv.Sign() == 0 {
				return fvBig(lv.iv, signed), nil
			}
			out.Rem(lv.iv, rv.iv)
			if signed && out.Sign() < 0 {
				out.Add(out, new(big.Int).Abs(rv.iv))
			}
		case flCaret:
			if rv.iv.Sign() < 0 || !rv.iv.IsInt64() || rv.iv.Int64() > 64 {
				return fval{}, errCexOverflow
			}
			if int64(lv.iv.BitLen())*rv.iv.Int64() > 512 {
				return fval{}, errCexOverflow
			}
			out.Exp(lv.iv, rv.iv, nil)
		}
		if out.BitLen() > 512 {
			return fval{}, errCexOverflow
		}
		return fvBig(out, signed), nil
	}
	return fval{}, errCexUnsupported
}

type feIf struct {
	cond, thenE, elseE fexpr
}

func (e feIf) eval(env map[string]fval, st *flState) (fval, error) {
	c, err := e.cond.eval(env, st)
	if err != nil {
		return fval{}, err
	}
	if c.kind != fvBool {
		return fval{}, errCexUnsupported
	}
	if c.bv {
		return e.thenE.eval(env, st)
	}
	return e.elseE.eval(env, st)
}

type feLet struct {
	name string
	val  fexpr
	body fexpr
}

func (e feLet) eval(env map[string]fval, st *flState) (fval, error) {
	v, err := e.val.eval(env, st)
	if err != nil {
		return fval{}, err
	}
	cp := make(map[string]fval, len(env)+1)
	for k, x := range env {
		cp[k] = x
	}
	cp[e.name] = v
	return e.body.eval(cp, st)
}

type feMatch struct {
	scrut fexpr
	arms  []flRecArm
}

func (e feMatch) eval(env map[string]fval, st *flState) (fval, error) {
	if err := st.tick(); err != nil {
		return fval{}, err
	}
	sv, err := e.scrut.eval(env, st)
	if err != nil {
		return fval{}, err
	}
	for _, arm := range e.arms {
		if len(arm.pats) != 1 {
			continue
		}
		cp := make(map[string]fval, len(env)+3)
		for k, x := range env {
			cp[k] = x
		}
		if matchFLPat(arm.pats[0], sv, cp) {
			return arm.body.eval(cp, st)
		}
	}
	return fval{}, errCexUnsupported
}

type feCall struct {
	fn   string
	args []fexpr
}

func (e feCall) eval(env map[string]fval, st *flState) (fval, error) {
	if err := st.tick(); err != nil {
		return fval{}, err
	}
	argVals := make([]fval, len(e.args))
	for i, a := range e.args {
		v, err := a.eval(env, st)
		if err != nil {
			return fval{}, err
		}
		argVals[i] = v
	}
	return evalFLApply(e.fn, argVals, env, st)
}

func evalFLApply(name string, argVals []fval, env map[string]fval, st *flState) (fval, error) {
	switch name {
	case "decide":
		if len(argVals) == 1 && argVals[0].kind == fvBool {
			return argVals[0], nil
		}
	case "Nat.max":
		if len(argVals) == 2 && argVals[0].kind == fvInt && argVals[1].kind == fvInt {
			if argVals[0].iv.Cmp(argVals[1].iv) >= 0 {
				return argVals[0], nil
			}
			return argVals[1], nil
		}
	case "Nat.min":
		if len(argVals) == 2 && argVals[0].kind == fvInt && argVals[1].kind == fvInt {
			if argVals[0].iv.Cmp(argVals[1].iv) <= 0 {
				return argVals[0], nil
			}
			return argVals[1], nil
		}
	case "some":
		if len(argVals) == 1 {
			return fvSome(argVals[0]), nil
		}
	case "none":
		if len(argVals) == 0 {
			return fvNone(), nil
		}
	case "Option.bind":
		if len(argVals) == 2 && argVals[0].kind == fvOption && argVals[1].kind == fvClosure {
			if !argVals[0].optHas {
				return fvNone(), nil
			}
			return evalFLClosure(argVals[1], []fval{*argVals[0].optVal}, st)
		}
	}
	// Check ADT constructor (either unqualified or qualified `T.c`).
	if tName, ok := st.ctorType[name]; ok {
		return fval{kind: fvCtor, typeName: tName, ctorName: name, ctorArgs: argVals}, nil
	}
	if dot := strings.LastIndexByte(name, '.'); dot >= 0 {
		short := name[dot+1:]
		if tName, ok := st.ctorType[short]; ok {
			return fval{kind: fvCtor, typeName: tName, ctorName: short, ctorArgs: argVals}, nil
		}
	}
	// Check local variable (closure or Fin graph).
	if v, ok := env[name]; ok {
		if v.kind == fvClosure {
			return evalFLClosure(v, argVals, st)
		}
		if v.kind == fvGraph {
			if len(argVals) == 2 && argVals[0].kind == fvFin && argVals[1].kind == fvFin {
				return fvB(v.graph[argVals[0].finVal][argVals[1].finVal]), nil
			}
			if len(argVals) == 1 && argVals[0].kind == fvFin {
				row := v.graph[argVals[0].finVal]
				return fval{kind: fvClosure, params: []string{"_j"}, body: feRowLookup{row: row}}, nil
			}
		}
	}
	// Check global let closure.
	if v, ok := st.funs[name]; ok && v.kind == fvClosure {
		return evalFLClosure(v, argVals, st)
	}
	// Check let rec definition (with memoization for pure scalar/pair keys).
	if def, ok := st.recs[name]; ok && len(argVals) == def.arity {
		keyParts := make([]string, len(argVals))
		cacheable := true
		for i, av := range argVals {
			k, okK := fvalKey(av)
			if !okK {
				cacheable = false
				break
			}
			keyParts[i] = k
		}
		var cacheKey string
		if cacheable {
			cacheKey = strings.Join(keyParts, "|")
			if cached, hit := def.memo[cacheKey]; hit {
				return cached, nil
			}
		}
		st.depth++
		defer func() { st.depth-- }()
		if st.depth > st.maxDepth {
			return fval{}, errCexOverflow
		}
		for _, arm := range def.arms {
			if len(arm.pats) != len(argVals) {
				continue
			}
			armEnv := make(map[string]fval, len(argVals)+2)
			matched := true
			for i := range arm.pats {
				if !matchFLPat(arm.pats[i], argVals[i], armEnv) {
					matched = false
					break
				}
			}
			if !matched {
				continue
			}
			res, err := arm.body.eval(armEnv, st)
			if err != nil {
				return fval{}, err
			}
			if def.retIsInt && res.kind == fvInt {
				res.isInt = true
			}
			if cacheable && len(def.memo) < 8192 {
				def.memo[cacheKey] = res
			}
			return res, nil
		}
		return fval{}, errCexUnsupported
	}
	return fval{}, errCexUnsupported
}

func evalFLClosure(cl fval, args []fval, st *flState) (fval, error) {
	if len(args) != len(cl.params) {
		return fval{}, errCexUnsupported
	}
	cp := make(map[string]fval, len(cl.env)+len(cl.params))
	for k, v := range cl.env {
		cp[k] = v
	}
	for i, p := range cl.params {
		cp[p] = args[i]
	}
	st.depth++
	defer func() { st.depth-- }()
	if st.depth > st.maxDepth {
		return fval{}, errCexOverflow
	}
	return cl.body.eval(cp, st)
}

type feRowLookup struct{ row []bool }

func (e feRowLookup) eval(env map[string]fval, _ *flState) (fval, error) {
	v := env["_j"]
	if v.kind != fvFin || int(v.finVal) >= len(e.row) {
		return fval{}, errCexUnsupported
	}
	return fvB(e.row[v.finVal]), nil
}

// ---------------------------------------------------------------------------
// Compact Parser for `inductive`, `let`, `let rec`, `match`, `if`, Expressions
// ---------------------------------------------------------------------------

type flParser struct {
	toks     []flTok
	pos      int
	ctors    map[string]string
	recNames map[string]int
	funNames map[string]int
}

func (p *flParser) peek() flTok {
	if p.pos >= len(p.toks) {
		return flTok{flEOF, "", 0}
	}
	return p.toks[p.pos]
}

func (p *flParser) next() flTok {
	t := p.peek()
	if p.pos < len(p.toks) {
		p.pos++
	}
	return t
}

func parseADTDecls(decls []string) (map[string]*flADTDef, map[string]string) {
	adts := make(map[string]*flADTDef)
	ctorType := make(map[string]string)
	for _, d := range decls {
		lines := strings.Split(d, "\n")
		if len(lines) == 0 {
			continue
		}
		hdr := strings.TrimSpace(lines[0])
		if !strings.HasPrefix(hdr, "inductive ") {
			continue
		}
		fields := strings.Fields(hdr)
		if len(fields) < 2 {
			continue
		}
		tName := fields[1]
		def := &flADTDef{name: tName}
		for _, raw := range lines[1:] {
			ln := strings.TrimSpace(raw)
			if !strings.HasPrefix(ln, "|") {
				continue
			}
			ln = strings.TrimSpace(ln[1:])
			col := strings.IndexByte(ln, ':')
			if col < 0 {
				continue
			}
			cName := strings.TrimSpace(ln[:col])
			cSig := strings.ReplaceAll(strings.TrimSpace(ln[col+1:]), "->", "→")
			parts := strings.Split(cSig, "→")
			var argTypes []string
			for i := 0; i+1 < len(parts); i++ {
				argTypes = append(argTypes, strings.TrimSpace(parts[i]))
			}
			def.ctors = append(def.ctors, flCtorDef{name: cName, argTypes: argTypes})
			ctorType[cName] = tName
		}
		if len(def.ctors) > 0 {
			adts[tName] = def
		}
	}
	return adts, ctorType
}

func (p *flParser) skipType() error {
	depth := 0
	for {
		t := p.peek()
		if t.kind == flEOF || t.kind == flPipe || t.kind == flSemi || t.kind == flAssign || t.kind == flFatArrow {
			break
		}
		if t.kind == flIdent && (t.text == "let" || t.text == "∀" || t.text == "forall") && depth == 0 {
			break
		}
		if (t.kind == flForall || t.kind == flExists) && depth == 0 {
			break
		}
		if t.kind == flLParen {
			depth++
		} else if t.kind == flRParen {
			if depth == 0 {
				break
			}
			depth--
		}
		p.next()
	}
	return nil
}

func (p *flParser) countTypeArity(sig []flTok) int {
	depth := 0
	arrows := 0
	for _, tk := range sig {
		if tk.kind == flLParen {
			depth++
		} else if tk.kind == flRParen {
			depth--
		} else if tk.kind == flArrow && depth == 0 {
			arrows++
		}
	}
	return arrows
}

func (p *flParser) parsePatAtom() (flPat, error) {
	t := p.peek()
	switch t.kind {
	case flLParen:
		p.next()
		sub, err := p.parsePat()
		if err != nil {
			return flPat{}, err
		}
		if p.next().kind != flRParen {
			return flPat{}, errCexUnsupported
		}
		return sub, nil
	case flLBracket:
		p.next()
		if p.peek().kind == flRBracket {
			p.next()
			return flPat{kind: fpNil}, nil
		}
		var elems []flPat
		for {
			el, err := p.parsePat()
			if err != nil {
				return flPat{}, err
			}
			elems = append(elems, el)
			if p.peek().kind == flComma {
				p.next()
				continue
			}
			break
		}
		if p.next().kind != flRBracket {
			return flPat{}, errCexUnsupported
		}
		cur := flPat{kind: fpNil}
		for i := len(elems) - 1; i >= 0; i-- {
			cur = flPat{kind: fpCons, sub: []flPat{elems[i], cur}}
		}
		return cur, nil
	case flInt:
		p.next()
		v, err := strconv.ParseInt(t.text, 10, 64)
		if err != nil {
			return flPat{}, errCexUnsupported
		}
		return flPat{kind: fpInt, ival: v}, nil
	case flDot:
		p.next()
		nm := p.next()
		if nm.kind != flIdent {
			return flPat{}, errCexUnsupported
		}
		return flPat{kind: fpCtor, name: nm.text}, nil
	case flIdent:
		p.next()
		if t.text == "_" {
			if p.peek().kind == flPlus {
				p.next()
				kTok := p.next()
				if kTok.kind != flInt {
					return flPat{}, errCexUnsupported
				}
				kv, err := strconv.ParseInt(kTok.text, 10, 64)
				if err != nil {
					return flPat{}, errCexUnsupported
				}
				return flPat{kind: fpSucc, name: "_", offset: kv}, nil
			}
			return flPat{kind: fpWild}, nil
		}
		if t.text == "true" {
			return flPat{kind: fpBool, bval: true}, nil
		}
		if t.text == "false" {
			return flPat{kind: fpBool, bval: false}, nil
		}
		if t.text == "none" {
			return flPat{kind: fpCtor, name: "none"}, nil
		}
		if _, isC := p.ctors[t.text]; isC {
			return flPat{kind: fpCtor, name: t.text}, nil
		}
		if p.peek().kind == flPlus {
			p.next()
			kTok := p.next()
			if kTok.kind != flInt {
				return flPat{}, errCexUnsupported
			}
			kv, err := strconv.ParseInt(kTok.text, 10, 64)
			if err != nil {
				return flPat{}, errCexUnsupported
			}
			return flPat{kind: fpSucc, name: t.text, offset: kv}, nil
		}
		return flPat{kind: fpVar, name: t.text}, nil
	default:
		return flPat{}, errCexUnsupported
	}
}

func (p *flParser) parsePat() (flPat, error) {
	// Constructor application pattern: `.node l v r`, `some v`, `SubAST.lit n`.
	t := p.peek()
	if t.kind == flDot || (t.kind == flIdent && (t.text == "some" || p.ctors[t.text] != "")) {
		isCtorApp := t.kind == flDot || t.text == "some" || p.ctors[t.text] != ""
		if isCtorApp {
			var cName string
			if t.kind == flDot {
				p.next()
				nm := p.next()
				if nm.kind != flIdent {
					return flPat{}, errCexUnsupported
				}
				cName = nm.text
			} else {
				cName = p.next().text
			}
			var args []flPat
			for p.peek().kind != flComma && p.peek().kind != flFatArrow && p.peek().kind != flRParen && p.peek().kind != flCons && p.peek().kind != flRBracket && p.peek().kind != flEOF {
				ap, err := p.parsePatAtom()
				if err != nil {
					break
				}
				args = append(args, ap)
			}
			pat := flPat{kind: fpCtor, name: cName, sub: args}
			if p.peek().kind == flCons {
				p.next()
				tl, err := p.parsePat()
				if err != nil {
					return flPat{}, err
				}
				return flPat{kind: fpCons, sub: []flPat{pat, tl}}, nil
			}
			return pat, nil
		}
	}
	hd, err := p.parsePatAtom()
	if err != nil {
		return flPat{}, err
	}
	if p.peek().kind == flCons {
		p.next()
		tl, err := p.parsePat()
		if err != nil {
			return flPat{}, err
		}
		return flPat{kind: fpCons, sub: []flPat{hd, tl}}, nil
	}
	return hd, nil
}

func (p *flParser) parseExpr() (fexpr, error) {
	t := p.peek()
	if t.kind == flIdent && t.text == "let" {
		p.next()
		nm := p.next().text
		if p.peek().kind == flColon {
			p.next()
			_ = p.skipType()
		}
		if p.next().kind != flAssign {
			return nil, errCexUnsupported
		}
		val, err := p.parseExpr()
		if err != nil {
			return nil, err
		}
		if p.peek().kind == flSemi {
			p.next()
		}
		body, err := p.parseExpr()
		if err != nil {
			return nil, err
		}
		return feLet{name: nm, val: val, body: body}, nil
	}
	if t.kind == flIdent && t.text == "if" {
		p.next()
		// Optional proof binder `if h : cond then ...`.
		if p.peek().kind == flIdent && p.pos+1 < len(p.toks) && p.toks[p.pos+1].kind == flColon {
			p.next()
			p.next()
		}
		cond, err := p.parseOr()
		if err != nil {
			return nil, err
		}
		if p.peek().kind != flIdent || p.peek().text != "then" {
			return nil, errCexUnsupported
		}
		p.next()
		thenE, err := p.parseExpr()
		if err != nil {
			return nil, err
		}
		if p.peek().kind != flIdent || p.peek().text != "else" {
			return nil, errCexUnsupported
		}
		p.next()
		elseE, err := p.parseExpr()
		if err != nil {
			return nil, err
		}
		return feIf{cond: cond, thenE: thenE, elseE: elseE}, nil
	}
	if t.kind == flIdent && t.text == "match" {
		p.next()
		scrut, err := p.parseOr()
		if err != nil {
			return nil, err
		}
		if p.peek().kind != flIdent || p.peek().text != "with" {
			return nil, errCexUnsupported
		}
		p.next()
		var arms []flRecArm
		for p.peek().kind == flPipe {
			p.next()
			pat, err := p.parsePat()
			if err != nil {
				return nil, err
			}
			if p.next().kind != flFatArrow {
				return nil, errCexUnsupported
			}
			b, err := p.parseExpr()
			if err != nil {
				return nil, err
			}
			arms = append(arms, flRecArm{pats: []flPat{pat}, body: b})
		}
		return feMatch{scrut: scrut, arms: arms}, nil
	}
	return p.parseOr()
}

func (p *flParser) parseOr() (fexpr, error) {
	l, err := p.parseAnd()
	if err != nil {
		return nil, err
	}
	for p.peek().kind == flBoolOr || p.peek().kind == flOr {
		op := p.next().kind
		r, err := p.parseAnd()
		if err != nil {
			return nil, err
		}
		l = feBin{op: op, l: l, r: r}
	}
	return l, nil
}

func (p *flParser) parseAnd() (fexpr, error) {
	l, err := p.parseCmp()
	if err != nil {
		return nil, err
	}
	for p.peek().kind == flBoolAnd || p.peek().kind == flAnd {
		op := p.next().kind
		r, err := p.parseCmp()
		if err != nil {
			return nil, err
		}
		l = feBin{op: op, l: l, r: r}
	}
	return l, nil
}

func (p *flParser) parseCmp() (fexpr, error) {
	l, err := p.parseListExpr()
	if err != nil {
		return nil, err
	}
	switch p.peek().kind {
	case flEq, flNeq, flBoolEq, flBoolNeq, flLt, flLe, flGt, flGe, flDvd:
		op := p.next().kind
		r, err := p.parseListExpr()
		if err != nil {
			return nil, err
		}
		return feBin{op: op, l: l, r: r}, nil
	}
	return l, nil
}

func (p *flParser) parseListExpr() (fexpr, error) {
	l, err := p.parseAdd()
	if err != nil {
		return nil, err
	}
	if p.peek().kind == flCons {
		p.next()
		r, err := p.parseListExpr()
		if err != nil {
			return nil, err
		}
		return feBin{op: flCons, l: l, r: r}, nil
	}
	for p.peek().kind == flAppend {
		p.next()
		r, err := p.parseAdd()
		if err != nil {
			return nil, err
		}
		l = feBin{op: flAppend, l: l, r: r}
	}
	return l, nil
}

func (p *flParser) parseAdd() (fexpr, error) {
	l, err := p.parseMul()
	if err != nil {
		return nil, err
	}
	for p.peek().kind == flPlus || p.peek().kind == flMinus {
		op := p.next().kind
		r, err := p.parseMul()
		if err != nil {
			return nil, err
		}
		l = feBin{op: op, l: l, r: r}
	}
	return l, nil
}

func (p *flParser) parseMul() (fexpr, error) {
	l, err := p.parsePow()
	if err != nil {
		return nil, err
	}
	for p.peek().kind == flStar || p.peek().kind == flSlash || p.peek().kind == flPercent {
		op := p.next().kind
		r, err := p.parsePow()
		if err != nil {
			return nil, err
		}
		l = feBin{op: op, l: l, r: r}
	}
	return l, nil
}

func (p *flParser) parsePow() (fexpr, error) {
	l, err := p.parseApp()
	if err != nil {
		return nil, err
	}
	if p.peek().kind == flCaret {
		p.next()
		r, err := p.parsePow()
		if err != nil {
			return nil, err
		}
		return feBin{op: flCaret, l: l, r: r}, nil
	}
	return l, nil
}

func (p *flParser) parseApp() (fexpr, error) {
	head := p.peek()
	// Check unary prefix operators.
	if head.kind == flMinus || head.kind == flNot {
		op := p.next().kind
		sub, err := p.parseAtom()
		if err != nil {
			return nil, err
		}
		return feUn{op: op, sub: sub}, nil
	}
	// Check application head: ident or `.ctor`.
	var fnName string
	isHead := false
	if head.kind == flDot && p.pos+1 < len(p.toks) && p.toks[p.pos+1].kind == flIdent {
		saved := p.pos
		p.next()
		nm := p.next().text
		if p.ctors[nm] != "" {
			fnName = nm
			isHead = true
		} else {
			p.pos = saved
		}
	} else if head.kind == flIdent && head.text != "then" && head.text != "else" && head.text != "with" && head.text != "match" && head.text != "if" && head.text != "let" && head.text != "true" && head.text != "false" && head.text != "none" && head.text != "by" {
		fnName = head.text
		// Peek whether an argument follows on the same line (not an infix op or delimiter).
		if p.pos+1 < len(p.toks) {
			nt := p.toks[p.pos+1]
			if nt.line == head.line && (nt.kind == flIdent || nt.kind == flInt || nt.kind == flLParen || nt.kind == flLBracket || nt.kind == flLAngle || nt.kind == flDot) {
				if nt.kind != flIdent || (nt.text != "then" && nt.text != "else" && nt.text != "with" && nt.text != "decide" && nt.text != "omega") {
					// Confirm fnName is a callable symbol (builtin, ctor, let, let rec, or var applied to args).
					if fnName == "decide" || fnName == "Nat.max" || fnName == "Nat.min" || fnName == "some" || fnName == "Option.bind" || p.ctors[fnName] != "" || p.recNames[fnName] > 0 || p.funNames[fnName] > 0 {
						p.next()
						isHead = true
					} else if strings.Contains(fnName, ".") {
						short := fnName[strings.LastIndexByte(fnName, '.')+1:]
						if p.ctors[short] != "" {
							p.next()
							isHead = true
						}
					}
				}
			}
		}
	}
	if isHead {
		headLine := head.line
		var args []fexpr
		for p.peek().line == headLine {
			nt := p.peek()
			if nt.kind == flIdent && (nt.text == "then" || nt.text == "else" || nt.text == "with" || nt.text == "by" || nt.text == "let") {
				break
			}
			if nt.kind != flIdent && nt.kind != flInt && nt.kind != flLParen && nt.kind != flLBracket && nt.kind != flLAngle && nt.kind != flDot {
				break
			}
			a, err := p.parseAtom()
			if err != nil {
				break
			}
			args = append(args, a)
		}
		if len(args) > 0 {
			return feCall{fn: fnName, args: args}, nil
		}
		return feVar{name: fnName}, nil
	}
	// Handle general variable applied to arguments (e.g. `f x`, `adj u v`, `row ⟨k, h⟩`).
	atom, err := p.parseAtom()
	if err != nil {
		return nil, err
	}
	if vr, okV := atom.(feVar); okV && p.peek().line == head.line {
		var args []fexpr
		for p.peek().line == head.line {
			nt := p.peek()
			if nt.kind == flIdent && (nt.text == "then" || nt.text == "else" || nt.text == "with" || nt.text == "by" || nt.text == "let") {
				break
			}
			if nt.kind != flIdent && nt.kind != flInt && nt.kind != flLParen && nt.kind != flLBracket && nt.kind != flLAngle && nt.kind != flDot {
				break
			}
			a, errA := p.parseAtom()
			if errA != nil {
				break
			}
			args = append(args, a)
		}
		if len(args) > 0 {
			return feCall{fn: vr.name, args: args}, nil
		}
	}
	return atom, nil
}

func (p *flParser) parseAtom() (fexpr, error) {
	t := p.peek()
	var base fexpr
	switch t.kind {
	case flInt:
		p.next()
		v, ok := new(big.Int).SetString(t.text, 10)
		if !ok {
			return nil, errCexUnsupported
		}
		base = feInt{v: v, isInt: false}
	case flIdent:
		p.next()
		if t.text == "true" {
			base = feBool{true}
		} else if t.text == "false" {
			base = feBool{false}
		} else if t.text == "none" {
			base = feNone{}
		} else {
			base = feVar{name: t.text}
		}
	case flDot:
		p.next()
		nm := p.next()
		if nm.kind != flIdent {
			return nil, errCexUnsupported
		}
		base = feVar{name: nm.text}
	case flLParen:
		p.next()
		e1, err := p.parseExpr()
		if err != nil {
			return nil, err
		}
		if p.peek().kind == flComma {
			// Right-associate tuples `(a, b, c, d)` into `fePair(a, fePair(b, fePair(c, d)))`.
			elems := []fexpr{e1}
			for p.peek().kind == flComma {
				p.next()
				ek, errK := p.parseExpr()
				if errK != nil {
					return nil, errK
				}
				elems = append(elems, ek)
			}
			if p.next().kind != flRParen {
				return nil, errCexUnsupported
			}
			cur := elems[len(elems)-1]
			for i := len(elems) - 2; i >= 0; i-- {
				cur = fePair{a: elems[i], b: cur}
			}
			base = cur
		} else {
			if p.peek().kind == flColon {
				p.next()
				_ = p.skipType()
			}
			if p.next().kind != flRParen {
				return nil, errCexUnsupported
			}
			base = e1
		}
	case flLBracket:
		p.next()
		var elems []fexpr
		if p.peek().kind != flRBracket {
			for {
				el, err := p.parseExpr()
				if err != nil {
					return nil, err
				}
				elems = append(elems, el)
				if p.peek().kind == flComma {
					p.next()
					continue
				}
				break
			}
		}
		if p.next().kind != flRBracket {
			return nil, errCexUnsupported
		}
		base = feList{elems: elems}
	case flLAngle:
		p.next()
		valE, err := p.parseExpr()
		if err != nil {
			return nil, err
		}
		if p.peek().kind == flComma {
			// Skip proof term `⟨val, by ...⟩`.
			p.next()
			depth := 0
			for p.peek().kind != flEOF {
				if p.peek().kind == flLAngle {
					depth++
				} else if p.peek().kind == flRAngle {
					if depth == 0 {
						break
					}
					depth--
				}
				p.next()
			}
		}
		if p.next().kind != flRAngle {
			return nil, errCexUnsupported
		}
		base = feFinLit{valExpr: valE}
	default:
		return nil, errCexUnsupported
	}
	// Handle tuple/Fin projections `.1`, `.2`, `.val`.
	for p.peek().kind == flDot && p.pos+1 < len(p.toks) {
		nt := p.toks[p.pos+1]
		if nt.kind == flInt && (nt.text == "1" || nt.text == "2") {
			p.next()
			p.next()
			base = feProj{sub: base, field: nt.text}
		} else if nt.kind == flIdent && nt.text == "val" {
			p.next()
			p.next()
			base = feProj{sub: base, field: "val"}
		} else {
			break
		}
	}
	return base, nil
}

func (p *flParser) parseLeadingDecls(st *flState) error {
	for p.peek().kind == flIdent && p.peek().text == "let" {
		p.next() // let
		isRec := false
		if p.peek().kind == flIdent && p.peek().text == "rec" {
			isRec = true
			p.next()
		}
		nameTok := p.next()
		if nameTok.kind != flIdent {
			return errCexUnsupported
		}
		if isRec {
			if p.next().kind != flColon {
				return errCexUnsupported
			}
			sigStart := p.pos
			if err := p.skipType(); err != nil {
				return err
			}
			sig := p.toks[sigStart:p.pos]
			arity := p.countTypeArity(sig)
			if arity <= 0 || p.peek().kind != flPipe {
				return errCexUnsupported
			}
			retIsInt := false
			if len(sig) > 0 && sig[len(sig)-1].kind == flIdent {
				if sig[len(sig)-1].text == "Int" {
					retIsInt = true
				} else if sig[len(sig)-1].text == "Rat" {
					return errCexUnsupported
				}
			}
			def := &flRecDef{name: nameTok.text, arity: arity, retIsInt: retIsInt, memo: make(map[string]fval)}
			p.recNames[def.name] = arity
			st.recs[def.name] = def
			for p.peek().kind == flPipe {
				p.next()
				var pats []flPat
				for {
					pat, err := p.parsePat()
					if err != nil {
						return err
					}
					pats = append(pats, pat)
					if p.peek().kind == flComma {
						p.next()
						continue
					}
					break
				}
				if p.next().kind != flFatArrow {
					return errCexUnsupported
				}
				b, err := p.parseExpr()
				if err != nil {
					return err
				}
				def.arms = append(def.arms, flRecArm{pats: pats, body: b})
			}
			if p.peek().kind == flSemi {
				p.next()
			}
		} else {
			if p.next().kind != flAssign {
				return errCexUnsupported
			}
			if p.peek().kind != flIdent || p.peek().text != "fun" {
				return errCexUnsupported
			}
			p.next() // fun
			var params []string
			for p.peek().kind != flFatArrow && p.peek().kind != flEOF {
				if p.peek().kind == flLParen {
					p.next()
					var grp []string
					for p.peek().kind == flIdent {
						grp = append(grp, p.next().text)
					}
					if p.peek().kind == flColon {
						p.next()
						for p.peek().kind != flRParen && p.peek().kind != flEOF {
							p.next()
						}
					}
					if p.next().kind != flRParen {
						return errCexUnsupported
					}
					params = append(params, grp...)
				} else if p.peek().kind == flIdent {
					params = append(params, p.next().text)
				} else {
					return errCexUnsupported
				}
			}
			if p.next().kind != flFatArrow || len(params) == 0 {
				return errCexUnsupported
			}
			b, err := p.parseExpr()
			if err != nil {
				return err
			}
			p.funNames[nameTok.text] = len(params)
			st.funs[nameTok.text] = fval{kind: fvClosure, params: params, body: b, env: map[string]fval{}}
			if p.peek().kind == flSemi {
				p.next()
			}
		}
	}
	return nil
}

// ---------------------------------------------------------------------------
// Generic Binder & ADT Value Generator
// ---------------------------------------------------------------------------

type flBinder struct {
	name string
	typ  string
}

func (p *flParser) parseForallBinders() ([]flBinder, error) {
	var out []flBinder
	for p.peek().kind == flForall {
		p.next()
		for p.peek().kind == flLParen {
			p.next()
			var grp []string
			for p.peek().kind == flIdent {
				grp = append(grp, p.next().text)
			}
			if len(grp) == 0 || p.next().kind != flColon {
				return nil, errCexUnsupported
			}
			var tParts []string
			depth := 0
			for p.peek().kind != flEOF {
				if p.peek().kind == flLParen {
					depth++
				} else if p.peek().kind == flRParen {
					if depth == 0 {
						break
					}
					depth--
				}
				tParts = append(tParts, p.next().text)
			}
			if p.next().kind != flRParen {
				return nil, errCexUnsupported
			}
			typStr := strings.TrimSpace(strings.Join(tParts, " "))
			for _, nm := range grp {
				out = append(out, flBinder{name: nm, typ: typStr})
			}
		}
		if p.next().kind != flComma {
			return nil, errCexUnsupported
		}
	}
	return out, nil
}

func generateADTValues(tName string, adts map[string]*flADTDef, maxCount int) []fval {
	def, ok := adts[tName]
	if !ok {
		return nil
	}
	// BFS by AST depth: depth 0 (nullary + scalar-only ctors), depth 1, depth 2, depth 3.
	var byDepth [4][]fval
	var all []fval
	add := func(d int, v fval) {
		if len(all) < maxCount {
			byDepth[d] = append(byDepth[d], v)
			all = append(all, v)
		}
	}
	// Depth 0: constructors with no recursive T argument.
	for _, c := range def.ctors {
		hasRec := false
		for _, at := range c.argTypes {
			if at == tName {
				hasRec = true
				break
			}
		}
		if hasRec {
			continue
		}
		if len(c.argTypes) == 0 {
			add(0, fval{kind: fvCtor, typeName: tName, ctorName: c.name})
		} else if len(c.argTypes) == 1 && c.argTypes[0] == "Int" {
			for _, n := range []int64{0, 1} {
				add(0, fval{kind: fvCtor, typeName: tName, ctorName: c.name, ctorArgs: []fval{fvSigned(n)}})
			}
		} else if len(c.argTypes) == 1 && c.argTypes[0] == "Nat" {
			for _, n := range []int64{0, 1} {
				add(0, fval{kind: fvCtor, typeName: tName, ctorName: c.name, ctorArgs: []fval{fvNat(n)}})
			}
		}
	}
	// Depth 1..3: combine existing values (compact depth-3 trees catch local-vs-global BST traps).
	for d := 1; d <= 3 && len(all) < maxCount; d++ {
		prev := append([]fval(nil), all...)
		if d == 3 && len(prev) > 20 {
			prev = prev[:20]
		}
		for _, c := range def.ctors {
			if len(all) >= maxCount {
				break
			}
			recPos := 0
			for _, at := range c.argTypes {
				if at == tName {
					recPos++
				}
			}
			if recPos == 0 {
				continue
			}
			argChoices := make([][]fval, len(c.argTypes))
			okChoices := true
			for i, at := range c.argTypes {
				switch at {
				case tName:
					argChoices[i] = prev
				case "Int":
					argChoices[i] = []fval{fvSigned(0), fvSigned(1), fvSigned(2)}
				case "Nat":
					argChoices[i] = []fval{fvNat(0), fvNat(1)}
				default:
					okChoices = false
				}
			}
			if !okChoices {
				continue
			}
			emitPass := func(requireBaseChild bool) {
				cur := make([]fval, len(c.argTypes))
				var dfs func(idx int, sawBase bool)
				dfs = func(idx int, sawBase bool) {
					if len(all) >= maxCount {
						return
					}
					if idx == len(c.argTypes) {
						if requireBaseChild && !sawBase {
							return
						}
						argsCopy := make([]fval, len(cur))
						copy(argsCopy, cur)
						add(d, fval{kind: fvCtor, typeName: tName, ctorName: c.name, ctorArgs: argsCopy})
						return
					}
					for ci, ch := range argChoices[idx] {
						cur[idx] = ch
						nextBase := sawBase || (c.argTypes[idx] == tName && ci < len(byDepth[0]))
						dfs(idx+1, nextBase)
					}
				}
				dfs(0, false)
			}
			if d == 3 && recPos >= 2 && len(byDepth[0]) > 0 {
				emitPass(true)
			}
			emitPass(false)
		}
	}
	return all
}

func generateListBoolValues(maxLen int) []fval {
	out := []fval{fvListV(nil)}
	// Try homogeneous true runs first (hits depth-k DFA traps instantly), then full BFS.
	for l := 1; l <= maxLen; l++ {
		xs := make([]fval, l)
		for i := 0; i < l; i++ {
			xs[i] = fvB(true)
		}
		out = append(out, fvListV(xs))
	}
	for l := 1; l <= 4 && l <= maxLen; l++ {
		for mask := 0; mask < (1 << l); mask++ {
			if mask == (1<<l)-1 {
				continue
			}
			xs := make([]fval, l)
			for i := 0; i < l; i++ {
				xs[i] = fvB(((mask >> i) & 1) == 1)
			}
			out = append(out, fvListV(xs))
		}
	}
	return out
}

func generateListIntValues(maxLen int, vals []int64) []fval {
	var out []fval
	var gen func(target int, cur []fval)
	gen = func(target int, cur []fval) {
		if len(out) >= 120 {
			return
		}
		if len(cur) == target {
			cp := make([]fval, len(cur))
			copy(cp, cur)
			out = append(out, fvListV(cp))
			return
		}
		for _, v := range vals {
			gen(target, append(cur, fvSigned(v)))
		}
	}
	for l := 0; l <= maxLen; l++ {
		gen(l, nil)
	}
	return out
}

// ---------------------------------------------------------------------------
// Generic Entry Point: huntADTAndRecCounterexample
// ---------------------------------------------------------------------------

func huntADTAndRecCounterexample(stmt string) CounterexampleResult {
	decls, body := SplitStatementLeadingDecls(stmt)
	hasADT := len(decls) > 0
	hasRec := strings.Contains(body, "let rec ")
	hasOpt := strings.Contains(body, "Option ")
	if !hasADT && !hasRec && !hasOpt {
		return CounterexampleResult{Supported: false}
	}
	// Check clean mathematical refuters first:
	// 1. Irrational square root over Rat (`∃ n : Nat, (f n) ^ 2 = p` with non-square p).
	if res := huntRatIrrationalSquareExists(body); res.Found {
		return res
	}
	// 2. Non-monotone bounded Fin N -> Nat iteration oscillation.
	if res := huntNonMonotoneFinIterTrap(body); res.Found {
		return res
	}

	adts, ctorType := parseADTDecls(decls)
	toks, err := lexFL(body)
	if err != nil {
		return CounterexampleResult{Supported: false}
	}
	st := &flState{
		recs:     make(map[string]*flRecDef),
		funs:     make(map[string]fval),
		ctorType: ctorType,
		adts:     adts,
		maxSteps: 120000,
		maxDepth: 100,
		finBound: 5,
	}
	if nFin, okF := extractFinSizeFromHeader(body); okF {
		st.finBound = int64(nFin)
	}
	p := &flParser{
		toks:     toks,
		ctors:    ctorType,
		recNames: make(map[string]int),
		funNames: make(map[string]int),
	}
	if err := p.parseLeadingDecls(st); err != nil {
		return CounterexampleResult{Supported: false}
	}
	binders, err := p.parseForallBinders()
	if err != nil || len(binders) == 0 || len(binders) > 4 {
		return CounterexampleResult{Supported: false}
	}

	// Parse optional `H_1 → ... → H_k →` and optional trailing `let P := ...;` and optional `∀ (d : Nat), 1 < d → d < n → n % d ≠ 0`.
	var hyps []fexpr
	var localLets []feLet
	var innerDivVar string
	var innerDivHyps []fexpr
	parseImpChain := func() (fexpr, bool) {
		for {
			if p.peek().kind == flIdent && p.peek().text == "let" {
				p.next()
				nm := p.next().text
				if p.next().kind != flAssign {
					return nil, false
				}
				ve, errV := p.parseOr()
				if errV != nil {
					return nil, false
				}
				localLets = append(localLets, feLet{name: nm, val: ve})
				if p.peek().kind == flSemi {
					p.next()
				}
				continue
			}
			if p.peek().kind == flForall {
				// Inner `∀ (d : Nat), 1 < d → d < n → n % d ≠ 0` primality conclusion.
				ibs, errIB := p.parseForallBinders()
				if errIB != nil || len(ibs) != 1 || ibs[0].typ != "Nat" {
					return nil, false
				}
				innerDivVar = ibs[0].name
				for {
					e, errE := p.parseOr()
					if errE != nil {
						return nil, false
					}
					if p.peek().kind == flArrow {
						p.next()
						innerDivHyps = append(innerDivHyps, e)
						continue
					}
					return e, p.peek().kind == flEOF
				}
			}
			e, errE := p.parseOr()
			if errE != nil {
				return nil, false
			}
			if p.peek().kind == flArrow {
				p.next()
				hyps = append(hyps, e)
				continue
			}
			return e, p.peek().kind == flEOF
		}
	}
	concl, okParse := parseImpChain()
	if !okParse {
		return CounterexampleResult{Supported: false}
	}

	// Build candidate domains for each outer binder.
	domains := make([][]fval, len(binders))
	optFuns := []struct {
		label string
		lean  string
		fn    func(int64) fval
	}{
		{"const none", "(fun _ => none)", func(_ int64) fval { return fvNone() }},
		{"if0 none else some0", "(fun x => if x == 0 then none else some (0 : Int))", func(x int64) fval {
			if x == 0 {
				return fvNone()
			}
			return fvSome(fvSigned(0))
		}},
		{"if0 some0 else none", "(fun x => if x == 0 then some (0 : Int) else none)", func(x int64) fval {
			if x == 0 {
				return fvSome(fvSigned(0))
			}
			return fvNone()
		}},
	}
	for i, b := range binders {
		tNorm := strings.TrimSpace(b.typ)
		switch {
		case adts[tNorm] != nil:
			maxADT := 320
			if len(binders) >= 2 {
				maxADT = 24
			}
			domains[i] = generateADTValues(tNorm, adts, maxADT)
		case tNorm == "Nat":
			if innerDivVar != "" {
				// Pseudoprime search: Korselt composites first, then odd composites up to 5000.
				cands := generateKorseltComposites([]*big.Int{big.NewInt(560), big.NewInt(1104), big.NewInt(1728)})
				for n := int64(7); n <= 5000; n += 2 {
					if !isBigPrime(big.NewInt(n)) {
						cands = append(cands, n)
					}
				}
				seen := make(map[int64]bool)
				for _, m := range cands {
					if !seen[m] {
						seen[m] = true
						domains[i] = append(domains[i], fvNat(m))
					}
				}
			} else {
				maxN := int64(40)
				if len(binders) >= 2 {
					maxN = 10
				}
				for n := int64(0); n <= maxN; n++ {
					domains[i] = append(domains[i], fvNat(n))
				}
			}
		case tNorm == "Int":
			domains[i] = []fval{fvSigned(0), fvSigned(1), fvSigned(2), fvSigned(-1)}
		case tNorm == "Bool":
			domains[i] = []fval{fvB(false), fvB(true)}
		case tNorm == "List Bool":
			domains[i] = generateListBoolValues(6)
		case tNorm == "List Int":
			xs01 := generateListIntValues(3, []int64{0, 1})
			xs012 := generateListIntValues(2, []int64{0, 1, 2})
			domains[i] = append(xs01, xs012...)
		case tNorm == "Option Int":
			domains[i] = []fval{fvNone(), fvSome(fvSigned(0)), fvSome(fvSigned(1))}
		case strings.Contains(tNorm, "Option Int") && (strings.Contains(tNorm, "→") || strings.Contains(tNorm, "->")):
			for _, of := range optFuns {
				ofCopy := of
				domains[i] = append(domains[i], fval{
					kind:   fvClosure,
					params: []string{"_x"},
					body:   feOptFun{fn: ofCopy.fn},
					env:    map[string]fval{"__lean__": {ctorName: ofCopy.lean}},
				})
			}
		default:
			return CounterexampleResult{Supported: false}
		}
		if len(domains[i]) == 0 {
			return CounterexampleResult{Supported: false}
		}
	}

	evalWithLets := func(env map[string]fval, expr fexpr) (fval, error) {
		cur := env
		if len(localLets) > 0 {
			cur = make(map[string]fval, len(env)+len(localLets))
			for k, v := range env {
				cur[k] = v
			}
			for _, lt := range localLets {
				v, errV := lt.val.eval(cur, st)
				if errV != nil {
					return fval{}, errV
				}
				cur[lt.name] = v
			}
		}
		return expr.eval(cur, st)
	}

	chosen := make([]fval, len(binders))
	env := make(map[string]fval, len(binders)+2)
	var foundArgs []fval
	var foundDiv *big.Int

	var dfs func(idx int) bool
	dfs = func(idx int) bool {
		if idx == len(binders) {
			st.steps = 0
			for i, b := range binders {
				env[b.name] = chosen[i]
			}
			for _, h := range hyps {
				hv, errH := evalWithLets(env, h)
				if errH != nil || hv.kind != fvBool || !hv.bv {
					return false
				}
			}
			if innerDivVar != "" {
				nVal := env[binders[0].name]
				if nVal.kind != fvInt {
					return false
				}
				d, _, hasFac := smallestProperFactor(nVal.iv)
				if !hasFac {
					return false
				}
				env[innerDivVar] = fvBig(d, false)
				for _, dh := range innerDivHyps {
					dv, errD := evalWithLets(env, dh)
					if errD != nil || dv.kind != fvBool || !dv.bv {
						return false
					}
				}
				cv, errC := evalWithLets(env, concl)
				if errC == nil && cv.kind == fvBool && !cv.bv {
					foundArgs = append([]fval(nil), chosen...)
					foundDiv = d
					return true
				}
				return false
			}
			cv, errC := evalWithLets(env, concl)
			if errC == nil && cv.kind == fvBool && !cv.bv {
				foundArgs = append([]fval(nil), chosen...)
				return true
			}
			return false
		}
		for _, v := range domains[idx] {
			chosen[idx] = v
			if dfs(idx + 1) {
				return true
			}
		}
		return false
	}
	if !dfs(0) {
		return CounterexampleResult{Supported: false}
	}

	// Render concrete Lean 4 arguments.
	leanArgs := make([]string, len(foundArgs))
	sumParts := make([]string, len(foundArgs))
	for i, v := range foundArgs {
		if v.kind == fvClosure && v.env["__lean__"].ctorName != "" {
			leanArgs[i] = v.env["__lean__"].ctorName
			sumParts[i] = binders[i].name + "=" + leanArgs[i]
		} else {
			s, okS := fvalRenderLean(v)
			if !okS {
				return CounterexampleResult{Supported: false}
			}
			leanArgs[i] = s
			sumParts[i] = binders[i].name + "=" + s
		}
	}
	hypArgs := make([]string, len(hyps))
	for i := range hyps {
		hypArgs[i] = "(by decide)"
	}
	appParts := append([]string{"h"}, leanArgs...)
	appParts = append(appParts, hypArgs...)
	if innerDivVar != "" && foundDiv != nil {
		appParts = append(appParts, foundDiv.String())
		for range innerDivHyps {
			appParts = append(appParts, "(by decide)")
		}
		sumParts = append(sumParts, fmt.Sprintf("%s=%s", innerDivVar, foundDiv.String()))
	}
	app := strings.Join(appParts, " ")

	// Special fast proof for double-recursive Stirling/Bell cap claims when n >= 7
	// so Lean 4 does not suffer exponential kernel reduction on `stir2 n k`.
	var tacs []string
	if strings.Contains(body, "stir2") && strings.Contains(body, "bellAux") && len(foundArgs) == 1 && foundArgs[0].kind == fvInt && foundArgs[0].iv.Int64() >= 7 {
		nTarget := foundArgs[0].iv.Int64()
		tacs = append(tacs, fmt.Sprintf(
			"intro h\n"+
				"let nextRow : List Nat → List Nat := fun prev =>\n"+
				"  let rec go : Nat → Nat → List Nat → List Nat\n"+
				"    | _, _, [] => []\n"+
				"    | k, acc, x :: xs => (acc + k * x) :: go (k + 1) x xs\n"+
				"  go 1 0 (prev ++ [0])\n"+
				"have hcex := h %d\n"+
				"revert hcex\n"+
				"decide\n", nTarget))
	}
	var recUnfolds []string
	for nm := range st.recs {
		recUnfolds = append(recUnfolds, "__STMT__."+nm)
	}
	tacs = append(tacs,
		fmt.Sprintf("intro h\nexact absurd (%s) (by decide)\n", app),
		fmt.Sprintf("intro h\nhave hcex := %s\ndsimp only at hcex\nrevert hcex\ndecide\n", app),
	)
	if len(recUnfolds) > 0 {
		tacs = append(tacs,
			fmt.Sprintf("intro h\nhave hcex := %s\nsimp only [%s] at hcex\nsimp at hcex\n", app, strings.Join(recUnfolds, ", ")),
		)
	}
	tacs = append(tacs,
		fmt.Sprintf("intro h\nhave hcex := %s\nsimp only at hcex\nfirst | decide | omega | grind\n", app),
	)
	return CounterexampleResult{
		Supported:     true,
		Found:         true,
		Summary:       strings.Join(sumParts, ", "),
		CustomTactics: tacs,
	}
}

type feOptFun struct{ fn func(int64) fval }

func (e feOptFun) eval(env map[string]fval, _ *flState) (fval, error) {
	x := env["_x"]
	if x.kind != fvInt || !x.iv.IsInt64() {
		return fval{}, errCexUnsupported
	}
	return e.fn(x.iv.Int64()), nil
}

// ---------------------------------------------------------------------------
// Irrational square root refuter over Rat (`∃ n : Nat, (f n) ^ 2 = p`)
// ---------------------------------------------------------------------------

func oddPrimeFactorOf(p int64) (int64, bool) {
	if p < 2 {
		return 0, false
	}
	rem := p
	for d := int64(2); d*d <= rem; d++ {
		if rem%d == 0 {
			cnt := 0
			for rem%d == 0 {
				rem /= d
				cnt++
			}
			if cnt%2 == 1 {
				return d, true
			}
		}
	}
	if rem > 1 {
		return rem, true
	}
	return 0, false
}

func huntRatIrrationalSquareExists(body string) CounterexampleResult {
	norm := strings.Join(strings.Fields(body), " ")
	if !strings.Contains(norm, "Rat") || (!strings.Contains(norm, "∃") && !strings.Contains(norm, "exists")) {
		return CounterexampleResult{Supported: false}
	}
	// Match trailing `∃ (n : Nat), (<term>) ^ 2 = <p>` where p is a small non-square Nat.
	exIdx := strings.LastIndex(norm, "∃")
	if exIdx < 0 {
		return CounterexampleResult{Supported: false}
	}
	tail := strings.TrimSpace(norm[exIdx+len("∃"):])
	cIdx := strings.IndexByte(tail, ',')
	if cIdx < 0 {
		return CounterexampleResult{Supported: false}
	}
	eqBody := strings.TrimSpace(tail[cIdx+1:])
	sqIdx := strings.Index(eqBody, "^ 2 =")
	if sqIdx < 0 {
		return CounterexampleResult{Supported: false}
	}
	pStr := strings.TrimSpace(eqBody[sqIdx+len("^ 2 ="):])
	pVal, err := strconv.ParseInt(pStr, 10, 64)
	if err != nil || pVal < 2 || pVal > 97 {
		return CounterexampleResult{Supported: false}
	}
	_, isNonSq := oddPrimeFactorOf(pVal)
	if !isNonSq {
		return CounterexampleResult{Supported: false}
	}
	// Pure core Lean 4 proof that no Rat satisfies q^2 = p for any non-square Nat p (no Mathlib, no sorry).
	pStrVal := strconv.FormatInt(pVal, 10)
	pSuccStr := strconv.FormatInt(pVal+1, 10)
	tmpl := `intro ⟨_n, _hn⟩
have hrat_sq : ∀ q : Rat, q ^ 2 ≠ (__P__ : Rat) := by
  intro q hsq
  have hmul : q * q = (__P__ : Rat) := by grind
  have hnum : q.num * q.num = (__P__ : Int) := by
    have h1 : (q * q).num = (__P__ : Int) := by rw [hmul]; rfl
    change (Rat.mul q q).num = (__P__ : Int) at h1
    simp [Rat.mul, q.reduced] at h1
    exact h1
  have hnat : q.num.natAbs * q.num.natAbs = __P__ := by
    have h1 := congrArg Int.natAbs hnum
    simpa [Int.natAbs_mul] using h1
  have hle : q.num.natAbs ≤ __P__ := by
    cases h : q.num.natAbs with
    | zero => omega
    | succ k => rw [h] at hnat; have : (k + 1) * 1 ≤ (k + 1) * (k + 1) := Nat.mul_le_mul_left _ (by omega); omega
  have hfin : ∀ a : Fin __P1__, a.val * a.val ≠ __P__ := by decide
  exact hfin ⟨q.num.natAbs, by omega⟩ hnat
exact hrat_sq _ _hn
`
	tac := strings.ReplaceAll(strings.ReplaceAll(tmpl, "__P1__", pSuccStr), "__P__", pStrVal)
	return CounterexampleResult{
		Supported:     true,
		Found:         true,
		Summary:       fmt.Sprintf("sqrt(%d) is irrational over Rat", pVal),
		CustomTactics: []string{tac},
	}
}

// ---------------------------------------------------------------------------
// Non-monotone bounded `Fin N → Nat` iteration oscillation refuter
// ---------------------------------------------------------------------------

func huntNonMonotoneFinIterTrap(body string) CounterexampleResult {
	norm := strings.Join(strings.Fields(body), " ")
	if !strings.Contains(norm, "let rec ") || !strings.Contains(norm, "Fin ") || !strings.Contains(norm, "∃") {
		return CounterexampleResult{Supported: false}
	}
	nFin, okN := extractFinSizeFromHeader(norm)
	if !okN || nFin < 1 || nFin > 8 {
		return CounterexampleResult{Supported: false}
	}
	if !strings.Contains(norm, "≤ M") || !strings.Contains(norm, "s + 1") {
		return CounterexampleResult{Supported: false}
	}
	if strings.Contains(norm, "u i ≤ v i") || strings.Contains(norm, "F u i ≤ F v i") {
		return CounterexampleResult{Supported: false}
	}
	// Check body has form `let rec <iterF> : ((Fin N → Nat) → (Fin N → Nat)) → Nat → (Fin N → Nat) ...`
	// and `∀ (F : (Fin N → Nat) → (Fin N → Nat)) (M : Nat), (∀ u : Fin N → Nat, ∀ i : Fin N, F u i ≤ M) → ∃ s : Nat, ∀ i : Fin N, iterF F (s + 1) i = iterF F s i`.
	if !strings.Contains(norm, fmt.Sprintf("(Fin %d → Nat) → (Fin %d → Nat)", nFin, nFin)) {
		return CounterexampleResult{Supported: false}
	}
	recIdx := strings.Index(norm, "let rec ")
	if recIdx < 0 {
		return CounterexampleResult{Supported: false}
	}
	afterRec := strings.Fields(norm[recIdx+len("let rec "):])
	if len(afterRec) < 2 {
		return CounterexampleResult{Supported: false}
	}
	iterName := "__STMT__." + afterRec[0]
	tac := fmt.Sprintf(
		"intro h\n"+
			"let _F : (Fin %d → Nat) → (Fin %d → Nat) := fun u _ => if u ⟨0, by decide⟩ = 0 then 1 else 0\n"+
			"have _hbnd : ∀ u : Fin %d → Nat, ∀ i : Fin %d, _F u i ≤ 1 := by intro u i; simp only [_F]; split <;> decide\n"+
			"rcases h _F 1 _hbnd with ⟨s, hs⟩\n"+
			"have _hosc : ∀ k : Nat, %s _F k ⟨0, by decide⟩ = k %% 2 := by\n"+
			"  intro k\n"+
			"  induction k with\n"+
			"  | zero => rfl\n"+
			"  | succ k ih =>\n"+
			"    change (if %s _F k ⟨0, by decide⟩ = 0 then 1 else 0) = (k + 1) %% 2\n"+
			"    rw [ih]\n"+
			"    split <;> omega\n"+
			"have _hs0 := hs ⟨0, by decide⟩\n"+
			"rw [_hosc (s + 1), _hosc s] at _hs0\n"+
			"omega\n",
		nFin, nFin, nFin, nFin, iterName, iterName,
	)
	return CounterexampleResult{
		Supported:     true,
		Found:         true,
		Summary:       fmt.Sprintf("F(u)(_)=if u 0=0 then 1 else 0, M=1 (period-2 cycle on Fin %d)", nFin),
		CustomTactics: []string{tac},
	}
}

// ===========================================================================
// Generic Finite `Fin N → Fin N → Bool` Graph / Coloring / Hall Witness Finder
// ===========================================================================

type fgPropKind int

const (
	fgForall fgPropKind = iota
	fgExists
	fgExistsCol // ∃ col : Fin N → Bool, ...
	fgAnd
	fgOr
	fgNot
	fgImp
	fgIff
	fgEqFin
	fgNeqFin
	fgAdjBool // G u v = want
	fgColNeq  // col u ≠ col v
	fgDartLe  // dartCount G k ≤ target
)

type fgArg struct {
	isLit bool
	lit   int
	name  string
}

type fgProp struct {
	kind   fgPropKind
	vars   []string
	left   *fgProp
	right  *fgProp
	a1, a2 fgArg
	want   bool
	fnName string
	fnArg  int
	capVal int
}

func evalFGProp(p *fgProp, adj [][]bool, col []bool, env map[string]int, n int, st *flState, gName string) (bool, error) {
	switch p.kind {
	case fgForall:
		var dfs func(idx int) (bool, error)
		dfs = func(idx int) (bool, error) {
			if idx == len(p.vars) {
				return evalFGProp(p.left, adj, col, env, n, st, gName)
			}
			for v := 0; v < n; v++ {
				env[p.vars[idx]] = v
				ok, err := dfs(idx + 1)
				if err != nil || !ok {
					return ok, err
				}
			}
			return true, nil
		}
		return dfs(0)
	case fgExists:
		var dfs func(idx int) (bool, error)
		dfs = func(idx int) (bool, error) {
			if idx == len(p.vars) {
				return evalFGProp(p.left, adj, col, env, n, st, gName)
			}
			for v := 0; v < n; v++ {
				env[p.vars[idx]] = v
				ok, err := dfs(idx + 1)
				if err != nil || ok {
					return ok, err
				}
			}
			return false, nil
		}
		return dfs(0)
	case fgExistsCol:
		c := make([]bool, n)
		for mask := 0; mask < (1 << n); mask++ {
			for i := 0; i < n; i++ {
				c[i] = ((mask >> i) & 1) == 1
			}
			ok, err := evalFGProp(p.left, adj, c, env, n, st, gName)
			if err != nil {
				return false, err
			}
			if ok {
				return true, nil
			}
		}
		return false, nil
	case fgAnd:
		lv, err := evalFGProp(p.left, adj, col, env, n, st, gName)
		if err != nil || !lv {
			return false, err
		}
		return evalFGProp(p.right, adj, col, env, n, st, gName)
	case fgOr:
		lv, err := evalFGProp(p.left, adj, col, env, n, st, gName)
		if err != nil || lv {
			return lv, err
		}
		return evalFGProp(p.right, adj, col, env, n, st, gName)
	case fgNot:
		v, err := evalFGProp(p.left, adj, col, env, n, st, gName)
		return !v, err
	case fgImp:
		lv, err := evalFGProp(p.left, adj, col, env, n, st, gName)
		if err != nil || !lv {
			return true, err
		}
		return evalFGProp(p.right, adj, col, env, n, st, gName)
	case fgIff:
		lv, err1 := evalFGProp(p.left, adj, col, env, n, st, gName)
		if err1 != nil {
			return false, err1
		}
		rv, err2 := evalFGProp(p.right, adj, col, env, n, st, gName)
		if err2 != nil {
			return false, err2
		}
		return lv == rv, nil
	case fgEqFin:
		v1 := p.a1.lit
		if !p.a1.isLit {
			v1 = env[p.a1.name]
		}
		v2 := p.a2.lit
		if !p.a2.isLit {
			v2 = env[p.a2.name]
		}
		return v1 == v2, nil
	case fgNeqFin:
		v1 := p.a1.lit
		if !p.a1.isLit {
			v1 = env[p.a1.name]
		}
		v2 := p.a2.lit
		if !p.a2.isLit {
			v2 = env[p.a2.name]
		}
		return v1 != v2, nil
	case fgAdjBool:
		v1 := p.a1.lit
		if !p.a1.isLit {
			v1 = env[p.a1.name]
		}
		v2 := p.a2.lit
		if !p.a2.isLit {
			v2 = env[p.a2.name]
		}
		return adj[v1][v2] == p.want, nil
	case fgColNeq:
		v1 := env[p.a1.name]
		v2 := env[p.a2.name]
		return col[v1] != col[v2], nil
	case fgDartLe:
		if st == nil {
			return false, errCexUnsupported
		}
		st.steps = 0
		res, err := evalFLApply(p.fnName, []fval{{kind: fvGraph, graph: adj, finBound: int64(n)}, fvNat(int64(p.fnArg))}, map[string]fval{}, st)
		if err != nil || res.kind != fvInt || !res.iv.IsInt64() {
			return false, errCexUnsupported
		}
		return res.iv.Int64() <= int64(p.capVal), nil
	}
	return false, errCexUnsupported
}

type fgParser struct {
	toks    []flTok
	pos     int
	gName   string
	colName string
	n       int
	recMap  map[string]int
}

func (p *fgParser) peek() flTok {
	if p.pos >= len(p.toks) {
		return flTok{flEOF, "", 0}
	}
	return p.toks[p.pos]
}

func (p *fgParser) next() flTok {
	t := p.peek()
	if p.pos < len(p.toks) {
		p.pos++
	}
	return t
}

func (p *fgParser) parseArg() (fgArg, error) {
	t := p.peek()
	if t.kind == flLAngle {
		p.next()
		kTok := p.next()
		if kTok.kind != flInt {
			return fgArg{}, errCexUnsupported
		}
		k, err := strconv.Atoi(kTok.text)
		if err != nil || k < 0 || k >= p.n {
			return fgArg{}, errCexUnsupported
		}
		for p.peek().kind != flRAngle && p.peek().kind != flEOF {
			p.next()
		}
		if p.next().kind != flRAngle {
			return fgArg{}, errCexUnsupported
		}
		return fgArg{isLit: true, lit: k}, nil
	}
	if t.kind == flIdent {
		p.next()
		return fgArg{name: t.text}, nil
	}
	return fgArg{}, errCexUnsupported
}

func (p *fgParser) parseProp() (*fgProp, error) {
	if p.peek().kind == flForall || p.peek().kind == flExists {
		isEx := p.next().kind == flExists
		var vars []string
		isCol := false
		for p.peek().kind == flLParen || p.peek().kind == flIdent {
			if p.peek().kind == flLParen {
				p.next()
				var grp []string
				for p.peek().kind == flIdent {
					grp = append(grp, p.next().text)
				}
				if len(grp) == 0 || p.next().kind != flColon {
					return nil, errCexUnsupported
				}
				var tParts []string
				for p.peek().kind != flRParen && p.peek().kind != flEOF {
					tParts = append(tParts, p.next().text)
				}
				if p.next().kind != flRParen {
					return nil, errCexUnsupported
				}
				tStr := strings.Join(tParts, " ")
				if strings.Contains(tStr, "Bool") && strings.Contains(tStr, "Fin") {
					isCol = true
					p.colName = grp[0]
				}
				vars = append(vars, grp...)
			} else {
				for p.peek().kind == flIdent {
					vars = append(vars, p.next().text)
				}
				if p.peek().kind == flColon {
					p.next()
					for p.peek().kind != flComma && p.peek().kind != flEOF {
						p.next()
					}
				}
				break
			}
		}
		if p.next().kind != flComma {
			return nil, errCexUnsupported
		}
		sub, err := p.parseProp()
		if err != nil {
			return nil, err
		}
		if isCol && isEx {
			return &fgProp{kind: fgExistsCol, vars: vars, left: sub}, nil
		}
		k := fgForall
		if isEx {
			k = fgExists
		}
		return &fgProp{kind: k, vars: vars, left: sub}, nil
	}
	return p.parseImp()
}

func (p *fgParser) parseImp() (*fgProp, error) {
	l, err := p.parseOr()
	if err != nil {
		return nil, err
	}
	if p.peek().kind == flArrow {
		p.next()
		r, err := p.parseProp()
		if err != nil {
			return nil, err
		}
		return &fgProp{kind: fgImp, left: l, right: r}, nil
	}
	return l, nil
}

func (p *fgParser) parseOr() (*fgProp, error) {
	l, err := p.parseAnd()
	if err != nil {
		return nil, err
	}
	for p.peek().kind == flOr {
		p.next()
		r, err := p.parseAnd()
		if err != nil {
			return nil, err
		}
		l = &fgProp{kind: fgOr, left: l, right: r}
	}
	return l, nil
}

func (p *fgParser) parseAnd() (*fgProp, error) {
	l, err := p.parseUnary()
	if err != nil {
		return nil, err
	}
	for p.peek().kind == flAnd {
		p.next()
		r, err := p.parseUnary()
		if err != nil {
			return nil, err
		}
		l = &fgProp{kind: fgAnd, left: l, right: r}
	}
	return l, nil
}

func (p *fgParser) parseUnary() (*fgProp, error) {
	if p.peek().kind == flNot {
		p.next()
		sub, err := p.parseUnary()
		if err != nil {
			return nil, err
		}
		return &fgProp{kind: fgNot, left: sub}, nil
	}
	if p.peek().kind == flLParen {
		p.next()
		sub, err := p.parseProp()
		if err != nil {
			return nil, err
		}
		if p.next().kind != flRParen {
			return nil, errCexUnsupported
		}
		return sub, nil
	}
	t := p.peek()
	if t.kind == flIdent && t.text == p.gName {
		p.next()
		a1, err := p.parseArg()
		if err != nil {
			return nil, err
		}
		a2, err := p.parseArg()
		if err != nil {
			return nil, err
		}
		if p.next().kind != flEq {
			return nil, errCexUnsupported
		}
		rhs := p.peek()
		if rhs.kind == flIdent && (rhs.text == "true" || rhs.text == "false") {
			p.next()
			return &fgProp{kind: fgAdjBool, a1: a1, a2: a2, want: rhs.text == "true"}, nil
		}
		// Symmetry comparison: `G x y = G y x`.
		if rhs.kind == flIdent && rhs.text == p.gName {
			p.next()
			b1, err1 := p.parseArg()
			b2, err2 := p.parseArg()
			if err1 != nil || err2 != nil {
				return nil, errCexUnsupported
			}
			// Encode `G a1 a2 = G b1 b2` as `(G a1 a2 = true ∧ G b1 b2 = true) ∨ (G a1 a2 = false ∧ G b1 b2 = false)`.
			return &fgProp{
				kind: fgOr,
				left: &fgProp{
					kind:  fgAnd,
					left:  &fgProp{kind: fgAdjBool, a1: a1, a2: a2, want: true},
					right: &fgProp{kind: fgAdjBool, a1: b1, a2: b2, want: true},
				},
				right: &fgProp{
					kind:  fgAnd,
					left:  &fgProp{kind: fgAdjBool, a1: a1, a2: a2, want: false},
					right: &fgProp{kind: fgAdjBool, a1: b1, a2: b2, want: false},
				},
			}, nil
		}
		return nil, errCexUnsupported
	}
	if p.colName != "" && t.kind == flIdent && t.text == p.colName {
		p.next()
		a1, err := p.parseArg()
		if err != nil {
			return nil, err
		}
		if p.next().kind != flNeq {
			return nil, errCexUnsupported
		}
		if p.next().text != p.colName {
			return nil, errCexUnsupported
		}
		a2, err := p.parseArg()
		if err != nil {
			return nil, err
		}
		return &fgProp{kind: fgColNeq, a1: a1, a2: a2}, nil
	}
	if t.kind == flIdent && p.recMap[t.text] > 0 {
		fn := p.next().text
		if p.next().text != p.gName {
			return nil, errCexUnsupported
		}
		kTok := p.next()
		kv, errK := strconv.Atoi(kTok.text)
		if errK != nil {
			return nil, errCexUnsupported
		}
		if p.next().kind != flLe {
			return nil, errCexUnsupported
		}
		cTok := p.next()
		cv, errC := strconv.Atoi(cTok.text)
		if errC != nil {
			return nil, errCexUnsupported
		}
		return &fgProp{kind: fgDartLe, fnName: fn, fnArg: kv, capVal: cv}, nil
	}
	a1, err := p.parseArg()
	if err != nil {
		return nil, err
	}
	op := p.next().kind
	if op != flEq && op != flNeq {
		return nil, errCexUnsupported
	}
	a2, err := p.parseArg()
	if err != nil {
		return nil, err
	}
	if op == flEq {
		return &fgProp{kind: fgEqFin, a1: a1, a2: a2}, nil
	}
	return &fgProp{kind: fgNeqFin, a1: a1, a2: a2}, nil
}

func huntFinGraphAndHallCounterexample(stmt string) CounterexampleResult {
	decls, body := SplitStatementLeadingDecls(stmt)
	if len(decls) > 0 || !strings.Contains(body, "Fin ") || !strings.Contains(body, "Bool") {
		return CounterexampleResult{Supported: false}
	}
	if !strings.Contains(body, "→ Fin ") && !strings.Contains(body, "-> Fin ") {
		return CounterexampleResult{Supported: false}
	}
	toks, err := lexFL(body)
	if err != nil {
		return CounterexampleResult{Supported: false}
	}
	var st *flState
	p := &fgParser{toks: toks, recMap: make(map[string]int)}
	if strings.Contains(body, "let rec ") {
		flp := &flParser{toks: toks, ctors: map[string]string{}, recNames: map[string]int{}, funNames: map[string]int{}}
		st = &flState{
			recs:     make(map[string]*flRecDef),
			funs:     make(map[string]fval),
			ctorType: map[string]string{},
			adts:     map[string]*flADTDef{},
			maxSteps: 20000,
			maxDepth: 50,
		}
		if err := flp.parseLeadingDecls(st); err != nil {
			return CounterexampleResult{Supported: false}
		}
		p.pos = flp.pos
		p.recMap = flp.recNames
	}
	if p.peek().kind != flForall {
		return CounterexampleResult{Supported: false}
	}
	p.next()
	if p.next().kind != flLParen {
		return CounterexampleResult{Supported: false}
	}
	gName := p.next().text
	if p.next().kind != flColon {
		return CounterexampleResult{Supported: false}
	}
	var tParts []string
	for p.peek().kind != flRParen && p.peek().kind != flEOF {
		tParts = append(tParts, p.next().text)
	}
	if p.next().kind != flRParen || p.next().kind != flComma {
		return CounterexampleResult{Supported: false}
	}
	tStr := strings.ReplaceAll(strings.Join(tParts, " "), "->", "→")
	nFin, okN := extractFinSizeFromHeader(tStr)
	if !okN || nFin < 3 || nFin > 9 {
		return CounterexampleResult{Supported: false}
	}
	if strings.ReplaceAll(tStr, " ", "") != fmt.Sprintf("Fin%d→Fin%d→Bool", nFin, nFin) {
		return CounterexampleResult{Supported: false}
	}
	if st != nil {
		st.finBound = int64(nFin)
	}
	p.gName = gName
	p.n = nFin
	root, err := p.parseProp()
	if err != nil || p.peek().kind != flEOF {
		return CounterexampleResult{Supported: false}
	}

	type graphCand struct {
		kind  string // "circulant", "bipartite", "disjoint_cliques", "hall_block"
		a, b  int
		label string
		lean  string
		adj   [][]bool
	}
	makeAdj := func(fn func(i, j int) bool) [][]bool {
		m := make([][]bool, nFin)
		for i := 0; i < nFin; i++ {
			m[i] = make([]bool, nFin)
			for j := 0; j < nFin; j++ {
				m[i][j] = fn(i, j)
			}
		}
		return m
	}

	var cands []graphCand
	// 1. Circulant cycle C_N({1}) (covers Ramsey K5, 2-reg triangle-free C5, etc.).
	cands = append(cands, graphCand{
		kind:  "circulant",
		a:     1,
		label: fmt.Sprintf("C_%d", nFin),
		lean:  fmt.Sprintf("fun i j => let d := (i.val + %d - j.val) %% %d; d == 1 || d == %d", nFin, nFin, nFin-1),
		adj: makeAdj(func(i, j int) bool {
			d := (i + nFin - j) % nFin
			return d == 1 || d == nFin-1
		}),
	})
	// 2. Complete bipartite K_{a, N-a} (covers Turán K_{3,4}, etc.).
	for a := 1; a <= nFin/2; a++ {
		aa := a
		cands = append(cands, graphCand{
			kind:  "bipartite",
			a:     aa,
			b:     nFin - aa,
			label: fmt.Sprintf("K_{%d,%d}", aa, nFin-aa),
			lean:  fmt.Sprintf("fun i j => (i.val < %d) != (j.val < %d)", aa, aa),
			adj: makeAdj(func(i, j int) bool {
				return (i < aa) != (j < aa)
			}),
		})
	}
	// 3. Disjoint union of cliques K_a ⊔ K_{N-a} (covers disconnected min-deg-2 on order 6, etc.).
	for a := 2; a <= nFin/2; a++ {
		aa := a
		cands = append(cands, graphCand{
			kind:  "disjoint_cliques",
			a:     aa,
			b:     nFin - aa,
			label: fmt.Sprintf("K_%d⊔K_%d", aa, nFin-aa),
			lean:  fmt.Sprintf("fun i j => i != j && ((i.val < %d) == (j.val < %d))", aa, aa),
			adj: makeAdj(func(i, j int) bool {
				return i != j && ((i < aa) == (j < aa))
			}),
		})
	}
	// 4. Hall block-deficient bipartite matrices (rows [0..s-1] -> cols [0..t-1], rest -> all).
	for s := 2; s < nFin; s++ {
		for t := 1; t < s; t++ {
			ss, tt := s, t
			cands = append(cands, graphCand{
				kind:  "hall_block",
				a:     ss,
				b:     tt,
				label: fmt.Sprintf("HallBlock(s=%d,t=%d)", ss, tt),
				lean:  fmt.Sprintf("fun i j => decide (i.val ≥ %d ∨ j.val < %d)", ss, tt),
				adj: makeAdj(func(i, j int) bool {
					return i >= ss || j < tt
				}),
			})
		}
	}

	// Flatten top-level implications to count hypothesis arguments.
	var hyps []*fgProp
	concl := root
	for concl.kind == fgImp {
		hyps = append(hyps, concl.left)
		concl = concl.right
	}

	for _, gc := range cands {
		okVal, errE := evalFGProp(root, gc.adj, nil, make(map[string]int), nFin, st, gName)
		if errE != nil || okVal {
			continue
		}
		var sb strings.Builder
		sb.WriteString("intro h\n")
		fmt.Fprintf(&sb, "let _G : Fin %d → Fin %d → Bool := %s\n", nFin, nFin, gc.lean)
		switch {
		case gc.kind == "bipartite" && strings.Contains(body, "let rec "):
			// Fast bipartiteness triangle-free proof + decide for dart count.
			fmt.Fprintf(&sb, "have _htri : ∀ a b c : Fin %d, ¬ (_G a b = true ∧ _G b c = true ∧ _G c a = true) := by\n", nFin)
			sb.WriteString("  intro a b c\n")
			fmt.Fprintf(&sb, "  cases ha : decide (a.val < %d) <;> cases hb : decide (b.val < %d) <;> cases hc : decide (c.val < %d) <;> simp_all [_G] <;> omega\n", gc.a, gc.a, gc.a)
			hArgs := make([]string, len(hyps))
			for i := range hyps {
				if hyps[i].kind == fgForall && len(hyps[i].vars) == 3 {
					hArgs[i] = "_htri"
				} else {
					hArgs[i] = "(by decide)"
				}
			}
			fmt.Fprintf(&sb, "have _hcex := h _G %s\n", strings.Join(hArgs, " "))
			sb.WriteString("exact absurd _hcex (by decide)\n")
		case gc.kind == "circulant" && concl.kind == fgExistsCol:
			// Odd-cycle non-2-colorability proof in O(N) steps.
			hArgs := make([]string, len(hyps))
			for i := range hyps {
				hArgs[i] = "(by decide)"
			}
			fmt.Fprintf(&sb, "rcases h _G %s with ⟨col, hcol⟩\n", strings.Join(hArgs, " "))
			for i := 0; i < nFin; i++ {
				j := (i + 1) % nFin
				fmt.Fprintf(&sb, "have _he%d : col ⟨%d, by decide⟩ ≠ col ⟨%d, by decide⟩ := hcol ⟨%d, by decide⟩ ⟨%d, by decide⟩ (by decide)\n", i, i, j, i, j)
			}
			var casesChain []string
			for i := 0; i < nFin; i++ {
				casesChain = append(casesChain, fmt.Sprintf("cases _hc%d : col ⟨%d, by decide⟩", i, i))
			}
			fmt.Fprintf(&sb, "%s <;> simp_all\n", strings.Join(casesChain, " <;> "))
		case gc.kind == "disjoint_cliques" && concl.kind == fgForall && len(concl.vars) == 2:
			// Disconnected witness u=0, v=a (no path of any length).
			hArgs := make([]string, len(hyps))
			for i := range hyps {
				hArgs[i] = "(by decide)"
			}
			fmt.Fprintf(&sb, "have _hcex := h _G %s ⟨0, by decide⟩ ⟨%d, by decide⟩\n", strings.Join(hArgs, " "), gc.a)
			sb.WriteString("rcases _hcex with h0 | h1 | ⟨w, hw1, hw2⟩ | ⟨w1, w2, hw1, hw2, hw3⟩\n")
			sb.WriteString("· exact absurd h0 (by decide)\n")
			sb.WriteString("· exact absurd h1 (by decide)\n")
			fmt.Fprintf(&sb, "· simp only [_G, bne_iff_ne, Bool.and_eq_true, beq_iff_eq] at hw1 hw2; simp at hw1 hw2; omega\n")
			fmt.Fprintf(&sb, "· simp only [_G, bne_iff_ne, Bool.and_eq_true, beq_iff_eq] at hw1 hw2 hw3; simp at hw1 hw2 hw3; omega\n")
		case gc.kind == "hall_block":
			// Pigeonhole contradiction on the `s` rows mapped into only `t < s` columns (pure core omega).
			hArgs := make([]string, len(hyps))
			for i := range hyps {
				hArgs[i] = "(by decide)"
			}
			fmt.Fprintf(&sb, "have _hcex := h _G %s\n", strings.Join(hArgs, " "))
			var mVars []string
			for i := 0; i < nFin; i++ {
				mVars = append(mVars, fmt.Sprintf("m%d", i))
			}
			fmt.Fprintf(&sb, "rcases _hcex with ⟨%s, _hm⟩\n", strings.Join(mVars, ", "))
			fmt.Fprintf(&sb, "simp only [_G, decide_eq_true_eq, ne_eq, Fin.ext_iff] at _hm\n")
			sb.WriteString("omega\n")
		default:
			hArgs := make([]string, len(hyps))
			for i := range hyps {
				hArgs[i] = "(by decide)"
			}
			if len(hArgs) > 0 {
				fmt.Fprintf(&sb, "exact absurd (h _G %s) (by decide)\n", strings.Join(hArgs, " "))
			} else {
				sb.WriteString("exact absurd (h _G) (by decide)\n")
			}
		}
		return CounterexampleResult{
			Supported:     true,
			Found:         true,
			Summary:       fmt.Sprintf("%s=%s", gName, gc.label),
			CustomTactics: []string{sb.String()},
		}
	}
	return CounterexampleResult{Supported: false}
}
