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
