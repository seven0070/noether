package vade

import (
	"errors"
	"fmt"
	"math/big"
	"strconv"
	"strings"
)

// HuntQuantifierAndHOCounterexample hunts for mathematically verified counterexamples
// across four general families beyond homogeneous all-Nat / all-Int universal claims:
//  1. Mixed Nat/Int universal propositions (e.g., `∀ (n : Nat) (z : Int), ...`)
//  2. Top-level quantifier alternation `∃ y, ∀ x, P y x` via verified symbolic diagonalization
//  3. Universal claims with inner bounded positive-coefficient linear Diophantine `∃` over Nat
//  4. Nested quantifier / implication / higher-order propositions (`(∃ ...) → (∀ ...)`,
//     `Prop`, `Nat → Prop`, `Nat → Nat`, `Nat → Int`, `(Nat → Nat) → Nat`) via finite-model
//     semantic evaluation with indicator functions and constructive game-semantics refutation.
func HuntQuantifierAndHOCounterexample(stmt string) CounterexampleResult {
	if res := huntMixedUniversalCounterexample(stmt); res.Found {
		return res
	}
	if res := huntExistsForallCounterexample(stmt); res.Found {
		return res
	}
	if res := huntInnerLinearDiophantineCounterexample(stmt); res.Found {
		return res
	}
	if res := huntBoundedFactorizationExistsCounterexample(stmt); res.Found {
		return res
	}
	if res := huntHigherOrderCounterexample(stmt); res.Found {
		return res
	}
	return CounterexampleResult{Supported: false}
}

type typedVar struct {
	name  string
	isInt bool // false = Nat, true = Int
}

func (p *cexParser) parseMixedQuantifiers(wantKind cexTokKind) ([]typedVar, error) {
	var vars []typedVar
	seen := make(map[string]bool)
	addVar := func(name string, isInt bool) error {
		if seen[name] {
			return errCexUnsupported
		}
		seen[name] = true
		vars = append(vars, typedVar{name: name, isInt: isInt})
		return nil
	}

	for p.peek().kind == wantKind {
		p.next()
		if p.peek().kind == tokLParen {
			for p.peek().kind == tokLParen {
				p.next()
				var group []string
				for p.peek().kind == tokIdent {
					group = append(group, p.next().text)
				}
				if len(group) == 0 || p.peek().kind != tokColon {
					return nil, errCexUnsupported
				}
				p.next() // :
				typ := p.next()
				if typ.kind != tokIdent || (typ.text != "Nat" && typ.text != "Int") {
					return nil, errCexUnsupported
				}
				if p.peek().kind != tokRParen {
					return nil, errCexUnsupported
				}
				p.next() // )
				for _, v := range group {
					if err := addVar(v, typ.text == "Int"); err != nil {
						return nil, err
					}
				}
			}
			if p.peek().kind != tokComma {
				return nil, errCexUnsupported
			}
			p.next() // ,
		} else {
			var group []string
			for p.peek().kind == tokIdent {
				group = append(group, p.next().text)
			}
			if len(group) == 0 || p.peek().kind != tokColon {
				return nil, errCexUnsupported
			}
			p.next() // :
			typ := p.next()
			if typ.kind != tokIdent || (typ.text != "Nat" && typ.text != "Int") {
				return nil, errCexUnsupported
			}
			if p.peek().kind != tokComma {
				return nil, errCexUnsupported
			}
			p.next() // ,
			for _, v := range group {
				if err := addVar(v, typ.text == "Int"); err != nil {
					return nil, err
				}
			}
		}
	}
	return vars, nil
}

// ---------------------------------------------------------------------------
// 1. Mixed Nat/Int universal counterexample hunter
// ---------------------------------------------------------------------------

func huntMixedUniversalCounterexample(stmt string) CounterexampleResult {
	toks, err := lexCex(stmt)
	if err != nil {
		return CounterexampleResult{Supported: false}
	}
	p := &cexParser{toks: toks, vars: make(map[string]bool), varTypes: make(map[string]bool)}
	if err := p.parseLeadingLetRecs(); err != nil {
		return CounterexampleResult{Supported: false}
	}
	vars, err := p.parseMixedQuantifiers(tokForall)
	if err != nil || len(vars) == 0 || len(vars) > 5 {
		return CounterexampleResult{Supported: false}
	}
	hasNat, hasInt := false, false
	for _, v := range vars {
		p.vars[v.name] = true
		p.varTypes[v.name] = v.isInt
		if v.isInt {
			hasInt = true
		} else {
			hasNat = true
		}
	}
	if !(hasNat && hasInt) {
		return CounterexampleResult{Supported: false}
	}
	body, err := p.parseIff()
	if err != nil || p.peek().kind != tokEOF {
		return CounterexampleResult{Supported: false}
	}

	bound := int64(4)
	if len(vars) <= 2 {
		bound = 8
	} else if len(vars) >= 4 {
		bound = 2
	}
	natGrid := make([]int64, 0, bound+1)
	for v := int64(0); v <= bound; v++ {
		natGrid = append(natGrid, v)
	}
	intGrid := make([]int64, 0, 2*bound+1)
	intGrid = append(intGrid, 0)
	for d := int64(1); d <= bound; d++ {
		intGrid = append(intGrid, -d, d)
	}

	env := make(map[string]*big.Int, len(vars))
	cur := make([]int64, len(vars))
	for _, v := range vars {
		env[v.name] = new(big.Int)
	}

	found := false
	supported := true
	var dfs func(idx int)
	dfs = func(idx int) {
		if found || !supported {
			return
		}
		if idx == len(vars) {
			for i, v := range vars {
				env[v.name].SetInt64(cur[i])
			}
			ok, evalErr := body.eval(env)
			if evalErr != nil {
				if errors.Is(evalErr, errCexOverflow) {
					return
				}
				supported = false
				return
			}
			if !ok {
				found = true
			}
			return
		}
		grid := natGrid
		if vars[idx].isInt {
			grid = intGrid
		}
		for _, val := range grid {
			cur[idx] = val
			dfs(idx + 1)
			if found || !supported {
				return
			}
		}
	}
	dfs(0)
	if !supported {
		return CounterexampleResult{Supported: false}
	}
	if !found {
		return CounterexampleResult{Supported: true, Found: false}
	}

	order := make([]string, len(vars))
	natAssign := make(map[string]uint64)
	intAssign := make(map[string]int64)
	parts := make([]string, len(vars))
	args := make([]string, len(vars))
	for i, v := range vars {
		order[i] = v.name
		parts[i] = fmt.Sprintf("%s=%d", v.name, cur[i])
		if v.isInt {
			intAssign[v.name] = cur[i]
			args[i] = fmt.Sprintf("(%d : Int)", cur[i])
		} else {
			natAssign[v.name] = uint64(cur[i])
			args[i] = strconv.FormatInt(cur[i], 10)
		}
	}
	app := "(h " + strings.Join(args, " ") + ")"
	return CounterexampleResult{
		Supported:         true,
		Found:             true,
		Assignments:       natAssign,
		SignedAssignments: intAssign,
		Order:             order,
		Summary:           strings.Join(parts, ", "),
		CustomTactics: []string{
			fmt.Sprintf("intro h\nexact absurd %s (by decide)\n", app),
			fmt.Sprintf("intro h\nhave hcex := %s\nomega\n", app),
			fmt.Sprintf("intro h\nhave hcex := %s\ngrind\n", app),
		},
	}
}

// ---------------------------------------------------------------------------
// 2. Top-level quantifier alternation: `∃ y1 ..., ∀ x1 ..., P y x`
// ---------------------------------------------------------------------------

type diagCandidate struct {
	label    string
	leanExpr string
	eval     func(exVals []*big.Int) *big.Int
}

func collectIntLiteralsProp(node propNode, out map[int64]bool) {
	var walkArith func(a arithNode)
	walkArith = func(a arithNode) {
		switch x := a.(type) {
		case intLit:
			if x.val.IsInt64() {
				out[x.val.Int64()] = true
			}
		case negArith:
			walkArith(x.sub)
		case castToIntArith:
			walkArith(x.sub)
		case castToNatArith:
			walkArith(x.sub)
		case toNatArith:
			walkArith(x.sub)
		case binArith:
			walkArith(x.left)
			walkArith(x.right)
		case callArith:
			for _, arg := range x.args {
				walkArith(arg)
			}
		case recCallArith:
			walkArith(x.arg)
		}
	}
	switch n := node.(type) {
	case notProp:
		collectIntLiteralsProp(n.sub, out)
	case binProp:
		collectIntLiteralsProp(n.left, out)
		collectIntLiteralsProp(n.right, out)
	case cmpProp:
		walkArith(n.left)
		walkArith(n.right)
	case dvdProp:
		walkArith(n.left)
		walkArith(n.right)
	}
}

func huntExistsForallCounterexample(stmt string) CounterexampleResult {
	toks, err := lexCex(stmt)
	if err != nil || len(toks) == 0 || toks[0].kind != tokExists {
		return CounterexampleResult{Supported: false}
	}
	p := &cexParser{toks: toks, vars: make(map[string]bool), varTypes: make(map[string]bool)}
	exVars, err := p.parseMixedQuantifiers(tokExists)
	if err != nil || len(exVars) == 0 || len(exVars) > 3 {
		return CounterexampleResult{Supported: false}
	}
	if p.peek().kind != tokForall {
		return CounterexampleResult{Supported: false}
	}
	allVars, err := p.parseMixedQuantifiers(tokForall)
	if err != nil || len(allVars) == 0 || len(allVars) > 3 {
		return CounterexampleResult{Supported: false}
	}
	for _, v := range exVars {
		p.vars[v.name] = true
		p.varTypes[v.name] = v.isInt
	}
	for _, v := range allVars {
		if p.vars[v.name] {
			return CounterexampleResult{Supported: false}
		}
		p.vars[v.name] = true
		p.varTypes[v.name] = v.isInt
	}
	body, err := p.parseIff()
	if err != nil || p.peek().kind != tokEOF {
		return CounterexampleResult{Supported: false}
	}

	// Build candidate diagonal expressions for each universal variable x_j.
	candsPerAll := make([][]diagCandidate, len(allVars))
	for j, av := range allVars {
		var cs []diagCandidate
		// Constants
		if av.isInt {
			cs = append(cs,
				diagCandidate{"0", "(0 : Int)", func(_ []*big.Int) *big.Int { return big.NewInt(0) }},
				diagCandidate{"1", "(1 : Int)", func(_ []*big.Int) *big.Int { return big.NewInt(1) }},
				diagCandidate{"-1", "(-1 : Int)", func(_ []*big.Int) *big.Int { return big.NewInt(-1) }},
			)
		} else {
			cs = append(cs,
				diagCandidate{"0", "0", func(_ []*big.Int) *big.Int { return big.NewInt(0) }},
				diagCandidate{"1", "1", func(_ []*big.Int) *big.Int { return big.NewInt(1) }},
			)
		}
		// Single existential variable diagonalizations of matching type
		for i, ev := range exVars {
			if ev.isInt != av.isInt {
				continue
			}
			idx := i
			name := ev.name
			cs = append(cs,
				diagCandidate{name, name, func(vs []*big.Int) *big.Int { return new(big.Int).Set(vs[idx]) }},
				diagCandidate{name + "+1", fmt.Sprintf("(%s + 1)", name), func(vs []*big.Int) *big.Int { return new(big.Int).Add(vs[idx], big.NewInt(1)) }},
				diagCandidate{"2*" + name + "+1", fmt.Sprintf("(2 * %s + 1)", name), func(vs []*big.Int) *big.Int {
					return new(big.Int).Add(new(big.Int).Mul(big.NewInt(2), vs[idx]), big.NewInt(1))
				}},
			)
			if av.isInt {
				cs = append(cs,
					diagCandidate{name + "-1", fmt.Sprintf("(%s - 1)", name), func(vs []*big.Int) *big.Int { return new(big.Int).Sub(vs[idx], big.NewInt(1)) }},
					diagCandidate{"-" + name, fmt.Sprintf("(-%s)", name), func(vs []*big.Int) *big.Int { return new(big.Int).Neg(vs[idx]) }},
				)
			}
		}
		// Sum of matching-type existential variables (when > 1)
		if len(exVars) > 1 {
			var matchIdx []int
			var matchNames []string
			for i, ev := range exVars {
				if ev.isInt == av.isInt {
					matchIdx = append(matchIdx, i)
					matchNames = append(matchNames, ev.name)
				}
			}
			if len(matchIdx) > 1 {
				sumExpr := strings.Join(matchNames, " + ")
				idxs := matchIdx
				cs = append(cs,
					diagCandidate{sumExpr, "(" + sumExpr + ")", func(vs []*big.Int) *big.Int {
						s := big.NewInt(0)
						for _, k := range idxs {
							s.Add(s, vs[k])
						}
						return s
					}},
					diagCandidate{sumExpr + "+1", "(" + sumExpr + " + 1)", func(vs []*big.Int) *big.Int {
						s := big.NewInt(1)
						for _, k := range idxs {
							s.Add(s, vs[k])
						}
						return s
					}},
				)
			}
		}
		candsPerAll[j] = cs
	}

	// Build thorough probe set for existential variables: grid + literals ± 1 + large probes.
	lits := make(map[int64]bool)
	collectIntLiteralsProp(body, lits)
	buildProbes := func(isInt bool) []int64 {
		seen := make(map[int64]bool)
		var pts []int64
		add := func(v int64) {
			if !isInt && v < 0 {
				return
			}
			if !seen[v] {
				seen[v] = true
				pts = append(pts, v)
			}
		}
		if len(exVars) == 1 {
			if isInt {
				for v := int64(-24); v <= 24; v++ {
					add(v)
				}
				for _, v := range []int64{-1000, -100, 100, 1000} {
					add(v)
				}
			} else {
				for v := int64(0); v <= 48; v++ {
					add(v)
				}
				for _, v := range []int64{100, 1000, 10000} {
					add(v)
				}
			}
		} else {
			lo, hi := int64(0), int64(6)
			if isInt {
				lo, hi = -4, 4
			}
			for v := lo; v <= hi; v++ {
				add(v)
			}
			add(50)
			if isInt {
				add(-50)
			}
		}
		for l := range lits {
			add(l - 1)
			add(l)
			add(l + 1)
		}
		return pts
	}
	exProbes := make([][]int64, len(exVars))
	for i, ev := range exVars {
		exProbes[i] = buildProbes(ev.isInt)
	}

	// Verify whether a diagonal tuple falsifies body for EVERY probed existential tuple.
	env := make(map[string]*big.Int, len(exVars)+len(allVars))
	exVals := make([]*big.Int, len(exVars))
	for i, ev := range exVars {
		exVals[i] = new(big.Int)
		env[ev.name] = exVals[i]
	}
	for _, av := range allVars {
		env[av.name] = new(big.Int)
	}

	checkDiag := func(chosen []diagCandidate) bool {
		evaluatedAny := false
		allFalse := true
		var walkEx func(idx int)
		walkEx = func(idx int) {
			if !allFalse {
				return
			}
			if idx == len(exVars) {
				for j, av := range allVars {
					v := chosen[j].eval(exVals)
					if !av.isInt && v.Sign() < 0 {
						allFalse = false
						return
					}
					env[av.name].Set(v)
				}
				res, evalErr := body.eval(env)
				if evalErr != nil {
					if errors.Is(evalErr, errCexOverflow) {
						return
					}
					allFalse = false
					return
				}
				evaluatedAny = true
				if res {
					allFalse = false
				}
				return
			}
			for _, v := range exProbes[idx] {
				exVals[idx].SetInt64(v)
				walkEx(idx + 1)
				if !allFalse {
					return
				}
			}
		}
		walkEx(0)
		return evaluatedAny && allFalse
	}

	chosen := make([]diagCandidate, len(allVars))
	var winner []diagCandidate
	var searchDiag func(j int)
	searchDiag = func(j int) {
		if winner != nil {
			return
		}
		if j == len(allVars) {
			if checkDiag(chosen) {
				winner = append([]diagCandidate(nil), chosen...)
			}
			return
		}
		for _, c := range candsPerAll[j] {
			chosen[j] = c
			searchDiag(j + 1)
			if winner != nil {
				return
			}
		}
	}
	searchDiag(0)

	if winner == nil {
		return CounterexampleResult{Supported: true, Found: false}
	}

	exNames := make([]string, len(exVars))
	for i, ev := range exVars {
		exNames[i] = ev.name
	}
	diagExprs := make([]string, len(winner))
	diagLabels := make([]string, len(winner))
	for j, w := range winner {
		diagExprs[j] = w.leanExpr
		diagLabels[j] = fmt.Sprintf("%s=%s", allVars[j].name, w.label)
	}
	pat := "⟨" + strings.Join(exNames, ", ") + ", hy⟩"
	app := "hy " + strings.Join(diagExprs, " ")
	return CounterexampleResult{
		Supported: true,
		Found:     true,
		Summary:   "diagonal(" + strings.Join(diagLabels, ", ") + ")",
		CustomTactics: []string{
			fmt.Sprintf("intro %s\nhave hcex := %s\nomega\n", pat, app),
			fmt.Sprintf("intro %s\nhave hcex := %s\ngrind\n", pat, app),
		},
	}
}

// ---------------------------------------------------------------------------
// 3. Universal claim with inner bounded positive linear Diophantine `∃`
//    e.g. `∀ (n : Nat), n ≥ 7 → ∃ (x y : Nat), 3 * x + 5 * y = n`
// ---------------------------------------------------------------------------

// extractPositiveLinearNat extracts `expr == c_0 + ∑ c_i * x_i` over Nat where
// every existential var x_i has strictly positive integer coefficient c_i >= 1,
// c_0 >= 0, and no other variables appear in expr.
func extractPositiveLinearNat(node arithNode, exIdx map[string]int, coeffs []int64) (constOff int64, ok bool) {
	switch x := node.(type) {
	case intLit:
		if !x.val.IsInt64() || x.val.Sign() < 0 {
			return 0, false
		}
		return x.val.Int64(), true
	case varRef:
		idx, isEx := exIdx[x.name]
		if !isEx || x.isInt {
			return 0, false
		}
		coeffs[idx]++
		return 0, true
	case binArith:
		if x.signed {
			return 0, false
		}
		switch x.op {
		case tokPlus:
			c1, ok1 := extractPositiveLinearNat(x.left, exIdx, coeffs)
			if !ok1 {
				return 0, false
			}
			c2, ok2 := extractPositiveLinearNat(x.right, exIdx, coeffs)
			if !ok2 {
				return 0, false
			}
			return c1 + c2, true
		case tokStar:
			if lit, isLit := x.left.(intLit); isLit && lit.val.IsInt64() && lit.val.Sign() > 0 {
				subC := make([]int64, len(coeffs))
				subOff, subOK := extractPositiveLinearNat(x.right, exIdx, subC)
				if !subOK {
					return 0, false
				}
				k := lit.val.Int64()
				for i := range coeffs {
					coeffs[i] += k * subC[i]
				}
				return k * subOff, true
			}
			if lit, isLit := x.right.(intLit); isLit && lit.val.IsInt64() && lit.val.Sign() > 0 {
				subC := make([]int64, len(coeffs))
				subOff, subOK := extractPositiveLinearNat(x.left, exIdx, subC)
				if !subOK {
					return 0, false
				}
				k := lit.val.Int64()
				for i := range coeffs {
					coeffs[i] += k * subC[i]
				}
				return k * subOff, true
			}
		}
	}
	return 0, false
}

// canRepresentLinearNat decides with 100% exactness whether ∑ coeffs[i] * x_i == target
// has a solution in Nat^k (requires all coeffs[i] >= 1).
func canRepresentLinearNat(coeffs []int64, target int64) bool {
	if target < 0 {
		return false
	}
	if target == 0 {
		return true
	}
	var solve func(idx int, rem int64) bool
	solve = func(idx int, rem int64) bool {
		if rem == 0 {
			return true
		}
		if idx == len(coeffs) {
			return false
		}
		c := coeffs[idx]
		if idx == len(coeffs)-1 {
			return rem%c == 0
		}
		for take := int64(0); take*c <= rem; take++ {
			if solve(idx+1, rem-take*c) {
				return true
			}
		}
		return false
	}
	return solve(0, target)
}

func huntInnerLinearDiophantineCounterexample(stmt string) CounterexampleResult {
	toks, err := lexCex(stmt)
	if err != nil {
		return CounterexampleResult{Supported: false}
	}
	p := &cexParser{toks: toks, vars: make(map[string]bool), varTypes: make(map[string]bool)}
	outerVars, err := p.parseQuantifiersOfType("Nat")
	if err != nil || len(outerVars) == 0 || len(outerVars) > 3 {
		return CounterexampleResult{Supported: false}
	}
	for _, v := range outerVars {
		p.vars[v] = true
		p.varTypes[v] = false
	}

	// Parse zero or more guard implications `H_1 → ... → H_m →` stopping at `∃`.
	var hyps []propNode
	for p.peek().kind != tokExists {
		save := p.pos
		h, herr := p.parseOr()
		if herr != nil || p.peek().kind != tokArrow {
			p.pos = save
			return CounterexampleResult{Supported: false}
		}
		p.next() // →
		hyps = append(hyps, h)
	}

	// Parse inner `∃ (x1 ... xk : Nat), E_lhs = E_rhs`.
	exVars, err := p.parseQuantifiersOfTypeExists("Nat")
	if err != nil || len(exVars) == 0 || len(exVars) > 4 {
		return CounterexampleResult{Supported: false}
	}
	exIdx := make(map[string]int, len(exVars))
	for i, v := range exVars {
		if p.vars[v] {
			return CounterexampleResult{Supported: false}
		}
		p.vars[v] = true
		p.varTypes[v] = false
		exIdx[v] = i
	}

	eqProp, err := p.parsePrimaryProp()
	if err != nil || p.peek().kind != tokEOF {
		return CounterexampleResult{Supported: false}
	}
	cmp, ok := eqProp.(cmpProp)
	if !ok || cmp.op != tokEq {
		return CounterexampleResult{Supported: false}
	}

	// Identify which side is the positive linear combination in exVars and which side is outer-only.
	tryMatch := func(linSide, rhsSide arithNode) (coeffs []int64, constOff int64, target arithNode, matched bool) {
		rhsVars := make(map[string]bool)
		cexCollectArithVars(rhsSide, rhsVars)
		for v := range rhsVars {
			if _, isEx := exIdx[v]; isEx {
				return nil, 0, nil, false
			}
		}
		c := make([]int64, len(exVars))
		off, ok := extractPositiveLinearNat(linSide, exIdx, c)
		if !ok {
			return nil, 0, nil, false
		}
		for _, ci := range c {
			if ci <= 0 {
				return nil, 0, nil, false
			}
		}
		return c, off, rhsSide, true
	}

	coeffs, constOff, targetExpr, matched := tryMatch(cmp.left, cmp.right)
	if !matched {
		coeffs, constOff, targetExpr, matched = tryMatch(cmp.right, cmp.left)
	}
	if !matched {
		return CounterexampleResult{Supported: false}
	}

	// Build outer variable candidate values including any threshold literals from hypotheses.
	lits := make(map[int64]bool)
	for _, h := range hyps {
		collectIntLiteralsProp(h, lits)
	}
	var candVals []uint64
	seenVal := make(map[uint64]bool)
	addVal := func(v uint64) {
		if !seenVal[v] {
			seenVal[v] = true
			candVals = append(candVals, v)
		}
	}
	maxBase := uint64(128)
	if len(outerVars) == 2 {
		maxBase = 24
	} else if len(outerVars) == 3 {
		maxBase = 10
	}
	for v := uint64(0); v <= maxBase; v++ {
		addVal(v)
	}
	for l := range lits {
		if l >= 0 && l <= 5000 {
			for d := int64(0); d <= 64; d++ {
				addVal(uint64(l + d))
			}
		}
	}

	env := make(map[string]*big.Int, len(outerVars))
	cur := make([]uint64, len(outerVars))
	for _, v := range outerVars {
		env[v] = new(big.Int)
	}

	found := false
	var search func(idx int)
	search = func(idx int) {
		if found {
			return
		}
		if idx == len(outerVars) {
			for i, name := range outerVars {
				env[name].SetUint64(cur[i])
			}
			for _, h := range hyps {
				okH, herr := h.eval(env)
				if herr != nil || !okH {
					return
				}
			}
			tv, terr := targetExpr.eval(env)
			if terr != nil || !tv.IsInt64() {
				return
			}
			tVal := tv.Int64() - constOff
			if tVal > 100000 {
				return
			}
			if !canRepresentLinearNat(coeffs, tVal) {
				found = true
			}
			return
		}
		for _, v := range candVals {
			cur[idx] = v
			search(idx + 1)
			if found {
				return
			}
		}
	}
	search(0)

	if !found {
		return CounterexampleResult{Supported: true, Found: false}
	}

	assign := make(map[string]uint64, len(outerVars))
	parts := make([]string, len(outerVars))
	appArgs := make([]string, 0, len(outerVars)+len(hyps))
	for i, name := range outerVars {
		assign[name] = cur[i]
		parts[i] = fmt.Sprintf("%s=%d", name, cur[i])
		appArgs = append(appArgs, strconv.FormatUint(cur[i], 10))
	}
	for range hyps {
		appArgs = append(appArgs, "(by first | decide | omega)")
	}
	pat := "⟨" + strings.Join(exVars, ", ") + ", hxy⟩"
	tacOmega := fmt.Sprintf("intro h\nobtain %s := h %s\nomega\n", pat, strings.Join(appArgs, " "))
	tacGrind := fmt.Sprintf("intro h\nobtain %s := h %s\ngrind\n", pat, strings.Join(appArgs, " "))
	return CounterexampleResult{
		Supported:     true,
		Found:         true,
		Assignments:   assign,
		Order:         outerVars,
		Summary:       strings.Join(parts, ", "),
		CustomTactics: []string{tacOmega, tacGrind},
	}
}

func (p *cexParser) parseQuantifiersOfTypeExists(wantType string) ([]string, error) {
	if p.peek().kind != tokExists {
		return nil, errCexUnsupported
	}
	vars, err := p.parseMixedQuantifiers(tokExists)
	if err != nil || len(vars) == 0 {
		return nil, errCexUnsupported
	}
	out := make([]string, len(vars))
	wantInt := wantType == "Int"
	for i, v := range vars {
		if v.isInt != wantInt {
			return nil, errCexUnsupported
		}
		out[i] = v.name
	}
	return out, nil
}

// ---------------------------------------------------------------------------
// 4. General Higher-Order & Constructive Game-Semantics Falsifier
//    Handles: `(∃ ...) → (∀ ...)`, `Prop`, `Nat → Prop`, `Int → Prop`,
//             `Nat → Nat`, `Nat → Int`, `(Nat → Nat) → Nat`
// ---------------------------------------------------------------------------

type hoTypeKind int

const (
	hoTyNat hoTypeKind = iota
	hoTyInt
	hoTyBool
	hoTyProp
	hoTyNatToProp
	hoTyIntToProp
	hoTyNatToNatToProp
	hoTyNatToNat
	hoTyNatToInt
	hoTyIntToInt
	hoTyBoolToBool
	hoTyNatToBool
	hoTyFnNatToNat // (Nat → Nat) → Nat
)

type hoBinder struct {
	name string
	typ  hoTypeKind
}

type hoTerm interface {
	evalTerm(env map[string]hoVal) (int64, error)
	isIntTerm() bool
}

type hoProp interface {
	evalProp(env map[string]hoVal, cfg *hoEvalCfg) (bool, error)
}

type hoVal struct {
	kind        hoTypeKind
	numVal      int64
	boolVal     bool
	propVal     bool
	predFn      func(int64) bool
	binPredFn   func(int64, int64) bool
	skolemFn    func(int64) int64
	skolemLean  func(xVar string) string
	numFn       func(int64) int64
	boolFn      func(bool) bool
	natToBoolFn func(int64) bool
	hoFn        func(func(int64) int64) int64
	leanExpr    string
	label       string
}

type hoEvalCfg struct {
	natOuter  []int64
	natInner  []int64
	intVals   []int64
	evalSteps int
	maxSteps  int
}

type hoIntLit struct {
	val   int64
	isInt bool
}

func (l hoIntLit) evalTerm(_ map[string]hoVal) (int64, error) { return l.val, nil }
func (l hoIntLit) isIntTerm() bool                            { return l.isInt }

type hoBoolLit struct {
	val bool
}

func (b hoBoolLit) evalTerm(_ map[string]hoVal) (int64, error) {
	if b.val {
		return 1, nil
	}
	return 0, nil
}
func (b hoBoolLit) isIntTerm() bool { return false }

type hoVarTerm struct {
	name  string
	isInt bool
}

func (v hoVarTerm) evalTerm(env map[string]hoVal) (int64, error) {
	val, ok := env[v.name]
	if !ok {
		return 0, errCexUnsupported
	}
	return val.numVal, nil
}
func (v hoVarTerm) isIntTerm() bool { return v.isInt }

type hoNegTerm struct{ sub hoTerm }

func (n hoNegTerm) evalTerm(env map[string]hoVal) (int64, error) {
	v, err := n.sub.evalTerm(env)
	return -v, err
}
func (n hoNegTerm) isIntTerm() bool { return true }

type hoBinTerm struct {
	op          cexTokKind
	left, right hoTerm
	isInt       bool
}

func (b hoBinTerm) isIntTerm() bool { return b.isInt }

func (b hoBinTerm) evalTerm(env map[string]hoVal) (int64, error) {
	lv, err := b.left.evalTerm(env)
	if err != nil {
		return 0, err
	}
	rv, err := b.right.evalTerm(env)
	if err != nil {
		return 0, err
	}
	switch b.op {
	case tokPlus:
		return lv + rv, nil
	case tokMinus:
		if b.isInt {
			return lv - rv, nil
		}
		if lv <= rv {
			return 0, nil
		}
		return lv - rv, nil
	case tokStar:
		return lv * rv, nil
	case tokSlash:
		if rv == 0 {
			return 0, nil
		}
		if b.isInt {
			q := lv / rv
			r := lv % rv
			if r < 0 {
				if rv > 0 {
					q--
				} else {
					q++
				}
			}
			return q, nil
		}
		return lv / rv, nil
	case tokPercent:
		if rv == 0 {
			return lv, nil
		}
		if b.isInt {
			r := lv % rv
			if r < 0 {
				absR := rv
				if absR < 0 {
					absR = -absR
				}
				r += absR
			}
			return r, nil
		}
		return lv % rv, nil
	case tokCaret:
		if rv < 0 || rv > 20 {
			return 0, errCexOverflow
		}
		res := int64(1)
		for i := int64(0); i < rv; i++ {
			res *= lv
		}
		return res, nil
	default:
		return 0, errCexUnsupported
	}
}

type hoFnAppTerm struct {
	fnName string
	arg    hoTerm
	retInt bool
}

func (f hoFnAppTerm) isIntTerm() bool { return f.retInt }

func (f hoFnAppTerm) evalTerm(env map[string]hoVal) (int64, error) {
	fnVal, ok := env[f.fnName]
	if !ok {
		return 0, errCexUnsupported
	}
	av, err := f.arg.evalTerm(env)
	if err != nil {
		return 0, err
	}
	if fnVal.numFn != nil {
		return fnVal.numFn(av), nil
	}
	if fnVal.boolFn != nil {
		if fnVal.boolFn(av != 0) {
			return 1, nil
		}
		return 0, nil
	}
	if fnVal.natToBoolFn != nil {
		if fnVal.natToBoolFn(av) {
			return 1, nil
		}
		return 0, nil
	}
	return 0, errCexUnsupported
}

type hoHoFnAppTerm struct {
	hoFnName string
	fnArg    string
}

func (f hoHoFnAppTerm) isIntTerm() bool { return false }

func (f hoHoFnAppTerm) evalTerm(env map[string]hoVal) (int64, error) {
	hoValObj, ok1 := env[f.hoFnName]
	argObj, ok2 := env[f.fnArg]
	if !ok1 || !ok2 || hoValObj.hoFn == nil || argObj.numFn == nil {
		return 0, errCexUnsupported
	}
	return hoValObj.hoFn(argObj.numFn), nil
}

type hoConstProp struct{ val bool }

func (c hoConstProp) evalProp(_ map[string]hoVal, _ *hoEvalCfg) (bool, error) { return c.val, nil }

type hoPropVar struct{ name string }

func (v hoPropVar) evalProp(env map[string]hoVal, _ *hoEvalCfg) (bool, error) {
	val, ok := env[v.name]
	if !ok || val.kind != hoTyProp {
		return false, errCexUnsupported
	}
	return val.propVal, nil
}

type hoPredAppProp struct {
	predName string
	arg      hoTerm
}

func (p hoPredAppProp) evalProp(env map[string]hoVal, _ *hoEvalCfg) (bool, error) {
	pv, ok := env[p.predName]
	if !ok || pv.predFn == nil {
		return false, errCexUnsupported
	}
	av, err := p.arg.evalTerm(env)
	if err != nil {
		return false, err
	}
	return pv.predFn(av), nil
}

type hoPred2AppProp struct {
	predName string
	arg1     hoTerm
	arg2     hoTerm
}

func (p hoPred2AppProp) evalProp(env map[string]hoVal, _ *hoEvalCfg) (bool, error) {
	pv, ok := env[p.predName]
	if !ok || pv.binPredFn == nil {
		return false, errCexUnsupported
	}
	v1, err := p.arg1.evalTerm(env)
	if err != nil {
		return false, err
	}
	v2, err := p.arg2.evalTerm(env)
	if err != nil {
		return false, err
	}
	return pv.binPredFn(v1, v2), nil
}

type hoCmpProp struct {
	op          cexTokKind
	left, right hoTerm
}

func (c hoCmpProp) evalProp(env map[string]hoVal, _ *hoEvalCfg) (bool, error) {
	lv, err := c.left.evalTerm(env)
	if err != nil {
		return false, err
	}
	rv, err := c.right.evalTerm(env)
	if err != nil {
		return false, err
	}
	switch c.op {
	case tokEq:
		return lv == rv, nil
	case tokNeq:
		return lv != rv, nil
	case tokLt:
		return lv < rv, nil
	case tokLe:
		return lv <= rv, nil
	case tokGt:
		return lv > rv, nil
	case tokGe:
		return lv >= rv, nil
	case tokDvd:
		if lv == 0 {
			return rv == 0, nil
		}
		return rv%lv == 0, nil
	default:
		return false, errCexUnsupported
	}
}

type hoNotProp struct{ sub hoProp }

func (n hoNotProp) evalProp(env map[string]hoVal, cfg *hoEvalCfg) (bool, error) {
	v, err := n.sub.evalProp(env, cfg)
	return !v, err
}

type hoBinPropNode struct {
	op          cexTokKind
	left, right hoProp
}

func (b hoBinPropNode) evalProp(env map[string]hoVal, cfg *hoEvalCfg) (bool, error) {
	lv, err := b.left.evalProp(env, cfg)
	if err != nil {
		return false, err
	}
	switch b.op {
	case tokAnd:
		if !lv {
			return false, nil
		}
		return b.right.evalProp(env, cfg)
	case tokOr:
		if lv {
			return true, nil
		}
		return b.right.evalProp(env, cfg)
	case tokArrow:
		if !lv {
			return true, nil
		}
		return b.right.evalProp(env, cfg)
	case tokIff:
		rv, err := b.right.evalProp(env, cfg)
		if err != nil {
			return false, err
		}
		return lv == rv, nil
	default:
		return false, errCexUnsupported
	}
}

type hoQuantProp struct {
	isExists bool
	binders  []hoBinder
	body     hoProp
}

func hoCatalogFor(typ hoTypeKind, innerForall bool, cfg *hoEvalCfg) []hoVal {
	switch typ {
	case hoTyNat:
		dom := cfg.natOuter
		if innerForall {
			dom = cfg.natInner
		}
		out := make([]hoVal, len(dom))
		for i, n := range dom {
			s := strconv.FormatInt(n, 10)
			out[i] = hoVal{kind: hoTyNat, numVal: n, leanExpr: s, label: s}
		}
		return out
	case hoTyInt:
		out := make([]hoVal, len(cfg.intVals))
		for i, z := range cfg.intVals {
			out[i] = hoVal{kind: hoTyInt, numVal: z, leanExpr: fmt.Sprintf("(%d : Int)", z), label: strconv.FormatInt(z, 10)}
		}
		return out
	case hoTyProp:
		return []hoVal{
			{kind: hoTyProp, propVal: true, leanExpr: "True", label: "True"},
			{kind: hoTyProp, propVal: false, leanExpr: "False", label: "False"},
		}
	case hoTyNatToProp:
		return []hoVal{
			{kind: hoTyNatToProp, predFn: func(n int64) bool { return n == 0 }, leanExpr: "(fun n => n = 0)", label: "fun n => n = 0"},
			{kind: hoTyNatToProp, predFn: func(n int64) bool { return n != 0 }, leanExpr: "(fun n => n ≠ 0)", label: "fun n => n ≠ 0"},
			{kind: hoTyNatToProp, predFn: func(n int64) bool { return n%2 == 0 }, leanExpr: "(fun n => n % 2 = 0)", label: "fun n => n % 2 = 0"},
			{kind: hoTyNatToProp, predFn: func(n int64) bool { return n%2 == 1 }, leanExpr: "(fun n => n % 2 = 1)", label: "fun n => n % 2 = 1"},
			{kind: hoTyNatToProp, predFn: func(n int64) bool { return n <= 1 }, leanExpr: "(fun n => n ≤ 1)", label: "fun n => n ≤ 1"},
			{kind: hoTyNatToProp, predFn: func(_ int64) bool { return true }, leanExpr: "(fun _ => True)", label: "fun _ => True"},
			{kind: hoTyNatToProp, predFn: func(_ int64) bool { return false }, leanExpr: "(fun _ => False)", label: "fun _ => False"},
		}
	case hoTyIntToProp:
		return []hoVal{
			{kind: hoTyIntToProp, predFn: func(z int64) bool { return z == 0 }, leanExpr: "(fun z => z = 0)", label: "fun z => z = 0"},
			{kind: hoTyIntToProp, predFn: func(z int64) bool { return z >= 0 }, leanExpr: "(fun z => z ≥ 0)", label: "fun z => z ≥ 0"},
			{kind: hoTyIntToProp, predFn: func(_ int64) bool { return true }, leanExpr: "(fun _ => True)", label: "fun _ => True"},
			{kind: hoTyIntToProp, predFn: func(_ int64) bool { return false }, leanExpr: "(fun _ => False)", label: "fun _ => False"},
		}
	case hoTyBool:
		return []hoVal{
			{kind: hoTyBool, numVal: 0, boolVal: false, leanExpr: "false", label: "false"},
			{kind: hoTyBool, numVal: 1, boolVal: true, leanExpr: "true", label: "true"},
		}
	case hoTyBoolToBool:
		return []hoVal{
			{kind: hoTyBoolToBool, boolFn: func(_ bool) bool { return false }, leanExpr: "(fun _ => false)", label: "fun _ => false"},
			{kind: hoTyBoolToBool, boolFn: func(_ bool) bool { return true }, leanExpr: "(fun _ => true)", label: "fun _ => true"},
			{kind: hoTyBoolToBool, boolFn: func(b bool) bool { return b }, leanExpr: "(fun b => b)", label: "fun b => b"},
			{kind: hoTyBoolToBool, boolFn: func(b bool) bool { return !b }, leanExpr: "(fun b => !b)", label: "fun b => !b"},
		}
	case hoTyNatToBool:
		return []hoVal{
			{kind: hoTyNatToBool, natToBoolFn: func(_ int64) bool { return false }, leanExpr: "(fun _ => false)", label: "fun _ => false"},
			{kind: hoTyNatToBool, natToBoolFn: func(_ int64) bool { return true }, leanExpr: "(fun _ => true)", label: "fun _ => true"},
			{kind: hoTyNatToBool, natToBoolFn: func(n int64) bool { return n%2 == 0 }, leanExpr: "(fun n => n % 2 == 0)", label: "fun n => n % 2 == 0"},
			{kind: hoTyNatToBool, natToBoolFn: func(n int64) bool { return n%2 == 1 }, leanExpr: "(fun n => n % 2 == 1)", label: "fun n => n % 2 == 1"},
			{kind: hoTyNatToBool, natToBoolFn: func(n int64) bool { return n == 0 }, leanExpr: "(fun n => n == 0)", label: "fun n => n == 0"},
			{kind: hoTyNatToBool, natToBoolFn: func(n int64) bool { return n <= 1 }, leanExpr: "(fun n => n <= 1)", label: "fun n => n <= 1"},
		}
	case hoTyNatToNatToProp:
		return []hoVal{
			{kind: hoTyNatToNatToProp, binPredFn: func(x, y int64) bool { return y == 2*x+1 }, skolemFn: func(x int64) int64 { return 2*x + 1 }, skolemLean: func(x string) string { return fmt.Sprintf("(2 * %s + 1)", x) }, leanExpr: "(fun x y => y = 2 * x + 1)", label: "fun x y => y = 2*x+1"},
			{kind: hoTyNatToNatToProp, binPredFn: func(x, y int64) bool { return y == 2*x }, skolemFn: func(x int64) int64 { return 2 * x }, skolemLean: func(x string) string { return fmt.Sprintf("(2 * %s)", x) }, leanExpr: "(fun x y => y = 2 * x)", label: "fun x y => y = 2*x"},
			{kind: hoTyNatToNatToProp, binPredFn: func(x, y int64) bool { return y == x+1 }, skolemFn: func(x int64) int64 { return x + 1 }, skolemLean: func(x string) string { return fmt.Sprintf("(%s + 1)", x) }, leanExpr: "(fun x y => y = x + 1)", label: "fun x y => y = x+1"},
			{kind: hoTyNatToNatToProp, binPredFn: func(x, y int64) bool { return x < y }, skolemFn: func(x int64) int64 { return x + 1 }, skolemLean: func(x string) string { return fmt.Sprintf("(%s + 1)", x) }, leanExpr: "(fun x y => x < y)", label: "fun x y => x < y"},
			{kind: hoTyNatToNatToProp, binPredFn: func(x, y int64) bool { return x <= y }, skolemFn: func(x int64) int64 { return x }, skolemLean: func(x string) string { return x }, leanExpr: "(fun x y => x ≤ y)", label: "fun x y => x ≤ y"},
			{kind: hoTyNatToNatToProp, binPredFn: func(x, y int64) bool { return x == y }, skolemFn: func(x int64) int64 { return x }, skolemLean: func(x string) string { return x }, leanExpr: "(fun x y => x = y)", label: "fun x y => x = y"},
			{kind: hoTyNatToNatToProp, binPredFn: func(x, y int64) bool { return y == x*x }, skolemFn: func(x int64) int64 { return x * x }, skolemLean: func(x string) string { return fmt.Sprintf("(%s * %s)", x, x) }, leanExpr: "(fun x y => y = x * x)", label: "fun x y => y = x*x"},
			{kind: hoTyNatToNatToProp, binPredFn: func(_, _ int64) bool { return true }, skolemFn: func(_ int64) int64 { return 0 }, skolemLean: func(_ string) string { return "0" }, leanExpr: "(fun _ _ => True)", label: "fun _ _ => True"},
			{kind: hoTyNatToNatToProp, binPredFn: func(_, _ int64) bool { return false }, leanExpr: "(fun _ _ => False)", label: "fun _ _ => False"},
		}
	case hoTyNatToNat:
		base := []hoVal{
			{kind: hoTyNatToNat, numFn: func(_ int64) int64 { return 0 }, leanExpr: "(fun _ => 0)", label: "fun _ => 0"},
			{kind: hoTyNatToNat, numFn: func(_ int64) int64 { return 1 }, leanExpr: "(fun _ => 1)", label: "fun _ => 1"},
			{kind: hoTyNatToNat, numFn: func(n int64) int64 { return n }, leanExpr: "(fun n => n)", label: "fun n => n"},
			{kind: hoTyNatToNat, numFn: func(n int64) int64 { return n + 1 }, leanExpr: "(fun n => n + 1)", label: "fun n => n + 1"},
			{kind: hoTyNatToNat, numFn: func(n int64) int64 { return 2 * n }, leanExpr: "(fun n => 2 * n)", label: "fun n => 2 * n"},
			{kind: hoTyNatToNat, numFn: func(n int64) int64 { return n % 2 }, leanExpr: "(fun n => n % 2)", label: "fun n => n % 2"},
		}
		if !innerForall {
			base = append(base,
				hoVal{
					kind: hoTyNatToNat,
					numFn: func(n int64) int64 {
						if n == 0 {
							return 1
						}
						return 0
					},
					leanExpr: "(fun n => if n = 0 then 1 else 0)",
					label:    "swap01",
				},
				hoVal{kind: hoTyNatToNat, numFn: func(n int64) int64 { return (n + 1) % 2 }, leanExpr: "(fun n => (n + 1) % 2)", label: "fun n => (n+1)%2"},
				hoVal{kind: hoTyNatToNat, numFn: func(n int64) int64 { return (n + 1) % 3 }, leanExpr: "(fun n => (n + 1) % 3)", label: "fun n => (n+1)%3"},
				hoVal{
					kind: hoTyNatToNat,
					numFn: func(n int64) int64 {
						if n == 0 {
							return 0
						}
						return n - 1
					},
					leanExpr: "(fun n => if n = 0 then 0 else n - 1)",
					label:    "pred",
				},
				hoVal{kind: hoTyNatToNat, numFn: func(n int64) int64 { return n * n }, leanExpr: "(fun n => n * n)", label: "fun n => n*n"},
			)
		}
		if innerForall {
			// Include point-mass indicator functions δ_k and 1-δ_k over {0, 1, 2} so finite-model
			// evaluation of inner `∀ g : Nat → Nat` guards is exact for all catalog functionals!
			for _, k := range []int64{0, 1, 2} {
				kk := k
				base = append(base,
					hoVal{
						kind: hoTyNatToNat,
						numFn: func(n int64) int64 {
							if n == kk {
								return 1
							}
							return 0
						},
						leanExpr: fmt.Sprintf("(fun n => if n = %d then 1 else 0)", kk),
						label:    fmt.Sprintf("δ_%d", kk),
					},
					hoVal{
						kind: hoTyNatToNat,
						numFn: func(n int64) int64 {
							if n == kk {
								return 0
							}
							return 1
						},
						leanExpr: fmt.Sprintf("(fun n => if n = %d then 0 else 1)", kk),
						label:    fmt.Sprintf("1-δ_%d", kk),
					},
				)
			}
		}
		return base
	case hoTyNatToInt:
		return []hoVal{
			{kind: hoTyNatToInt, numFn: func(_ int64) int64 { return 0 }, leanExpr: "(fun _ => (0 : Int))", label: "fun _ => 0"},
			{kind: hoTyNatToInt, numFn: func(_ int64) int64 { return 1 }, leanExpr: "(fun _ => (1 : Int))", label: "fun _ => 1"},
			{kind: hoTyNatToInt, numFn: func(_ int64) int64 { return -1 }, leanExpr: "(fun _ => (-1 : Int))", label: "fun _ => -1"},
			{kind: hoTyNatToInt, numFn: func(n int64) int64 { return n }, leanExpr: "(fun n => Int.ofNat n)", label: "fun n => Int.ofNat n"},
			{kind: hoTyNatToInt, numFn: func(n int64) int64 { return -n }, leanExpr: "(fun n => -Int.ofNat n)", label: "fun n => -Int.ofNat n"},
			{kind: hoTyNatToInt, numFn: func(n int64) int64 { return n % 2 }, leanExpr: "(fun n => Int.ofNat (n % 2))", label: "fun n => n % 2"},
			{kind: hoTyNatToInt, numFn: func(n int64) int64 { return 2*n - 1 }, leanExpr: "(fun n => 2 * Int.ofNat n - 1)", label: "fun n => 2*n - 1"},
			{kind: hoTyNatToInt, numFn: func(n int64) int64 { return 1 - 2*n }, leanExpr: "(fun n => 1 - 2 * Int.ofNat n)", label: "fun n => 1 - 2*n"},
			{kind: hoTyNatToInt, numFn: func(n int64) int64 { return n*n - 2 }, leanExpr: "(fun n => Int.ofNat n * Int.ofNat n - 2)", label: "fun n => n^2 - 2"},
		}
	case hoTyIntToInt:
		return []hoVal{
			{kind: hoTyIntToInt, numFn: func(_ int64) int64 { return 0 }, leanExpr: "(fun _ => (0 : Int))", label: "fun _ => 0"},
			{kind: hoTyIntToInt, numFn: func(_ int64) int64 { return 1 }, leanExpr: "(fun _ => (1 : Int))", label: "fun _ => 1"},
			{kind: hoTyIntToInt, numFn: func(z int64) int64 { return z }, leanExpr: "(fun z => z)", label: "fun z => z"},
			{kind: hoTyIntToInt, numFn: func(z int64) int64 { return -z }, leanExpr: "(fun z => -z)", label: "fun z => -z"},
			{kind: hoTyIntToInt, numFn: func(z int64) int64 { return z + 1 }, leanExpr: "(fun z => z + 1)", label: "fun z => z + 1"},
		}
	case hoTyFnNatToNat:
		return []hoVal{
			{kind: hoTyFnNatToNat, hoFn: func(g func(int64) int64) int64 { return g(0) }, leanExpr: "(fun g => g 0)", label: "fun g => g 0"},
			{kind: hoTyFnNatToNat, hoFn: func(g func(int64) int64) int64 { return g(1) }, leanExpr: "(fun g => g 1)", label: "fun g => g 1"},
			{kind: hoTyFnNatToNat, hoFn: func(g func(int64) int64) int64 { return g(2) }, leanExpr: "(fun g => g 2)", label: "fun g => g 2"},
			{kind: hoTyFnNatToNat, hoFn: func(g func(int64) int64) int64 { return g(0) + g(1) }, leanExpr: "(fun g => g 0 + g 1)", label: "fun g => g 0 + g 1"},
			{kind: hoTyFnNatToNat, hoFn: func(g func(int64) int64) int64 { return g(g(0)) }, leanExpr: "(fun g => g (g 0))", label: "fun g => g (g 0)"},
			{kind: hoTyFnNatToNat, hoFn: func(_ func(int64) int64) int64 { return 0 }, leanExpr: "(fun _ => 0)", label: "fun _ => 0"},
			{kind: hoTyFnNatToNat, hoFn: func(_ func(int64) int64) int64 { return 1 }, leanExpr: "(fun _ => 1)", label: "fun _ => 1"},
		}
	default:
		return nil
	}
}

func (q hoQuantProp) evalProp(env map[string]hoVal, cfg *hoEvalCfg) (bool, error) {
	// Exact infinite-domain Skolem check for `∀ x : Nat, ∃ y : Nat, R x y` when R exposes skolemFn.
	if !q.isExists && len(q.binders) == 1 && q.binders[0].typ == hoTyNat {
		if innerEx, okEx := q.body.(hoQuantProp); okEx && innerEx.isExists && len(innerEx.binders) == 1 && innerEx.binders[0].typ == hoTyNat {
			if p2, okP2 := innerEx.body.(hoPred2AppProp); okP2 {
				if rv, okR := env[p2.predName]; okR && rv.skolemFn != nil {
					if a1, ok1 := p2.arg1.(hoVarTerm); ok1 && a1.name == q.binders[0].name {
						if a2, ok2 := p2.arg2.(hoVarTerm); ok2 && a2.name == innerEx.binders[0].name {
							return true, nil
						}
					}
				}
			}
		}
	}
	return q.evalRec(0, env, cfg, nil)
}

func (q hoQuantProp) evalRec(idx int, env map[string]hoVal, cfg *hoEvalCfg, witnessOut *[]hoVal) (bool, error) {
	if cfg != nil && cfg.maxSteps > 0 {
		cfg.evalSteps++
		if cfg.evalSteps > cfg.maxSteps {
			return false, errCexOverflow
		}
	}
	if idx == len(q.binders) {
		return q.body.evalProp(env, cfg)
	}
	b := q.binders[idx]
	cands := hoCatalogFor(b.typ, !q.isExists, cfg)
	if len(cands) == 0 {
		return false, errCexUnsupported
	}
	prev, hadPrev := env[b.name]
	defer func() {
		if hadPrev {
			env[b.name] = prev
		} else {
			delete(env, b.name)
		}
	}()

	for _, c := range cands {
		env[b.name] = c
		if witnessOut != nil {
			(*witnessOut)[idx] = c
		}
		res, err := q.evalRec(idx+1, env, cfg, witnessOut)
		if err != nil {
			return false, err
		}
		if q.isExists && res {
			return true, nil
		}
		if !q.isExists && !res {
			return false, nil
		}
	}
	if q.isExists {
		return false, nil
	}
	return true, nil
}

// findQuantWitness searches for concrete values matching wantResult (true for ∃, false for ∀).
func (q hoQuantProp) findQuantWitness(env map[string]hoVal, cfg *hoEvalCfg, wantResult bool) ([]hoVal, bool) {
	chosen := make([]hoVal, len(q.binders))
	var found []hoVal
	var dfs func(idx int)
	dfs = func(idx int) {
		if found != nil {
			return
		}
		if idx == len(q.binders) {
			res, err := q.body.evalProp(env, cfg)
			if err == nil && res == wantResult {
				found = append([]hoVal(nil), chosen...)
			}
			return
		}
		b := q.binders[idx]
		// For witnesses we emit into Lean, prefer clean outer catalog functions first.
		cands := hoCatalogFor(b.typ, false, cfg)
		prev, hadPrev := env[b.name]
		defer func() {
			if hadPrev {
				env[b.name] = prev
			} else {
				delete(env, b.name)
			}
		}()
		for _, c := range cands {
			env[b.name] = c
			chosen[idx] = c
			dfs(idx + 1)
			if found != nil {
				return
			}
		}
	}
	dfs(0)
	return found, found != nil
}

// ---------------------------------------------------------------------------
// Higher-Order Parser
// ---------------------------------------------------------------------------

type hoParser struct {
	toks  []cexTok
	pos   int
	types map[string]hoTypeKind
	lits  map[int64]bool
}

func (p *hoParser) peek() cexTok {
	if p.pos >= len(p.toks) {
		return cexTok{tokEOF, ""}
	}
	return p.toks[p.pos]
}

func (p *hoParser) next() cexTok {
	t := p.peek()
	if p.pos < len(p.toks) {
		p.pos++
	}
	return t
}

func (p *hoParser) parseType() (hoTypeKind, error) {
	lhs, err := p.parseAtomicType()
	if err != nil {
		return 0, err
	}
	if p.peek().kind == tokArrow {
		p.next()
		rhs, err := p.parseType()
		if err != nil {
			return 0, err
		}
		switch {
		case lhs == hoTyNat && rhs == hoTyProp:
			return hoTyNatToProp, nil
		case lhs == hoTyInt && rhs == hoTyProp:
			return hoTyIntToProp, nil
		case lhs == hoTyNat && rhs == hoTyNatToProp:
			return hoTyNatToNatToProp, nil
		case lhs == hoTyNat && rhs == hoTyNat:
			return hoTyNatToNat, nil
		case lhs == hoTyNat && rhs == hoTyInt:
			return hoTyNatToInt, nil
		case lhs == hoTyInt && rhs == hoTyInt:
			return hoTyIntToInt, nil
		case lhs == hoTyBool && rhs == hoTyBool:
			return hoTyBoolToBool, nil
		case lhs == hoTyNat && rhs == hoTyBool:
			return hoTyNatToBool, nil
		case lhs == hoTyNatToNat && rhs == hoTyNat:
			return hoTyFnNatToNat, nil
		default:
			return 0, errCexUnsupported
		}
	}
	return lhs, nil
}

func (p *hoParser) parseAtomicType() (hoTypeKind, error) {
	t := p.peek()
	if t.kind == tokLParen {
		p.next()
		inner, err := p.parseType()
		if err != nil || p.peek().kind != tokRParen {
			return 0, errCexUnsupported
		}
		p.next()
		return inner, nil
	}
	if t.kind != tokIdent {
		return 0, errCexUnsupported
	}
	p.next()
	switch t.text {
	case "Nat":
		return hoTyNat, nil
	case "Int":
		return hoTyInt, nil
	case "Bool":
		return hoTyBool, nil
	case "Prop":
		return hoTyProp, nil
	default:
		return 0, errCexUnsupported
	}
}

func (p *hoParser) parseBinders() ([]hoBinder, error) {
	var binders []hoBinder
	if p.peek().kind == tokLParen {
		for p.peek().kind == tokLParen {
			p.next()
			var names []string
			for p.peek().kind == tokIdent {
				names = append(names, p.next().text)
			}
			if len(names) == 0 || p.peek().kind != tokColon {
				return nil, errCexUnsupported
			}
			p.next()
			typ, err := p.parseType()
			if err != nil {
				return nil, err
			}
			if p.peek().kind != tokRParen {
				return nil, errCexUnsupported
			}
			p.next()
			for _, n := range names {
				binders = append(binders, hoBinder{name: n, typ: typ})
			}
		}
	} else {
		var names []string
		for p.peek().kind == tokIdent {
			names = append(names, p.next().text)
		}
		if len(names) == 0 || p.peek().kind != tokColon {
			return nil, errCexUnsupported
		}
		p.next()
		typ, err := p.parseType()
		if err != nil {
			return nil, err
		}
		for _, n := range names {
			binders = append(binders, hoBinder{name: n, typ: typ})
		}
	}
	if p.peek().kind != tokComma {
		return nil, errCexUnsupported
	}
	p.next() // ,
	return binders, nil
}

func (p *hoParser) parseProp() (hoProp, error) {
	return p.parseIff()
}

func (p *hoParser) parseIff() (hoProp, error) {
	left, err := p.parseImp()
	if err != nil {
		return nil, err
	}
	for p.peek().kind == tokIff {
		p.next()
		right, err := p.parseImp()
		if err != nil {
			return nil, err
		}
		left = hoBinPropNode{tokIff, left, right}
	}
	return left, nil
}

func (p *hoParser) parseImp() (hoProp, error) {
	if p.peek().kind == tokForall || p.peek().kind == tokExists {
		isEx := p.next().kind == tokExists
		binders, err := p.parseBinders()
		if err != nil {
			return nil, err
		}
		saved := make(map[string]hoTypeKind)
		existed := make(map[string]bool)
		for _, b := range binders {
			if prev, ok := p.types[b.name]; ok {
				saved[b.name] = prev
				existed[b.name] = true
			}
			p.types[b.name] = b.typ
		}
		body, err := p.parseIff()
		for _, b := range binders {
			if existed[b.name] {
				p.types[b.name] = saved[b.name]
			} else {
				delete(p.types, b.name)
			}
		}
		if err != nil {
			return nil, err
		}
		return hoQuantProp{isExists: isEx, binders: binders, body: body}, nil
	}

	left, err := p.parseOr()
	if err != nil {
		return nil, err
	}
	if p.peek().kind == tokArrow {
		p.next()
		right, err := p.parseImp()
		if err != nil {
			return nil, err
		}
		return hoBinPropNode{tokArrow, left, right}, nil
	}
	return left, nil
}

func (p *hoParser) parseOr() (hoProp, error) {
	left, err := p.parseAnd()
	if err != nil {
		return nil, err
	}
	for p.peek().kind == tokOr {
		p.next()
		right, err := p.parseAnd()
		if err != nil {
			return nil, err
		}
		left = hoBinPropNode{tokOr, left, right}
	}
	return left, nil
}

func (p *hoParser) parseAnd() (hoProp, error) {
	left, err := p.parseUnaryProp()
	if err != nil {
		return nil, err
	}
	for p.peek().kind == tokAnd {
		p.next()
		right, err := p.parseUnaryProp()
		if err != nil {
			return nil, err
		}
		left = hoBinPropNode{tokAnd, left, right}
	}
	return left, nil
}

func (p *hoParser) parseUnaryProp() (hoProp, error) {
	if p.peek().kind == tokNot {
		p.next()
		sub, err := p.parseUnaryProp()
		if err != nil {
			return nil, err
		}
		return hoNotProp{sub}, nil
	}
	return p.parsePrimaryProp()
}

func (p *hoParser) parsePrimaryProp() (hoProp, error) {
	if p.peek().kind == tokIdent {
		name := p.peek().text
		if name == "True" {
			p.next()
			return hoConstProp{true}, nil
		}
		if name == "False" {
			p.next()
			return hoConstProp{false}, nil
		}
		if typ, ok := p.types[name]; ok {
			switch typ {
			case hoTyProp:
				p.next()
				return hoPropVar{name: name}, nil
			case hoTyNatToProp, hoTyIntToProp:
				p.next()
				arg, err := p.parseTermAtom()
				if err != nil {
					return nil, err
				}
				return hoPredAppProp{predName: name, arg: arg}, nil
			case hoTyNatToNatToProp:
				p.next()
				arg1, err := p.parseTermAtom()
				if err != nil {
					return nil, err
				}
				arg2, err := p.parseTermAtom()
				if err != nil {
					return nil, err
				}
				return hoPred2AppProp{predName: name, arg1: arg1, arg2: arg2}, nil
			}
		}
	}

	if p.peek().kind == tokLParen {
		save := p.pos
		p.next()
		sub, err := p.parseIff()
		if err == nil && p.peek().kind == tokRParen {
			p.next()
			return sub, nil
		}
		p.pos = save
	}

	left, err := p.parseTermAdd()
	if err != nil {
		return nil, err
	}
	op := p.peek().kind
	switch op {
	case tokEq, tokNeq, tokLt, tokLe, tokGt, tokGe, tokDvd:
		p.next()
		right, err := p.parseTermAdd()
		if err != nil {
			return nil, err
		}
		return hoCmpProp{op: op, left: left, right: right}, nil
	default:
		return nil, errCexUnsupported
	}
}

func (p *hoParser) parseTermAdd() (hoTerm, error) {
	left, err := p.parseTermMul()
	if err != nil {
		return nil, err
	}
	for p.peek().kind == tokPlus || p.peek().kind == tokMinus {
		op := p.next().kind
		right, err := p.parseTermMul()
		if err != nil {
			return nil, err
		}
		left = hoBinTerm{op: op, left: left, right: right, isInt: left.isIntTerm() || right.isIntTerm()}
	}
	return left, nil
}

func (p *hoParser) parseTermMul() (hoTerm, error) {
	left, err := p.parseTermPow()
	if err != nil {
		return nil, err
	}
	for p.peek().kind == tokStar || p.peek().kind == tokSlash || p.peek().kind == tokPercent {
		op := p.next().kind
		right, err := p.parseTermPow()
		if err != nil {
			return nil, err
		}
		left = hoBinTerm{op: op, left: left, right: right, isInt: left.isIntTerm() || right.isIntTerm()}
	}
	return left, nil
}

func (p *hoParser) parseTermPow() (hoTerm, error) {
	base, err := p.parseTermAtom()
	if err != nil {
		return nil, err
	}
	if p.peek().kind == tokCaret {
		p.next()
		exp, err := p.parseTermPow()
		if err != nil {
			return nil, err
		}
		return hoBinTerm{op: tokCaret, left: base, right: exp, isInt: base.isIntTerm()}, nil
	}
	return base, nil
}

func (p *hoParser) parseTermAtom() (hoTerm, error) {
	t := p.peek()
	switch t.kind {
	case tokMinus:
		p.next()
		sub, err := p.parseTermAtom()
		if err != nil {
			return nil, err
		}
		return hoNegTerm{sub}, nil
	case tokInt:
		p.next()
		v, err := strconv.ParseInt(t.text, 10, 64)
		if err != nil {
			return nil, errCexUnsupported
		}
		p.lits[v] = true
		return hoIntLit{val: v, isInt: false}, nil
	case tokIdent:
		if t.text == "true" {
			p.next()
			return hoBoolLit{val: true}, nil
		}
		if t.text == "false" {
			p.next()
			return hoBoolLit{val: false}, nil
		}
		typ, ok := p.types[t.text]
		if !ok {
			return nil, errCexUnsupported
		}
		switch typ {
		case hoTyNat, hoTyBool:
			p.next()
			return hoVarTerm{name: t.text, isInt: false}, nil
		case hoTyInt:
			p.next()
			return hoVarTerm{name: t.text, isInt: true}, nil
		case hoTyNatToNat, hoTyNatToInt, hoTyIntToInt, hoTyBoolToBool, hoTyNatToBool:
			p.next()
			arg, err := p.parseTermAtom()
			if err != nil {
				return nil, err
			}
			return hoFnAppTerm{fnName: t.text, arg: arg, retInt: typ == hoTyNatToInt || typ == hoTyIntToInt}, nil
		case hoTyFnNatToNat:
			p.next()
			argTok := p.next()
			if argTok.kind != tokIdent || p.types[argTok.text] != hoTyNatToNat {
				return nil, errCexUnsupported
			}
			return hoHoFnAppTerm{hoFnName: t.text, fnArg: argTok.text}, nil
		default:
			return nil, errCexUnsupported
		}
	case tokLParen:
		p.next()
		sub, err := p.parseTermAdd()
		if err != nil {
			return nil, err
		}
		if p.peek().kind == tokColon {
			p.next()
			typ := p.next()
			if typ.kind != tokIdent || (typ.text != "Nat" && typ.text != "Int") {
				return nil, errCexUnsupported
			}
		}
		if p.peek().kind != tokRParen {
			return nil, errCexUnsupported
		}
		p.next()
		return sub, nil
	default:
		return nil, errCexUnsupported
	}
}

// ---------------------------------------------------------------------------
// Constructive Game-Semantics Lean 4 Falsifier
// ---------------------------------------------------------------------------

type hoSynth struct {
	cfg     *hoEvalCfg
	nextID  int
	witness []string
}

func (s *hoSynth) fresh(prefix string) string {
	s.nextID++
	return fmt.Sprintf("%s%d", prefix, s.nextID)
}

func (s *hoSynth) synthTrueTerm(node hoProp, env map[string]hoVal) (string, bool) {
	switch n := node.(type) {
	case hoConstProp:
		if n.val {
			return "trivial", true
		}
		return "", false
	case hoCmpProp, hoPredAppProp, hoPred2AppProp, hoPropVar:
		return "(by first | rfl | decide | omega | grind | simp_all)", true
	case hoNotProp:
		hn := s.fresh("_hn")
		lines, ok := s.synthRefuteLines(n.sub, env, hn)
		if !ok {
			return "", false
		}
		return fmt.Sprintf("(by intro %s; %s)", hn, strings.Join(lines, "; ")), true
	case hoBinPropNode:
		switch n.op {
		case tokAnd:
			lt, ok1 := s.synthTrueTerm(n.left, env)
			rt, ok2 := s.synthTrueTerm(n.right, env)
			if !ok1 || !ok2 {
				return "", false
			}
			return fmt.Sprintf("⟨%s, %s⟩", lt, rt), true
		case tokOr:
			if lv, err := n.left.evalProp(env, s.cfg); err == nil && lv {
				if lt, ok := s.synthTrueTerm(n.left, env); ok {
					return fmt.Sprintf("(Or.inl %s)", lt), true
				}
			}
			if rt, ok := s.synthTrueTerm(n.right, env); ok {
				return fmt.Sprintf("(Or.inr %s)", rt), true
			}
			return "", false
		case tokArrow:
			if lv, err := n.left.evalProp(env, s.cfg); err == nil && !lv {
				hl := s.fresh("_hl")
				lines, ok := s.synthRefuteLines(n.left, env, hl)
				if !ok {
					return "", false
				}
				if rc, isConst := n.right.(hoConstProp); isConst && !rc.val {
					return fmt.Sprintf("(by intro %s; %s)", hl, strings.Join(lines, "; ")), true
				}
				return fmt.Sprintf("(by intro %s; exfalso; %s)", hl, strings.Join(lines, "; ")), true
			}
			if rt, ok := s.synthTrueTerm(n.right, env); ok {
				return fmt.Sprintf("(by intro _; exact %s)", rt), true
			}
			return "", false
		case tokIff:
			fwd, ok1 := s.synthTrueTerm(hoBinPropNode{tokArrow, n.left, n.right}, env)
			bwd, ok2 := s.synthTrueTerm(hoBinPropNode{tokArrow, n.right, n.left}, env)
			if !ok1 || !ok2 {
				return "", false
			}
			return fmt.Sprintf("⟨%s, %s⟩", fwd, bwd), true
		}
	case hoQuantProp:
		if n.isExists {
			vals, ok := n.findQuantWitness(env, s.cfg, true)
			if !ok {
				return "", false
			}
			nextEnv := copyHOEnv(env)
			exprs := make([]string, len(vals))
			for i, b := range n.binders {
				nextEnv[b.name] = vals[i]
				exprs[i] = vals[i].leanExpr
				s.witness = append(s.witness, fmt.Sprintf("%s=%s", b.name, vals[i].label))
			}
			bodyTerm, ok := s.synthTrueTerm(n.body, nextEnv)
			if !ok {
				return "", false
			}
			return fmt.Sprintf("⟨%s, %s⟩", strings.Join(exprs, ", "), bodyTerm), true
		}
		// Skolem witness for `∀ x : Nat, ∃ y : Nat, R x y` when R has a known Lean Skolem term.
		if len(n.binders) == 1 && n.binders[0].typ == hoTyNat {
			if innerEx, okEx := n.body.(hoQuantProp); okEx && innerEx.isExists && len(innerEx.binders) == 1 && innerEx.binders[0].typ == hoTyNat {
				if p2, okP2 := innerEx.body.(hoPred2AppProp); okP2 {
					if rv, okR := env[p2.predName]; okR && rv.skolemLean != nil {
						if a1, ok1 := p2.arg1.(hoVarTerm); ok1 && a1.name == n.binders[0].name {
							if a2, ok2 := p2.arg2.(hoVarTerm); ok2 && a2.name == innerEx.binders[0].name {
								xv := s.fresh("_sx")
								return fmt.Sprintf("(by intro %s; exact ⟨%s, by first | rfl | omega | grind | simp_all⟩)", xv, rv.skolemLean(xv)), true
							}
						}
					}
				}
			}
		}
		// Universal true premise (e.g. `∀ g : Nat → Nat, g 0 = 0 → g 0 = 0` or `∀ x ≤ B, f x ≤ B`):
		return "(by intros; first | omega | grind | simp_all | decide | rfl)", true
	}
	return "", false
}

func (s *hoSynth) synthRefuteLines(node hoProp, env map[string]hoVal, hypName string) ([]string, bool) {
	switch n := node.(type) {
	case hoConstProp:
		if !n.val {
			return []string{"exact " + hypName}, true
		}
		return nil, false
	case hoCmpProp, hoPredAppProp, hoPred2AppProp, hoPropVar:
		return []string{fmt.Sprintf("first | (revert %s; decide) | omega | grind | simp_all | exact %s", hypName, hypName)}, true
	case hoNotProp:
		term, ok := s.synthTrueTerm(n.sub, env)
		if !ok {
			return nil, false
		}
		return []string{fmt.Sprintf("exact %s %s", hypName, term)}, true
	case hoBinPropNode:
		switch n.op {
		case tokArrow:
			term, ok := s.synthTrueTerm(n.left, env)
			if !ok {
				return nil, false
			}
			hNext := s.fresh("hc")
			tail, ok := s.synthRefuteLines(n.right, env, hNext)
			if !ok {
				return nil, false
			}
			return append([]string{fmt.Sprintf("have %s := %s %s", hNext, hypName, term)}, tail...), true
		case tokAnd:
			if lv, err := n.left.evalProp(env, s.cfg); err == nil && !lv {
				hNext := s.fresh("hc")
				tail, ok := s.synthRefuteLines(n.left, env, hNext)
				if !ok {
					return nil, false
				}
				return append([]string{fmt.Sprintf("have %s := %s.1", hNext, hypName)}, tail...), true
			}
			hNext := s.fresh("hc")
			tail, ok := s.synthRefuteLines(n.right, env, hNext)
			if !ok {
				return nil, false
			}
			return append([]string{fmt.Sprintf("have %s := %s.2", hNext, hypName)}, tail...), true
		case tokOr:
			hL := s.fresh("hl")
			hR := s.fresh("hr")
			leftLines, ok1 := s.synthRefuteLines(n.left, env, hL)
			rightLines, ok2 := s.synthRefuteLines(n.right, env, hR)
			if !ok1 || !ok2 {
				return nil, false
			}
			return []string{
				fmt.Sprintf("rcases %s with %s | %s", hypName, hL, hR),
				"· " + strings.Join(leftLines, "; "),
				"· " + strings.Join(rightLines, "; "),
			}, true
		case tokIff:
			lv, errL := n.left.evalProp(env, s.cfg)
			rv, errR := n.right.evalProp(env, s.cfg)
			if errL != nil || errR != nil || lv == rv {
				return nil, false
			}
			if lv && !rv {
				term, ok := s.synthTrueTerm(n.left, env)
				if !ok {
					return nil, false
				}
				hNext := s.fresh("hc")
				tail, ok := s.synthRefuteLines(n.right, env, hNext)
				if !ok {
					return nil, false
				}
				return append([]string{fmt.Sprintf("have %s := %s.mp %s", hNext, hypName, term)}, tail...), true
			}
			term, ok := s.synthTrueTerm(n.right, env)
			if !ok {
				return nil, false
			}
			hNext := s.fresh("hc")
			tail, ok := s.synthRefuteLines(n.left, env, hNext)
			if !ok {
				return nil, false
			}
			return append([]string{fmt.Sprintf("have %s := %s.mpr %s", hNext, hypName, term)}, tail...), true
		}
	case hoQuantProp:
		if !n.isExists {
			vals, ok := n.findQuantWitness(env, s.cfg, false)
			if !ok {
				return nil, false
			}
			nextEnv := copyHOEnv(env)
			exprs := make([]string, len(vals))
			for i, b := range n.binders {
				nextEnv[b.name] = vals[i]
				exprs[i] = vals[i].leanExpr
				s.witness = append(s.witness, fmt.Sprintf("%s=%s", b.name, vals[i].label))
			}
			hNext := s.fresh("hc")
			tail, ok := s.synthRefuteLines(n.body, nextEnv, hNext)
			if !ok {
				return nil, false
			}
			return append([]string{fmt.Sprintf("have %s := %s %s", hNext, hypName, strings.Join(exprs, " "))}, tail...), true
		}
		// Inner `∃ z : Nat, ...`: handle (A) bounded existential and (B) alternating `∃ s, ∀ x, P s x`.
		if len(n.binders) == 1 && n.binders[0].typ == hoTyNat {
			zOrig := n.binders[0].name
			// (B) Alternating `∃ s : Nat, ∀ x : Nat, body` via symbolic diagonalization.
			if innerAll, okAll := n.body.(hoQuantProp); okAll && !innerAll.isExists && len(innerAll.binders) == 1 && innerAll.binders[0].typ == hoTyNat {
				xOrig := innerAll.binders[0].name
				type hoDiag struct {
					expr string
					fn   func(int64) int64
				}
				sv := s.fresh("_s")
				hs := s.fresh("_hs")
				hd := s.fresh("_hd")
				diags := []hoDiag{
					{sv + " + 1", func(sVal int64) int64 { return sVal + 1 }},
					{sv, func(sVal int64) int64 { return sVal }},
					{"2 * " + sv + " + 1", func(sVal int64) int64 { return 2*sVal + 1 }},
					{"0", func(_ int64) int64 { return 0 }},
					{"1", func(_ int64) int64 { return 1 }},
				}
				testEnv := copyHOEnv(env)
				for _, d := range diags {
					allFalse := true
					for sVal := int64(0); sVal <= 48; sVal++ {
						testEnv[zOrig] = hoVal{kind: hoTyNat, numVal: sVal}
						testEnv[xOrig] = hoVal{kind: hoTyNat, numVal: d.fn(sVal)}
						res, err := innerAll.body.evalProp(testEnv, s.cfg)
						if err != nil || res {
							allFalse = false
							break
						}
					}
					if allFalse {
						return []string{
							fmt.Sprintf("obtain ⟨%s, %s⟩ := %s", sv, hs, hypName),
							fmt.Sprintf("have %s := %s (%s)", hd, hs, d.expr),
							fmt.Sprintf("try simp only at %s", hd),
							fmt.Sprintf("first | omega | grind | (rcases %s with _hl | _hr <;> omega)", hd),
						}, true
					}
				}
			}
			// (A) Bounded existential `∃ z : Nat, z ≤ K ∧ ...` (or `z < K`).
			extractUpper := func(p hoProp) (int64, bool) {
				if bin, okB := p.(hoBinPropNode); okB && bin.op == tokAnd {
					if c, okC := bin.left.(hoCmpProp); okC {
						if lv, okL := c.left.(hoVarTerm); okL && lv.name == zOrig {
							if rv, errR := c.right.evalTerm(env); errR == nil && rv >= 0 && rv <= 12 {
								if c.op == tokLe {
									return rv, true
								}
								if c.op == tokLt && rv > 0 {
									return rv - 1, true
								}
							}
						}
						if rv, okR := c.right.(hoVarTerm); okR && rv.name == zOrig {
							if lv, errL := c.left.evalTerm(env); errL == nil && lv >= 0 && lv <= 12 {
								if c.op == tokGe {
									return lv, true
								}
								if c.op == tokGt && lv > 0 {
									return lv - 1, true
								}
							}
						}
					}
				}
				return 0, false
			}
			if maxK, okK := extractUpper(n.body); okK {
				zv := s.fresh("_z")
				hz := s.fresh("_hz")
				hb := s.fresh("_hb")
				disj := make([]string, maxK+1)
				for k := int64(0); k <= maxK; k++ {
					disj[k] = fmt.Sprintf("%s = %d", zv, k)
				}
				pats := make([]string, maxK+1)
				for k := int64(0); k <= maxK; k++ {
					pats[k] = "rfl"
				}
				return []string{
					fmt.Sprintf("obtain ⟨%s, %s⟩ := %s", zv, hz, hypName),
					fmt.Sprintf("try simp only at %s", hz),
					fmt.Sprintf("first | omega | grind | (have %s : %s := by omega; rcases %s with %s <;> simp_all)",
						hb, strings.Join(disj, " ∨ "), hb, strings.Join(pats, " | ")),
				}, true
			}
		}
	}
	return nil, false
}

func copyHOEnv(src map[string]hoVal) map[string]hoVal {
	dst := make(map[string]hoVal, len(src)+2)
	for k, v := range src {
		dst[k] = v
	}
	return dst
}

func hoPropHasQuantOrHO(p hoProp) bool {
	switch n := p.(type) {
	case hoQuantProp:
		return true
	case hoPropVar, hoPredAppProp, hoPred2AppProp:
		return true
	case hoNotProp:
		return hoPropHasQuantOrHO(n.sub)
	case hoBinPropNode:
		return hoPropHasQuantOrHO(n.left) || hoPropHasQuantOrHO(n.right)
	default:
		return false
	}
}

func isFlatFirstOrderUniversal(root hoProp) bool {
	q, ok := root.(hoQuantProp)
	if !ok || q.isExists {
		return false
	}
	for _, b := range q.binders {
		if b.typ != hoTyNat && b.typ != hoTyInt {
			return false
		}
	}
	return !hoPropHasQuantOrHO(q.body)
}

func huntHigherOrderCounterexample(stmt string) CounterexampleResult {
	toks, err := lexCex(stmt)
	if err != nil {
		return CounterexampleResult{Supported: false}
	}
	hp := &hoParser{
		toks:  toks,
		types: make(map[string]hoTypeKind),
		lits:  make(map[int64]bool),
	}
	root, err := hp.parseProp()
	if err != nil || hp.peek().kind != tokEOF {
		return CounterexampleResult{Supported: false}
	}
	// Pure flat first-order `∀ (x1..xk : Nat/Int), quantifierFreeBody` is already
	// handled by HuntNatCounterexample / HuntIntCounterexample / huntMixedUniversalCounterexample.
	if isFlatFirstOrderUniversal(root) {
		return CounterexampleResult{Supported: false}
	}

	// Build finite-model numeric test domains enriched with all literal neighborhoods.
	natOuter := []int64{0, 1, 2, 3, 4, 5, 6, 7}
	seenOuter := map[int64]bool{0: true, 1: true, 2: true, 3: true, 4: true, 5: true, 6: true, 7: true}
	natInner := make([]int64, 0, 32)
	seenInner := make(map[int64]bool)
	for i := int64(0); i <= 16; i++ {
		natInner = append(natInner, i)
		seenInner[i] = true
	}
	for _, x := range []int64{32, 64, 100} {
		natInner = append(natInner, x)
		seenInner[x] = true
	}
	intVals := []int64{0, 1, -1, 2, -2, 3, -3}
	seenInt := map[int64]bool{0: true, 1: true, -1: true, 2: true, -2: true, 3: true, -3: true}
	for l := range hp.lits {
		for _, cand := range []int64{l - 1, l, l + 1} {
			if cand >= 0 && cand <= 1000 {
				if !seenOuter[cand] && len(natOuter) < 16 {
					seenOuter[cand] = true
					natOuter = append(natOuter, cand)
				}
				if !seenInner[cand] {
					seenInner[cand] = true
					natInner = append(natInner, cand)
				}
			}
			if cand >= -1000 && cand <= 1000 && !seenInt[cand] && len(intVals) < 20 {
				seenInt[cand] = true
				intVals = append(intVals, cand)
			}
		}
	}

	cfg := &hoEvalCfg{
		natOuter: natOuter,
		natInner: natInner,
		intVals:  intVals,
		maxSteps: 50000,
	}

	env := make(map[string]hoVal)
	res, evalErr := root.evalProp(env, cfg)
	if evalErr != nil {
		return CounterexampleResult{Supported: false}
	}
	if res {
		return CounterexampleResult{Supported: true, Found: false}
	}

	cfg.evalSteps = 0
	synth := &hoSynth{cfg: cfg}
	lines, ok := synth.synthRefuteLines(root, make(map[string]hoVal), "h0")
	if !ok || len(lines) == 0 {
		return CounterexampleResult{Supported: true, Found: false}
	}

	tac := "intro h0\n" + strings.Join(lines, "\n") + "\n"
	summary := "higher-order witness"
	if len(synth.witness) > 0 {
		summary = strings.Join(synth.witness, ", ")
	}
	return CounterexampleResult{
		Supported:     true,
		Found:         true,
		Summary:       summary,
		CustomTactics: []string{tac},
	}
}

// ---------------------------------------------------------------------------
// 5. Universal claim with inner bounded multiplicative factorization `∃`
//    e.g. `∀ (n : Nat), n ≥ 1 → ∃ (a b : Nat), a > 1 ∧ b > 1 ∧ P(n) = a * b`
// ---------------------------------------------------------------------------

func flattenAndProps(node propNode, out *[]propNode) {
	if bp, ok := node.(binProp); ok && bp.op == tokAnd {
		flattenAndProps(bp.left, out)
		flattenAndProps(bp.right, out)
		return
	}
	*out = append(*out, node)
}

func huntBoundedFactorizationExistsCounterexample(stmt string) CounterexampleResult {
	toks, err := lexCex(stmt)
	if err != nil {
		return CounterexampleResult{Supported: false}
	}
	p := &cexParser{toks: toks, vars: make(map[string]bool), varTypes: make(map[string]bool)}
	outerVars, err := p.parseQuantifiersOfType("Nat")
	if err != nil || len(outerVars) == 0 || len(outerVars) > 3 {
		return CounterexampleResult{Supported: false}
	}
	for _, v := range outerVars {
		p.vars[v] = true
		p.varTypes[v] = false
	}

	var hyps []propNode
	for p.peek().kind != tokExists {
		save := p.pos
		h, herr := p.parseOr()
		if herr != nil || p.peek().kind != tokArrow {
			p.pos = save
			return CounterexampleResult{Supported: false}
		}
		p.next()
		hyps = append(hyps, h)
	}
	exVars, err := p.parseQuantifiersOfTypeExists("Nat")
	if err != nil || len(exVars) != 2 {
		return CounterexampleResult{Supported: false}
	}
	exSet := map[string]bool{exVars[0]: true, exVars[1]: true}
	for _, v := range exVars {
		if p.vars[v] {
			return CounterexampleResult{Supported: false}
		}
		p.vars[v] = true
		p.varTypes[v] = false
	}
	exBody, err := p.parseIff()
	if err != nil || p.peek().kind != tokEOF {
		return CounterexampleResult{Supported: false}
	}

	var conjuncts []propNode
	flattenAndProps(exBody, &conjuncts)
	if len(conjuncts) < 2 {
		return CounterexampleResult{Supported: false}
	}

	// Find a multiplicative factorization equality `a * b = target(outer)` (either side/order).
	isVarPairMul := func(n arithNode) bool {
		ba, ok := n.(binArith)
		if !ok || ba.op != tokStar || ba.signed {
			return false
		}
		l, okL := ba.left.(varRef)
		r, okR := ba.right.(varRef)
		if !okL || !okR {
			return false
		}
		return (l.name == exVars[0] && r.name == exVars[1]) || (l.name == exVars[1] && r.name == exVars[0])
	}
	var targetExpr arithNode
	for _, c := range conjuncts {
		cmp, ok := c.(cmpProp)
		if !ok || cmp.op != tokEq {
			continue
		}
		if isVarPairMul(cmp.left) {
			tv := make(map[string]bool)
			cexCollectArithVars(cmp.right, tv)
			hasEx := false
			for v := range tv {
				if exSet[v] {
					hasEx = true
				}
			}
			if !hasEx {
				targetExpr = cmp.right
				break
			}
		}
		if isVarPairMul(cmp.right) {
			tv := make(map[string]bool)
			cexCollectArithVars(cmp.left, tv)
			hasEx := false
			for v := range tv {
				if exSet[v] {
					hasEx = true
				}
			}
			if !hasEx {
				targetExpr = cmp.left
				break
			}
		}
	}
	if targetExpr == nil {
		return CounterexampleResult{Supported: false}
	}

	// Probe boundary values first (0, 1, 2, ..., 24 plus literal neighborhoods).
	lits := make(map[int64]bool)
	for _, h := range hyps {
		collectIntLiteralsProp(h, lits)
	}
	var candVals []uint64
	seen := make(map[uint64]bool)
	addVal := func(v uint64) {
		if !seen[v] {
			seen[v] = true
			candVals = append(candVals, v)
		}
	}
	maxV := uint64(32)
	if len(outerVars) == 2 {
		maxV = 10
	} else if len(outerVars) == 3 {
		maxV = 5
	}
	for v := uint64(0); v <= maxV; v++ {
		addVal(v)
	}
	for l := range lits {
		if l >= 0 && l <= 1000 {
			for d := int64(0); d <= 8; d++ {
				addVal(uint64(l + d))
			}
		}
	}

	env := make(map[string]*big.Int, len(outerVars)+2)
	for _, v := range outerVars {
		env[v] = new(big.Int)
	}
	env[exVars[0]] = new(big.Int)
	env[exVars[1]] = new(big.Int)
	cur := make([]uint64, len(outerVars))
	found := false
	var foundM int64

	hasFactor := func(m int64) bool {
		for d := int64(1); d*d <= m; d++ {
			if m%d != 0 {
				continue
			}
			q := m / d
			pairs := [][2]int64{{d, q}}
			if q != d {
				pairs = append(pairs, [2]int64{q, d})
			}
			for _, pr := range pairs {
				env[exVars[0]].SetInt64(pr[0])
				env[exVars[1]].SetInt64(pr[1])
				if ok, err := exBody.eval(env); err == nil && ok {
					return true
				}
			}
		}
		return false
	}

	var search func(idx int)
	search = func(idx int) {
		if found {
			return
		}
		if idx == len(outerVars) {
			for i, name := range outerVars {
				env[name].SetUint64(cur[i])
			}
			for _, h := range hyps {
				if okH, errH := h.eval(env); errH != nil || !okH {
					return
				}
			}
			mv, errM := targetExpr.eval(env)
			if errM != nil || !mv.IsInt64() || mv.Sign() <= 0 || mv.Int64() > 100000 {
				return
			}
			m := mv.Int64()
			if !hasFactor(m) {
				found = true
				foundM = m
			}
			return
		}
		for _, v := range candVals {
			cur[idx] = v
			search(idx + 1)
			if found {
				return
			}
		}
	}
	search(0)

	if !found || foundM > 120 {
		return CounterexampleResult{Supported: false}
	}

	assign := make(map[string]uint64, len(outerVars))
	parts := make([]string, len(outerVars))
	appArgs := make([]string, 0, len(outerVars)+len(hyps))
	for i, name := range outerVars {
		assign[name] = cur[i]
		parts[i] = fmt.Sprintf("%s=%d", name, cur[i])
		appArgs = append(appArgs, strconv.FormatUint(cur[i], 10))
	}
	for range hyps {
		appArgs = append(appArgs, "(by first | decide | omega)")
	}
	aN, bN := exVars[0], exVars[1]
	// Fast pure-core Lean 4 contradiction:
	// 1. If a > 1 ∧ b > 1 ∧ a * b = M with M < 4, Nat.mul_le_mul gives 4 ≤ M.
	// 2. Otherwise bound both factors by M (since M > 0 implies a ≤ M ∧ b ≤ M) and decide over Fin (M+1).
	var tacs []string
	if foundM < 4 {
		tacs = append(tacs, fmt.Sprintf(
			"intro h\nobtain ⟨%s, %s, hbody⟩ := h %s\nhave ha2 : 2 ≤ %s := by omega\nhave hb2 : 2 ≤ %s := by omega\nhave hmul : 2 * 2 ≤ %s * %s := Nat.mul_le_mul ha2 hb2\nomega\n",
			aN, bN, strings.Join(appArgs, " "), aN, bN, aN, bN))
	}
	if foundM <= 30 {
		disj := make([]string, foundM+1)
		pats := make([]string, foundM+1)
		for k := int64(0); k <= foundM; k++ {
			disj[k] = fmt.Sprintf("%s = %d", aN, k)
			pats[k] = "rfl"
		}
		tacs = append(tacs, fmt.Sprintf(
			"intro h\nobtain ⟨%s, %s, hbody⟩ := h %s\nhave hle_a : %s ≤ %d := by\n  cases %s with\n  | zero => simp at hbody\n  | succ _k => have : %s * (_k + 1) = %s * _k + %s := Nat.mul_succ %s _k; omega\nhave hda : %s := by omega\nrcases hda with %s <;> simp_all <;> omega\n",
			aN, bN, strings.Join(appArgs, " "), aN, foundM, bN, aN, aN, aN, aN,
			strings.Join(disj, " ∨ "), strings.Join(pats, " | ")))
	}
	return CounterexampleResult{
		Supported:     true,
		Found:         true,
		Assignments:   assign,
		Order:         outerVars,
		Summary:       strings.Join(parts, ", "),
		CustomTactics: tacs,
	}
}
