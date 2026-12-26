package vade

import (
	"errors"
	"fmt"
	"math/big"
	"strings"
)

func cexSignedSearchBound(nVars int) (int64, bool) {
	switch nVars {
	case 1:
		return 64, true
	case 2:
		return 8, true
	case 3:
		return 4, true
	case 4:
		return 2, true
	case 5, 6:
		return 1, true
	default:
		return 0, false
	}
}

// HuntIntCounterexample parses a universally quantified signed Int proposition
// (1..6 variables, e.g. `∀ a b : Int, ...`) and performs a deterministic
// symmetric grid search [-bound..bound] plus a seeded signed LCG probe to find
// a concrete counterexample using exact big.Int signed arithmetic.
func HuntIntCounterexample(stmt string) CounterexampleResult {
	toks, err := lexCex(stmt)
	if err != nil {
		return CounterexampleResult{Supported: false}
	}
	p := &cexParser{toks: toks, vars: make(map[string]bool), varTypes: make(map[string]bool), signed: true}
	if err := p.parseLeadingLetRecs(); err != nil {
		return CounterexampleResult{Supported: false}
	}
	order, err := p.parseQuantifiersOfType("Int")
	if err != nil || len(order) == 0 {
		return CounterexampleResult{Supported: false}
	}
	bound, ok := cexSignedSearchBound(len(order))
	if !ok {
		return CounterexampleResult{Supported: false}
	}
	for _, v := range order {
		p.vars[v] = true
		p.varTypes[v] = true
	}
	body, err := p.parseIff()
	if err != nil || p.peek().kind != tokEOF {
		return CounterexampleResult{Supported: false}
	}

	env := make(map[string]*big.Int, len(order))
	cur := make([]int64, len(order))
	for _, v := range order {
		env[v] = new(big.Int)
	}

	found := false
	supported := true
	evalCur := func() {
		for i, name := range order {
			env[name].SetInt64(cur[i])
		}
		okVal, evalErr := body.eval(env)
		if evalErr != nil {
			if errors.Is(evalErr, errCexOverflow) {
				return
			}
			supported = false
			return
		}
		if !okVal {
			found = true
		}
	}

	// Build symmetric search order: 0, -1, 1, -2, 2, ... so small negative witnesses
	// are found immediately.
	gridVals := make([]int64, 0, 2*bound+1)
	gridVals = append(gridVals, 0)
	for d := int64(1); d <= bound; d++ {
		gridVals = append(gridVals, -d, d)
	}

	var search func(idx int)
	search = func(idx int) {
		if found || !supported {
			return
		}
		if idx == len(order) {
			evalCur()
			return
		}
		for _, v := range gridVals {
			cur[idx] = v
			search(idx + 1)
			if found || !supported {
				return
			}
		}
	}
	search(0)

	// Phase 2: deterministic seeded signed LCG probe for larger witnesses.
	if supported && !found {
		maxAbs := int64(500)
		samples := 256
		if len(order) >= 3 {
			maxAbs = 100
		}
		if len(order) >= 5 {
			maxAbs = 32
			samples = 512
		}
		span := uint64(2*maxAbs + 1)
		seed := uint64(0x517cc1b727220a95)
		nextSigned := func() int64 {
			seed = seed*6364136223846793005 + 1442695040888963407
			return int64((seed>>33)%span) - maxAbs
		}
		for s := 0; s < samples && !found && supported; s++ {
			for i := range cur {
				cur[i] = nextSigned()
			}
			evalCur()
		}
	}

	if !supported {
		return CounterexampleResult{Supported: false}
	}
	if !found {
		return CounterexampleResult{Supported: true, Found: false, IsSigned: true, Order: order}
	}

	assign := make(map[string]int64, len(order))
	parts := make([]string, len(order))
	for i, name := range order {
		assign[name] = cur[i]
		parts[i] = fmt.Sprintf("%s=%d", name, cur[i])
	}
	return CounterexampleResult{
		Supported:         true,
		Found:             true,
		IsSigned:          true,
		SignedAssignments: assign,
		Order:             order,
		Summary:           strings.Join(parts, ", "),
	}
}

// HuntCounterexample runs bounded Nat counterexample hunting, then signed Int
// counterexample hunting, then mixed-quantifier / quantifier-alternation /
// inner linear Diophantine / higher-order counterexample hunting, then
// Rational (`Rat`), structural `List`, and finite abstract-algebra counterexample hunting.
func HuntCounterexample(stmt string) CounterexampleResult {
	natRes := HuntNatCounterexample(stmt)
	if natRes.Found {
		return natRes
	}
	if natRes.Supported {
		return natRes
	}
	intRes := HuntIntCounterexample(stmt)
	if intRes.Found {
		return intRes
	}
	if intRes.Supported {
		return intRes
	}
	if hoRes := HuntQuantifierAndHOCounterexample(stmt); hoRes.Found {
		return hoRes
	}
	return HuntRatAndStructCounterexample(stmt)
}
