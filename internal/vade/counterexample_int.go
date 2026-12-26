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
// (1..6 variables via dense symmetric grid, plus 7..48 variables via sparse
// basis / block-matrix / seeded probing, with optional local `let x := ...`
// bindings) using exact big.Int signed arithmetic.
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
	if len(order) > 48 {
		return CounterexampleResult{Supported: false}
	}
	for _, v := range order {
		p.vars[v] = true
		p.varTypes[v] = true
	}
	lets, err := p.parseLocalLets()
	if err != nil {
		return CounterexampleResult{Supported: false}
	}
	body, err := p.parseIff()
	if err != nil || p.peek().kind != tokEOF {
		return CounterexampleResult{Supported: false}
	}
	if len(lets) > 0 {
		body = letProp{lets: lets, body: body}
	}

	env := make(map[string]*big.Int, len(order)+len(lets))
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

	bound, hasDenseGrid := cexSignedSearchBound(len(order))
	if hasDenseGrid {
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
	} else {
		// High-arity (7..48 vars) general sparse basis probing (e.g., matrix rings,
		// multilinear forms, non-commutative identities, zero-divisor witnesses).
		n := len(order)
		clear := func() {
			for i := range cur {
				cur[i] = 0
			}
		}
		// 1. All-zero and all-one probes.
		clear()
		evalCur()
		if supported && !found {
			for i := range cur {
				cur[i] = 1
			}
			evalCur()
		}
		// 2. Weight-1 signed basis vectors.
		for i := 0; i < n && supported && !found; i++ {
			clear()
			cur[i] = 1
			evalCur()
			if supported && !found {
				cur[i] = -1
				evalCur()
			}
		}
		// 3. Weight-2 positive pairs (catches 2-matrix zero divisors and non-commuting pairs).
		for i := 0; i < n && supported && !found; i++ {
			for j := i + 1; j < n && supported && !found; j++ {
				clear()
				cur[i] = 1
				cur[j] = 1
				evalCur()
			}
		}
		// 4. Structured weight-3 block-basis triples when n = k * B with B in {4, 9, 16}.
		if supported && !found {
			for _, matEntries := range []int{4, 9, 16} {
				if n == 3*matEntries {
					dim := 2
					if matEntries == 9 {
						dim = 3
					} else if matEntries == 16 {
						dim = 4
					}
					// Chainable basis triples E_{r1,c1}, E_{c1,c2}, E_{c2,c3}.
					for r1 := 0; r1 < dim && supported && !found; r1++ {
						for c1 := 0; c1 < dim && supported && !found; c1++ {
							for c2 := 0; c2 < dim && supported && !found; c2++ {
								for c3 := 0; c3 < dim && supported && !found; c3++ {
									clear()
									cur[r1*dim+c1] = 1
									cur[matEntries+c1*dim+c2] = 1
									cur[2*matEntries+c2*dim+c3] = 1
									evalCur()
								}
							}
						}
					}
					break
				}
			}
		}
		// 5. Seeded sparse random probes (2..4 nonzeros in {-1, 1, -2, 2}).
		if supported && !found {
			seed := uint64(0x9e3779b97f4a7c15)
			nextU := func(mod uint64) uint64 {
				seed = seed*6364136223846793005 + 1442695040888963407
				return (seed >> 33) % mod
			}
			vals := []int64{-1, 1, -2, 2}
			for s := 0; s < 512 && supported && !found; s++ {
				clear()
				k := 2 + int(nextU(3))
				for t := 0; t < k; t++ {
					cur[int(nextU(uint64(n)))] = vals[int(nextU(uint64(len(vals))))]
				}
				evalCur()
			}
		}
	}

	if !supported {
		return CounterexampleResult{Supported: false}
	}
	if !found {
		if !hasDenseGrid {
			// Sparse probing is incomplete: never claim exhaustive support.
			return CounterexampleResult{Supported: false}
		}
		return CounterexampleResult{Supported: true, Found: false, IsSigned: true, Order: order}
	}

	assign := make(map[string]int64, len(order))
	parts := make([]string, len(order))
	argStrs := make([]string, len(order))
	for i, name := range order {
		assign[name] = cur[i]
		parts[i] = fmt.Sprintf("%s=%d", name, cur[i])
		argStrs[i] = fmt.Sprintf("(%d : Int)", cur[i])
	}
	summary := strings.Join(parts, ", ")
	if len(order) > 8 {
		var nz []string
		for i, name := range order {
			if cur[i] != 0 {
				nz = append(nz, fmt.Sprintf("%s=%d", name, cur[i]))
			}
		}
		if len(nz) == 0 {
			summary = "all-0"
		} else {
			summary = strings.Join(nz, ", ") + " (rest 0)"
		}
	}
	var customTacs []string
	if len(lets) > 0 {
		app := "(h " + strings.Join(argStrs, " ") + ")"
		customTacs = []string{
			fmt.Sprintf("intro h\nhave hcex := %s\ndsimp only at hcex\nexact absurd hcex (by decide)\n", app),
			fmt.Sprintf("intro h\nhave hcex := %s\nsimp only at hcex\nomega\n", app),
			fmt.Sprintf("intro h\nhave hcex := %s\nsimp only at hcex\ngrind\n", app),
		}
	}
	return CounterexampleResult{
		Supported:         true,
		Found:             true,
		IsSigned:          true,
		SignedAssignments: assign,
		Order:             order,
		Summary:           summary,
		CustomTactics:     customTacs,
	}
}

// HuntCounterexample runs bounded Nat counterexample hunting, then signed Int
// counterexample hunting, then modular primality/Carmichael pseudoprime hunting,
// then mixed-quantifier / quantifier-alternation / inner Diophantine / higher-order
// counterexample hunting, then Rational (`Rat`), structural `List`, and finite
// abstract-algebra counterexample hunting.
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
	if ntRes := huntModularPrimalityTrap(stmt); ntRes.Found {
		return ntRes
	}
	if hoRes := HuntQuantifierAndHOCounterexample(stmt); hoRes.Found {
		return hoRes
	}
	return HuntRatAndStructCounterexample(stmt)
}
