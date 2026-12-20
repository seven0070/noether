package smt

import (
	"fmt"
	"math/big"
	"sort"
)

// LIAConfig configures the Branch-and-Bound + Chvátal-Gomory LIA solver.
type LIAConfig struct {
	MaxNodes       int
	MaxCutsPerNode int
}

// LIAResult holds the result of solving a conjunction of linear constraints over
// mixed integer/rational variables (no variable-count cap).
type LIAResult struct {
	Status Status
	Model  map[string]*big.Rat
	Proof  *BBProofNode
	Core   []int32 // original constraint literals used in UNSAT proof
	Nodes  int
	Cuts   int
}

func defaultLIAConfig(cfg LIAConfig) LIAConfig {
	if cfg.MaxNodes <= 0 {
		cfg.MaxNodes = 10000
	}
	if cfg.MaxCutsPerNode <= 0 {
		cfg.MaxCutsPerNode = 64
	}
	return cfg
}

// floorRat returns the largest integer <= q.
func floorRat(q *big.Rat) *big.Int {
	if q.IsInt() {
		return new(big.Int).Set(q.Num())
	}
	quo, rem := new(big.Int).QuoRem(q.Num(), q.Denom(), new(big.Int))
	if rem.Sign() < 0 {
		quo.Sub(quo, big.NewInt(1))
	}
	return quo
}

// ceilRat returns the smallest integer >= q.
func ceilRat(q *big.Rat) *big.Int {
	if q.IsInt() {
		return new(big.Int).Set(q.Num())
	}
	fl := floorRat(q)
	return fl.Add(fl, big.NewInt(1))
}

func bigGCD(a, b *big.Int) *big.Int {
	return new(big.Int).GCD(nil, nil, new(big.Int).Abs(a), new(big.Int).Abs(b))
}

func bigLCM(a, b *big.Int) *big.Int {
	if a.Sign() == 0 || b.Sign() == 0 {
		return big.NewInt(1)
	}
	g := bigGCD(a, b)
	q := new(big.Int).Quo(new(big.Int).Abs(a), g)
	return q.Mul(q, new(big.Int).Abs(b))
}

// gcdCGCut attempts to derive a Chvátal-Gomory cut from a single normalized <= constraint
// whose variables are all integer variables: scale to coprime integer coeffs and floor RHS.
func gcdCGCut(ac activeConstraint, intVars map[string]bool) (*CGCutCert, LinearConstraint, bool) {
	if len(ac.normCoeffs) == 0 {
		return nil, LinearConstraint{}, false
	}
	for v := range ac.normCoeffs {
		if !intVars[v] {
			return nil, LinearConstraint{}, false
		}
	}
	// Clear denominators using LCM of all coefficient denominators.
	lcm := big.NewInt(1)
	for _, c := range ac.normCoeffs {
		lcm = bigLCM(lcm, c.Denom())
	}
	// Compute GCD of scaled integer numerators.
	g := big.NewInt(0)
	scaledInt := make(map[string]*big.Int, len(ac.normCoeffs))
	for v, c := range ac.normCoeffs {
		num := new(big.Int).Mul(c.Num(), new(big.Int).Quo(lcm, c.Denom()))
		scaledInt[v] = num
		if g.Sign() == 0 {
			g.Abs(num)
		} else {
			g = bigGCD(g, num)
		}
	}
	if g.Sign() <= 0 {
		return nil, LinearConstraint{}, false
	}

	// Multiplier w = lcm / g makes all variable coefficients coprime integers.
	weight := new(big.Rat).SetFrac(lcm, g)
	rawRHS := new(big.Rat).Mul(ac.normRHS, weight)

	// Floor RHS (if strict and already integer, tighten by 1).
	cutRHSInt := floorRat(rawRHS)
	if ac.strict && rawRHS.IsInt() {
		cutRHSInt.Sub(cutRHSInt, big.NewInt(1))
	}
	cutRHS := new(big.Rat).SetInt(cutRHSInt)

	// Only emit when strictly stronger than the scaled constraint.
	if cutRHS.Cmp(rawRHS) == 0 && !ac.strict {
		return nil, LinearConstraint{}, false
	}
	// Also skip if weight == 1 and non-strict and RHS is already integer.
	if weight.Cmp(big.NewRat(1, 1)) == 0 && !ac.strict && ac.normRHS.IsInt() {
		return nil, LinearConstraint{}, false
	}

	origCoeffsStr := make(map[string]string, len(ac.normCoeffs))
	cutCoeffs := make(LinearExpr, len(scaledInt))
	cutCoeffsStr := make(map[string]string, len(scaledInt))
	for v, num := range scaledInt {
		origCoeffsStr[v] = ac.normCoeffs[v].RatString()
		q := new(big.Int).Quo(num, g)
		r := new(big.Rat).SetInt(q)
		cutCoeffs[v] = r
		cutCoeffsStr[v] = r.RatString()
	}

	cert := &CGCutCert{
		Rows: []FarkasRow{{
			Lit:    ac.lit,
			Weight: weight.RatString(),
			Coeffs: origCoeffsStr,
			RHS:    ac.normRHS.RatString(),
			Strict: ac.strict,
		}},
		Coeffs: cutCoeffsStr,
		RawRHS: rawRHS.RatString(),
		RHS:    cutRHS.RatString(),
		Note:   "gcd_cg",
	}
	if err := VerifyCGCut(cert, intVars); err != nil {
		return nil, LinearConstraint{}, false
	}
	return cert, LinearConstraint{Coeffs: cutCoeffs, Op: OpLE, RHS: cutRHS}, true
}

// gomoryCut attempts to derive a Chvátal-Gomory cut from a fractional basic integer row
// whose non-basic variables are all integer variables currently tight at integer bounds.
func gomoryCut(lra *LRASolver, basicVar int, intVars map[string]bool) (*CGCutCert, LinearConstraint, bool) {
	rIdx := lra.basicRow[basicVar]
	if rIdx < 0 {
		return nil, LinearConstraint{}, false
	}
	row := lra.rows[rIdx]
	if lra.val[basicVar].d.Sign() != 0 || lra.val[basicVar].r.IsInt() {
		return nil, LinearConstraint{}, false
	}
	if !lra.isSlack[basicVar] && !intVars[lra.varNames[basicVar]] {
		return nil, LinearConstraint{}, false
	}
	// If basicVar is a slack, verify its definition is over integer vars with integer coeffs.
	if lra.isSlack[basicVar] {
		def := lra.slackDefs[basicVar]
		for v, c := range def {
			if !intVars[v] || !c.IsInt() {
				return nil, LinearConstraint{}, false
			}
		}
	}

	// Shift non-basics to z_j >= 0 at their active integer bound:
	// basicVar + sum d_j * z_j = b_0, where b_0 = val[basicVar].r
	b0 := lra.val[basicVar].r
	fb0 := new(big.Rat).Sub(b0, new(big.Rat).SetInt(floorRat(b0)))
	if fb0.Sign() <= 0 {
		return nil, LinearConstraint{}, false
	}

	var terms []weightedBound
	for nb, a := range row.coeffs {
		if a.Sign() == 0 {
			continue
		}
		if !lra.isSlack[nb] && !intVars[lra.varNames[nb]] {
			return nil, LinearConstraint{}, false
		}
		if lra.isSlack[nb] {
			for v, c := range lra.slackDefs[nb] {
				if !intVars[v] || !c.IsInt() {
					return nil, LinearConstraint{}, false
				}
			}
		}
		// Check whether nb is tight at its lower or upper bound (integer, non-strict).
		if lo := lra.lo[nb]; lo != nil && lo.val.cmp(lra.val[nb]) == 0 && !lo.strict && lo.val.r.IsInt() {
			// x_nb = lo + z_nb  =>  -a * x_nb = -a * lo - a * z_nb  =>  d_j = -a
			d := new(big.Rat).Neg(a)
			fd := new(big.Rat).Sub(d, new(big.Rat).SetInt(floorRat(d)))
			if fd.Sign() > 0 {
				// -fd * (x_nb - lo) <= 0  <=>  fd * (-x_nb) <= -fd * lo
				terms = append(terms, weightedBound{b: lo, mult: fd})
			}
		} else if hi := lra.hi[nb]; hi != nil && hi.val.cmp(lra.val[nb]) == 0 && !hi.strict && hi.val.r.IsInt() {
			// x_nb = hi - z_nb  =>  -a * x_nb = -a * hi + a * z_nb  =>  d_j = +a
			d := new(big.Rat).Set(a)
			fd := new(big.Rat).Sub(d, new(big.Rat).SetInt(floorRat(d)))
			if fd.Sign() > 0 {
				// -fd * (hi - x_nb) <= 0  <=>  fd * (x_nb) <= fd * hi
				terms = append(terms, weightedBound{b: hi, mult: fd})
			}
		} else {
			return nil, LinearConstraint{}, false
		}
	}
	if len(terms) == 0 {
		return nil, LinearConstraint{}, false
	}

	// Build cut as a pure CG combination:
	// sum_{nb} fd_j * bound_j <= sum(w_i * b_i) (and gomory violation check uses -f(b_0)).
	cutExpr := make(LinearExpr)
	cutRHS := new(big.Rat).Neg(fb0)
	sumWB := new(big.Rat)
	anyStrict := false
	var rows []FarkasRow
	for _, t := range terms {
		w := new(big.Rat).Mul(t.mult, t.b.scale)
		if w.Sign() <= 0 {
			continue
		}
		cutExpr = cutExpr.Add(t.b.normCoeffs.Scale(w))
		wb := new(big.Rat).Mul(w, t.b.normRHS)
		cutRHS.Add(cutRHS, wb)
		sumWB.Add(sumWB, wb)
		if t.b.strict {
			anyStrict = true
		}
		cStr := make(map[string]string, len(t.b.normCoeffs))
		for k, v := range t.b.normCoeffs {
			cStr[k] = v.RatString()
		}
		rows = append(rows, FarkasRow{
			Lit:    t.b.lit,
			Weight: w.RatString(),
			Coeffs: cStr,
			RHS:    t.b.normRHS.RatString(),
			Strict: t.b.strict,
		})
	}
	// Note: Gomory fractional cuts have fractional coefficients over x_j (not pure CG on rows alone)
	// unless derived via the integer basis combination. Verify integrality of cutExpr/RHS before emitting.
	if len(cutExpr) == 0 {
		return nil, LinearConstraint{}, false
	}
	cutRHSInt := floorRat(sumWB)
	if anyStrict && sumWB.IsInt() {
		cutRHSInt.Sub(cutRHSInt, big.NewInt(1))
	}
	rhsRat := new(big.Rat).SetInt(cutRHSInt)
	// Check raw vs floored validity: only keep if it cuts off the current fractional point!
	curVal := cutExpr.Eval(lra.Model())
	if curVal.Cmp(cutRHS) <= 0 || curVal.Cmp(rhsRat) <= 0 {
		return nil, LinearConstraint{}, false
	}
	// Keep as a pure CG cut ONLY when VerifyCGCut passes (strictly sound!).
	coeffsStr := make(map[string]string, len(cutExpr))
	for k, v := range cutExpr {
		coeffsStr[k] = v.RatString()
	}
	cert := &CGCutCert{
		Rows:   rows,
		Coeffs: coeffsStr,
		RawRHS: sumWB.RatString(),
		RHS:    rhsRat.RatString(),
		Note:   "gomory",
	}
	if err := VerifyCGCut(cert, intVars); err != nil {
		return nil, LinearConstraint{}, false
	}
	return cert, LinearConstraint{Coeffs: cutExpr, Op: OpLE, RHS: rhsRat}, true
}

// VerifyCGCut independently validates a Chvátal-Gomory cut certificate:
// all row weights > 0, combined coefficients are exact integers (and 0 on non-int vars),
// and RHS == floor(rawRHS) (or rawRHS-1 when strict and rawRHS is integer).
func VerifyCGCut(cert *CGCutCert, intVars map[string]bool) error {
	if cert == nil || len(cert.Rows) == 0 {
		return fmt.Errorf("cg_cut: empty certificate")
	}
	colSum := make(map[string]*big.Rat)
	rawRHS := new(big.Rat)
	anyStrict := false

	for i, r := range cert.Rows {
		w, ok := new(big.Rat).SetString(r.Weight)
		if !ok || w.Sign() <= 0 {
			return fmt.Errorf("cg_cut: row %d non-positive weight %q", i, r.Weight)
		}
		rhs, ok := new(big.Rat).SetString(r.RHS)
		if !ok {
			return fmt.Errorf("cg_cut: row %d invalid rhs %q", i, r.RHS)
		}
		for v, cs := range r.Coeffs {
			c, ok := new(big.Rat).SetString(cs)
			if !ok {
				return fmt.Errorf("cg_cut: row %d var %s invalid coeff %q", i, v, cs)
			}
			if cur, ok := colSum[v]; ok {
				cur.Add(cur, new(big.Rat).Mul(w, c))
			} else {
				colSum[v] = new(big.Rat).Mul(w, c)
			}
		}
		rawRHS.Add(rawRHS, new(big.Rat).Mul(w, rhs))
		if r.Strict {
			anyStrict = true
		}
	}

	for v, s := range colSum {
		if s.Sign() == 0 {
			continue
		}
		if !intVars[v] {
			return fmt.Errorf("cg_cut: non-integer variable %s has non-zero coefficient %s", v, s.RatString())
		}
		if !s.IsInt() {
			return fmt.Errorf("cg_cut: variable %s has non-integer combined coeff %s", v, s.RatString())
		}
		declaredStr, ok := cert.Coeffs[v]
		if !ok {
			return fmt.Errorf("cg_cut: missing declared coeff for %s", v)
		}
		declared, ok := new(big.Rat).SetString(declaredStr)
		if !ok || declared.Cmp(s) != 0 {
			return fmt.Errorf("cg_cut: declared coeff %q for %s != %s", declaredStr, v, s.RatString())
		}
	}
	for v, ds := range cert.Coeffs {
		d, ok := new(big.Rat).SetString(ds)
		if !ok {
			return fmt.Errorf("cg_cut: invalid declared coeff %q for %s", ds, v)
		}
		if d.Sign() == 0 {
			continue
		}
		if s, ok := colSum[v]; !ok || s.Cmp(d) != 0 {
			return fmt.Errorf("cg_cut: extra declared coeff %s=%q", v, ds)
		}
	}

	expectedRHS := floorRat(rawRHS)
	if anyStrict && rawRHS.IsInt() {
		expectedRHS.Sub(expectedRHS, big.NewInt(1))
	}
	declaredRHS, ok := new(big.Rat).SetString(cert.RHS)
	if !ok || !declaredRHS.IsInt() || declaredRHS.Num().Cmp(expectedRHS) != 0 {
		return fmt.Errorf("cg_cut: declared rhs %q != expected %s", cert.RHS, expectedRHS.String())
	}
	if cert.RawRHS != "" {
		declaredRaw, ok := new(big.Rat).SetString(cert.RawRHS)
		if !ok || declaredRaw.Cmp(rawRHS) != 0 {
			return fmt.Errorf("cg_cut: declared raw_rhs %q != expected %s", cert.RawRHS, rawRHS.RatString())
		}
	}
	return nil
}

// SolveLIA solves a conjunction of linear constraints with mixed integer/rational
// variables using Chvátal-Gomory / GCD cuts + Branch-and-Bound over exact Dual Simplex.
// There is NO variable-count cap. On UNSAT it emits an exact Farkas-leaf B&B/CG proof tree.
func SolveLIA(constraints []LinearConstraint, lits []int32, intVars map[string]bool, cfg LIAConfig) LIAResult {
	cfg = defaultLIAConfig(cfg)
	lra := NewLRASolver()
	coreSet := make(map[int32]bool)
	for _, lit := range lits {
		if lit >= 0 {
			coreSet[lit] = true
		}
	}

	// Load original constraints (split == into <= and >=).
	expanded := make([]LinearConstraint, 0, len(constraints))
	expandedLits := make([]int32, 0, len(constraints))
	for i, c := range constraints {
		var lit int32 = -1
		if i < len(lits) {
			lit = lits[i]
		}
		if c.Op == OpEQ {
			expanded = append(expanded,
				LinearConstraint{Coeffs: c.Coeffs.Clone(), Op: OpLE, RHS: new(big.Rat).Set(c.RHS)},
				LinearConstraint{Coeffs: c.Coeffs.Clone(), Op: OpGE, RHS: new(big.Rat).Set(c.RHS)},
			)
			expandedLits = append(expandedLits, lit, lit)
		} else {
			expanded = append(expanded, c)
			expandedLits = append(expandedLits, lit)
		}
	}

	var preCuts []*CGCutCert
	for i, c := range expanded {
		confl, cert := lra.Assert(c, expandedLits[i])
		if confl != nil {
			return LIAResult{
				Status: UNSAT,
				Proof:  &BBProofNode{Kind: "farkas", Farkas: cert},
				Core:   collectCoreFromProof(&BBProofNode{Kind: "farkas", Farkas: cert}, coreSet),
				Nodes:  1,
			}
		}
	}

	// Pre-pass: GCD Chvátal-Gomory cuts on every integer constraint (handles 2x+2y==3 in 1 step!).
	origActive := make([]activeConstraint, len(lra.active))
	copy(origActive, lra.active)
	for _, ac := range origActive {
		cutCert, cutC, ok := gcdCGCut(ac, intVars)
		if !ok {
			continue
		}
		preCuts = append(preCuts, cutCert)
		confl, farkas := lra.Assert(cutC, -2)
		if confl != nil {
			node := wrapCuts(preCuts, &BBProofNode{Kind: "farkas", Farkas: farkas})
			return LIAResult{
				Status: UNSAT,
				Proof:  node,
				Core:   collectCoreFromProof(node, coreSet),
				Nodes:  1,
				Cuts:   len(preCuts),
			}
		}
	}

	// Sort integer variable names for deterministic branching.
	intNames := make([]string, 0, len(intVars))
	for name, isInt := range intVars {
		if isInt {
			intNames = append(intNames, name)
		}
	}
	sort.Strings(intNames)

	nodes := 0
	cuts := len(preCuts)

	var bnb func(depth int) (Status, map[string]*big.Rat, *BBProofNode)
	bnb = func(depth int) (Status, map[string]*big.Rat, *BBProofNode) {
		nodes++
		if nodes > cfg.MaxNodes {
			return UNKNOWN, nil, nil
		}

		// Relax with Dual Simplex.
		confl, farkas, err := lra.CheckWithErr()
		if err != nil {
			return UNKNOWN, nil, nil
		}
		if confl != nil {
			return UNSAT, nil, &BBProofNode{Kind: "farkas", Farkas: farkas}
		}

		// Apply pure Gomory/CG cuts if available at this node.
		var nodeCuts []*CGCutCert
		for cutIter := 0; cutIter < cfg.MaxCutsPerNode; cutIter++ {
			model := lra.Model()
			added := false
			for _, name := range intNames {
				id, ok := lra.varIndex[name]
				if !ok {
					continue
				}
				v, exists := model[name]
				if !exists || v.IsInt() {
					continue
				}
				cutCert, cutC, ok := gomoryCut(lra, id, intVars)
				if !ok {
					continue
				}
				nodeCuts = append(nodeCuts, cutCert)
				cuts++
				if confl, farkas := lra.Assert(cutC, -2); confl != nil {
					return UNSAT, nil, wrapCuts(nodeCuts, &BBProofNode{Kind: "farkas", Farkas: farkas})
				}
				confl, farkas, err := lra.CheckWithErr()
				if err != nil {
					return UNKNOWN, nil, nil
				}
				if confl != nil {
					return UNSAT, nil, wrapCuts(nodeCuts, &BBProofNode{Kind: "farkas", Farkas: farkas})
				}
				added = true
				break
			}
			if !added {
				break
			}
		}

		model := lra.Model()

		// Choose most-fractional integer variable (closest to 0.5).
		branchVar := ""
		var branchVal *big.Rat
		bestDist := big.NewRat(1, 1)
		half := big.NewRat(1, 2)

		for _, name := range intNames {
			v, ok := model[name]
			if !ok {
				v = new(big.Rat)
				model[name] = v
			}
			if v.IsInt() {
				continue
			}
			frac := new(big.Rat).Sub(v, new(big.Rat).SetInt(floorRat(v)))
			dist := new(big.Rat).Sub(frac, half)
			dist.Abs(dist)
			if branchVar == "" || dist.Cmp(bestDist) < 0 {
				branchVar = name
				branchVal = new(big.Rat).Set(v)
				bestDist = dist
			}
		}

		if branchVar == "" {
			// Verify every constraint against the exact integer model.
			for _, c := range constraints {
				if !c.Eval(model) {
					return UNKNOWN, nil, nil
				}
			}
			return SAT, model, nil
		}

		fl := floorRat(branchVal)
		cl := ceilRat(branchVal)

		// Left branch: branchVar <= fl
		lra.Push()
		leftLvl := len(lra.frames) - 1
		var leftNode *BBProofNode
		var leftStatus Status
		var leftModel map[string]*big.Rat
		leftC := LinearConstraint{
			Coeffs: LinearExpr{branchVar: big.NewRat(1, 1)},
			Op:     OpLE,
			RHS:    new(big.Rat).SetInt(fl),
		}
		if confl, farkas := lra.Assert(leftC, -1); confl != nil {
			leftStatus = UNSAT
			leftNode = &BBProofNode{Kind: "farkas", Farkas: farkas}
		} else {
			leftStatus, leftModel, leftNode = bnb(depth + 1)
		}
		lra.Pop(leftLvl)

		if leftStatus == SAT {
			return SAT, leftModel, nil
		}
		if leftStatus == UNKNOWN {
			return UNKNOWN, nil, nil
		}

		// Right branch: branchVar >= cl
		lra.Push()
		rightLvl := len(lra.frames) - 1
		var rightNode *BBProofNode
		var rightStatus Status
		var rightModel map[string]*big.Rat
		rightC := LinearConstraint{
			Coeffs: LinearExpr{branchVar: big.NewRat(1, 1)},
			Op:     OpGE,
			RHS:    new(big.Rat).SetInt(cl),
		}
		if confl, farkas := lra.Assert(rightC, -1); confl != nil {
			rightStatus = UNSAT
			rightNode = &BBProofNode{Kind: "farkas", Farkas: farkas}
		} else {
			rightStatus, rightModel, rightNode = bnb(depth + 1)
		}
		lra.Pop(rightLvl)

		if rightStatus == SAT {
			return SAT, rightModel, nil
		}
		if rightStatus == UNKNOWN {
			return UNKNOWN, nil, nil
		}

		split := &BBProofNode{
			Kind:  "split",
			Var:   branchVar,
			Floor: fl.String(),
			Ceil:  cl.String(),
			Left:  leftNode,
			Right: rightNode,
		}
		return UNSAT, nil, wrapCuts(nodeCuts, split)
	}

	st, model, proof := bnb(0)
	if st == UNSAT {
		proof = wrapCuts(preCuts, proof)
		return LIAResult{
			Status: UNSAT,
			Proof:  proof,
			Core:   collectCoreFromProof(proof, coreSet),
			Nodes:  nodes,
			Cuts:   cuts,
		}
	}
	return LIAResult{
		Status: st,
		Model:  model,
		Nodes:  nodes,
		Cuts:   cuts,
	}
}

func wrapCuts(cuts []*CGCutCert, inner *BBProofNode) *BBProofNode {
	cur := inner
	for i := len(cuts) - 1; i >= 0; i-- {
		cur = &BBProofNode{
			Kind: "cg_cut",
			Cut:  cuts[i],
			Left: cur,
		}
	}
	return cur
}

func collectCoreFromProof(node *BBProofNode, validLits map[int32]bool) []int32 {
	seen := make(map[int32]bool)
	var out []int32
	var walk func(n *BBProofNode)
	walk = func(n *BBProofNode) {
		if n == nil {
			return
		}
		if n.Farkas != nil {
			for _, r := range n.Farkas.Rows {
				if r.Lit >= 0 && validLits[r.Lit] && !seen[r.Lit] {
					seen[r.Lit] = true
					out = append(out, r.Lit)
				}
			}
		}
		if n.Cut != nil {
			for _, r := range n.Cut.Rows {
				if r.Lit >= 0 && validLits[r.Lit] && !seen[r.Lit] {
					seen[r.Lit] = true
					out = append(out, r.Lit)
				}
			}
		}
		walk(n.Left)
		walk(n.Right)
	}
	walk(node)
	sort.Slice(out, func(i, j int) bool { return out[i] < out[j] })
	return out
}

// VerifyBBProof independently checks the structure and local validity of every
// Farkas leaf, Chvátal-Gomory cut, and integer split in a BBProofNode tree.
func VerifyBBProof(node *BBProofNode, intVars map[string]bool) error {
	if node == nil {
		return fmt.Errorf("bb_proof: nil node")
	}
	switch node.Kind {
	case "farkas":
		return VerifyFarkas(node.Farkas)
	case "cg_cut":
		if err := VerifyCGCut(node.Cut, intVars); err != nil {
			return err
		}
		return VerifyBBProof(node.Left, intVars)
	case "split":
		if !intVars[node.Var] {
			return fmt.Errorf("bb_proof: split on non-integer var %q", node.Var)
		}
		fl, ok1 := new(big.Int).SetString(node.Floor, 10)
		cl, ok2 := new(big.Int).SetString(node.Ceil, 10)
		if !ok1 || !ok2 {
			return fmt.Errorf("bb_proof: invalid split bounds %q / %q", node.Floor, node.Ceil)
		}
		if new(big.Int).Sub(cl, fl).Cmp(big.NewInt(1)) != 0 {
			return fmt.Errorf("bb_proof: split ceil %s != floor %s + 1", cl.String(), fl.String())
		}
		if err := VerifyBBProof(node.Left, intVars); err != nil {
			return fmt.Errorf("bb_proof left (%s<=%s): %w", node.Var, node.Floor, err)
		}
		if err := VerifyBBProof(node.Right, intVars); err != nil {
			return fmt.Errorf("bb_proof right (%s>=%s): %w", node.Var, node.Ceil, err)
		}
		return nil
	default:
		return fmt.Errorf("bb_proof: unknown node kind %q", node.Kind)
	}
}
