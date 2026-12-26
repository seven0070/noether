package vade

import (
	"fmt"
	"math/big"
	"strings"
)

// SynthesizeQuotientProof synthesizes a zero-Mathlib, pure core Lean 4 proof
// body for finite-quotient ring (Z/mZ) theorems, Diophantine mod-m obstructions,
// signed-Int CRT divisibility theorems, and prime-power (p -> p^2) lifts with
// zero AI calls.
//
// Every candidate is exhaustively verified over the finite quotient ring in Go
// before emitting Lean code, and Lean 4 + `#print axioms` still independently
// kernel-checks the resulting proof.
func SynthesizeQuotientProof(stmt string) (string, bool) {
	if body, ok := synthNatQuotient(stmt); ok {
		return body, true
	}
	if body, ok := synthIntCRTDivisibility(stmt); ok {
		return body, true
	}
	return "", false
}

func powIntBound(base, exp, limit int) (int, bool) {
	res := 1
	for i := 0; i < exp; i++ {
		if base > 0 && res > limit/base {
			return 0, false
		}
		res *= base
	}
	return res, res <= limit
}

func gcdInt(a, b int) int {
	for b != 0 {
		a, b = b, a%b
	}
	if a < 0 {
		return -a
	}
	return a
}

func lcmInt(a, b int) int {
	if a == 0 || b == 0 {
		return 0
	}
	return (a / gcdInt(a, b)) * b
}

type primePowFactor struct {
	prime int
	power int
}

func factorPrimePowers(m int) []primePowFactor {
	var out []primePowFactor
	n := m
	for d := 2; d*d <= n; d++ {
		if n%d == 0 {
			pw := 1
			for n%d == 0 {
				pw *= d
				n /= d
			}
			out = append(out, primePowFactor{prime: d, power: pw})
		}
	}
	if n > 1 {
		out = append(out, primePowFactor{prime: n, power: n})
	}
	return out
}

func isPureNatPolyArith(node arithNode, allowMod bool) bool {
	switch n := node.(type) {
	case intLit, varRef:
		return true
	case binArith:
		switch n.op {
		case tokPlus, tokStar:
			return isPureNatPolyArith(n.left, allowMod) && isPureNatPolyArith(n.right, allowMod)
		case tokCaret:
			expLit, ok := n.right.(intLit)
			if !ok || expLit.val.Sign() < 0 || expLit.val.Cmp(big.NewInt(12)) > 0 {
				return false
			}
			return isPureNatPolyArith(n.left, allowMod)
		case tokPercent:
			if !allowMod {
				return false
			}
			modLit, ok := n.right.(intLit)
			if !ok || !modLit.val.IsInt64() {
				return false
			}
			mv := modLit.val.Int64()
			if mv < 2 || mv > 64 {
				return false
			}
			return isPureNatPolyArith(n.left, allowMod)
		default:
			return false
		}
	default:
		return false
	}
}

func isPureNatPolyProp(node propNode, allowMod bool) bool {
	switch n := node.(type) {
	case constProp:
		return true
	case notProp:
		return isPureNatPolyProp(n.sub, allowMod)
	case binProp:
		return isPureNatPolyProp(n.left, allowMod) && isPureNatPolyProp(n.right, allowMod)
	case cmpProp:
		return isPureNatPolyArith(n.left, allowMod) && isPureNatPolyArith(n.right, allowMod)
	default:
		return false
	}
}

func collectNatModuli(node propNode, out *[]int) {
	var visitArith func(a arithNode)
	visitArith = func(a arithNode) {
		switch x := a.(type) {
		case binArith:
			if x.op == tokPercent {
				if ml, ok := x.right.(intLit); ok && ml.val.IsInt64() {
					mv := int(ml.val.Int64())
					if mv >= 2 {
						*out = append(*out, mv)
					}
				}
			}
			visitArith(x.left)
			visitArith(x.right)
		}
	}
	switch n := node.(type) {
	case notProp:
		collectNatModuli(n.sub, out)
	case binProp:
		collectNatModuli(n.left, out)
		collectNatModuli(n.right, out)
	case cmpProp:
		visitArith(n.left)
		visitArith(n.right)
	}
}

// allVarsUnderMod reports whether every variable occurrence in node sits inside
// a `% m` subexpression, ensuring Z/MZ reduction is algebraically valid.
func allVarsUnderMod(node propNode) bool {
	var checkArith func(a arithNode, underMod bool) bool
	checkArith = func(a arithNode, underMod bool) bool {
		switch x := a.(type) {
		case intLit:
			return true
		case varRef:
			return underMod
		case binArith:
			if x.op == tokPercent {
				return checkArith(x.left, true) && checkArith(x.right, true)
			}
			return checkArith(x.left, underMod) && checkArith(x.right, underMod)
		default:
			return false
		}
	}
	switch n := node.(type) {
	case constProp:
		return true
	case notProp:
		return allVarsUnderMod(n.sub)
	case binProp:
		return allVarsUnderMod(n.left) && allVarsUnderMod(n.right)
	case cmpProp:
		return checkArith(n.left, false) && checkArith(n.right, false)
	default:
		return false
	}
}

func renderQuotArith(node arithNode, varMap map[string]string, isInt bool) string {
	switch n := node.(type) {
	case intLit:
		return n.val.String()
	case varRef:
		if rep, ok := varMap[n.name]; ok {
			return rep
		}
		return n.name
	case negArith:
		return "(-" + renderQuotArith(n.sub, varMap, isInt) + ")"
	case binArith:
		l := renderQuotArith(n.left, varMap, isInt)
		r := renderQuotArith(n.right, varMap, isInt)
		var op string
		switch n.op {
		case tokPlus:
			op = "+"
		case tokMinus:
			op = "-"
		case tokStar:
			op = "*"
		case tokPercent:
			op = "%"
		case tokCaret:
			op = "^"
		default:
			return ""
		}
		return fmt.Sprintf("(%s %s %s)", l, op, r)
	default:
		return ""
	}
}

func renderQuotProp(node propNode, varMap map[string]string) string {
	switch n := node.(type) {
	case constProp:
		if bool(n) {
			return "True"
		}
		return "False"
	case notProp:
		return "(¬ " + renderQuotProp(n.sub, varMap) + ")"
	case binProp:
		l := renderQuotProp(n.left, varMap)
		r := renderQuotProp(n.right, varMap)
		var op string
		switch n.op {
		case tokAnd:
			op = "∧"
		case tokOr:
			op = "∨"
		case tokArrow:
			op = "→"
		case tokIff:
			op = "↔"
		}
		return fmt.Sprintf("(%s %s %s)", l, op, r)
	case cmpProp:
		l := renderQuotArith(n.left, varMap, false)
		r := renderQuotArith(n.right, varMap, false)
		var op string
		switch n.op {
		case tokEq:
			op = "="
		case tokNeq:
			op = "≠"
		case tokLt:
			op = "<"
		case tokLe:
			op = "≤"
		case tokGt:
			op = ">"
		case tokGe:
			op = "≥"
		}
		return fmt.Sprintf("(%s %s %s)", l, op, r)
	default:
		return ""
	}
}

func checkAllResidues(order []string, mod int, fn func(env map[string]*big.Int) bool) bool {
	env := make(map[string]*big.Int, len(order))
	for _, v := range order {
		env[v] = new(big.Int)
	}
	var dfs func(idx int) bool
	dfs = func(idx int) bool {
		if idx == len(order) {
			return fn(env)
		}
		for r := int64(0); r < int64(mod); r++ {
			env[order[idx]].SetInt64(r)
			if !dfs(idx + 1) {
				return false
			}
		}
		return true
	}
	return dfs(0)
}

func synthNatQuotient(stmt string) (string, bool) {
	toks, err := lexCex(stmt)
	if err != nil {
		return "", false
	}
	p := &cexParser{toks: toks, vars: make(map[string]bool)}
	order, err := p.parseQuantifiersOfType("Nat")
	if err != nil || len(order) == 0 || len(order) > 3 {
		return "", false
	}
	for _, v := range order {
		p.vars[v] = true
	}
	body, err := p.parseIff()
	if err != nil || p.peek().kind != tokEOF {
		return "", false
	}
	if !isPureNatPolyProp(body, true) {
		return "", false
	}

	// Sub-engine 1A: Prime-Power Lift (P % p = 0 -> Q % p^2 = 0).
	if proof, ok := synthNatPrimePowerLift(order, body); ok {
		return proof, true
	}

	// Sub-engine 1B: Direct Z/MZ quotient reduction when all variables sit under `% m`.
	var moduli []int
	collectNatModuli(body, &moduli)
	if len(moduli) > 0 && allVarsUnderMod(body) {
		M := 1
		seenMod := make(map[int]bool)
		uniqueMods := make([]int, 0, len(moduli))
		for _, m := range moduli {
			M = lcmInt(M, m)
			if M > 64 {
				M = 0
				break
			}
			if !seenMod[m] {
				seenMod[m] = true
				uniqueMods = append(uniqueMods, m)
			}
		}
		if M >= 2 {
			if _, ok := powIntBound(M, len(order), 1024); ok {
				holds := checkAllResidues(order, M, func(env map[string]*big.Int) bool {
					v, eerr := body.eval(env)
					return eerr == nil && v
				})
				if holds {
					return emitNatDirectModProof(order, body, M, uniqueMods), true
				}
			}
		}
	}

	// Sub-engine 1C: Diophantine mod-m obstruction for `LHS ≠ RHS`.
	if cmp, ok := body.(cmpProp); ok && cmp.op == tokNeq && isPureNatPolyArith(cmp.left, false) && isPureNatPolyArith(cmp.right, false) {
		for _, m := range []int{2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12} {
			if _, ok := powIntBound(m, len(order), 512); !ok {
				continue
			}
			bigM := big.NewInt(int64(m))
			blocked := checkAllResidues(order, m, func(env map[string]*big.Int) bool {
				lv, err1 := cmp.left.eval(env)
				rv, err2 := cmp.right.eval(env)
				if err1 != nil || err2 != nil {
					return false
				}
				return new(big.Int).Rem(lv, bigM).Cmp(new(big.Int).Rem(rv, bigM)) != 0
			})
			if blocked {
				return emitNatDiophantineObstructionProof(order, cmp.left, cmp.right, m), true
			}
		}
	}

	return "", false
}

func emitNatDirectModProof(order []string, body propNode, M int, uniqueMods []int) string {
	var sb strings.Builder
	fmt.Fprintf(&sb, "intro %s\n", strings.Join(order, " "))
	varMap := make(map[string]string, len(order))
	binders := make([]string, len(order))
	args := make([]string, len(order))
	extraSimp := make([]string, 0)

	for i, v := range order {
		rn := fmt.Sprintf("_r%d", i)
		hn := fmt.Sprintf("_hm%d", i)
		varMap[v] = rn + ".val"
		binders[i] = rn
		args[i] = fmt.Sprintf("⟨%s %% %d, %s⟩", v, M, hn)
		fmt.Fprintf(&sb, "have %s : %s %% %d < %d := Nat.mod_lt %s (by decide)\n", hn, v, M, M, v)
		for _, m := range uniqueMods {
			if m != M {
				dn := fmt.Sprintf("_hd%d_%d", i, m)
				fmt.Fprintf(&sb, "have %s : (%s %% %d) %% %d = %s %% %d := by omega\n", dn, v, M, m, v, m)
				extraSimp = append(extraSimp, dn)
			}
		}
	}

	finProp := renderQuotProp(body, varMap)
	fmt.Fprintf(&sb, "have _hfin : ∀ %s : Fin %d, %s := by decide\n", strings.Join(binders, " "), M, finProp)
	fmt.Fprintf(&sb, "have _h := _hfin %s\n", strings.Join(args, " "))
	simpList := append([]string{"Nat.pow_mod", "Nat.mul_mod", "Nat.add_mod", "Nat.mod_mod"}, extraSimp...)
	fmt.Fprintf(&sb, "simpa only [%s] using _h", strings.Join(simpList, ", "))
	return sb.String()
}

func emitNatDiophantineObstructionProof(order []string, lhs, rhs arithNode, m int) string {
	var sb strings.Builder
	fmt.Fprintf(&sb, "intro %s _heq\n", strings.Join(order, " "))
	idMap := make(map[string]string, len(order))
	varMap := make(map[string]string, len(order))
	binders := make([]string, len(order))
	args := make([]string, len(order))
	for i, v := range order {
		idMap[v] = v
		rn := fmt.Sprintf("_r%d", i)
		hn := fmt.Sprintf("_hm%d", i)
		varMap[v] = rn + ".val"
		binders[i] = rn
		args[i] = fmt.Sprintf("⟨%s %% %d, %s⟩", v, m, hn)
	}

	lOrig := renderQuotArith(lhs, idMap, false)
	rOrig := renderQuotArith(rhs, idMap, false)
	lFin := renderQuotArith(lhs, varMap, false)
	rFin := renderQuotArith(rhs, varMap, false)

	fmt.Fprintf(&sb, "have _hmod : %s %% %d = %s %% %d := congrArg (· %% %d) _heq\n", lOrig, m, rOrig, m, m)
	for i, v := range order {
		fmt.Fprintf(&sb, "have _hm%d : %s %% %d < %d := Nat.mod_lt %s (by decide)\n", i, v, m, m, v)
	}
	fmt.Fprintf(&sb, "have _hfin : ∀ %s : Fin %d, %s %% %d ≠ %s %% %d := by decide\n", strings.Join(binders, " "), m, lFin, m, rFin, m)
	fmt.Fprintf(&sb, "have _h := _hfin %s\n", strings.Join(args, " "))
	fmt.Fprintf(&sb, "have _h' : %s %% %d ≠ %s %% %d := by\n", lOrig, m, rOrig, m)
	sb.WriteString("  simpa only [Nat.pow_mod, Nat.mul_mod, Nat.add_mod, Nat.mod_mod] using _h\n")
	sb.WriteString("exact _h' _hmod")
	return sb.String()
}

func extractZeroModCmp(node propNode) (expr arithNode, mod int, ok bool) {
	cmp, isCmp := node.(cmpProp)
	if !isCmp || cmp.op != tokEq {
		return nil, 0, false
	}
	rl, okR := cmp.right.(intLit)
	if !okR || rl.val.Sign() != 0 {
		return nil, 0, false
	}
	ba, okB := cmp.left.(binArith)
	if !okB || ba.op != tokPercent {
		return nil, 0, false
	}
	ml, okM := ba.right.(intLit)
	if !okM || !ml.val.IsInt64() {
		return nil, 0, false
	}
	mv := int(ml.val.Int64())
	if mv < 2 {
		return nil, 0, false
	}
	if !isPureNatPolyArith(ba.left, false) {
		return nil, 0, false
	}
	return ba.left, mv, true
}

func synthNatPrimePowerLift(order []string, body propNode) (string, bool) {
	if len(order) == 0 || len(order) > 2 {
		return "", false
	}
	imp, ok := body.(binProp)
	if !ok || imp.op != tokArrow {
		return "", false
	}
	lhsExpr, p, ok1 := extractZeroModCmp(imp.left)
	rhsExpr, p2, ok2 := extractZeroModCmp(imp.right)
	if !ok1 || !ok2 || p < 2 || p > 13 || p2 != p*p {
		return "", false
	}
	bigP := big.NewInt(int64(p))
	bigP2 := big.NewInt(int64(p2))

	// Check 1: lhsExpr(x) % p == 0 implies all coordinates x_i == 0 mod p.
	forcesZero := checkAllResidues(order, p, func(env map[string]*big.Int) bool {
		lv, err := lhsExpr.eval(env)
		if err != nil {
			return false
		}
		if new(big.Int).Rem(lv, bigP).Sign() != 0 {
			return true
		}
		for _, v := range order {
			if env[v].Sign() != 0 {
				return false
			}
		}
		return true
	})
	if !forcesZero {
		return "", false
	}

	// Check 2: rhsExpr(p * x) % p^2 == 0 for all x in (Z/pZ)^k.
	liftsClean := checkAllResidues(order, p, func(env map[string]*big.Int) bool {
		scaled := make(map[string]*big.Int, len(order))
		for _, v := range order {
			scaled[v] = new(big.Int).Mul(bigP, env[v])
		}
		rv, err := rhsExpr.eval(scaled)
		if err != nil {
			return false
		}
		return new(big.Int).Rem(rv, bigP2).Sign() == 0
	})
	if !liftsClean {
		return "", false
	}

	var sb strings.Builder
	fmt.Fprintf(&sb, "intro %s _himp\n", strings.Join(order, " "))
	varMap := make(map[string]string, len(order))
	scaledMap := make(map[string]string, len(order))
	binders := make([]string, len(order))
	args := make([]string, len(order))
	zeroConjs := make([]string, len(order))
	varResNames := make([]string, len(order))
	divArgs := make([]string, len(order))
	rwNames := make([]string, len(order))
	mulModNames := make([]string, len(order))

	for i, v := range order {
		rn := fmt.Sprintf("_r%d", i)
		varMap[v] = rn + ".val"
		scaledMap[v] = fmt.Sprintf("(%d * %s.val)", p, rn)
		binders[i] = rn
		args[i] = fmt.Sprintf("⟨%s %% %d, _hm%d⟩", v, p, i)
		zeroConjs[i] = fmt.Sprintf("%s.val = 0", rn)
		varResNames[i] = fmt.Sprintf("_hz%d", i)
		divArgs[i] = fmt.Sprintf("⟨(%s / %d) %% %d, _hu%d⟩", v, p, p, i)
		rwNames[i] = fmt.Sprintf("_hdiv%d", i)
		mulModNames[i] = fmt.Sprintf("_hpm%d", i)
		fmt.Fprintf(&sb, "have _hm%d : %s %% %d < %d := Nat.mod_lt %s (by decide)\n", i, v, p, p, v)
	}

	lFin := renderQuotArith(lhsExpr, varMap, false)
	fmt.Fprintf(&sb, "have _hfin : ∀ %s : Fin %d, %s %% %d = 0 → %s := by decide\n",
		strings.Join(binders, " "), p, lFin, p, strings.Join(zeroConjs, " ∧ "))

	if len(order) == 1 {
		fmt.Fprintf(&sb, "have %s := _hfin %s (by simpa only [Nat.pow_mod, Nat.mul_mod, Nat.add_mod, Nat.mod_mod] using _himp)\n",
			varResNames[0], args[0])
	} else {
		fmt.Fprintf(&sb, "have ⟨%s⟩ := _hfin %s (by simpa only [Nat.pow_mod, Nat.mul_mod, Nat.add_mod, Nat.mod_mod] using _himp)\n",
			strings.Join(varResNames, ", "), strings.Join(args, " "))
	}
	fmt.Fprintf(&sb, "dsimp only at %s\n", strings.Join(varResNames, " "))
	for i, v := range order {
		fmt.Fprintf(&sb, "have %s : %s = %d * (%s / %d) := by omega\n", rwNames[i], v, p, v, p)
	}
	fmt.Fprintf(&sb, "rw [%s]\n", strings.Join(rwNames, ", "))
	for i, v := range order {
		fmt.Fprintf(&sb, "have _hu%d : (%s / %d) %% %d < %d := Nat.mod_lt (%s / %d) (by decide)\n", i, v, p, p, p, v, p)
	}
	rScaled := renderQuotArith(rhsExpr, scaledMap, false)
	fmt.Fprintf(&sb, "have _hfin2 : ∀ %s : Fin %d, %s %% %d = 0 := by decide\n",
		strings.Join(binders, " "), p, rScaled, p2)
	fmt.Fprintf(&sb, "have _h2 := _hfin2 %s\n", strings.Join(divArgs, " "))
	for i, v := range order {
		fmt.Fprintf(&sb, "have %s : (%d * ((%s / %d) %% %d)) %% %d = (%d * (%s / %d)) %% %d := by omega\n",
			mulModNames[i], p, v, p, p, p2, p, v, p, p2)
	}
	simpList := append([]string{"Nat.pow_mod", "Nat.mul_mod", "Nat.add_mod", "Nat.mod_mod"}, mulModNames...)
	fmt.Fprintf(&sb, "simpa only [%s] using _h2", strings.Join(simpList, ", "))
	return sb.String(), true
}

func isPureIntPolyArith(node arithNode) bool {
	switch n := node.(type) {
	case intLit, varRef:
		return true
	case negArith:
		return isPureIntPolyArith(n.sub)
	case binArith:
		switch n.op {
		case tokPlus, tokMinus, tokStar:
			return isPureIntPolyArith(n.left) && isPureIntPolyArith(n.right)
		default:
			return false
		}
	default:
		return false
	}
}

func intEmod(x, m *big.Int) *big.Int {
	r := new(big.Int).Rem(x, m)
	if r.Sign() < 0 {
		r.Add(r, m)
	}
	return r
}

func synthIntCRTDivisibility(stmt string) (string, bool) {
	if !strings.Contains(stmt, "Int") || !strings.Contains(stmt, "∣") {
		return "", false
	}
	toks, err := lexCex(stmt)
	if err != nil {
		return "", false
	}
	p := &cexParser{toks: toks, vars: make(map[string]bool), signed: true, allowCasts: true}
	order, err := p.parseQuantifiersOfType("Int")
	if err != nil || len(order) == 0 || len(order) > 3 {
		return "", false
	}
	for _, v := range order {
		p.vars[v] = true
	}
	body, err := p.parseIff()
	if err != nil || p.peek().kind != tokEOF {
		return "", false
	}

	var hyp propNode
	var goalNode propNode = body
	if imp, ok := body.(binProp); ok && imp.op == tokArrow {
		hyp = imp.left
		goalNode = imp.right
	}

	goalDvd, ok := goalNode.(dvdProp)
	if !ok {
		return "", false
	}
	modLit, okM := goalDvd.left.(intLit)
	if !okM || !modLit.val.IsInt64() {
		return "", false
	}
	M := int(modLit.val.Int64())
	if M < 2 || M > 1000 || !isPureIntPolyArith(goalDvd.right) {
		return "", false
	}

	// Validate hypothesis shape (none, equation `hL = hR`, or divisibility `D ∣ hExpr`).
	var (
		hypKind string // "", "eq", "dvd"
		hypL    arithNode
		hypR    arithNode
		hypD    int
	)
	if hyp != nil {
		switch h := hyp.(type) {
		case cmpProp:
			if h.op != tokEq || !isPureIntPolyArith(h.left) || !isPureIntPolyArith(h.right) {
				return "", false
			}
			hypKind = "eq"
			hypL, hypR = h.left, h.right
		case dvdProp:
			dl, okD := h.left.(intLit)
			if !okD || !dl.val.IsInt64() || !isPureIntPolyArith(h.right) {
				return "", false
			}
			dVal := int(dl.val.Int64())
			if dVal < 2 || dVal > 64 {
				return "", false
			}
			hypKind = "dvd"
			hypD = dVal
			hypL = h.right
		default:
			return "", false
		}
	}

	factors := factorPrimePowers(M)
	if len(factors) == 0 {
		return "", false
	}

	type crtPlan struct {
		targetMod int // q = p^e
		checkMod  int // Q (either q or q*p lift, or hypD)
	}
	plans := make([]crtPlan, 0, len(factors))

	for _, f := range factors {
		q := f.power
		var candQs []int
		if hypKind == "dvd" {
			if hypD%q != 0 && q%hypD != 0 {
				return "", false
			}
			// Check at Q = lcm(q, hypD) so both hypothesis and target reduce cleanly.
			candQs = []int{lcmInt(q, hypD)}
		} else {
			candQs = []int{q}
			if q*f.prime <= 32 {
				candQs = append(candQs, q*f.prime)
			}
		}

		chosenQ := 0
		bigQTarget := big.NewInt(int64(q))
		for _, Q := range candQs {
			if _, ok := powIntBound(Q, len(order), 512); !ok {
				continue
			}
			bigQ := big.NewInt(int64(Q))
			holds := checkAllResidues(order, Q, func(env map[string]*big.Int) bool {
				switch hypKind {
				case "eq":
					lv, e1 := hypL.eval(env)
					rv, e2 := hypR.eval(env)
					if e1 != nil || e2 != nil {
						return false
					}
					if intEmod(lv, bigQ).Cmp(intEmod(rv, bigQ)) != 0 {
						return true
					}
				case "dvd":
					lv, e1 := hypL.eval(env)
					if e1 != nil {
						return false
					}
					if intEmod(lv, big.NewInt(int64(hypD))).Sign() != 0 {
						return true
					}
				}
				tv, et := goalDvd.right.eval(env)
				if et != nil {
					return false
				}
				return intEmod(tv, bigQTarget).Sign() == 0
			})
			if holds {
				chosenQ = Q
				break
			}
		}
		if chosenQ == 0 {
			return "", false
		}
		plans = append(plans, crtPlan{targetMod: q, checkMod: chosenQ})
	}

	var sb strings.Builder
	if hypKind == "" {
		fmt.Fprintf(&sb, "intro %s\n", strings.Join(order, " "))
	} else {
		fmt.Fprintf(&sb, "intro %s _hhyp\n", strings.Join(order, " "))
	}
	sb.WriteString("rw [Int.dvd_iff_emod_eq_zero]\n")
	if hypKind == "dvd" {
		sb.WriteString("rw [Int.dvd_iff_emod_eq_zero] at _hhyp\n")
	}

	idMap := make(map[string]string, len(order))
	for _, v := range order {
		idMap[v] = v
	}
	targetOrig := renderQuotArith(goalDvd.right, idMap, true)

	for idx, pl := range plans {
		q := pl.targetMod
		Q := pl.checkMod
		fmt.Fprintf(&sb, "have _hq%d : %s %% %d = 0 := by\n", idx, targetOrig, q)

		varMap := make(map[string]string, len(order))
		binders := make([]string, len(order))
		args := make([]string, len(order))
		coeNames := make([]string, len(order))
		redNames := make([]string, len(order))
		for i, v := range order {
			rn := fmt.Sprintf("_r%d", i)
			varMap[v] = fmt.Sprintf("(%s.val : Int)", rn)
			binders[i] = rn
			args[i] = fmt.Sprintf("⟨(%s %% %d).toNat, _hn%d⟩", v, Q, i)
			coeNames[i] = fmt.Sprintf("_he%d", i)
			redNames[i] = fmt.Sprintf("_hr%d", i)
		}

		if hypKind == "eq" {
			lOrig := renderQuotArith(hypL, idMap, true)
			rOrig := renderQuotArith(hypR, idMap, true)
			fmt.Fprintf(&sb, "  have _hm : %s %% %d = %s %% %d := congrArg (· %% %d) _hhyp\n", lOrig, Q, rOrig, Q, Q)
		}
		for i, v := range order {
			fmt.Fprintf(&sb, "  have _hn%d : (%s %% %d).toNat < %d := by omega\n", i, v, Q, Q)
		}

		targetFin := renderQuotArith(goalDvd.right, varMap, true)
		var finClaim string
		switch hypKind {
		case "":
			finClaim = fmt.Sprintf("%s %% %d = 0", targetFin, q)
		case "eq":
			lFin := renderQuotArith(hypL, varMap, true)
			rFin := renderQuotArith(hypR, varMap, true)
			finClaim = fmt.Sprintf("%s %% %d = %s %% %d → %s %% %d = 0", lFin, Q, rFin, Q, targetFin, q)
		case "dvd":
			hFin := renderQuotArith(hypL, varMap, true)
			finClaim = fmt.Sprintf("%s %% %d = 0 → %s %% %d = 0", hFin, hypD, targetFin, q)
		}
		fmt.Fprintf(&sb, "  have _hfin : ∀ %s : Fin %d, %s := by decide\n", strings.Join(binders, " "), Q, finClaim)
		fmt.Fprintf(&sb, "  have _h := _hfin %s\n", strings.Join(args, " "))
		for i, v := range order {
			fmt.Fprintf(&sb, "  have %s : ((%s %% %d).toNat : Int) = %s %% %d := Int.toNat_of_nonneg (Int.emod_nonneg %s (by decide))\n",
				coeNames[i], v, Q, v, Q, v)
		}
		fmt.Fprintf(&sb, "  simp only [%s] at _h\n", strings.Join(coeNames, ", "))

		var hypRedNames []string
		if hypKind == "dvd" && hypD != Q {
			for i, v := range order {
				rn := fmt.Sprintf("_hhr%d", i)
				fmt.Fprintf(&sb, "  have %s : (%s %% %d) %% %d = %s %% %d := by omega\n", rn, v, Q, hypD, v, hypD)
				hypRedNames = append(hypRedNames, rn)
			}
		}

		if Q != q {
			for i, v := range order {
				fmt.Fprintf(&sb, "  have %s : (%s %% %d) %% %d = %s %% %d := by omega\n", redNames[i], v, Q, q, v, q)
			}
		}

		baseSimp := []string{"Int.add_emod", "Int.mul_emod", "Int.sub_emod", "Int.neg_emod", "Int.emod_emod"}
		targetSimp := append([]string{}, baseSimp...)
		if Q != q {
			targetSimp = append(targetSimp, redNames...)
		}

		switch hypKind {
		case "":
			fmt.Fprintf(&sb, "  simpa only [%s] using _h\n", strings.Join(targetSimp, ", "))
		case "eq":
			fmt.Fprintf(&sb, "  have _hres := _h (by simpa only [%s] using _hm)\n", strings.Join(baseSimp, ", "))
			fmt.Fprintf(&sb, "  simpa only [%s] using _hres\n", strings.Join(targetSimp, ", "))
		case "dvd":
			hSimp := append([]string{}, baseSimp...)
			hSimp = append(hSimp, hypRedNames...)
			fmt.Fprintf(&sb, "  have _hres := _h (by simpa only [%s] using _hhyp)\n", strings.Join(hSimp, ", "))
			fmt.Fprintf(&sb, "  simpa only [%s] using _hres\n", strings.Join(targetSimp, ", "))
		}
	}

	if len(plans) == 1 && plans[0].targetMod == M {
		sb.WriteString("exact _hq0")
	} else {
		sb.WriteString("omega")
	}
	return sb.String(), true
}
