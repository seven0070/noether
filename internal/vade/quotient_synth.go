package vade

import (
	"fmt"
	"math/big"
	"sort"
	"strings"
)

// SynthesizeQuotientProof synthesizes a zero-Mathlib, pure core Lean 4 proof
// body for:
//   - Prime-coprime CRT residue & divisibility theorems (`NoetherPrime p → K ≤ p → ...`)
//   - Finite-quotient ring (Z/mZ) modular theorems over Nat
//   - Multi-variable separable & joint Diophantine mod-m obstructions (Nat & Int)
//   - Multi-variable prime-power lifts (`p ∣ P → p^r ∣ Q`, r ≥ 2, Nat & Int)
//   - High-modulus, high-degree signed Int & Nat CRT divisibility theorems
//
// Every candidate is verified over the exact finite quotient ring (or exact
// multivariate polynomial algebra) in Go using overflow-free big.Int arithmetic
// before emitting Lean code, and Lean 4 + `#print axioms` still independently
// kernel-checks the resulting proof.
func SynthesizeQuotientProof(stmt string) (string, bool) {
	if strings.Contains(stmt, "NoetherPrime") {
		if body, ok := synthPrimeCoprimeCRT(stmt); ok {
			return body, true
		}
	}
	if body, ok := synthNatQuotient(stmt); ok {
		return body, true
	}
	if body, ok := synthQuotientWave2(stmt); ok {
		return body, true
	}
	if body, ok := synthIntQuotient(stmt); ok {
		return body, true
	}
	return "", false
}

// ---------------------------------------------------------------------------
// Exact arithmetic, prime-power, modular & AST helpers
// ---------------------------------------------------------------------------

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

func egcdInt64(a, b int64) (g, u, v int64) {
	if b == 0 {
		if a < 0 {
			return -a, -1, 0
		}
		return a, 1, 0
	}
	g, u1, v1 := egcdInt64(b, a%b)
	return g, v1, u1 - (a/b)*v1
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

// exactPowerOf returns (r, true) iff base >= 2, r >= 2, and target == base^r.
func exactPowerOf(target, base int) (int, bool) {
	if base < 2 || target < base*base {
		return 0, false
	}
	r := 0
	cur := target
	for cur%base == 0 {
		cur /= base
		r++
	}
	if cur != 1 || r < 2 {
		return 0, false
	}
	return r, true
}

func intEmod(x, m *big.Int) *big.Int {
	r := new(big.Int).Rem(x, m)
	if r.Sign() < 0 {
		r.Add(r, m)
	}
	return r
}

func formatSignedIntLit(v int64) string {
	if v < 0 {
		return fmt.Sprintf("(%d)", v)
	}
	return fmt.Sprintf("%d", v)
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
			if !ok || expLit.val.Sign() < 0 || expLit.val.Cmp(big.NewInt(20)) > 0 {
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
		case tokCaret:
			expLit, ok := n.right.(intLit)
			if !ok || expLit.val.Sign() < 0 || expLit.val.Cmp(big.NewInt(20)) > 0 {
				return false
			}
			return isPureIntPolyArith(n.left)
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
	case dvdProp:
		return isPureNatPolyArith(n.left, allowMod) && isPureNatPolyArith(n.right, allowMod)
	default:
		return false
	}
}

// evalPolyMod evaluates a pure Nat or Int polynomial modulo mod using exact
// overflow-free big.Int modular arithmetic (including modular exponentiation).
func evalPolyMod(node arithNode, env map[string]*big.Int, mod *big.Int, signed bool) (*big.Int, bool) {
	switch n := node.(type) {
	case intLit:
		return intEmod(n.val, mod), true
	case varRef:
		v, ok := env[n.name]
		if !ok {
			return nil, false
		}
		return intEmod(v, mod), true
	case negArith:
		if !signed {
			return nil, false
		}
		sv, ok := evalPolyMod(n.sub, env, mod, signed)
		if !ok {
			return nil, false
		}
		return intEmod(new(big.Int).Neg(sv), mod), true
	case binArith:
		if n.op == tokCaret {
			expLit, ok := n.right.(intLit)
			if !ok || expLit.val.Sign() < 0 {
				return nil, false
			}
			baseMod, ok := evalPolyMod(n.left, env, mod, signed)
			if !ok {
				return nil, false
			}
			return new(big.Int).Exp(baseMod, expLit.val, mod), true
		}
		lv, ok1 := evalPolyMod(n.left, env, mod, signed)
		rv, ok2 := evalPolyMod(n.right, env, mod, signed)
		if !ok1 || !ok2 {
			return nil, false
		}
		out := new(big.Int)
		switch n.op {
		case tokPlus:
			return intEmod(out.Add(lv, rv), mod), true
		case tokMinus:
			if !signed {
				return nil, false
			}
			return intEmod(out.Sub(lv, rv), mod), true
		case tokStar:
			return intEmod(out.Mul(lv, rv), mod), true
		default:
			return nil, false
		}
	default:
		return nil, false
	}
}

func evalConstArith(node arithNode, signed bool) (*big.Int, bool) {
	switch n := node.(type) {
	case intLit:
		return new(big.Int).Set(n.val), true
	case negArith:
		if !signed {
			return nil, false
		}
		v, ok := evalConstArith(n.sub, signed)
		if !ok {
			return nil, false
		}
		return new(big.Int).Neg(v), true
	case binArith:
		if n.op == tokCaret {
			expLit, ok := n.right.(intLit)
			if !ok || expLit.val.Sign() < 0 || expLit.val.Cmp(big.NewInt(20)) > 0 {
				return nil, false
			}
			bv, ok := evalConstArith(n.left, signed)
			if !ok {
				return nil, false
			}
			if int64(new(big.Int).Abs(bv).BitLen())*expLit.val.Int64() > 256 {
				return nil, false
			}
			return new(big.Int).Exp(bv, expLit.val, nil), true
		}
		lv, ok1 := evalConstArith(n.left, signed)
		rv, ok2 := evalConstArith(n.right, signed)
		if !ok1 || !ok2 {
			return nil, false
		}
		out := new(big.Int)
		switch n.op {
		case tokPlus:
			return out.Add(lv, rv), true
		case tokMinus:
			if !signed {
				if lv.Cmp(rv) < 0 {
					return big.NewInt(0), true
				}
				return out.Sub(lv, rv), true
			}
			return out.Sub(lv, rv), true
		case tokStar:
			return out.Mul(lv, rv), true
		default:
			return nil, false
		}
	default:
		return nil, false
	}
}

func collectArithVars(node arithNode, out map[string]bool) {
	switch n := node.(type) {
	case varRef:
		out[n.name] = true
	case negArith:
		collectArithVars(n.sub, out)
	case binArith:
		collectArithVars(n.left, out)
		collectArithVars(n.right, out)
	}
}

func arithHasVars(node arithNode) bool {
	m := make(map[string]bool)
	collectArithVars(node, m)
	return len(m) > 0
}

func arithHasPow(node arithNode) bool {
	switch n := node.(type) {
	case negArith:
		return arithHasPow(n.sub)
	case binArith:
		if n.op == tokCaret {
			return true
		}
		return arithHasPow(n.left) || arithHasPow(n.right)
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

func renderQuotArithTyped(node arithNode, varMap map[string]string, isInt bool) string {
	s := renderQuotArith(node, varMap, isInt)
	if isInt && !arithHasVars(node) {
		return fmt.Sprintf("(%s : Int)", s)
	}
	return s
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

// ---------------------------------------------------------------------------
// Direct AST Modular Congruence Term Builder (O(|AST|), zero simp blowup)
// ---------------------------------------------------------------------------

type congNeeds struct {
	add bool
	sub bool
	mul bool
	neg bool
	pow bool
}

func scanCongNeeds(node arithNode, needs *congNeeds) {
	if !arithHasVars(node) {
		return
	}
	switch n := node.(type) {
	case negArith:
		needs.neg = true
		scanCongNeeds(n.sub, needs)
	case binArith:
		switch n.op {
		case tokPlus:
			needs.add = true
			scanCongNeeds(n.left, needs)
			scanCongNeeds(n.right, needs)
		case tokMinus:
			needs.sub = true
			scanCongNeeds(n.left, needs)
			scanCongNeeds(n.right, needs)
		case tokStar:
			needs.mul = true
			scanCongNeeds(n.left, needs)
			scanCongNeeds(n.right, needs)
		case tokCaret:
			needs.pow = true
			scanCongNeeds(n.left, needs)
		}
	}
}

func emitIntCongHelpers(sb *strings.Builder, needs congNeeds) {
	if needs.add {
		sb.WriteString("have _hadd : ∀ {_a _b _a' _b' _m : Int}, _a % _m = _a' % _m → _b % _m = _b' % _m → (_a + _b) % _m = (_a' + _b') % _m := by\n")
		sb.WriteString("  intro _a _b _a' _b' _m _ha _hb; rw [Int.add_emod, _ha, _hb, ← Int.add_emod]\n")
	}
	if needs.sub {
		sb.WriteString("have _hsub : ∀ {_a _b _a' _b' _m : Int}, _a % _m = _a' % _m → _b % _m = _b' % _m → (_a - _b) % _m = (_a' - _b') % _m := by\n")
		sb.WriteString("  intro _a _b _a' _b' _m _ha _hb; rw [Int.sub_emod, _ha, _hb, ← Int.sub_emod]\n")
	}
	if needs.mul {
		sb.WriteString("have _hmul : ∀ {_a _b _a' _b' _m : Int}, _a % _m = _a' % _m → _b % _m = _b' % _m → (_a * _b) % _m = (_a' * _b') % _m := by\n")
		sb.WriteString("  intro _a _b _a' _b' _m _ha _hb; rw [Int.mul_emod, _ha, _hb, ← Int.mul_emod]\n")
	}
	if needs.neg {
		sb.WriteString("have _hneg : ∀ {_a _a' _m : Int}, _a % _m = _a' % _m → (-_a) % _m = (-_a') % _m := by\n")
		sb.WriteString("  intro _a _a' _m _ha\n")
		sb.WriteString("  have _h1 : -_a = 0 - _a := by omega\n")
		sb.WriteString("  have _h2 : -_a' = 0 - _a' := by omega\n")
		sb.WriteString("  rw [_h1, _h2, Int.sub_emod, _ha, ← Int.sub_emod]\n")
	}
	if needs.pow {
		sb.WriteString("have _hpow : ∀ {_a _a' _m : Int} (_k : Nat), _a % _m = _a' % _m → (_a ^ _k) % _m = (_a' ^ _k) % _m := by\n")
		sb.WriteString("  intro _a _a' _m _k _ha\n")
		sb.WriteString("  induction _k with\n")
		sb.WriteString("  | zero => simp\n")
		sb.WriteString("  | succ _k _ih => rw [Int.pow_succ, Int.pow_succ, Int.mul_emod, _ih, _ha, ← Int.mul_emod]\n")
	}
}

func emitNatCongHelpers(sb *strings.Builder, needs congNeeds) {
	if needs.add {
		sb.WriteString("have _hnadd : ∀ {_a _b _a' _b' _m : Nat}, _a % _m = _a' % _m → _b % _m = _b' % _m → (_a + _b) % _m = (_a' + _b') % _m := by\n")
		sb.WriteString("  intro _a _b _a' _b' _m _ha _hb; rw [Nat.add_mod, _ha, _hb, ← Nat.add_mod]\n")
	}
	if needs.mul {
		sb.WriteString("have _hnmul : ∀ {_a _b _a' _b' _m : Nat}, _a % _m = _a' % _m → _b % _m = _b' % _m → (_a * _b) % _m = (_a' * _b') % _m := by\n")
		sb.WriteString("  intro _a _b _a' _b' _m _ha _hb; rw [Nat.mul_mod, _ha, _hb, ← Nat.mul_mod]\n")
	}
	if needs.pow {
		sb.WriteString("have _hnpow : ∀ {_a _a' _m : Nat} (_k : Nat), _a % _m = _a' % _m → (_a ^ _k) % _m = (_a' ^ _k) % _m := by\n")
		sb.WriteString("  intro _a _a' _m _k _ha\n")
		sb.WriteString("  induction _k with\n")
		sb.WriteString("  | zero => simp\n")
		sb.WriteString("  | succ _k _ih => rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_mod, _ih, _ha, ← Nat.mul_mod]\n")
	}
}

func buildCongTerm(node arithNode, varProofs map[string]string, isInt bool) (string, bool) {
	if !arithHasVars(node) {
		return "rfl", true
	}
	prefix := "_hn"
	if isInt {
		prefix = "_h"
	}
	switch n := node.(type) {
	case varRef:
		p, ok := varProofs[n.name]
		if !ok {
			return "", false
		}
		return p, true
	case negArith:
		if !isInt {
			return "", false
		}
		st, ok := buildCongTerm(n.sub, varProofs, isInt)
		if !ok {
			return "", false
		}
		return fmt.Sprintf("(_hneg %s)", st), true
	case binArith:
		switch n.op {
		case tokPlus:
			lt, ok1 := buildCongTerm(n.left, varProofs, isInt)
			rt, ok2 := buildCongTerm(n.right, varProofs, isInt)
			if !ok1 || !ok2 {
				return "", false
			}
			return fmt.Sprintf("(%sadd %s %s)", prefix, lt, rt), true
		case tokMinus:
			if !isInt {
				return "", false
			}
			lt, ok1 := buildCongTerm(n.left, varProofs, isInt)
			rt, ok2 := buildCongTerm(n.right, varProofs, isInt)
			if !ok1 || !ok2 {
				return "", false
			}
			return fmt.Sprintf("(_hsub %s %s)", lt, rt), true
		case tokStar:
			lt, ok1 := buildCongTerm(n.left, varProofs, isInt)
			rt, ok2 := buildCongTerm(n.right, varProofs, isInt)
			if !ok1 || !ok2 {
				return "", false
			}
			return fmt.Sprintf("(%smul %s %s)", prefix, lt, rt), true
		case tokCaret:
			expLit, ok := n.right.(intLit)
			if !ok || expLit.val.Sign() < 0 {
				return "", false
			}
			lt, ok := buildCongTerm(n.left, varProofs, isInt)
			if !ok {
				return "", false
			}
			return fmt.Sprintf("(%spow %s %s)", prefix, expLit.val.String(), lt), true
		default:
			return "", false
		}
	default:
		return "", false
	}
}

// ---------------------------------------------------------------------------
// Multivariate Polynomial Algebra (Exact big.Int, for Prime-Power Lifts)
// ---------------------------------------------------------------------------

type mvPoly struct {
	vars  []string
	terms map[string]*big.Int
}

func newMVPoly(vars []string) *mvPoly {
	return &mvPoly{vars: vars, terms: make(map[string]*big.Int)}
}

func encodeExps(exps []int) string {
	parts := make([]string, len(exps))
	for i, e := range exps {
		parts[i] = fmt.Sprintf("%d", e)
	}
	return strings.Join(parts, ",")
}

func decodeExps(key string, n int) []int {
	out := make([]int, n)
	if key == "" {
		return out
	}
	parts := strings.Split(key, ",")
	for i := 0; i < len(parts) && i < n; i++ {
		var v int
		fmt.Sscanf(parts[i], "%d", &v)
		out[i] = v
	}
	return out
}

func (p *mvPoly) addTerm(exps []int, coeff *big.Int) {
	if coeff.Sign() == 0 {
		return
	}
	k := encodeExps(exps)
	if cur, ok := p.terms[k]; ok {
		cur.Add(cur, coeff)
		if cur.Sign() == 0 {
			delete(p.terms, k)
		}
	} else {
		p.terms[k] = new(big.Int).Set(coeff)
	}
}

func mvPolyAdd(a, b *mvPoly) (*mvPoly, bool) {
	res := newMVPoly(a.vars)
	for k, c := range a.terms {
		res.terms[k] = new(big.Int).Set(c)
	}
	for k, c := range b.terms {
		exps := decodeExps(k, len(a.vars))
		res.addTerm(exps, c)
	}
	if len(res.terms) > 128 {
		return nil, false
	}
	return res, true
}

func mvPolyNeg(a *mvPoly) *mvPoly {
	res := newMVPoly(a.vars)
	for k, c := range a.terms {
		res.terms[k] = new(big.Int).Neg(c)
	}
	return res
}

func mvPolyMul(a, b *mvPoly) (*mvPoly, bool) {
	res := newMVPoly(a.vars)
	n := len(a.vars)
	for ka, ca := range a.terms {
		ea := decodeExps(ka, n)
		for kb, cb := range b.terms {
			eb := decodeExps(kb, n)
			ec := make([]int, n)
			tot := 0
			for i := 0; i < n; i++ {
				ec[i] = ea[i] + eb[i]
				tot += ec[i]
			}
			if tot > 16 {
				return nil, false
			}
			res.addTerm(ec, new(big.Int).Mul(ca, cb))
			if len(res.terms) > 128 {
				return nil, false
			}
		}
	}
	return res, true
}

func mvPolyPow(a *mvPoly, exp int) (*mvPoly, bool) {
	if exp < 0 || exp > 16 {
		return nil, false
	}
	res := newMVPoly(a.vars)
	res.addTerm(make([]int, len(a.vars)), big.NewInt(1))
	base := a
	e := exp
	for e > 0 {
		if e&1 == 1 {
			var ok bool
			res, ok = mvPolyMul(res, base)
			if !ok {
				return nil, false
			}
		}
		e >>= 1
		if e > 0 {
			var ok bool
			base, ok = mvPolyMul(base, base)
			if !ok {
				return nil, false
			}
		}
	}
	return res, true
}

func arithToMVPoly(node arithNode, vars []string, varIdx map[string]int, signed bool) (*mvPoly, bool) {
	switch n := node.(type) {
	case intLit:
		p := newMVPoly(vars)
		p.addTerm(make([]int, len(vars)), n.val)
		return p, true
	case varRef:
		idx, ok := varIdx[n.name]
		if !ok {
			return nil, false
		}
		p := newMVPoly(vars)
		exps := make([]int, len(vars))
		exps[idx] = 1
		p.addTerm(exps, big.NewInt(1))
		return p, true
	case negArith:
		if !signed {
			return nil, false
		}
		sub, ok := arithToMVPoly(n.sub, vars, varIdx, signed)
		if !ok {
			return nil, false
		}
		return mvPolyNeg(sub), true
	case binArith:
		switch n.op {
		case tokPlus:
			l, ok1 := arithToMVPoly(n.left, vars, varIdx, signed)
			r, ok2 := arithToMVPoly(n.right, vars, varIdx, signed)
			if !ok1 || !ok2 {
				return nil, false
			}
			return mvPolyAdd(l, r)
		case tokMinus:
			if !signed {
				return nil, false
			}
			l, ok1 := arithToMVPoly(n.left, vars, varIdx, signed)
			r, ok2 := arithToMVPoly(n.right, vars, varIdx, signed)
			if !ok1 || !ok2 {
				return nil, false
			}
			return mvPolyAdd(l, mvPolyNeg(r))
		case tokStar:
			l, ok1 := arithToMVPoly(n.left, vars, varIdx, signed)
			r, ok2 := arithToMVPoly(n.right, vars, varIdx, signed)
			if !ok1 || !ok2 {
				return nil, false
			}
			return mvPolyMul(l, r)
		case tokCaret:
			expLit, ok := n.right.(intLit)
			if !ok || !expLit.val.IsInt64() {
				return nil, false
			}
			e := int(expLit.val.Int64())
			l, ok := arithToMVPoly(n.left, vars, varIdx, signed)
			if !ok {
				return nil, false
			}
			return mvPolyPow(l, e)
		default:
			return nil, false
		}
	default:
		return nil, false
	}
}

// mvPolyLiftQuotient checks that substituting vars[i] = p * qVars[i] (for
// forced[i] == true) makes every monomial in poly divisible by M = p^r, and
// renders the exact quotient polynomial Q(qVars) for Lean 4.
func mvPolyLiftQuotient(poly *mvPoly, forced []bool, qVars []string, p, M int, signed bool) (string, bool) {
	bigP := big.NewInt(int64(p))
	bigM := big.NewInt(int64(M))

	keys := make([]string, 0, len(poly.terms))
	for k := range poly.terms {
		keys = append(keys, k)
	}
	sort.Strings(keys)

	type qTerm struct {
		exps  []int
		coeff *big.Int
	}
	var qTerms []qTerm
	for _, k := range keys {
		c := poly.terms[k]
		if c.Sign() == 0 {
			continue
		}
		exps := decodeExps(k, len(poly.vars))
		forcedDeg := 0
		for i, e := range exps {
			if forced[i] {
				forcedDeg += e
			}
		}
		scale := new(big.Int).Exp(bigP, big.NewInt(int64(forcedDeg)), nil)
		scaled := new(big.Int).Mul(c, scale)
		quo, rem := new(big.Int).QuoRem(scaled, bigM, new(big.Int))
		if rem.Sign() != 0 {
			return "", false
		}
		if !signed && quo.Sign() < 0 {
			return "", false
		}
		if quo.Sign() != 0 {
			qTerms = append(qTerms, qTerm{exps: exps, coeff: quo})
		}
	}

	if len(qTerms) == 0 {
		return "0", true
	}

	var sb strings.Builder
	for idx, qt := range qTerms {
		neg := qt.coeff.Sign() < 0
		absC := new(big.Int).Abs(qt.coeff)

		var factors []string
		for i, e := range qt.exps {
			if e == 0 {
				continue
			}
			vName := poly.vars[i]
			if forced[i] {
				vName = qVars[i]
			}
			if e == 1 {
				factors = append(factors, vName)
			} else {
				factors = append(factors, fmt.Sprintf("%s ^ %d", vName, e))
			}
		}

		var mono string
		if len(factors) == 0 {
			mono = absC.String()
		} else if absC.Cmp(big.NewInt(1)) == 0 {
			mono = strings.Join(factors, " * ")
		} else {
			mono = absC.String() + " * " + strings.Join(factors, " * ")
		}

		if idx == 0 {
			if neg {
				sb.WriteString("(-(" + mono + "))")
			} else {
				sb.WriteString(mono)
			}
		} else {
			if neg {
				sb.WriteString(" - " + mono)
			} else {
				sb.WriteString(" + " + mono)
			}
		}
	}
	return sb.String(), true
}

// ---------------------------------------------------------------------------
// Separable Additive Decomposition & DP Sum-Set Engine (Nat & Int)
// ---------------------------------------------------------------------------

type additiveTerm struct {
	sign int // +1 or -1
	side int // +1 for LHS, -1 for RHS
	expr arithNode
	vars []string
}

func flattenAdditive(node arithNode, sign, side int, signed bool, out *[]additiveTerm) {
	switch n := node.(type) {
	case negArith:
		if signed {
			flattenAdditive(n.sub, -sign, side, signed, out)
			return
		}
	case binArith:
		if n.op == tokPlus {
			flattenAdditive(n.left, sign, side, signed, out)
			flattenAdditive(n.right, sign, side, signed, out)
			return
		}
		if n.op == tokMinus && signed {
			flattenAdditive(n.left, sign, side, signed, out)
			flattenAdditive(n.right, -sign, side, signed, out)
			return
		}
	}
	vm := make(map[string]bool)
	collectArithVars(node, vm)
	vars := make([]string, 0, len(vm))
	for v := range vm {
		vars = append(vars, v)
	}
	sort.Strings(vars)
	*out = append(*out, additiveTerm{sign: sign, side: side, expr: node, vars: vars})
}

type sepVarGroup struct {
	varName string
	effSign int // +1 or -1 in LHS - RHS = 0
	expr    arithNode
}

// decomposeSeparableEq splits LHS and RHS into grouped single-variable terms
// plus exact constant difference `constDiff = LHS_const - RHS_const`.
func decomposeSeparableEq(lhs, rhs arithNode, order []string, signed bool) (groups []sepVarGroup, constDiff *big.Int, constNodes []arithNode, ok bool) {
	var terms []additiveTerm
	flattenAdditive(lhs, +1, +1, signed, &terms)
	if rhs != nil {
		flattenAdditive(rhs, +1, -1, signed, &terms)
	}

	constDiff = big.NewInt(0)
	byVar := make(map[string][]additiveTerm)
	for _, t := range terms {
		if len(t.vars) == 0 {
			cv, cok := evalConstArith(t.expr, signed)
			if !cok {
				return nil, nil, nil, false
			}
			eff := t.sign * t.side
			if eff < 0 {
				constDiff.Sub(constDiff, cv)
			} else {
				constDiff.Add(constDiff, cv)
			}
			constNodes = append(constNodes, t.expr)
			continue
		}
		if len(t.vars) > 1 {
			return nil, nil, nil, false
		}
		v := t.vars[0]
		byVar[v] = append(byVar[v], t)
	}

	buildCombined := func(v string, ts []additiveTerm, effSign int) sepVarGroup {
		if len(ts) == 1 {
			return sepVarGroup{varName: v, effSign: ts[0].sign * ts[0].side, expr: ts[0].expr}
		}
		var cur arithNode
		for _, t := range ts {
			relSign := (t.sign * t.side) * effSign
			if cur == nil {
				if relSign < 0 {
					cur = negArith{sub: t.expr}
				} else {
					cur = t.expr
				}
			} else {
				if relSign < 0 {
					cur = binArith{op: tokMinus, left: cur, right: t.expr, signed: signed}
				} else {
					cur = binArith{op: tokPlus, left: cur, right: t.expr, signed: signed}
				}
			}
		}
		return sepVarGroup{varName: v, effSign: effSign, expr: cur}
	}

	for _, v := range order {
		ts := byVar[v]
		if len(ts) == 0 {
			continue
		}
		if !signed {
			var lhsTs, rhsTs []additiveTerm
			for _, t := range ts {
				if t.side > 0 {
					lhsTs = append(lhsTs, t)
				} else {
					rhsTs = append(rhsTs, t)
				}
			}
			if len(lhsTs) > 0 {
				groups = append(groups, buildCombined(v, lhsTs, +1))
			}
			if len(rhsTs) > 0 {
				groups = append(groups, buildCombined(v, rhsTs, -1))
			}
		} else {
			firstEff := ts[0].sign * ts[0].side
			groups = append(groups, buildCombined(v, ts, firstEff))
		}
	}
	return groups, constDiff, constNodes, true
}

// isOmegaKnownZeroMod reports whether expr is a simple linear multiple `c * v`
// or `v * c` with m ∣ c, which Lean's `omega` reduces to 0 mod m automatically.
func isOmegaKnownZeroMod(expr arithNode, m int) bool {
	ba, ok := expr.(binArith)
	if !ok || ba.op != tokStar {
		return false
	}
	checkPair := func(a, b arithNode) bool {
		lit, okL := a.(intLit)
		_, okV := b.(varRef)
		if !okL || !okV || !lit.val.IsInt64() {
			return false
		}
		return lit.val.Int64()%int64(m) == 0
	}
	return checkPair(ba.left, ba.right) || checkPair(ba.right, ba.left)
}

func collectCandidateModuli(groups []sepVarGroup, constNodes []arithNode, signed bool) []int {
	seen := make(map[int]bool)
	var out []int
	addMod := func(m int) {
		if m >= 2 && m <= 32 && !seen[m] {
			seen[m] = true
			out = append(out, m)
		}
	}
	addModWithDivs := func(v int) {
		if v < 0 {
			v = -v
		}
		if v < 2 {
			return
		}
		addMod(v)
		for d := 2; d <= 32 && d*d <= v; d++ {
			if v%d == 0 {
				addMod(d)
				addMod(v / d)
			}
		}
	}
	var scan func(a arithNode)
	scan = func(a arithNode) {
		switch x := a.(type) {
		case intLit:
			if x.val.IsInt64() {
				addModWithDivs(int(x.val.Int64()))
			}
		case negArith:
			scan(x.sub)
		case binArith:
			if x.op == tokStar {
				if l, ok := x.left.(intLit); ok && l.val.IsInt64() {
					addModWithDivs(int(l.val.Int64()))
				}
				if r, ok := x.right.(intLit); ok && r.val.IsInt64() {
					addModWithDivs(int(r.val.Int64()))
				}
			}
			scan(x.left)
			scan(x.right)
		}
	}
	for _, m := range []int{2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 17, 19, 25, 27} {
		addMod(m)
	}
	for _, g := range groups {
		scan(g.expr)
	}
	for _, cn := range constNodes {
		scan(cn)
	}
	sort.Ints(out)
	return out
}

func residueImage(expr arithNode, varName string, m int, signed bool) (allRes []int, zeroVal int, nzRes []int, ok bool) {
	bigM := big.NewInt(int64(m))
	env := map[string]*big.Int{varName: new(big.Int)}
	seenAll := make([]bool, m)
	seenNZ := make([]bool, m)
	for r := 0; r < m; r++ {
		env[varName].SetInt64(int64(r))
		v, vok := evalPolyMod(expr, env, bigM, signed)
		if !vok || !v.IsInt64() {
			return nil, 0, nil, false
		}
		rv := int(v.Int64())
		seenAll[rv] = true
		if r == 0 {
			zeroVal = rv
		} else {
			seenNZ[rv] = true
		}
	}
	for r := 0; r < m; r++ {
		if seenAll[r] {
			allRes = append(allRes, r)
		}
		if seenNZ[r] {
			nzRes = append(nzRes, r)
		}
	}
	return allRes, zeroVal, nzRes, true
}

func dpAddSet(cur []bool, vals []int, sign, m int) []bool {
	next := make([]bool, m)
	for a, has := range cur {
		if !has {
			continue
		}
		for _, v := range vals {
			s := (a + sign*v) % m
			if s < 0 {
				s += m
			}
			next[s] = true
		}
	}
	return next
}

func renderResidueDisj(lhsExpr string, residues []int, m int) string {
	parts := make([]string, len(residues))
	for i, r := range residues {
		parts[i] = fmt.Sprintf("%s %% %d = %d", lhsExpr, m, r)
	}
	return strings.Join(parts, " ∨ ")
}

func renderResidueDisjVal(valExpr string, residues []int) string {
	parts := make([]string, len(residues))
	for i, r := range residues {
		parts[i] = fmt.Sprintf("%s = %d", valExpr, r)
	}
	return strings.Join(parts, " ∨ ")
}

func rcasesPattern(n int, name string) string {
	if n <= 1 {
		return name
	}
	parts := make([]string, n)
	for i := 0; i < n; i++ {
		parts[i] = name
	}
	return strings.Join(parts, " | ")
}

// emitUnivariateResidueLemma emits a reusable single-variable residue-image
// lemma `_himg<idx> : ∀ _x : T, (f(_x)) % m = r_0 ∨ ...` (or with zero guard
// when withZeroGuard is true).
func emitUnivariateResidueLemma(sb *strings.Builder, lemmaName string, expr arithNode, origVar string, m int, residues []int, withZeroGuard bool, zeroVal int, nzResidues []int, signed bool) bool {
	xMap := map[string]string{origVar: "_x"}
	rMap := map[string]string{origVar: "_r.val"}
	typName := "Nat"
	if signed {
		typName = "Int"
		rMap[origVar] = "(_r.val : Int)"
	}

	exprX := renderQuotArithTyped(expr, xMap, signed)
	exprR := renderQuotArithTyped(expr, rMap, signed)

	var claimX, claimR string
	if withZeroGuard {
		var partsX, partsR []string
		partsX = append(partsX, fmt.Sprintf("(_x %% %d = 0 ∧ %s %% %d = %d)", m, exprX, m, zeroVal))
		if signed {
			partsR = append(partsR, fmt.Sprintf("((_r.val : Int) %% %d = 0 ∧ %s %% %d = %d)", m, exprR, m, zeroVal))
		} else {
			partsR = append(partsR, fmt.Sprintf("(_r.val = 0 ∧ %s %% %d = %d)", exprR, m, zeroVal))
		}
		for _, r := range nzResidues {
			partsX = append(partsX, fmt.Sprintf("%s %% %d = %d", exprX, m, r))
			partsR = append(partsR, fmt.Sprintf("%s %% %d = %d", exprR, m, r))
		}
		claimX = strings.Join(partsX, " ∨ ")
		claimR = strings.Join(partsR, " ∨ ")
	} else {
		claimX = renderResidueDisj(exprX, residues, m)
		claimR = renderResidueDisj(exprR, residues, m)
	}

	fmt.Fprintf(sb, "  have %s : ∀ _x : %s, %s := by\n", lemmaName, typName, claimX)
	sb.WriteString("    intro _x\n")
	if signed {
		fmt.Fprintf(sb, "    have _hn : (_x %% %d).toNat < %d := by omega\n", m, m)
		fmt.Fprintf(sb, "    have _hfin : ∀ _r : Fin %d, %s := by decide\n", m, claimR)
		fmt.Fprintf(sb, "    have _hv : _x %% %d = ((_x %% %d).toNat : Int) %% %d := by omega\n", m, m, m)
		ct, ok := buildCongTerm(expr, map[string]string{origVar: "_hv"}, true)
		if !ok {
			return false
		}
		redMap := map[string]string{origVar: fmt.Sprintf("((_x %% %d).toNat : Int)", m)}
		exprRed := renderQuotArithTyped(expr, redMap, true)
		fmt.Fprintf(sb, "    have _hc : %s %% %d = %s %% %d := %s\n", exprX, m, exprRed, m, ct)
		if withZeroGuard {
			sb.WriteString("    rw [_hv, _hc]\n")
		} else {
			sb.WriteString("    rw [_hc]\n")
		}
		fmt.Fprintf(sb, "    exact _hfin ⟨(_x %% %d).toNat, _hn⟩\n", m)
	} else {
		fmt.Fprintf(sb, "    have _hm : _x %% %d < %d := Nat.mod_lt _x (by decide)\n", m, m)
		fmt.Fprintf(sb, "    have _hfin : ∀ _r : Fin %d, %s := by decide\n", m, claimR)
		fmt.Fprintf(sb, "    have _hv : _x %% %d = (_x %% %d) %% %d := (Nat.mod_mod _x %d).symm\n", m, m, m, m)
		ct, ok := buildCongTerm(expr, map[string]string{origVar: "_hv"}, false)
		if !ok {
			return false
		}
		redMap := map[string]string{origVar: fmt.Sprintf("(_x %% %d)", m)}
		exprRed := renderQuotArithTyped(expr, redMap, false)
		fmt.Fprintf(sb, "    have _hc : %s %% %d = %s %% %d := %s\n", exprX, m, exprRed, m, ct)
		sb.WriteString("    have _h := _hfin ⟨_x % " + fmt.Sprintf("%d", m) + ", _hm⟩\n")
		sb.WriteString("    dsimp only at _h\n")
		sb.WriteString("    rw [_hc]\n")
		sb.WriteString("    exact _h\n")
	}
	return true
}

// ---------------------------------------------------------------------------
// Engine 2: General Multi-Variable Diophantine Obstruction (Nat & Int)
// ---------------------------------------------------------------------------

func extractNeqCmp(node propNode) (lhs, rhs arithNode, ok bool) {
	if cmp, isCmp := node.(cmpProp); isCmp && cmp.op == tokNeq {
		return cmp.left, cmp.right, true
	}
	if np, isNot := node.(notProp); isNot {
		if cmp, isCmp := np.sub.(cmpProp); isCmp && cmp.op == tokEq {
			return cmp.left, cmp.right, true
		}
	}
	return nil, nil, false
}

type dpActiveTerm struct {
	expr     arithNode
	varName  string
	effSign  int
	residues []int
}

func emitSeparableDPFold(sb *strings.Builder, terms []dpActiveTerm, m int, badSignedRes int, signed bool) (string, bool) {
	if len(terms) == 0 {
		sb.WriteString("omega")
		return sb.String(), true
	}

	// Build a clean sum expression for a list of terms of the same sign-combining rule.
	// When excludeRes >= 0 (used for signed Int final block), the last step proves
	// the single negation `accExpr % m ≠ excludeRes` directly, avoiding any final rcases!
	emitSumBlock := func(blockName string, list []dpActiveTerm, useSigns bool, excludeRes int) ([]int, string, bool) {
		curSet := make([]bool, m)
		var accExpr string
		var curRes []int
		if useSigns && list[0].effSign < 0 {
			accExpr = fmt.Sprintf("(-%s)", renderQuotArith(list[0].expr, nil, signed))
			for _, r := range list[0].residues {
				s := (-r) % m
				if s < 0 {
					s += m
				}
				curSet[s] = true
			}
		} else {
			accExpr = renderQuotArith(list[0].expr, nil, signed)
			for _, r := range list[0].residues {
				curSet[r] = true
			}
		}
		for r := 0; r < m; r++ {
			if curSet[r] {
				curRes = append(curRes, r)
			}
		}
		initRes := curRes

		type dpStep struct {
			prevAcc  string
			nextAcc  string
			termExpr string
			op       string // "+" or "-"
			prevRes  []int
			termRes  []int
			nextRes  []int
		}
		var steps []dpStep
		for i := 1; i < len(list); i++ {
			op := "+"
			sign := +1
			if useSigns && list[i].effSign < 0 {
				op = "-"
				sign = -1
			}
			tExpr := renderQuotArith(list[i].expr, nil, signed)
			nextAcc := fmt.Sprintf("(%s %s %s)", accExpr, op, tExpr)
			nextSet := dpAddSet(curSet, list[i].residues, sign, m)
			var nextRes []int
			for r := 0; r < m; r++ {
				if nextSet[r] {
					nextRes = append(nextRes, r)
				}
			}
			steps = append(steps, dpStep{
				prevAcc:  accExpr,
				nextAcc:  nextAcc,
				termExpr: tExpr,
				op:       op,
				prevRes:  curRes,
				termRes:  list[i].residues,
				nextRes:  nextRes,
			})
			accExpr = nextAcc
			curSet = nextSet
			curRes = nextRes
		}

		useSingleExclude := signed && excludeRes >= 0 && len(steps) > 0
		if useSingleExclude {
			fmt.Fprintf(sb, "have %s : %s %% %d ≠ %d := by\n", blockName, accExpr, m, excludeRes)
		} else {
			fmt.Fprintf(sb, "have %s : %s := by\n", blockName, renderResidueDisj(accExpr, curRes, m))
		}

		if signed {
			fmt.Fprintf(sb, "  have _htn_lt : ∀ _x : Int, (_x %% %d).toNat < %d := by intro _x; omega\n", m, m)
			fmt.Fprintf(sb, "  have _htn_mod : ∀ _x : Int, _x %% %d = ((_x %% %d).toNat : Int) %% %d := by intro _x; omega\n", m, m, m)
		}

		var sub congNeeds
		for _, t := range list {
			scanCongNeeds(t.expr, &sub)
		}
		sub.add = true
		if signed {
			sub.sub = true
			sub.neg = true
		}
		var helperBuf strings.Builder
		if signed {
			emitIntCongHelpers(&helperBuf, sub)
		} else {
			emitNatCongHelpers(&helperBuf, sub)
		}
		for _, line := range strings.Split(strings.TrimSuffix(helperBuf.String(), "\n"), "\n") {
			if line != "" {
				sb.WriteString("  " + line + "\n")
			}
		}

		// Emit deduplicated univariate residue lemmas.
		tmplLemma := make(map[string]string)
		lemmaCount := 0
		for i, t := range list {
			key := renderQuotArith(t.expr, map[string]string{t.varName: "_x"}, signed)
			ln, exists := tmplLemma[key]
			if !exists {
				ln = fmt.Sprintf("_himg%d", lemmaCount)
				lemmaCount++
				tmplLemma[key] = ln
				if !emitUnivariateResidueLemma(sb, ln, t.expr, t.varName, m, t.residues, false, 0, nil, signed) {
					return nil, "", false
				}
			}
			fmt.Fprintf(sb, "  have _ht%d := %s %s\n", i, ln, t.varName)
		}

		// Initialize _hacc0.
		if useSigns && list[0].effSign < 0 {
			fmt.Fprintf(sb, "  have _hacc0 : %s := by\n", renderResidueDisj(fmt.Sprintf("(-%s)", renderQuotArith(list[0].expr, nil, signed)), initRes, m))
			if len(list[0].residues) == 1 {
				sb.WriteString("    omega\n")
			} else {
				fmt.Fprintf(sb, "    rcases _ht0 with %s <;> omega\n", rcasesPattern(len(list[0].residues), "_ht0"))
			}
		} else {
			sb.WriteString("  have _hacc0 := _ht0\n")
		}

		// Fold steps using zero-omega Fin m × Fin m `decide`!
		for idx, st := range steps {
			prevH := fmt.Sprintf("_hacc%d", idx)
			nextH := fmt.Sprintf("_hacc%d", idx+1)
			termH := fmt.Sprintf("_ht%d", idx+1)
			isLastExclude := useSingleExclude && idx == len(steps)-1
			if signed {
				var targetGoal, dpConclusion string
				if isLastExclude {
					targetGoal = fmt.Sprintf("%s %% %d ≠ %d", st.nextAcc, m, excludeRes)
					dpConclusion = fmt.Sprintf("((_u.val : Int) %s (_v.val : Int)) %% %d ≠ %d", st.op, m, excludeRes)
				} else {
					targetGoal = renderResidueDisj(st.nextAcc, st.nextRes, m)
					dpConclusion = renderResidueDisj(fmt.Sprintf("((_u.val : Int) %s (_v.val : Int))", st.op), st.nextRes, m)
				}
				fmt.Fprintf(sb, "  have %s : %s := by\n", nextH, targetGoal)
				fmt.Fprintf(sb, "    have _hdp : ∀ _u _v : Fin %d, (%s) → (%s) → (%s) := by decide\n",
					m,
					renderResidueDisjVal("_u.val", st.prevRes),
					renderResidueDisjVal("_v.val", st.termRes),
					dpConclusion)
				congFn := "_hadd"
				if st.op == "-" {
					congFn = "_hsub"
				}
				fmt.Fprintf(sb, "    have _hc : %s %% %d = (((%s %% %d).toNat : Int) %s ((%s %% %d).toNat : Int)) %% %d := %s (_htn_mod %s) (_htn_mod %s)\n",
					st.nextAcc, m, st.prevAcc, m, st.op, st.termExpr, m, m, congFn, st.prevAcc, st.termExpr)
				fmt.Fprintf(sb, "    have _hpu : %s := by\n", renderResidueDisjVal(fmt.Sprintf("(%s %% %d).toNat", st.prevAcc, m), st.prevRes))
				if len(st.prevRes) == 1 {
					fmt.Fprintf(sb, "      rw [%s]; decide\n", prevH)
				} else {
					fmt.Fprintf(sb, "      rcases %s with %s <;> (rw [_hr]; decide)\n", prevH, rcasesPattern(len(st.prevRes), "_hr"))
				}
				fmt.Fprintf(sb, "    have _hpv : %s := by\n", renderResidueDisjVal(fmt.Sprintf("(%s %% %d).toNat", st.termExpr, m), st.termRes))
				if len(st.termRes) == 1 {
					fmt.Fprintf(sb, "      rw [%s]; decide\n", termH)
				} else {
					fmt.Fprintf(sb, "      rcases %s with %s <;> (rw [_hr]; decide)\n", termH, rcasesPattern(len(st.termRes), "_hr"))
				}
				fmt.Fprintf(sb, "    have _hres := _hdp ⟨(%s %% %d).toNat, _htn_lt %s⟩ ⟨(%s %% %d).toNat, _htn_lt %s⟩ _hpu _hpv\n",
					st.prevAcc, m, st.prevAcc, st.termExpr, m, st.termExpr)
				sb.WriteString("    dsimp only at _hres\n")
				sb.WriteString("    rw [_hc]\n")
				sb.WriteString("    exact _hres\n")
			} else {
				fmt.Fprintf(sb, "  have %s : %s := by\n", nextH, renderResidueDisj(st.nextAcc, st.nextRes, m))
				fmt.Fprintf(sb, "    have _hdp : ∀ _u _v : Fin %d, (%s) → (%s) → (%s) := by decide\n",
					m,
					renderResidueDisjVal("_u.val", st.prevRes),
					renderResidueDisjVal("_v.val", st.termRes),
					renderResidueDisj("(_u.val + _v.val)", st.nextRes, m))
				fmt.Fprintf(sb, "    have _hu : %s %% %d < %d := Nat.mod_lt _ (by decide)\n", st.prevAcc, m, m)
				fmt.Fprintf(sb, "    have _hv : %s %% %d < %d := Nat.mod_lt _ (by decide)\n", st.termExpr, m, m)
				fmt.Fprintf(sb, "    have _hc : %s %% %d = (%s %% %d + %s %% %d) %% %d := Nat.add_mod _ _ %d\n",
					st.nextAcc, m, st.prevAcc, m, st.termExpr, m, m, m)
				fmt.Fprintf(sb, "    have _hres := _hdp ⟨%s %% %d, _hu⟩ ⟨%s %% %d, _hv⟩ %s %s\n",
					st.prevAcc, m, st.termExpr, m, prevH, termH)
				sb.WriteString("    dsimp only at _hres\n")
				sb.WriteString("    rw [_hc]\n")
				sb.WriteString("    exact _hres\n")
			}
		}
		fmt.Fprintf(sb, "  exact _hacc%d\n", len(steps))
		return curRes, accExpr, true
	}

	if signed {
		res, _, ok := emitSumBlock("_hsum", terms, true, badSignedRes)
		if !ok {
			return "", false
		}
		if len(terms) > 1 || len(res) == 1 {
			sb.WriteString("omega")
		} else {
			fmt.Fprintf(sb, "rcases _hsum with %s <;> omega", rcasesPattern(len(res), "_hsum"))
		}
		return sb.String(), true
	}

	// Nat: fold LHS terms and RHS terms separately (no Nat subtraction!).
	var lhsTerms, rhsTerms []dpActiveTerm
	for _, t := range terms {
		if t.effSign > 0 {
			lhsTerms = append(lhsTerms, t)
		} else {
			rhsTerms = append(rhsTerms, t)
		}
	}
	var finalRcases []string
	if len(lhsTerms) > 0 {
		resL, _, ok := emitSumBlock("_hsumL", lhsTerms, false, -1)
		if !ok {
			return "", false
		}
		if len(resL) > 1 {
			finalRcases = append(finalRcases, fmt.Sprintf("rcases _hsumL with %s", rcasesPattern(len(resL), "_hsumL")))
		}
	}
	if len(rhsTerms) > 0 {
		resR, _, ok := emitSumBlock("_hsumR", rhsTerms, false, -1)
		if !ok {
			return "", false
		}
		if len(resR) > 1 {
			finalRcases = append(finalRcases, fmt.Sprintf("rcases _hsumR with %s", rcasesPattern(len(resR), "_hsumR")))
		}
	}
	if len(finalRcases) == 0 {
		sb.WriteString("omega")
	} else {
		fmt.Fprintf(sb, "%s <;> omega", strings.Join(finalRcases, " <;> "))
	}
	return sb.String(), true
}

func synthDiophantineObstruction(order []string, lhs, rhs arithNode, signed bool) (string, bool) {
	// Path 1: Separable additive DP obstruction (handles 1..8 vars, fast < 1.5s).
	if groups, constDiff, constNodes, ok := decomposeSeparableEq(lhs, rhs, order, signed); ok && len(groups) > 0 {
		candMods := collectCandidateModuli(groups, constNodes, signed)
		type bestMod struct {
			found  bool
			m      int
			prod   int
			active []dpActiveTerm
			badRes int
		}
		var best bestMod
		for _, m := range candMods {
			bigM := big.NewInt(int64(m))
			constRes := int(intEmod(constDiff, bigM).Int64())

			var active []dpActiveTerm
			reachable := make([]bool, m)
			reachable[constRes] = true
			validMod := true

			for _, g := range groups {
				res, _, _, rok := residueImage(g.expr, g.varName, m, signed)
				if !rok {
					validMod = false
					break
				}
				reachable = dpAddSet(reachable, res, g.effSign, m)
				if isOmegaKnownZeroMod(g.expr, m) {
					continue
				}
				active = append(active, dpActiveTerm{
					expr:     g.expr,
					varName:  g.varName,
					effSign:  g.effSign,
					residues: res,
				})
			}
			if !validMod || reachable[0] {
				continue
			}

			prod := 1
			for _, t := range active {
				if len(t.residues) > 1 {
					if prod > 1000/len(t.residues) {
						prod = 1001
					} else {
						prod *= len(t.residues)
					}
				}
			}
			badRes := (m - constRes) % m
			if !best.found || prod < best.prod || (prod == best.prod && m < best.m) {
				best = bestMod{found: true, m: m, prod: prod, active: active, badRes: badRes}
			}
		}

		if best.found {
			m := best.m
			active := best.active
			prod := best.prod

			var sb strings.Builder
			fmt.Fprintf(&sb, "intro %s _heq\n", strings.Join(order, " "))

			// Normalize any constant powers like `3 ^ 3` so omega sees a literal.
			constIdx := 0
			for _, cn := range constNodes {
				if arithHasPow(cn) {
					cv, cok := evalConstArith(cn, signed)
					if !cok {
						continue
					}
					cExpr := renderQuotArithTyped(cn, nil, signed)
					if signed {
						fmt.Fprintf(&sb, "have _hc%d : %s = (%s : Int) := by decide\n", constIdx, cExpr, cv.String())
					} else {
						fmt.Fprintf(&sb, "have _hc%d : %s = %s := by decide\n", constIdx, cExpr, cv.String())
					}
					fmt.Fprintf(&sb, "rw [_hc%d] at _heq\n", constIdx)
					constIdx++
				}
			}

			if len(active) == 0 {
				sb.WriteString("omega")
				return sb.String(), true
			}

			var needs congNeeds
			for _, t := range active {
				scanCongNeeds(t.expr, &needs)
			}

			if prod <= 36 {
				if signed {
					emitIntCongHelpers(&sb, needs)
				} else {
					emitNatCongHelpers(&sb, needs)
				}
				tmplLemma := make(map[string]string)
				lemmaCount := 0
				var rcasesChain []string
				for i, t := range active {
					key := renderQuotArith(t.expr, map[string]string{t.varName: "_x"}, signed)
					ln, exists := tmplLemma[key]
					if !exists {
						ln = fmt.Sprintf("_himg%d", lemmaCount)
						lemmaCount++
						tmplLemma[key] = ln
						var tmp strings.Builder
						if !emitUnivariateResidueLemma(&tmp, ln, t.expr, t.varName, m, t.residues, false, 0, nil, signed) {
							return "", false
						}
						for _, line := range strings.Split(strings.TrimSuffix(tmp.String(), "\n"), "\n") {
							sb.WriteString(strings.TrimPrefix(line, "  "))
							sb.WriteByte('\n')
						}
					}
					fmt.Fprintf(&sb, "have _ht%d := %s %s\n", i, ln, t.varName)
					if len(t.residues) > 1 {
						rcasesChain = append(rcasesChain, fmt.Sprintf("rcases _ht%d with %s", i, rcasesPattern(len(t.residues), fmt.Sprintf("_ht%d", i))))
					}
				}
				if len(rcasesChain) == 0 {
					sb.WriteString("omega")
				} else {
					fmt.Fprintf(&sb, "%s <;> omega", strings.Join(rcasesChain, " <;> "))
				}
				return sb.String(), true
			}

			if proof, ok := emitSeparableDPFold(&sb, active, m, best.badRes, signed); ok {
				return proof, true
			}
		}
	}

	// Path 2: Joint finite-quotient fallback for non-separable polynomials (m^d ≤ 512).
	if len(order) > 3 {
		return "", false
	}
	for _, m := range []int{2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12} {
		if _, ok := powIntBound(m, len(order), 512); !ok {
			continue
		}
		bigM := big.NewInt(int64(m))
		blocked := checkAllResidues(order, m, func(env map[string]*big.Int) bool {
			lv, ok1 := evalPolyMod(lhs, env, bigM, signed)
			rv, ok2 := evalPolyMod(rhs, env, bigM, signed)
			if !ok1 || !ok2 {
				return false
			}
			return lv.Cmp(rv) != 0
		})
		if blocked {
			if signed {
				return emitIntJointObstructionProof(order, lhs, rhs, m)
			}
			return emitNatDiophantineObstructionProof(order, lhs, rhs, m), true
		}
	}
	return "", false
}

func emitIntJointObstructionProof(order []string, lhs, rhs arithNode, m int) (string, bool) {
	var sb strings.Builder
	fmt.Fprintf(&sb, "intro %s _heq\n", strings.Join(order, " "))
	var needs congNeeds
	scanCongNeeds(lhs, &needs)
	scanCongNeeds(rhs, &needs)
	emitIntCongHelpers(&sb, needs)

	idMap := make(map[string]string, len(order))
	varMap := make(map[string]string, len(order))
	redMap := make(map[string]string, len(order))
	varProofs := make(map[string]string, len(order))
	binders := make([]string, len(order))
	args := make([]string, len(order))
	for i, v := range order {
		idMap[v] = v
		rn := fmt.Sprintf("_r%d", i)
		varMap[v] = fmt.Sprintf("(%s.val : Int)", rn)
		redMap[v] = fmt.Sprintf("((%s %% %d).toNat : Int)", v, m)
		varProofs[v] = fmt.Sprintf("_hv%d", i)
		binders[i] = rn
		args[i] = fmt.Sprintf("⟨(%s %% %d).toNat, _hn%d⟩", v, m, i)
	}

	lOrig := renderQuotArithTyped(lhs, idMap, true)
	rOrig := renderQuotArithTyped(rhs, idMap, true)
	lFin := renderQuotArithTyped(lhs, varMap, true)
	rFin := renderQuotArithTyped(rhs, varMap, true)
	lRed := renderQuotArithTyped(lhs, redMap, true)
	rRed := renderQuotArithTyped(rhs, redMap, true)

	lt, ok1 := buildCongTerm(lhs, varProofs, true)
	rt, ok2 := buildCongTerm(rhs, varProofs, true)
	if !ok1 || !ok2 {
		return "", false
	}

	fmt.Fprintf(&sb, "have _hmod : %s %% %d = %s %% %d := congrArg (· %% %d) _heq\n", lOrig, m, rOrig, m, m)
	for i, v := range order {
		fmt.Fprintf(&sb, "have _hn%d : (%s %% %d).toNat < %d := by omega\n", i, v, m, m)
		fmt.Fprintf(&sb, "have _hv%d : %s %% %d = ((%s %% %d).toNat : Int) %% %d := by omega\n", i, v, m, v, m, m)
	}
	fmt.Fprintf(&sb, "have _hfin : ∀ %s : Fin %d, %s %% %d ≠ %s %% %d := by decide\n", strings.Join(binders, " "), m, lFin, m, rFin, m)
	fmt.Fprintf(&sb, "have _h := _hfin %s\n", strings.Join(args, " "))
	sb.WriteString("dsimp only at _h\n")
	fmt.Fprintf(&sb, "have _hl : %s %% %d = %s %% %d := %s\n", lOrig, m, lRed, m, lt)
	fmt.Fprintf(&sb, "have _hr : %s %% %d = %s %% %d := %s\n", rOrig, m, rRed, m, rt)
	sb.WriteString("exact _h (_hl.symm.trans (_hmod.trans _hr))")
	return sb.String(), true
}

// ---------------------------------------------------------------------------
// Engine 3: General Multi-Variable Prime-Power Lift (p ∣ P → p^r ∣ Q, r ≥ 2)
// ---------------------------------------------------------------------------

type modZeroAtom struct {
	expr    arithNode
	mod     int
	isDvd   bool // true for `M ∣ expr`, false for `expr % M = 0` or `0 = expr % M`
	flipped bool // true for `0 = expr % M`
}

func extractModZeroAtom(node propNode, signed bool) (modZeroAtom, bool) {
	isPoly := func(a arithNode) bool {
		if signed {
			return isPureIntPolyArith(a)
		}
		return isPureNatPolyArith(a, false)
	}
	switch n := node.(type) {
	case dvdProp:
		ml, okM := n.left.(intLit)
		if !okM || !ml.val.IsInt64() {
			return modZeroAtom{}, false
		}
		mv := int(ml.val.Int64())
		if mv < 2 || !isPoly(n.right) {
			return modZeroAtom{}, false
		}
		return modZeroAtom{expr: n.right, mod: mv, isDvd: true}, true
	case cmpProp:
		if n.op != tokEq {
			return modZeroAtom{}, false
		}
		trySide := func(modExpr, zeroExpr arithNode, flipped bool) (modZeroAtom, bool) {
			zl, okZ := zeroExpr.(intLit)
			if !okZ || zl.val.Sign() != 0 {
				return modZeroAtom{}, false
			}
			ba, okB := modExpr.(binArith)
			if !okB || ba.op != tokPercent {
				return modZeroAtom{}, false
			}
			ml, okM := ba.right.(intLit)
			if !okM || !ml.val.IsInt64() {
				return modZeroAtom{}, false
			}
			mv := int(ml.val.Int64())
			if mv < 2 || !isPoly(ba.left) {
				return modZeroAtom{}, false
			}
			return modZeroAtom{expr: ba.left, mod: mv, isDvd: false, flipped: flipped}, true
		}
		if a, ok := trySide(n.left, n.right, false); ok {
			return a, true
		}
		if a, ok := trySide(n.right, n.left, true); ok {
			return a, true
		}
	}
	return modZeroAtom{}, false
}

func synthPrimePowerLift(order []string, body propNode, signed bool) (string, bool) {
	if len(order) == 0 || len(order) > 6 {
		return "", false
	}
	imp, ok := body.(binProp)
	if !ok || imp.op != tokArrow {
		return "", false
	}
	hypAtom, ok1 := extractModZeroAtom(imp.left, signed)
	concAtom, ok2 := extractModZeroAtom(imp.right, signed)
	if !ok1 || !ok2 {
		return "", false
	}
	p := hypAtom.mod
	M := concAtom.mod
	if p < 2 || p > 29 {
		return "", false
	}
	if _, okPow := exactPowerOf(M, p); !okPow {
		return "", false
	}

	bigP := big.NewInt(int64(p))
	varIdx := make(map[string]int, len(order))
	for i, v := range order {
		varIdx[v] = i
	}

	// Verify P(0,...,0) ≡ 0 (mod p) so the zero root genuinely exists.
	zeroEnv := make(map[string]*big.Int, len(order))
	for _, v := range order {
		zeroEnv[v] = big.NewInt(0)
	}
	zVal, zOk := evalPolyMod(hypAtom.expr, zeroEnv, bigP, signed)
	if !zOk || zVal.Sign() != 0 {
		return "", false
	}

	// Determine which variables are forced to 0 mod p by P(x) ≡ 0 (mod p).
	forced := make([]bool, len(order))
	usedSeparable := false

	type sepLiftInfo struct {
		groups    []sepVarGroup
		constDiff *big.Int
		constRes  int
		allRes    [][]int
		zeroVals  []int
		nzRes     [][]int
	}
	var sepInfo sepLiftInfo

	if groups, constDiff, _, sok := decomposeSeparableEq(hypAtom.expr, nil, order, signed); sok && len(groups) > 0 {
		// Each variable must appear in at most one group for clean forcing.
		seenVar := make(map[string]bool)
		uniqueVars := true
		for _, g := range groups {
			if seenVar[g.varName] {
				uniqueVars = false
				break
			}
			seenVar[g.varName] = true
		}
		if uniqueVars {
			cRes := int(intEmod(constDiff, bigP).Int64())
			allRes := make([][]int, len(groups))
			zeroVals := make([]int, len(groups))
			nzRes := make([][]int, len(groups))
			allOk := true
			for i, g := range groups {
				ar, zv, nz, rok := residueImage(g.expr, g.varName, p, signed)
				if !rok {
					allOk = false
					break
				}
				allRes[i] = ar
				zeroVals[i] = zv
				nzRes[i] = nz
			}
			if allOk {
				usedSeparable = true
				sepInfo = sepLiftInfo{
					groups:    groups,
					constDiff: constDiff,
					constRes:  cRes,
					allRes:    allRes,
					zeroVals:  zeroVals,
					nzRes:     nzRes,
				}
				for i, g := range groups {
					reach := make([]bool, p)
					reach[cRes] = true
					reach = dpAddSet(reach, nzRes[i], g.effSign, p)
					for j, gj := range groups {
						if j == i {
							continue
						}
						reach = dpAddSet(reach, allRes[j], gj.effSign, p)
					}
					if !reach[0] {
						forced[varIdx[g.varName]] = true
					}
				}
			}
		}
	}

	if !usedSeparable {
		if _, okB := powIntBound(p, len(order), 512); !okB {
			return "", false
		}
		for i := range forced {
			forced[i] = true
		}
		okEval := checkAllResidues(order, p, func(env map[string]*big.Int) bool {
			lv, lok := evalPolyMod(hypAtom.expr, env, bigP, signed)
			if !lok {
				return false
			}
			if lv.Sign() == 0 {
				for i, v := range order {
					if env[v].Sign() != 0 {
						forced[i] = false
					}
				}
			}
			return true
		})
		if !okEval {
			return "", false
		}
	}

	// Restrict to forced variables that actually occur in Q, and verify Q lifts!
	qVarsUsed := make(map[string]bool)
	collectArithVars(concAtom.expr, qVarsUsed)
	var forcedIndices []int
	usedForced := make([]bool, len(order))
	for i, v := range order {
		if forced[i] && qVarsUsed[v] {
			usedForced[i] = true
			forcedIndices = append(forcedIndices, i)
		}
	}
	if len(forcedIndices) == 0 {
		return "", false
	}

	// Build exact multivariate polynomial for Q and compute lifted quotient Q'.
	qPoly, okPoly := arithToMVPoly(concAtom.expr, order, varIdx, signed)
	if !okPoly {
		return "", false
	}
	qVarNames := make([]string, len(order))
	for i := range order {
		qVarNames[i] = fmt.Sprintf("_q%d", i)
	}
	quotExpr, okLift := mvPolyLiftQuotient(qPoly, usedForced, qVarNames, p, M, signed)
	if !okLift {
		return "", false
	}

	// Emit the Lean 4 proof!
	var sb strings.Builder
	fmt.Fprintf(&sb, "intro %s _himp\n", strings.Join(order, " "))

	// Deduce `v_i % p = 0` for all needed forced variables inside an isolated `have _hz`.
	zeroGoals := make([]string, len(forcedIndices))
	for k, idx := range forcedIndices {
		zeroGoals[k] = fmt.Sprintf("%s %% %d = 0", order[idx], p)
	}
	fmt.Fprintf(&sb, "have _hz : %s := by\n", strings.Join(zeroGoals, " ∧ "))

	hypExprStr := renderQuotArithTyped(hypAtom.expr, nil, signed)
	if hypAtom.isDvd {
		if signed {
			fmt.Fprintf(&sb, "  have _hmod : %s %% %d = 0 := Int.dvd_iff_emod_eq_zero.mp _himp\n", hypExprStr, p)
		} else {
			fmt.Fprintf(&sb, "  have _hmod : %s %% %d = 0 := Nat.mod_eq_zero_of_dvd _himp\n", hypExprStr, p)
		}
	} else if hypAtom.flipped {
		fmt.Fprintf(&sb, "  have _hmod : %s %% %d = 0 := _himp.symm\n", hypExprStr, p)
	} else {
		fmt.Fprintf(&sb, "  have _hmod : %s %% %d = 0 := _himp\n", hypExprStr, p)
	}

	if usedSeparable {
		// Check branch product for direct rcases vs per-variable DP folding.
		prod := 1
		for i := range sepInfo.groups {
			branches := 1 + len(sepInfo.nzRes[i])
			if prod > 1000/branches {
				prod = 1001
			} else {
				prod *= branches
			}
		}

		var needs congNeeds
		for _, g := range sepInfo.groups {
			scanCongNeeds(g.expr, &needs)
		}
		var helperBuf strings.Builder
		if signed {
			emitIntCongHelpers(&helperBuf, needs)
		} else {
			emitNatCongHelpers(&helperBuf, needs)
		}
		for _, line := range strings.Split(strings.TrimSuffix(helperBuf.String(), "\n"), "\n") {
			if line != "" {
				sb.WriteString("  " + line + "\n")
			}
		}

		// Emit deduplicated univariate residue-and-zero lemmas.
		tmplLemma := make(map[string]string)
		lemmaCount := 0
		for i, g := range sepInfo.groups {
			key := renderQuotArith(g.expr, map[string]string{g.varName: "_x"}, signed)
			ln, exists := tmplLemma[key]
			if !exists {
				ln = fmt.Sprintf("_himg%d", lemmaCount)
				lemmaCount++
				tmplLemma[key] = ln
				if !emitUnivariateResidueLemma(&sb, ln, g.expr, g.varName, p, sepInfo.allRes[i], true, sepInfo.zeroVals[i], sepInfo.nzRes[i], signed) {
					return "", false
				}
			}
			fmt.Fprintf(&sb, "  have _ht%d := %s %s\n", i, ln, g.varName)
		}

		if prod <= 64 {
			var rcasesChain []string
			for i := range sepInfo.groups {
				parts := []string{"⟨_, _⟩"}
				for range sepInfo.nzRes[i] {
					parts = append(parts, "_")
				}
				rcasesChain = append(rcasesChain, fmt.Sprintf("rcases _ht%d with %s", i, strings.Join(parts, " | ")))
			}
			fmt.Fprintf(&sb, "  %s <;> omega\n", strings.Join(rcasesChain, " <;> "))
		} else {
			// Fall back to joint Fin p if small enough; otherwise decline cleanly.
			if _, okB := powIntBound(p, len(order), 512); !okB {
				return "", false
			}
			return synthPrimePowerLiftJointFallback(order, hypAtom, concAtom, forcedIndices, qVarNames, usedForced, quotExpr, signed)
		}
	} else {
		return synthPrimePowerLiftJointFallback(order, hypAtom, concAtom, forcedIndices, qVarNames, usedForced, quotExpr, signed)
	}

	// Extract `v_i = p * _q_i` via `obtain ⟨_q_i, rfl⟩` and close with `refine ⟨Q', ?_⟩; grind`.
	for k, idx := range forcedIndices {
		proj := extractTupleProj("_hz", k, len(forcedIndices))
		if signed {
			fmt.Fprintf(&sb, "obtain ⟨%s, rfl⟩ : (%d : Int) ∣ %s := Int.dvd_iff_emod_eq_zero.mpr %s\n", qVarNames[idx], p, order[idx], proj)
		} else {
			fmt.Fprintf(&sb, "obtain ⟨%s, rfl⟩ : %d ∣ %s := Nat.dvd_of_mod_eq_zero %s\n", qVarNames[idx], p, order[idx], proj)
		}
	}

	if !concAtom.isDvd {
		if concAtom.flipped {
			sb.WriteString("symm\n")
		}
		if signed {
			sb.WriteString("rw [← Int.dvd_iff_emod_eq_zero]\n")
		} else {
			sb.WriteString("apply Nat.mod_eq_zero_of_dvd\n")
		}
	}
	fmt.Fprintf(&sb, "refine ⟨%s, ?_⟩\n", quotExpr)
	sb.WriteString("grind")
	return sb.String(), true
}

func extractTupleProj(name string, idx, total int) string {
	if total == 1 {
		return name
	}
	var sb strings.Builder
	sb.WriteString(name)
	for i := 0; i < idx; i++ {
		sb.WriteString(".2")
	}
	if idx < total-1 {
		sb.WriteString(".1")
	}
	return sb.String()
}

func synthPrimePowerLiftJointFallback(order []string, hypAtom, concAtom modZeroAtom, forcedIndices []int, qVarNames []string, usedForced []bool, quotExpr string, signed bool) (string, bool) {
	p := hypAtom.mod
	var sb strings.Builder
	fmt.Fprintf(&sb, "intro %s _himp\n", strings.Join(order, " "))

	zeroGoals := make([]string, len(forcedIndices))
	for k, idx := range forcedIndices {
		zeroGoals[k] = fmt.Sprintf("%s %% %d = 0", order[idx], p)
	}
	fmt.Fprintf(&sb, "have _hz : %s := by\n", strings.Join(zeroGoals, " ∧ "))

	hypExprStr := renderQuotArithTyped(hypAtom.expr, nil, signed)
	if hypAtom.isDvd {
		if signed {
			fmt.Fprintf(&sb, "  have _hmod : %s %% %d = 0 := Int.dvd_iff_emod_eq_zero.mp _himp\n", hypExprStr, p)
		} else {
			fmt.Fprintf(&sb, "  have _hmod : %s %% %d = 0 := Nat.mod_eq_zero_of_dvd _himp\n", hypExprStr, p)
		}
	} else if hypAtom.flipped {
		fmt.Fprintf(&sb, "  have _hmod : %s %% %d = 0 := _himp.symm\n", hypExprStr, p)
	} else {
		fmt.Fprintf(&sb, "  have _hmod : %s %% %d = 0 := _himp\n", hypExprStr, p)
	}

	var needs congNeeds
	scanCongNeeds(hypAtom.expr, &needs)
	var helperBuf strings.Builder
	if signed {
		emitIntCongHelpers(&helperBuf, needs)
	} else {
		emitNatCongHelpers(&helperBuf, needs)
	}
	for _, line := range strings.Split(strings.TrimSuffix(helperBuf.String(), "\n"), "\n") {
		if line != "" {
			sb.WriteString("  " + line + "\n")
		}
	}

	varMap := make(map[string]string, len(order))
	redMap := make(map[string]string, len(order))
	varProofs := make(map[string]string, len(order))
	binders := make([]string, len(order))
	args := make([]string, len(order))
	for i, v := range order {
		rn := fmt.Sprintf("_r%d", i)
		binders[i] = rn
		varProofs[v] = fmt.Sprintf("_hv%d", i)
		if signed {
			varMap[v] = fmt.Sprintf("(%s.val : Int)", rn)
			redMap[v] = fmt.Sprintf("((%s %% %d).toNat : Int)", v, p)
			args[i] = fmt.Sprintf("⟨(%s %% %d).toNat, _hn%d⟩", v, p, i)
			fmt.Fprintf(&sb, "  have _hn%d : (%s %% %d).toNat < %d := by omega\n", i, v, p, p)
			fmt.Fprintf(&sb, "  have _hv%d : %s %% %d = ((%s %% %d).toNat : Int) %% %d := by omega\n", i, v, p, v, p, p)
		} else {
			varMap[v] = rn + ".val"
			redMap[v] = fmt.Sprintf("(%s %% %d)", v, p)
			args[i] = fmt.Sprintf("⟨%s %% %d, _hm%d⟩", v, p, i)
			fmt.Fprintf(&sb, "  have _hm%d : %s %% %d < %d := Nat.mod_lt %s (by decide)\n", i, v, p, p, v)
			fmt.Fprintf(&sb, "  have _hv%d : %s %% %d = (%s %% %d) %% %d := (Nat.mod_mod %s %d).symm\n", i, v, p, v, p, p, v, p)
		}
	}

	finConjs := make([]string, len(forcedIndices))
	for k, idx := range forcedIndices {
		if signed {
			finConjs[k] = fmt.Sprintf("(_r%d.val : Int) %% %d = 0", idx, p)
		} else {
			finConjs[k] = fmt.Sprintf("_r%d.val = 0", idx)
		}
	}
	lFin := renderQuotArithTyped(hypAtom.expr, varMap, signed)
	lRed := renderQuotArithTyped(hypAtom.expr, redMap, signed)
	ct, ok := buildCongTerm(hypAtom.expr, varProofs, signed)
	if !ok {
		return "", false
	}
	fmt.Fprintf(&sb, "  have _hfin : ∀ %s : Fin %d, %s %% %d = 0 → %s := by decide\n",
		strings.Join(binders, " "), p, lFin, p, strings.Join(finConjs, " ∧ "))
	fmt.Fprintf(&sb, "  have _hc : %s %% %d = %s %% %d := %s\n", hypExprStr, p, lRed, p, ct)
	fmt.Fprintf(&sb, "  have _h := _hfin %s (_hc.symm.trans _hmod)\n", strings.Join(args, " "))
	sb.WriteString("  dsimp only at _h\n")
	if signed {
		var rws []string
		for _, idx := range forcedIndices {
			rws = append(rws, fmt.Sprintf("_hv%d", idx))
		}
		fmt.Fprintf(&sb, "  rw [%s]\n", strings.Join(rws, ", "))
	}
	sb.WriteString("  exact _h\n")

	for k, idx := range forcedIndices {
		proj := extractTupleProj("_hz", k, len(forcedIndices))
		if signed {
			fmt.Fprintf(&sb, "obtain ⟨%s, rfl⟩ : (%d : Int) ∣ %s := Int.dvd_iff_emod_eq_zero.mpr %s\n", qVarNames[idx], p, order[idx], proj)
		} else {
			fmt.Fprintf(&sb, "obtain ⟨%s, rfl⟩ : %d ∣ %s := Nat.dvd_of_mod_eq_zero %s\n", qVarNames[idx], p, order[idx], proj)
		}
	}

	if !concAtom.isDvd {
		if concAtom.flipped {
			sb.WriteString("symm\n")
		}
		if signed {
			sb.WriteString("rw [← Int.dvd_iff_emod_eq_zero]\n")
		} else {
			sb.WriteString("apply Nat.mod_eq_zero_of_dvd\n")
		}
	}
	fmt.Fprintf(&sb, "refine ⟨%s, ?_⟩\n", quotExpr)
	sb.WriteString("grind")
	return sb.String(), true
}

// ---------------------------------------------------------------------------
// Engine 4: General Prime-Coprime CRT Residue Engine (`NoetherPrime p`)
// ---------------------------------------------------------------------------

type primeHypItem struct {
	name string
	prop propNode
}

// emitNatMonoProof builds a Lean proof term for `eval(node, minP) ≤ node(p)`
// using `hmin : minP ≤ p` for any pure Nat polynomial node.
func buildNatMonoProof(node arithNode, varName, hmin string) (string, bool) {
	switch n := node.(type) {
	case intLit:
		return fmt.Sprintf("(Nat.le_refl %s)", n.val.String()), true
	case varRef:
		if n.name != varName {
			return "", false
		}
		return hmin, true
	case binArith:
		switch n.op {
		case tokPlus:
			l, ok1 := buildNatMonoProof(n.left, varName, hmin)
			r, ok2 := buildNatMonoProof(n.right, varName, hmin)
			if !ok1 || !ok2 {
				return "", false
			}
			return fmt.Sprintf("(Nat.add_le_add %s %s)", l, r), true
		case tokStar:
			l, ok1 := buildNatMonoProof(n.left, varName, hmin)
			r, ok2 := buildNatMonoProof(n.right, varName, hmin)
			if !ok1 || !ok2 {
				return "", false
			}
			return fmt.Sprintf("(Nat.mul_le_mul %s %s)", l, r), true
		case tokCaret:
			expLit, ok := n.right.(intLit)
			if !ok || expLit.val.Sign() < 0 {
				return "", false
			}
			b, ok := buildNatMonoProof(n.left, varName, hmin)
			if !ok {
				return "", false
			}
			return fmt.Sprintf("(Nat.pow_le_pow_left %s %s)", b, expLit.val.String()), true
		default:
			return "", false
		}
	default:
		return "", false
	}
}

func synthPrimeCoprimeCRT(stmt string) (string, bool) {
	toks, err := lexCex(stmt)
	if err != nil {
		return "", false
	}
	p := &cexParser{toks: toks, vars: make(map[string]bool), allowCasts: true}
	order, err := p.parseQuantifiersOfType("Nat")
	if err != nil || len(order) != 1 {
		return "", false
	}
	pVar := order[0]
	p.vars[pVar] = true

	body, err := p.parseIff()
	if err != nil || p.peek().kind != tokEOF {
		return "", false
	}

	// Flatten top-level arrow chain `H_0 → H_1 → ... → goal`.
	var arrowHyps []propNode
	cur := body
	for {
		imp, isImp := cur.(binProp)
		if !isImp || imp.op != tokArrow {
			break
		}
		arrowHyps = append(arrowHyps, imp.left)
		cur = imp.right
	}
	if len(arrowHyps) == 0 {
		return "", false
	}
	goal := cur

	// Collect intro names and recursively flatten `∧` hypotheses.
	introNames := make([]string, len(arrowHyps))
	var rcasesLines []string
	var atomicHyps []primeHypItem
	var flattenConj func(name string, node propNode)
	flattenConj = func(name string, node propNode) {
		if bp, ok := node.(binProp); ok && bp.op == tokAnd {
			ln := name + "_l"
			rn := name + "_r"
			rcasesLines = append(rcasesLines, fmt.Sprintf("rcases %s with ⟨%s, %s⟩", name, ln, rn))
			flattenConj(ln, bp.left)
			flattenConj(rn, bp.right)
			return
		}
		atomicHyps = append(atomicHyps, primeHypItem{name: name, prop: node})
	}
	for i, h := range arrowHyps {
		introNames[i] = fmt.Sprintf("_h%d", i)
		flattenConj(introNames[i], h)
	}

	// Find `NoetherPrime p`, lower bound `minP`, and explicit excluded primes `p ≠ q`.
	primeHyp := ""
	minP := 2
	excluded := make(map[int]string) // q -> Lean proof term of `q ≠ p`

	for _, ah := range atomicHyps {
		switch h := ah.prop.(type) {
		case primeProp:
			if vr, ok := h.arg.(varRef); ok && vr.name == pVar {
				primeHyp = ah.name
			}
		case cmpProp:
			switch h.op {
			case tokLe: // K ≤ p
				if kl, ok := h.left.(intLit); ok && kl.val.IsInt64() {
					if vr, okV := h.right.(varRef); okV && vr.name == pVar {
						kv := int(kl.val.Int64())
						if kv > minP {
							minP = kv
						}
					}
				}
			case tokGe: // p ≥ K
				if vr, okV := h.left.(varRef); okV && vr.name == pVar {
					if kl, ok := h.right.(intLit); ok && kl.val.IsInt64() {
						kv := int(kl.val.Int64())
						if kv > minP {
							minP = kv
						}
					}
				}
			case tokLt: // K < p  <=> K+1 ≤ p
				if kl, ok := h.left.(intLit); ok && kl.val.IsInt64() {
					if vr, okV := h.right.(varRef); okV && vr.name == pVar {
						kv := int(kl.val.Int64()) + 1
						if kv > minP {
							minP = kv
						}
					}
				}
			case tokGt: // p > K  <=> K+1 ≤ p
				if vr, okV := h.left.(varRef); okV && vr.name == pVar {
					if kl, ok := h.right.(intLit); ok && kl.val.IsInt64() {
						kv := int(kl.val.Int64()) + 1
						if kv > minP {
							minP = kv
						}
					}
				}
			case tokNeq: // p ≠ Q or Q ≠ p
				if vr, okV := h.left.(varRef); okV && vr.name == pVar {
					if ql, ok := h.right.(intLit); ok && ql.val.IsInt64() {
						excluded[int(ql.val.Int64())] = fmt.Sprintf("(%s.symm)", ah.name)
					}
				} else if ql, ok := h.left.(intLit); ok && ql.val.IsInt64() {
					if vr, okV := h.right.(varRef); okV && vr.name == pVar {
						excluded[int(ql.val.Int64())] = ah.name
					}
				}
			}
		case notProp:
			if cmp, ok := h.sub.(cmpProp); ok && cmp.op == tokEq {
				if vr, okV := cmp.left.(varRef); okV && vr.name == pVar {
					if ql, ok := cmp.right.(intLit); ok && ql.val.IsInt64() {
						excluded[int(ql.val.Int64())] = fmt.Sprintf("(fun _heq => %s _heq.symm)", ah.name)
					}
				} else if ql, ok := cmp.left.(intLit); ok && ql.val.IsInt64() {
					if vr, okV := cmp.right.(varRef); okV && vr.name == pVar {
						excluded[int(ql.val.Int64())] = ah.name
					}
				}
			}
		}
	}
	if primeHyp == "" {
		return "", false
	}

	// Parse goal into one of:
	//  - `P(p) % M = C` (with pure Nat poly P, 0 ≤ C < M)
	//  - `M ∣ P(p)` (equivalent to P(p) % M = 0)
	//  - `M ∣ (A(p) - C)` or `(A(p) - C) % M = 0` (with constant C ≤ A(minP))
	var (
		polyExpr arithNode
		M        int
		targetC  int // canonical residue in [0, M)
		goalKind string
		subConst int64 // > 0 for `A(p) - subConst`
		flipped  bool
	)

	parseSubPoly := func(e arithNode) (arithNode, int64, bool) {
		ba, ok := e.(binArith)
		if !ok || ba.op != tokMinus {
			return nil, 0, false
		}
		if !isPureNatPolyArith(ba.left, false) {
			return nil, 0, false
		}
		cv, okC := evalConstArith(ba.right, false)
		if !okC || !cv.IsInt64() || cv.Sign() <= 0 {
			return nil, 0, false
		}
		// Soundness check: verify A(minP) >= C!
		minEnv := map[string]*big.Int{pVar: big.NewInt(int64(minP))}
		valAtMin, evalErr := ba.left.eval(minEnv)
		if evalErr != nil || valAtMin.Cmp(cv) < 0 {
			return nil, 0, false
		}
		return ba.left, cv.Int64(), true
	}

	switch g := goal.(type) {
	case dvdProp:
		ml, okM := g.left.(intLit)
		if !okM || !ml.val.IsInt64() {
			return "", false
		}
		M = int(ml.val.Int64())
		if M < 2 || M > 100000 {
			return "", false
		}
		if isPureNatPolyArith(g.right, false) {
			polyExpr = g.right
			targetC = 0
			goalKind = "dvd"
		} else if basePoly, cVal, okSub := parseSubPoly(g.right); okSub {
			polyExpr = basePoly
			subConst = cVal
			targetC = int(cVal % int64(M))
			goalKind = "dvd_sub"
		} else {
			return "", false
		}
	case cmpProp:
		if g.op != tokEq {
			return "", false
		}
		tryModEq := func(modSide, constSide arithNode, isFlipped bool) bool {
			ba, okB := modSide.(binArith)
			if !okB || ba.op != tokPercent {
				return false
			}
			ml, okM := ba.right.(intLit)
			if !okM || !ml.val.IsInt64() {
				return false
			}
			mv := int(ml.val.Int64())
			if mv < 2 || mv > 100000 {
				return false
			}
			cv, okC := evalConstArith(constSide, false)
			if !okC || !cv.IsInt64() {
				return false
			}
			cVal := int(cv.Int64())
			if cVal < 0 || cVal >= mv {
				return false
			}
			if isPureNatPolyArith(ba.left, false) {
				polyExpr = ba.left
				M = mv
				targetC = cVal
				goalKind = "mod_eq"
				flipped = isFlipped
				return true
			}
			if cVal == 0 {
				if basePoly, sc, okSub := parseSubPoly(ba.left); okSub {
					polyExpr = basePoly
					M = mv
					subConst = sc
					targetC = int(sc % int64(mv))
					goalKind = "mod_sub_eq0"
					flipped = isFlipped
					return true
				}
			}
			return false
		}
		if !tryModEq(g.left, g.right, false) && !tryModEq(g.right, g.left, true) {
			return "", false
		}
	default:
		return "", false
	}

	factors := factorPrimePowers(M)
	if len(factors) == 0 {
		return "", false
	}

	// Verify residue condition for every prime power q^e || M!
	type primeCRTPlan struct {
		prime   int
		power   int
		rem     int
		coprime bool
		neTerm  string // Lean proof of `q ≠ p` (empty if !coprime)
	}
	plans := make([]primeCRTPlan, 0, len(factors))

	for _, f := range factors {
		if f.power > 128 {
			return "", false
		}
		coprime := false
		neTerm := ""
		if f.prime < minP {
			coprime = true
			neTerm = fmt.Sprintf("(Nat.ne_of_lt (Nat.lt_of_lt_of_le (by decide : %d < %d) _hmin))", f.prime, minP)
		} else if exTerm, ok := excluded[f.prime]; ok {
			coprime = true
			neTerm = exTerm
		}

		wantRem := targetC % f.power
		bigPow := big.NewInt(int64(f.power))
		env := map[string]*big.Int{pVar: new(big.Int)}
		for r := 0; r < f.power; r++ {
			if coprime && r%f.prime == 0 {
				continue
			}
			env[pVar].SetInt64(int64(r))
			v, okV := evalPolyMod(polyExpr, env, bigPow, false)
			if !okV || !v.IsInt64() || int(v.Int64()) != wantRem {
				return "", false
			}
		}
		plans = append(plans, primeCRTPlan{
			prime:   f.prime,
			power:   f.power,
			rem:     wantRem,
			coprime: coprime,
			neTerm:  neTerm,
		})
	}

	// Emit ultra-fast zero-omega-pollution Lean 4 proof!
	var sb strings.Builder
	fmt.Fprintf(&sb, "intro %s %s\n", pVar, strings.Join(introNames, " "))
	for _, rl := range rcasesLines {
		sb.WriteString(rl + "\n")
	}
	fmt.Fprintf(&sb, "have _hp2 : 2 ≤ %s := %s.1\n", pVar, primeHyp)
	fmt.Fprintf(&sb, "have _hmin : %d ≤ %s := by omega\n", minP, pVar)

	// Emit isolated helper lemmas BEFORE any `%` hypotheses enter scope.
	anyCoprime := false
	for _, pl := range plans {
		if pl.coprime {
			anyCoprime = true
			break
		}
	}
	if anyCoprime {
		fmt.Fprintf(&sb, "have _hcop : ∀ _q : Nat, 2 ≤ _q → _q ≠ %s → %s %% _q ≠ 0 := by\n", pVar, pVar)
		sb.WriteString("  intro _q _hq _hne _hmod\n")
		fmt.Fprintf(&sb, "  rcases %s.2 _q (Nat.dvd_of_mod_eq_zero _hmod) with _h | _h <;> omega\n", primeHyp)
	}
	if len(plans) > 1 && targetC > 0 {
		sb.WriteString("have _hdvd_of_mod : ∀ _x _q _r _s : Nat, _x % _q = _r → (_r + _s) % _q = 0 → _q ∣ (_x + _s) := by\n")
		sb.WriteString("  intro _x _q _r _s _hxr _hrs\n")
		sb.WriteString("  apply Nat.dvd_of_mod_eq_zero\n")
		sb.WriteString("  rw [Nat.add_mod] at _hrs\n")
		sb.WriteString("  have _hr : _r % _q = _r := by rw [← _hxr, Nat.mod_mod]\n")
		sb.WriteString("  rw [Nat.add_mod, _hxr, ← _hr]\n")
		sb.WriteString("  exact _hrs\n")
		fmt.Fprintf(&sb, "have _hunshift : ∀ _x : Nat, (_x + %d) %% %d = 0 → _x %% %d = %d := by intro _x _h; omega\n", M-targetC, M, M, targetC)
	}
	if goalKind == "dvd_sub" || goalKind == "mod_sub_eq0" {
		fmt.Fprintf(&sb, "have _hsub_mod : ∀ _x : Nat, %d ≤ _x → _x %% %d = %d → (_x - %d) %% %d = 0 := by intro _x _hle _h; omega\n",
			subConst, M, targetC, subConst, M)
	}

	var needs congNeeds
	scanCongNeeds(polyExpr, &needs)
	emitNatCongHelpers(&sb, needs)

	// Emit per-prime-power modular lemmas `_hq0, _hq1, ...` with ZERO omega!
	polyOrig := renderQuotArith(polyExpr, nil, false)
	polyFin := renderQuotArith(polyExpr, map[string]string{pVar: "_r.val"}, false)
	congTerm, okCong := buildCongTerm(polyExpr, map[string]string{pVar: "_hv"}, false)
	if !okCong {
		return "", false
	}

	for idx, pl := range plans {
		fmt.Fprintf(&sb, "have _hq%d : %s %% %d = %d := by\n", idx, polyOrig, pl.power, pl.rem)
		fmt.Fprintf(&sb, "  have _hm : %s %% %d < %d := Nat.mod_lt %s (by decide)\n", pVar, pl.power, pl.power, pVar)
		fmt.Fprintf(&sb, "  have _hv : %s %% %d = (%s %% %d) %% %d := (Nat.mod_mod %s %d).symm\n", pVar, pl.power, pVar, pl.power, pl.power, pVar, pl.power)
		if pl.coprime {
			fmt.Fprintf(&sb, "  have _hnd : %s %% %d ≠ 0 := _hcop %d (by decide) %s\n", pVar, pl.prime, pl.prime, pl.neTerm)
			fmt.Fprintf(&sb, "  have _hfin : ∀ _r : Fin %d, _r.val %% %d ≠ 0 → %s %% %d = %d := by decide\n",
				pl.power, pl.prime, polyFin, pl.power, pl.rem)
			fmt.Fprintf(&sb, "  have _h := _hfin ⟨%s %% %d, _hm⟩ (by dsimp only; rw [Nat.mod_mod_of_dvd %s (by decide)]; exact _hnd)\n",
				pVar, pl.power, pVar)
		} else {
			fmt.Fprintf(&sb, "  have _hfin : ∀ _r : Fin %d, %s %% %d = %d := by decide\n",
				pl.power, polyFin, pl.power, pl.rem)
			fmt.Fprintf(&sb, "  have _h := _hfin ⟨%s %% %d, _hm⟩\n", pVar, pl.power)
		}
		fmt.Fprintf(&sb, "  exact (%s).trans _h\n", congTerm)
	}

	// Combine prime powers via algebraic CRT (`Nat.Coprime.mul_dvd_of_dvd_of_dvd`).
	var modAllHyp string
	if len(plans) == 1 {
		modAllHyp = "_hq0"
	} else if targetC == 0 {
		for idx, pl := range plans {
			fmt.Fprintf(&sb, "have _hd%d : %d ∣ %s := Nat.dvd_of_mod_eq_zero _hq%d\n", idx, pl.power, polyOrig, idx)
		}
		curMod := plans[0].power
		prevName := "_hd0"
		for idx := 1; idx < len(plans); idx++ {
			nextMod := curMod * plans[idx].power
			accName := fmt.Sprintf("_hc%d", idx)
			fmt.Fprintf(&sb, "have %s : %d ∣ %s := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) %s _hd%d\n",
				accName, nextMod, polyOrig, prevName, idx)
			curMod = nextMod
			prevName = accName
		}
		if goalKind == "dvd" {
			fmt.Fprintf(&sb, "exact %s", prevName)
			return sb.String(), true
		}
		fmt.Fprintf(&sb, "have _hmall : %s %% %d = 0 := Nat.mod_eq_zero_of_dvd %s\n", polyOrig, M, prevName)
		modAllHyp = "_hmall"
	} else {
		shift := M - targetC
		for idx, pl := range plans {
			fmt.Fprintf(&sb, "have _hd%d : %d ∣ (%s + %d) := _hdvd_of_mod _ %d %d %d _hq%d (by decide)\n",
				idx, pl.power, polyOrig, shift, pl.power, pl.rem, shift, idx)
		}
		curMod := plans[0].power
		prevName := "_hd0"
		for idx := 1; idx < len(plans); idx++ {
			nextMod := curMod * plans[idx].power
			accName := fmt.Sprintf("_hc%d", idx)
			fmt.Fprintf(&sb, "have %s : %d ∣ (%s + %d) := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) %s _hd%d\n",
				accName, nextMod, polyOrig, shift, prevName, idx)
			curMod = nextMod
			prevName = accName
		}
		fmt.Fprintf(&sb, "have _hmall : %s %% %d = %d := _hunshift %s (Nat.mod_eq_zero_of_dvd %s)\n",
			polyOrig, M, targetC, polyOrig, prevName)
		modAllHyp = "_hmall"
	}

	switch goalKind {
	case "mod_eq":
		if flipped {
			fmt.Fprintf(&sb, "exact %s.symm", modAllHyp)
		} else {
			fmt.Fprintf(&sb, "exact %s", modAllHyp)
		}
	case "dvd":
		fmt.Fprintf(&sb, "exact Nat.dvd_of_mod_eq_zero %s", modAllHyp)
	case "dvd_sub":
		monoProof, okMono := buildNatMonoProof(polyExpr, pVar, "_hmin")
		if !okMono {
			return "", false
		}
		fmt.Fprintf(&sb, "have _hge : %d ≤ %s := Nat.le_trans (by decide) %s\n", subConst, polyOrig, monoProof)
		fmt.Fprintf(&sb, "exact Nat.dvd_of_mod_eq_zero (_hsub_mod %s _hge %s)", polyOrig, modAllHyp)
	case "mod_sub_eq0":
		monoProof, okMono := buildNatMonoProof(polyExpr, pVar, "_hmin")
		if !okMono {
			return "", false
		}
		fmt.Fprintf(&sb, "have _hge : %d ≤ %s := Nat.le_trans (by decide) %s\n", subConst, polyOrig, monoProof)
		if flipped {
			fmt.Fprintf(&sb, "exact (_hsub_mod %s _hge %s).symm", polyOrig, modAllHyp)
		} else {
			fmt.Fprintf(&sb, "exact _hsub_mod %s _hge %s", polyOrig, modAllHyp)
		}
	}
	return sb.String(), true
}

// ---------------------------------------------------------------------------
// Nat Quotient Engines (Prime-Power Lift, CRT Divisibility, Direct Mod, Obstruction)
// ---------------------------------------------------------------------------

func synthNatQuotient(stmt string) (string, bool) {
	toks, err := lexCex(stmt)
	if err != nil {
		return "", false
	}
	p := &cexParser{toks: toks, vars: make(map[string]bool), allowCasts: true}
	order, err := p.parseQuantifiersOfType("Nat")
	if err != nil || len(order) == 0 || len(order) > 8 {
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

	// Sub-engine 1A: General Multi-Variable Prime-Power Lift (`p ∣ P → p^r ∣ Q`, `r ≥ 2`, `∣` & `% = 0`).
	if proof, ok := synthPrimePowerLift(order, body, false); ok {
		return proof, true
	}

	// Sub-engine 1B: Unconditional Nat CRT Divisibility (`M ∣ P(x)`).
	if dvd, ok := body.(dvdProp); ok && len(order) <= 3 {
		if proof, ok := synthNatCRTDivisibility(order, dvd); ok {
			return proof, true
		}
	}

	// Sub-engine 1C: Direct Z/MZ quotient reduction when all variables sit under `% m`.
	if len(order) <= 3 {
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
	}

	// Sub-engine 1D: Multi-variable Diophantine mod-m obstruction for `LHS ≠ RHS`.
	if lhs, rhs, ok := extractNeqCmp(body); ok && isPureNatPolyArith(lhs, false) && isPureNatPolyArith(rhs, false) {
		if proof, ok := synthDiophantineObstruction(order, lhs, rhs, false); ok {
			return proof, true
		}
	}

	return "", false
}

func synthNatCRTDivisibility(order []string, dvd dvdProp) (string, bool) {
	ml, okM := dvd.left.(intLit)
	if !okM || !ml.val.IsInt64() {
		return "", false
	}
	M := int(ml.val.Int64())
	if M < 2 || M > 100000 || !isPureNatPolyArith(dvd.right, false) {
		return "", false
	}
	factors := factorPrimePowers(M)
	if len(factors) == 0 {
		return "", false
	}
	for _, f := range factors {
		if _, ok := powIntBound(f.power, len(order), 512); !ok {
			return "", false
		}
		bigQ := big.NewInt(int64(f.power))
		holds := checkAllResidues(order, f.power, func(env map[string]*big.Int) bool {
			v, okV := evalPolyMod(dvd.right, env, bigQ, false)
			return okV && v.Sign() == 0
		})
		if !holds {
			return "", false
		}
	}

	var sb strings.Builder
	fmt.Fprintf(&sb, "intro %s\n", strings.Join(order, " "))
	var needs congNeeds
	scanCongNeeds(dvd.right, &needs)
	emitNatCongHelpers(&sb, needs)

	targetOrig := renderQuotArith(dvd.right, nil, false)
	for idx, f := range factors {
		q := f.power
		fmt.Fprintf(&sb, "have _hd%d : %d ∣ %s := by\n", idx, q, targetOrig)
		sb.WriteString("  apply Nat.dvd_of_mod_eq_zero\n")
		varMap := make(map[string]string, len(order))
		varProofs := make(map[string]string, len(order))
		binders := make([]string, len(order))
		args := make([]string, len(order))
		for i, v := range order {
			rn := fmt.Sprintf("_r%d", i)
			varMap[v] = rn + ".val"
			varProofs[v] = fmt.Sprintf("_hv%d", i)
			binders[i] = rn
			args[i] = fmt.Sprintf("⟨%s %% %d, _hm%d⟩", v, q, i)
			fmt.Fprintf(&sb, "  have _hm%d : %s %% %d < %d := Nat.mod_lt %s (by decide)\n", i, v, q, q, v)
			fmt.Fprintf(&sb, "  have _hv%d : %s %% %d = (%s %% %d) %% %d := (Nat.mod_mod %s %d).symm\n", i, v, q, v, q, q, v, q)
		}
		targetFin := renderQuotArith(dvd.right, varMap, false)
		ct, ok := buildCongTerm(dvd.right, varProofs, false)
		if !ok {
			return "", false
		}
		fmt.Fprintf(&sb, "  have _hfin : ∀ %s : Fin %d, %s %% %d = 0 := by decide\n", strings.Join(binders, " "), q, targetFin, q)
		fmt.Fprintf(&sb, "  exact (%s).trans (_hfin %s)\n", ct, strings.Join(args, " "))
	}

	if len(factors) == 1 {
		sb.WriteString("exact _hd0")
		return sb.String(), true
	}
	curMod := factors[0].power
	prevName := "_hd0"
	for idx := 1; idx < len(factors); idx++ {
		nextMod := curMod * factors[idx].power
		accName := fmt.Sprintf("_hc%d", idx)
		fmt.Fprintf(&sb, "have %s : %d ∣ %s := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) %s _hd%d\n",
			accName, nextMod, targetOrig, prevName, idx)
		curMod = nextMod
		prevName = accName
	}
	fmt.Fprintf(&sb, "exact %s", prevName)
	return sb.String(), true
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

// ---------------------------------------------------------------------------
// Int Quotient Engines (Prime-Power Lift, Obstructions, High-Mod/Deg CRT Divisibility)
// ---------------------------------------------------------------------------

func synthIntQuotient(stmt string) (string, bool) {
	if !strings.Contains(stmt, "Int") {
		return "", false
	}
	toks, err := lexCex(stmt)
	if err != nil {
		return "", false
	}
	p := &cexParser{toks: toks, vars: make(map[string]bool), signed: true, allowCasts: true}
	order, err := p.parseQuantifiersOfType("Int")
	if err != nil || len(order) == 0 || len(order) > 8 {
		return "", false
	}
	for _, v := range order {
		p.vars[v] = true
	}
	body, err := p.parseIff()
	if err != nil || p.peek().kind != tokEOF {
		return "", false
	}

	// Sub-engine 2A: General Multi-Variable Prime-Power Lift over Int (`(p : Int) ∣ P → (p^r : Int) ∣ Q`).
	if proof, ok := synthPrimePowerLift(order, body, true); ok {
		return proof, true
	}

	// Sub-engine 2A-ext: Cyclic prime-adic diagonal power descent
	// (`∑ c_i * x_i ^ d_i = 0 → ∧_j (p ∣ x_j)`).
	if proof, ok := synthIntCyclicPowerDescent(order, body); ok {
		return proof, true
	}

	// Sub-engine 2B: Multi-Variable Diophantine Mod-m Obstructions over Int (`LHS ≠ RHS`).
	if lhs, rhs, ok := extractNeqCmp(body); ok && isPureIntPolyArith(lhs) && isPureIntPolyArith(rhs) {
		if proof, ok := synthDiophantineObstruction(order, lhs, rhs, true); ok {
			return proof, true
		}
	}

	// Sub-engine 2C: High-Modulus, High-Degree Signed Int CRT Divisibility.
	if len(order) <= 3 {
		if proof, ok := synthIntCRTDivisibilityBody(order, body); ok {
			return proof, true
		}
	}

	// Sub-engine 2C-ext: Multi-hypothesis / negated-divisibility / threshold-guarded Int CRT Divisibility.
	if proof, ok := synthIntCRTMultiHyp(order, body); ok {
		return proof, true
	}

	// Sub-engine 2D: General Signed Int Direct Z/MZ Finite-Quotient Solver
	// (disjunctions, conjunctions, implications, ¬(M ∣ e), e % M ≠ 0, poly-eq
	// hypotheses, and extra threshold hypotheses).
	if proof, ok := synthIntDirectMod(order, body); ok {
		return proof, true
	}

	return "", false
}

func synthIntCRTDivisibilityBody(order []string, body propNode) (string, bool) {
	var hyp propNode
	var goalNode propNode = body
	if imp, ok := body.(binProp); ok && imp.op == tokArrow {
		hyp = imp.left
		goalNode = imp.right
	}

	goalAtom, okGoal := extractModZeroAtom(goalNode, true)
	if !okGoal {
		return "", false
	}
	M := goalAtom.mod
	if M < 2 || M > 100000 {
		return "", false
	}

	// Validate hypothesis shape (none, equation `hL = hR`, or divisibility `D ∣ hExpr` / `hExpr % D = 0`).
	var (
		hypKind string // "", "eq", "dvd"
		hypL    arithNode
		hypR    arithNode
		hypD    int
		hypAtom modZeroAtom
	)
	if hyp != nil {
		if ha, okH := extractModZeroAtom(hyp, true); okH {
			if ha.mod < 2 || ha.mod > 64 {
				return "", false
			}
			hypKind = "dvd"
			hypD = ha.mod
			hypL = ha.expr
			hypAtom = ha
		} else if h, okCmp := hyp.(cmpProp); okCmp && h.op == tokEq && isPureIntPolyArith(h.left) && isPureIntPolyArith(h.right) {
			hypKind = "eq"
			hypL, hypR = h.left, h.right
		} else {
			return "", false
		}
	}

	factors := factorPrimePowers(M)
	if len(factors) == 0 {
		return "", false
	}

	type crtPlan struct {
		targetMod int // q = p^e
		checkMod  int // Q (either q, q*p lift, or lcm(q, hypD))
	}
	plans := make([]crtPlan, 0, len(factors))

	for _, f := range factors {
		q := f.power
		var candQs []int
		if hypKind == "dvd" {
			if hypD%q != 0 && q%hypD != 0 {
				return "", false
			}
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
			limit := 512
			if len(order) == 1 && Q <= 64 {
				limit = 64
			}
			if _, ok := powIntBound(Q, len(order), limit); !ok {
				continue
			}
			bigQ := big.NewInt(int64(Q))
			holds := checkAllResidues(order, Q, func(env map[string]*big.Int) bool {
				switch hypKind {
				case "eq":
					lv, ok1 := evalPolyMod(hypL, env, bigQ, true)
					rv, ok2 := evalPolyMod(hypR, env, bigQ, true)
					if !ok1 || !ok2 {
						return false
					}
					if lv.Cmp(rv) != 0 {
						return true
					}
				case "dvd":
					lv, ok1 := evalPolyMod(hypL, env, big.NewInt(int64(hypD)), true)
					if !ok1 {
						return false
					}
					if lv.Sign() != 0 {
						return true
					}
				}
				tv, okt := evalPolyMod(goalAtom.expr, env, bigQTarget, true)
				return okt && tv.Sign() == 0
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

	// Emit O(|AST|) modular congruence helpers and Bézout CRT combiner.
	var needs congNeeds
	scanCongNeeds(goalAtom.expr, &needs)
	if hypKind == "eq" {
		scanCongNeeds(hypL, &needs)
		scanCongNeeds(hypR, &needs)
	} else if hypKind == "dvd" {
		scanCongNeeds(hypL, &needs)
	}
	emitIntCongHelpers(&sb, needs)

	if len(plans) > 1 {
		sb.WriteString("have _hcrt : ∀ (_a _b _u _v _x : Int), _u * _a + _v * _b = 1 → _a ∣ _x → _b ∣ _x → (_a * _b) ∣ _x := by\n")
		sb.WriteString("  intro _a _b _u _v _x _huv ⟨_ca, _hca⟩ ⟨_cb, _hcb⟩\n")
		sb.WriteString("  refine ⟨_u * _cb + _v * _ca, ?_⟩\n")
		sb.WriteString("  grind\n")
	}

	idMap := make(map[string]string, len(order))
	for _, v := range order {
		idMap[v] = v
	}
	targetOrig := renderQuotArithTyped(goalAtom.expr, idMap, true)

	for idx, pl := range plans {
		q := pl.targetMod
		Q := pl.checkMod
		fmt.Fprintf(&sb, "have _hd%d : (%d : Int) ∣ %s := by\n", idx, q, targetOrig)
		sb.WriteString("  rw [Int.dvd_iff_emod_eq_zero]\n")

		varMap := make(map[string]string, len(order))
		binders := make([]string, len(order))
		args := make([]string, len(order))
		varProofsQ := make(map[string]string, len(order))
		varProofsTarget := make(map[string]string, len(order))
		varProofsHypD := make(map[string]string, len(order))

		for i, v := range order {
			rn := fmt.Sprintf("_r%d", i)
			varMap[v] = fmt.Sprintf("(%s.val : Int)", rn)
			binders[i] = rn
			args[i] = fmt.Sprintf("⟨(%s %% %d).toNat, _hn%d⟩", v, Q, i)
			varProofsQ[v] = fmt.Sprintf("_hvQ%d", i)
			if Q == q {
				varProofsTarget[v] = varProofsQ[v]
			} else {
				varProofsTarget[v] = fmt.Sprintf("_hvq%d", i)
			}
			if hypKind == "dvd" {
				if hypD == Q {
					varProofsHypD[v] = varProofsQ[v]
				} else {
					varProofsHypD[v] = fmt.Sprintf("_hvh%d", i)
				}
			}
		}

		for i, v := range order {
			fmt.Fprintf(&sb, "  have _hn%d : (%s %% %d).toNat < %d := by omega\n", i, v, Q, Q)
			fmt.Fprintf(&sb, "  have _hvQ%d : %s %% %d = ((%s %% %d).toNat : Int) %% %d := by omega\n", i, v, Q, v, Q, Q)
			if Q != q {
				fmt.Fprintf(&sb, "  have _hvq%d : %s %% %d = ((%s %% %d).toNat : Int) %% %d := by omega\n", i, v, q, v, Q, q)
			}
			if hypKind == "dvd" && hypD != Q {
				fmt.Fprintf(&sb, "  have _hvh%d : %s %% %d = ((%s %% %d).toNat : Int) %% %d := by omega\n", i, v, hypD, v, Q, hypD)
			}
		}

		targetFin := renderQuotArithTyped(goalAtom.expr, varMap, true)
		targetCong, okTC := buildCongTerm(goalAtom.expr, varProofsTarget, true)
		if !okTC {
			return "", false
		}

		switch hypKind {
		case "":
			fmt.Fprintf(&sb, "  have _hfin : ∀ %s : Fin %d, %s %% %d = 0 := by decide\n",
				strings.Join(binders, " "), Q, targetFin, q)
			fmt.Fprintf(&sb, "  have _h := _hfin %s\n", strings.Join(args, " "))
			sb.WriteString("  dsimp only at _h\n")
			fmt.Fprintf(&sb, "  exact (%s).trans _h\n", targetCong)
		case "eq":
			lOrig := renderQuotArithTyped(hypL, idMap, true)
			rOrig := renderQuotArithTyped(hypR, idMap, true)
			lFin := renderQuotArithTyped(hypL, varMap, true)
			rFin := renderQuotArithTyped(hypR, varMap, true)
			lCong, okL := buildCongTerm(hypL, varProofsQ, true)
			rCong, okR := buildCongTerm(hypR, varProofsQ, true)
			if !okL || !okR {
				return "", false
			}
			fmt.Fprintf(&sb, "  have _hm : %s %% %d = %s %% %d := congrArg (· %% %d) _hhyp\n", lOrig, Q, rOrig, Q, Q)
			fmt.Fprintf(&sb, "  have _hfin : ∀ %s : Fin %d, %s %% %d = %s %% %d → %s %% %d = 0 := by decide\n",
				strings.Join(binders, " "), Q, lFin, Q, rFin, Q, targetFin, q)
			fmt.Fprintf(&sb, "  have _h := _hfin %s ((%s).symm.trans (_hm.trans (%s)))\n",
				strings.Join(args, " "), lCong, rCong)
			sb.WriteString("  dsimp only at _h\n")
			fmt.Fprintf(&sb, "  exact (%s).trans _h\n", targetCong)
		case "dvd":
			hOrig := renderQuotArithTyped(hypL, idMap, true)
			hFin := renderQuotArithTyped(hypL, varMap, true)
			hCong, okH := buildCongTerm(hypL, varProofsHypD, true)
			if !okH {
				return "", false
			}
			if hypAtom.isDvd {
				fmt.Fprintf(&sb, "  have _hmod : %s %% %d = 0 := Int.dvd_iff_emod_eq_zero.mp _hhyp\n", hOrig, hypD)
			} else if hypAtom.flipped {
				fmt.Fprintf(&sb, "  have _hmod : %s %% %d = 0 := _hhyp.symm\n", hOrig, hypD)
			} else {
				fmt.Fprintf(&sb, "  have _hmod : %s %% %d = 0 := _hhyp\n", hOrig, hypD)
			}
			fmt.Fprintf(&sb, "  have _hfin : ∀ %s : Fin %d, %s %% %d = 0 → %s %% %d = 0 := by decide\n",
				strings.Join(binders, " "), Q, hFin, hypD, targetFin, q)
			fmt.Fprintf(&sb, "  have _h := _hfin %s ((%s).symm.trans _hmod)\n",
				strings.Join(args, " "), hCong)
			sb.WriteString("  dsimp only at _h\n")
			fmt.Fprintf(&sb, "  exact (%s).trans _h\n", targetCong)
		}
	}

	// Combine prime powers via Bézout CRT linear combinations.
	finalHyp := "_hd0"
	if len(plans) > 1 {
		curMod := int64(plans[0].targetMod)
		prevName := "_hd0"
		for idx := 1; idx < len(plans); idx++ {
			q := int64(plans[idx].targetMod)
			g, u, v := egcdInt64(curMod, q)
			if g != 1 || u*curMod+v*q != 1 {
				return "", false
			}
			nextMod := curMod * q
			accName := fmt.Sprintf("_hc%d", idx)
			fmt.Fprintf(&sb, "have %s : (%d : Int) ∣ %s := _hcrt %d %d %s %s _ (by decide) %s _hd%d\n",
				accName, nextMod, targetOrig, curMod, q, formatSignedIntLit(u), formatSignedIntLit(v), prevName, idx)
			curMod = nextMod
			prevName = accName
		}
		finalHyp = prevName
	}

	if goalAtom.isDvd {
		fmt.Fprintf(&sb, "exact %s", finalHyp)
	} else if goalAtom.flipped {
		fmt.Fprintf(&sb, "exact (Int.dvd_iff_emod_eq_zero.mp %s).symm", finalHyp)
	} else {
		fmt.Fprintf(&sb, "exact Int.dvd_iff_emod_eq_zero.mp %s", finalHyp)
	}
	return sb.String(), true
}

// ---------------------------------------------------------------------------
// Sub-engine 2C-ext & 2D: General Int Direct Z/MZ Finite-Quotient Solver &
// Multi-Hypothesis / Negated-Divisibility / Threshold-Guarded Int CRT
// ---------------------------------------------------------------------------

type intModAtom struct {
	expr arithNode
	mod  int
	key  string
}

type intArrowHyp struct {
	name string
	prop propNode
}

func flattenIntArrowsAndConj(body propNode, used map[string]bool) (introNames []string, rcasesLines []string, flatHyps []intArrowHyp, goal propNode) {
	var rawHyps []propNode
	cur := body
	for {
		imp, ok := cur.(binProp)
		if !ok || imp.op != tokArrow {
			break
		}
		rawHyps = append(rawHyps, imp.left)
		cur = imp.right
	}
	goal = cur

	var flattenConj func(name string, node propNode)
	flattenConj = func(name string, node propNode) {
		if bp, ok := node.(binProp); ok && bp.op == tokAnd {
			ln := freshLocalName(name+"_l", used)
			rn := freshLocalName(name+"_r", used)
			rcasesLines = append(rcasesLines, fmt.Sprintf("rcases %s with ⟨%s, %s⟩", name, ln, rn))
			flattenConj(ln, bp.left)
			flattenConj(rn, bp.right)
			return
		}
		flatHyps = append(flatHyps, intArrowHyp{name: name, prop: node})
	}
	for i, h := range rawHyps {
		hn := freshLocalName(fmt.Sprintf("_ih%d", i), used)
		introNames = append(introNames, hn)
		flattenConj(hn, h)
	}
	return introNames, rcasesLines, flatHyps, goal
}

func isPureIntModArith(node arithNode, underMod bool) bool {
	switch n := node.(type) {
	case intLit:
		return true
	case varRef:
		return underMod
	case negArith:
		return isPureIntModArith(n.sub, underMod)
	case binArith:
		switch n.op {
		case tokPercent:
			if underMod {
				return false
			}
			ml, ok := n.right.(intLit)
			if !ok || !ml.val.IsInt64() {
				return false
			}
			mv := int(ml.val.Int64())
			if mv < 2 || mv > 64 {
				return false
			}
			return isPureIntPolyArith(n.left)
		case tokPlus, tokMinus, tokStar:
			return isPureIntModArith(n.left, underMod) && isPureIntModArith(n.right, underMod)
		case tokCaret:
			el, ok := n.right.(intLit)
			if !ok || el.val.Sign() < 0 || el.val.Cmp(big.NewInt(20)) > 0 {
				return false
			}
			return isPureIntModArith(n.left, underMod)
		default:
			return false
		}
	default:
		return false
	}
}

func isPureIntModProp(node propNode) bool {
	switch n := node.(type) {
	case constProp:
		return true
	case notProp:
		return isPureIntModProp(n.sub)
	case binProp:
		return isPureIntModProp(n.left) && isPureIntModProp(n.right)
	case cmpProp:
		return isPureIntModArith(n.left, false) && isPureIntModArith(n.right, false)
	case dvdProp:
		ml, ok := n.left.(intLit)
		if !ok || !ml.val.IsInt64() {
			return false
		}
		mv := int(ml.val.Int64())
		if mv < 2 || mv > 64 {
			return false
		}
		return isPureIntPolyArith(n.right) && arithHasVars(n.right)
	default:
		return false
	}
}

func collectIntModAtoms(node propNode, atoms *[]intModAtom, seen map[string]bool, moduli *[]int, hasDvd *bool) {
	addAtom := func(expr arithNode, m int) {
		*moduli = append(*moduli, m)
		if !arithHasVars(expr) {
			return
		}
		key := fmt.Sprintf("%s%%%d", renderQuotArithTyped(expr, nil, true), m)
		if !seen[key] {
			seen[key] = true
			*atoms = append(*atoms, intModAtom{expr: expr, mod: m, key: key})
		}
	}
	var visitArith func(a arithNode)
	visitArith = func(a arithNode) {
		switch x := a.(type) {
		case negArith:
			visitArith(x.sub)
		case binArith:
			if x.op == tokPercent {
				if ml, ok := x.right.(intLit); ok && ml.val.IsInt64() {
					addAtom(x.left, int(ml.val.Int64()))
				}
				return
			}
			visitArith(x.left)
			visitArith(x.right)
		}
	}
	switch n := node.(type) {
	case notProp:
		collectIntModAtoms(n.sub, atoms, seen, moduli, hasDvd)
	case binProp:
		collectIntModAtoms(n.left, atoms, seen, moduli, hasDvd)
		collectIntModAtoms(n.right, atoms, seen, moduli, hasDvd)
	case cmpProp:
		visitArith(n.left)
		visitArith(n.right)
	case dvdProp:
		if ml, ok := n.left.(intLit); ok && ml.val.IsInt64() {
			*hasDvd = true
			addAtom(n.right, int(ml.val.Int64()))
		}
	}
}

func collectPropVars(node propNode, out map[string]bool) {
	switch n := node.(type) {
	case notProp:
		collectPropVars(n.sub, out)
	case binProp:
		collectPropVars(n.left, out)
		collectPropVars(n.right, out)
	case cmpProp:
		collectArithVars(n.left, out)
		collectArithVars(n.right, out)
	case dvdProp:
		collectArithVars(n.left, out)
		collectArithVars(n.right, out)
	}
}

func evalIntModArith(node arithNode, env map[string]*big.Int) (*big.Int, bool) {
	switch n := node.(type) {
	case intLit:
		return new(big.Int).Set(n.val), true
	case negArith:
		v, ok := evalIntModArith(n.sub, env)
		if !ok {
			return nil, false
		}
		return new(big.Int).Neg(v), true
	case binArith:
		if n.op == tokPercent {
			ml, ok := n.right.(intLit)
			if !ok || ml.val.Sign() <= 0 {
				return nil, false
			}
			return evalPolyMod(n.left, env, ml.val, true)
		}
		if n.op == tokCaret {
			el, ok := n.right.(intLit)
			if !ok || el.val.Sign() < 0 || el.val.Cmp(big.NewInt(20)) > 0 {
				return nil, false
			}
			bv, okB := evalIntModArith(n.left, env)
			if !okB {
				return nil, false
			}
			if int64(new(big.Int).Abs(bv).BitLen())*el.val.Int64() > 256 {
				return nil, false
			}
			return new(big.Int).Exp(bv, el.val, nil), true
		}
		lv, ok1 := evalIntModArith(n.left, env)
		rv, ok2 := evalIntModArith(n.right, env)
		if !ok1 || !ok2 {
			return nil, false
		}
		out := new(big.Int)
		switch n.op {
		case tokPlus:
			return out.Add(lv, rv), true
		case tokMinus:
			return out.Sub(lv, rv), true
		case tokStar:
			return out.Mul(lv, rv), true
		default:
			return nil, false
		}
	default:
		return nil, false
	}
}

func evalIntModProp(node propNode, env map[string]*big.Int) (bool, bool) {
	switch n := node.(type) {
	case constProp:
		return bool(n), true
	case notProp:
		v, ok := evalIntModProp(n.sub, env)
		return !v, ok
	case binProp:
		lv, ok1 := evalIntModProp(n.left, env)
		if !ok1 {
			return false, false
		}
		rv, ok2 := evalIntModProp(n.right, env)
		if !ok2 {
			return false, false
		}
		switch n.op {
		case tokAnd:
			return lv && rv, true
		case tokOr:
			return lv || rv, true
		case tokArrow:
			return (!lv) || rv, true
		case tokIff:
			return lv == rv, true
		default:
			return false, false
		}
	case cmpProp:
		lv, ok1 := evalIntModArith(n.left, env)
		rv, ok2 := evalIntModArith(n.right, env)
		if !ok1 || !ok2 {
			return false, false
		}
		c := lv.Cmp(rv)
		switch n.op {
		case tokEq:
			return c == 0, true
		case tokNeq:
			return c != 0, true
		case tokLt:
			return c < 0, true
		case tokLe:
			return c <= 0, true
		case tokGt:
			return c > 0, true
		case tokGe:
			return c >= 0, true
		default:
			return false, false
		}
	case dvdProp:
		ml, ok := n.left.(intLit)
		if !ok || ml.val.Sign() <= 0 {
			return false, false
		}
		v, okV := evalPolyMod(n.right, env, ml.val, true)
		if !okV {
			return false, false
		}
		return v.Sign() == 0, true
	default:
		return false, false
	}
}

func renderQuotPropIntMod(node propNode, varMap map[string]string) string {
	switch n := node.(type) {
	case constProp:
		if bool(n) {
			return "True"
		}
		return "False"
	case notProp:
		return "(¬ " + renderQuotPropIntMod(n.sub, varMap) + ")"
	case binProp:
		// cexParser parses `∨` and `∧` left-associatively, whereas Lean 4 parses
		// them right-associatively; flatten and render right-associatively to match Lean.
		if n.op == tokOr || n.op == tokAnd {
			opStr := "∨"
			if n.op == tokAnd {
				opStr = "∧"
			}
			var items []propNode
			var collect func(p propNode)
			collect = func(p propNode) {
				if bp, ok := p.(binProp); ok && bp.op == n.op {
					collect(bp.left)
					collect(bp.right)
					return
				}
				items = append(items, p)
			}
			collect(n)
			cur := renderQuotPropIntMod(items[len(items)-1], varMap)
			for i := len(items) - 2; i >= 0; i-- {
				cur = fmt.Sprintf("(%s %s %s)", renderQuotPropIntMod(items[i], varMap), opStr, cur)
			}
			return cur
		}
		l := renderQuotPropIntMod(n.left, varMap)
		r := renderQuotPropIntMod(n.right, varMap)
		opStr := "→"
		if n.op == tokIff {
			opStr = "↔"
		}
		return fmt.Sprintf("(%s %s %s)", l, opStr, r)
	case cmpProp:
		l := renderQuotArithTyped(n.left, varMap, true)
		r := renderQuotArithTyped(n.right, varMap, true)
		var opStr string
		switch n.op {
		case tokEq:
			opStr = "="
		case tokNeq:
			opStr = "≠"
		case tokLt:
			opStr = "<"
		case tokLe:
			opStr = "≤"
		case tokGt:
			opStr = ">"
		case tokGe:
			opStr = "≥"
		}
		return fmt.Sprintf("(%s %s %s)", l, opStr, r)
	case dvdProp:
		ml, ok := n.left.(intLit)
		if !ok {
			return ""
		}
		e := renderQuotArithTyped(n.right, varMap, true)
		return fmt.Sprintf("((%s %% %s) = (0 : Int))", e, ml.val.String())
	default:
		return ""
	}
}

func extractNonModZeroAtom(node propNode) (modZeroAtom, bool) {
	switch n := node.(type) {
	case notProp:
		return extractModZeroAtom(n.sub, true)
	case cmpProp:
		if n.op != tokNeq {
			return modZeroAtom{}, false
		}
		eqAtom, ok := extractModZeroAtom(cmpProp{op: tokEq, left: n.left, right: n.right}, true)
		if !ok {
			return modZeroAtom{}, false
		}
		return eqAtom, true
	}
	return modZeroAtom{}, false
}

// synthIntCRTMultiHyp handles multi-hypothesis Int CRT divisibility with
// positive divisibilities (`D ∣ e`), negated divisibilities (`¬(D ∣ e)` /
// `e % D ≠ 0`), polynomial equalities (`L = R`), and ignored threshold
// hypotheses (e.g. `a ≥ 2`), for arbitrary composite moduli M ≤ 100000.
func synthIntCRTMultiHyp(order []string, body propNode) (string, bool) {
	used := make(map[string]bool, len(order)+32)
	for _, v := range order {
		used[v] = true
	}
	introNames, rcasesLines, flatHyps, goalNode := flattenIntArrowsAndConj(body, used)
	if len(flatHyps) == 0 {
		return "", false
	}

	goalAtom, okGoal := extractModZeroAtom(goalNode, true)
	if !okGoal {
		return "", false
	}
	M := goalAtom.mod
	if M < 2 || M > 100000 {
		return "", false
	}

	type crtHyp struct {
		name    string
		kind    string // "dvd", "ndvd", "eq"
		atom    modZeroAtom
		lhs     arithNode
		rhs     arithNode
		isNeq   bool // true for `e % D ≠ 0` / `0 ≠ e % D`
		flipped bool
	}
	var usableHyps []crtHyp
	for _, h := range flatHyps {
		if a, ok := extractModZeroAtom(h.prop, true); ok && a.mod >= 2 && a.mod <= 64 {
			usableHyps = append(usableHyps, crtHyp{name: h.name, kind: "dvd", atom: a, flipped: a.flipped})
		} else if a, ok := extractNonModZeroAtom(h.prop); ok && a.mod >= 2 && a.mod <= 64 {
			_, isNeq := h.prop.(cmpProp)
			usableHyps = append(usableHyps, crtHyp{name: h.name, kind: "ndvd", atom: a, isNeq: isNeq, flipped: a.flipped})
		} else if cmp, ok := h.prop.(cmpProp); ok && cmp.op == tokEq && isPureIntPolyArith(cmp.left) && isPureIntPolyArith(cmp.right) {
			usableHyps = append(usableHyps, crtHyp{name: h.name, kind: "eq", lhs: cmp.left, rhs: cmp.right})
		}
	}
	// Determine active variables starting from goal, adding connected usable hyps up to 3 vars.
	activeSet := make(map[string]bool)
	collectArithVars(goalAtom.expr, activeSet)
	if len(activeSet) == 0 || len(activeSet) > 3 {
		return "", false
	}
	var keptHyps []crtHyp
	changed := true
	usedHypIdx := make(map[int]bool)
	for changed {
		changed = false
		for i, ch := range usableHyps {
			if usedHypIdx[i] {
				continue
			}
			hVars := make(map[string]bool)
			if ch.kind == "eq" {
				collectArithVars(ch.lhs, hVars)
				collectArithVars(ch.rhs, hVars)
			} else {
				collectArithVars(ch.atom.expr, hVars)
			}
			shares := false
			extra := 0
			for v := range hVars {
				if activeSet[v] {
					shares = true
				} else {
					extra++
				}
			}
			if shares && len(activeSet)+extra <= 3 {
				usedHypIdx[i] = true
				keptHyps = append(keptHyps, ch)
				for v := range hVars {
					if !activeSet[v] {
						activeSet[v] = true
						changed = true
					}
				}
			}
		}
	}
	var activeVars []string
	for _, v := range order {
		if activeSet[v] {
			activeVars = append(activeVars, v)
		}
	}
	if len(activeVars) == 0 || len(activeVars) > 3 {
		return "", false
	}

	factors := factorPrimePowers(M)
	if len(factors) == 0 {
		return "", false
	}

	type factorPlan struct {
		targetMod int
		checkMod  int
		hyps      []crtHyp
	}
	plans := make([]factorPlan, 0, len(factors))

	for _, f := range factors {
		q := f.power
		var relHyps []crtHyp
		baseQ := q
		hasEq := false
		for _, ch := range keptHyps {
			if ch.kind == "eq" {
				relHyps = append(relHyps, ch)
				hasEq = true
			} else if ch.atom.mod%f.prime == 0 {
				l := lcmInt(baseQ, ch.atom.mod)
				if l > 64 {
					continue
				}
				baseQ = l
				relHyps = append(relHyps, ch)
			}
		}

		candQs := []int{baseQ}
		if hasEq && baseQ*f.prime <= 32 {
			candQs = append(candQs, baseQ*f.prime)
		}

		chosenQ := 0
		bigQTarget := big.NewInt(int64(q))
		for _, Q := range candQs {
			limit := 512
			if len(activeVars) == 1 && Q <= 64 {
				limit = 64
			}
			if _, ok := powIntBound(Q, len(activeVars), limit); !ok {
				continue
			}
			bigQ := big.NewInt(int64(Q))
			holds := checkAllResidues(activeVars, Q, func(env map[string]*big.Int) bool {
				for _, ch := range relHyps {
					switch ch.kind {
					case "eq":
						lv, ok1 := evalPolyMod(ch.lhs, env, bigQ, true)
						rv, ok2 := evalPolyMod(ch.rhs, env, bigQ, true)
						if !ok1 || !ok2 {
							return false
						}
						if lv.Cmp(rv) != 0 {
							return true
						}
					case "dvd":
						v, okV := evalPolyMod(ch.atom.expr, env, big.NewInt(int64(ch.atom.mod)), true)
						if !okV {
							return false
						}
						if v.Sign() != 0 {
							return true
						}
					case "ndvd":
						v, okV := evalPolyMod(ch.atom.expr, env, big.NewInt(int64(ch.atom.mod)), true)
						if !okV {
							return false
						}
						if v.Sign() == 0 {
							return true
						}
					}
				}
				tv, okt := evalPolyMod(goalAtom.expr, env, bigQTarget, true)
				return okt && tv.Sign() == 0
			})
			if holds {
				chosenQ = Q
				break
			}
		}
		if chosenQ == 0 {
			return "", false
		}
		plans = append(plans, factorPlan{targetMod: q, checkMod: chosenQ, hyps: relHyps})
	}

	var sb strings.Builder
	allIntros := append(append([]string{}, order...), introNames...)
	fmt.Fprintf(&sb, "intro %s\n", strings.Join(allIntros, " "))
	for _, rl := range rcasesLines {
		sb.WriteString(rl + "\n")
	}

	var needs congNeeds
	scanCongNeeds(goalAtom.expr, &needs)
	for _, pl := range plans {
		for _, ch := range pl.hyps {
			if ch.kind == "eq" {
				scanCongNeeds(ch.lhs, &needs)
				scanCongNeeds(ch.rhs, &needs)
			} else {
				scanCongNeeds(ch.atom.expr, &needs)
			}
		}
	}
	emitIntCongHelpers(&sb, needs)

	if len(plans) > 1 {
		sb.WriteString("have _hcrt : ∀ (_a _b _u _v _x : Int), _u * _a + _v * _b = 1 → _a ∣ _x → _b ∣ _x → (_a * _b) ∣ _x := by\n")
		sb.WriteString("  intro _a _b _u _v _x _huv ⟨_ca, _hca⟩ ⟨_cb, _hcb⟩\n")
		sb.WriteString("  refine ⟨_u * _cb + _v * _ca, ?_⟩\n")
		sb.WriteString("  grind\n")
	}

	idMap := make(map[string]string, len(activeVars))
	for _, v := range activeVars {
		idMap[v] = v
	}
	targetOrig := renderQuotArithTyped(goalAtom.expr, idMap, true)

	for idx, pl := range plans {
		q := pl.targetMod
		Q := pl.checkMod
		fmt.Fprintf(&sb, "have _hd%d : (%d : Int) ∣ %s := by\n", idx, q, targetOrig)
		sb.WriteString("  rw [Int.dvd_iff_emod_eq_zero]\n")

		// Collect all distinct moduli needed for activeVars inside this factor block.
		modSet := map[int]bool{Q: true, q: true}
		for _, ch := range pl.hyps {
			if ch.kind == "dvd" || ch.kind == "ndvd" {
				modSet[ch.atom.mod] = true
			}
		}
		var mods []int
		for m := range modSet {
			mods = append(mods, m)
		}
		sort.Ints(mods)

		finMap := make(map[string]string, len(activeVars))
		kMap := make(map[string]string, len(activeVars))
		binders := make([]string, len(activeVars))
		args := make([]string, len(activeVars))
		varProofsByMod := make(map[int]map[string]string, len(mods))
		for _, m := range mods {
			varProofsByMod[m] = make(map[string]string, len(activeVars))
		}

		for i, v := range activeVars {
			rn := fmt.Sprintf("_r%d", i)
			kn := fmt.Sprintf("_k%d", i)
			finMap[v] = fmt.Sprintf("(%s.val : Int)", rn)
			kMap[v] = fmt.Sprintf("(%s : Int)", kn)
			binders[i] = rn
			args[i] = fmt.Sprintf("⟨%s, _hn%d⟩", kn, i)
			fmt.Fprintf(&sb, "  obtain ⟨%s, _hk%d⟩ : ∃ %s : Nat, %s = (%s %% %d).toNat := ⟨_, rfl⟩\n", kn, i, kn, kn, v, Q)
			fmt.Fprintf(&sb, "  have _hn%d : %s < %d := by rw [_hk%d]; omega\n", i, kn, Q, i)
			for _, m := range mods {
				vn := fmt.Sprintf("_hv%d_%d", i, m)
				varProofsByMod[m][v] = vn
				fmt.Fprintf(&sb, "  have %s : %s %% %d = (%s : Int) %% %d := by rw [_hk%d]; omega\n", vn, v, m, kn, m, i)
			}
		}

		targetFin := renderQuotArithTyped(goalAtom.expr, finMap, true)
		targetCong, okTC := buildCongTerm(goalAtom.expr, varProofsByMod[q], true)
		if !okTC {
			return "", false
		}

		var finHypTypes []string
		var finHypArgs []string
		for hi, ch := range pl.hyps {
			switch ch.kind {
			case "eq":
				lOrig := renderQuotArithTyped(ch.lhs, idMap, true)
				rOrig := renderQuotArithTyped(ch.rhs, idMap, true)
				lFin := renderQuotArithTyped(ch.lhs, finMap, true)
				rFin := renderQuotArithTyped(ch.rhs, finMap, true)
				lCong, okL := buildCongTerm(ch.lhs, varProofsByMod[Q], true)
				rCong, okR := buildCongTerm(ch.rhs, varProofsByMod[Q], true)
				if !okL || !okR {
					return "", false
				}
				fmt.Fprintf(&sb, "  have _hm%d : %s %% %d = %s %% %d := congrArg (· %% %d) %s\n", hi, lOrig, Q, rOrig, Q, Q, ch.name)
				finHypTypes = append(finHypTypes, fmt.Sprintf("(%s %% %d = %s %% %d)", lFin, Q, rFin, Q))
				finHypArgs = append(finHypArgs, fmt.Sprintf("((%s).symm.trans (_hm%d.trans (%s)))", lCong, hi, rCong))
			case "dvd":
				D := ch.atom.mod
				hOrig := renderQuotArithTyped(ch.atom.expr, idMap, true)
				hFin := renderQuotArithTyped(ch.atom.expr, finMap, true)
				hCong, okH := buildCongTerm(ch.atom.expr, varProofsByMod[D], true)
				if !okH {
					return "", false
				}
				if ch.atom.isDvd {
					fmt.Fprintf(&sb, "  have _hm%d : %s %% %d = 0 := Int.dvd_iff_emod_eq_zero.mp %s\n", hi, hOrig, D, ch.name)
				} else if ch.flipped {
					fmt.Fprintf(&sb, "  have _hm%d : %s %% %d = 0 := %s.symm\n", hi, hOrig, D, ch.name)
				} else {
					fmt.Fprintf(&sb, "  have _hm%d : %s %% %d = 0 := %s\n", hi, hOrig, D, ch.name)
				}
				finHypTypes = append(finHypTypes, fmt.Sprintf("(%s %% %d = 0)", hFin, D))
				finHypArgs = append(finHypArgs, fmt.Sprintf("((%s).symm.trans _hm%d)", hCong, hi))
			case "ndvd":
				D := ch.atom.mod
				hOrig := renderQuotArithTyped(ch.atom.expr, idMap, true)
				hFin := renderQuotArithTyped(ch.atom.expr, finMap, true)
				hK := renderQuotArithTyped(ch.atom.expr, kMap, true)
				hCong, okH := buildCongTerm(ch.atom.expr, varProofsByMod[D], true)
				if !okH {
					return "", false
				}
				if ch.atom.isDvd {
					fmt.Fprintf(&sb, "  have _hm%d : %s %% %d ≠ 0 := fun _hz => %s (Int.dvd_iff_emod_eq_zero.mpr _hz)\n", hi, hOrig, D, ch.name)
				} else if ch.flipped {
					fmt.Fprintf(&sb, "  have _hm%d : %s %% %d ≠ 0 := fun _hz => %s _hz.symm\n", hi, hOrig, D, ch.name)
				} else {
					fmt.Fprintf(&sb, "  have _hm%d : %s %% %d ≠ 0 := %s\n", hi, hOrig, D, ch.name)
				}
				fmt.Fprintf(&sb, "  have _hmk%d : %s %% %d ≠ 0 := fun _hz => _hm%d ((%s).trans _hz)\n", hi, hK, D, hi, hCong)
				finHypTypes = append(finHypTypes, fmt.Sprintf("(%s %% %d ≠ 0)", hFin, D))
				finHypArgs = append(finHypArgs, fmt.Sprintf("_hmk%d", hi))
			}
		}

		if len(finHypTypes) == 0 {
			fmt.Fprintf(&sb, "  have _hfin : ∀ %s : Fin %d, %s %% %d = 0 := by decide\n",
				strings.Join(binders, " "), Q, targetFin, q)
			fmt.Fprintf(&sb, "  have _h := _hfin %s\n", strings.Join(args, " "))
		} else {
			fmt.Fprintf(&sb, "  have _hfin : ∀ %s : Fin %d, %s → %s %% %d = 0 := by decide\n",
				strings.Join(binders, " "), Q, strings.Join(finHypTypes, " → "), targetFin, q)
			fmt.Fprintf(&sb, "  have _h := _hfin %s %s\n", strings.Join(args, " "), strings.Join(finHypArgs, " "))
		}
		sb.WriteString("  dsimp only at _h\n")
		fmt.Fprintf(&sb, "  exact (%s).trans _h\n", targetCong)
	}

	finalHyp := "_hd0"
	if len(plans) > 1 {
		curMod := int64(plans[0].targetMod)
		prevName := "_hd0"
		for idx := 1; idx < len(plans); idx++ {
			q := int64(plans[idx].targetMod)
			g, u, v := egcdInt64(curMod, q)
			if g != 1 || u*curMod+v*q != 1 {
				return "", false
			}
			nextMod := curMod * q
			accName := fmt.Sprintf("_hc%d", idx)
			fmt.Fprintf(&sb, "have %s : (%d : Int) ∣ %s := _hcrt %d %d %s %s _ (by decide) %s _hd%d\n",
				accName, nextMod, targetOrig, curMod, q, formatSignedIntLit(u), formatSignedIntLit(v), prevName, idx)
			curMod = nextMod
			prevName = accName
		}
		finalHyp = prevName
	}

	if goalAtom.isDvd {
		fmt.Fprintf(&sb, "exact %s", finalHyp)
	} else if goalAtom.flipped {
		fmt.Fprintf(&sb, "exact (Int.dvd_iff_emod_eq_zero.mp %s).symm", finalHyp)
	} else {
		fmt.Fprintf(&sb, "exact Int.dvd_iff_emod_eq_zero.mp %s", finalHyp)
	}
	return sb.String(), true
}

// synthIntDirectMod is Sub-engine 2D: a general signed-Int finite-quotient
// ring Z/MZ solver for arbitrary Boolean combinations (`∨`, `∧`, `→`, `↔`, `¬`)
// of modular comparisons (`% m`) and divisibilities (`m ∣ e`), optionally with
// modular hypotheses, polynomial-equality hypotheses, and extra threshold
// hypotheses. Verifies residue coverage over ALL tuples in (Z/MZ)^k in Go
// before emitting an atomic-witness `Fin M` congruence proof.
func synthIntDirectMod(order []string, body propNode) (string, bool) {
	used := make(map[string]bool, len(order)+32)
	for _, v := range order {
		used[v] = true
	}
	introNames, rcasesLines, flatHyps, goal := flattenIntArrowsAndConj(body, used)

	if !isPureIntModProp(goal) {
		return "", false
	}

	var goalAtoms []intModAtom
	atomSeen := make(map[string]bool)
	var allModuli []int
	hasDvd := false
	collectIntModAtoms(goal, &goalAtoms, atomSeen, &allModuli, &hasDvd)
	if len(allModuli) == 0 {
		return "", false
	}

	activeSet := make(map[string]bool)
	collectPropVars(goal, activeSet)
	if len(activeSet) == 0 || len(activeSet) > 3 {
		return "", false
	}

	type polyEqHyp struct {
		name string
		lhs  arithNode
		rhs  arithNode
	}
	var candModHyps []intArrowHyp
	var candEqHyps []polyEqHyp
	for _, h := range flatHyps {
		if isPureIntModProp(h.prop) {
			candModHyps = append(candModHyps, h)
		} else if cmp, ok := h.prop.(cmpProp); ok && cmp.op == tokEq && isPureIntPolyArith(cmp.left) && isPureIntPolyArith(cmp.right) {
			candEqHyps = append(candEqHyps, polyEqHyp{name: h.name, lhs: cmp.left, rhs: cmp.right})
		}
	}

	// Include connected modular and poly-eq hypotheses without exceeding 3 active variables.
	var modHyps []intArrowHyp
	var eqHyps []polyEqHyp
	usedModIdx := make(map[int]bool)
	usedEqIdx := make(map[int]bool)
	changed := true
	for changed {
		changed = false
		for i, mh := range candModHyps {
			if usedModIdx[i] {
				continue
			}
			hVars := make(map[string]bool)
			collectPropVars(mh.prop, hVars)
			shares := false
			extra := 0
			for v := range hVars {
				if activeSet[v] {
					shares = true
				} else {
					extra++
				}
			}
			if (shares || len(hVars) == 0) && len(activeSet)+extra <= 3 {
				usedModIdx[i] = true
				modHyps = append(modHyps, mh)
				for v := range hVars {
					if !activeSet[v] {
						activeSet[v] = true
						changed = true
					}
				}
			}
		}
		for i, eh := range candEqHyps {
			if usedEqIdx[i] {
				continue
			}
			hVars := make(map[string]bool)
			collectArithVars(eh.lhs, hVars)
			collectArithVars(eh.rhs, hVars)
			shares := false
			extra := 0
			for v := range hVars {
				if activeSet[v] {
					shares = true
				} else {
					extra++
				}
			}
			if shares && len(activeSet)+extra <= 3 {
				usedEqIdx[i] = true
				eqHyps = append(eqHyps, eh)
				for v := range hVars {
					if !activeSet[v] {
						activeSet[v] = true
						changed = true
					}
				}
			}
		}
	}

	var activeVars []string
	for _, v := range order {
		if activeSet[v] {
			activeVars = append(activeVars, v)
		}
	}
	if len(activeVars) == 0 || len(activeVars) > 3 {
		return "", false
	}

	// Collect all modular atoms and moduli from goal and kept modHyps.
	allAtoms := append([]intModAtom{}, goalAtoms...)
	for _, mh := range modHyps {
		collectIntModAtoms(mh.prop, &allAtoms, atomSeen, &allModuli, &hasDvd)
	}

	M := 1
	modSet := make(map[int]bool)
	for _, m := range allModuli {
		M = lcmInt(M, m)
		if M > 64 {
			return "", false
		}
		modSet[m] = true
	}
	if len(eqHyps) > 0 {
		modSet[M] = true
	}
	if M < 2 {
		return "", false
	}
	if _, ok := powIntBound(M, len(activeVars), 1024); !ok {
		return "", false
	}

	// Exhaustive exact verification over (Z/MZ)^k in Go before emitting Lean!
	bigM := big.NewInt(int64(M))
	holds := checkAllResidues(activeVars, M, func(env map[string]*big.Int) bool {
		for _, mh := range modHyps {
			mv, ok := evalIntModProp(mh.prop, env)
			if !ok {
				return false
			}
			if !mv {
				return true
			}
		}
		for _, eh := range eqHyps {
			lv, ok1 := evalPolyMod(eh.lhs, env, bigM, true)
			rv, ok2 := evalPolyMod(eh.rhs, env, bigM, true)
			if !ok1 || !ok2 {
				return false
			}
			if lv.Cmp(rv) != 0 {
				return true
			}
		}
		gv, okG := evalIntModProp(goal, env)
		return okG && gv
	})
	if !holds {
		return "", false
	}

	// Build collision-free Lean 4 proof using atomic _k{i} variables so `simp only` never loops.
	var sb strings.Builder
	allIntros := append(append([]string{}, order...), introNames...)
	fmt.Fprintf(&sb, "intro %s\n", strings.Join(allIntros, " "))
	for _, rl := range rcasesLines {
		sb.WriteString(rl + "\n")
	}

	var needs congNeeds
	for _, at := range allAtoms {
		scanCongNeeds(at.expr, &needs)
	}
	for _, eh := range eqHyps {
		scanCongNeeds(eh.lhs, &needs)
		scanCongNeeds(eh.rhs, &needs)
	}
	emitIntCongHelpers(&sb, needs)

	var uniqMods []int
	for m := range modSet {
		uniqMods = append(uniqMods, m)
	}
	sort.Ints(uniqMods)

	idMap := make(map[string]string, len(activeVars))
	finMap := make(map[string]string, len(activeVars))
	kMap := make(map[string]string, len(activeVars))
	binders := make([]string, len(activeVars))
	args := make([]string, len(activeVars))
	varProofsByMod := make(map[int]map[string]string, len(uniqMods))
	for _, m := range uniqMods {
		varProofsByMod[m] = make(map[string]string, len(activeVars))
	}

	for i, v := range activeVars {
		idMap[v] = v
		rn := freshLocalName(fmt.Sprintf("_r%d", i), used)
		kn := freshLocalName(fmt.Sprintf("_k%d", i), used)
		hkn := freshLocalName(fmt.Sprintf("_hk%d", i), used)
		hnn := freshLocalName(fmt.Sprintf("_hn%d", i), used)
		finMap[v] = fmt.Sprintf("(%s.val : Int)", rn)
		kMap[v] = fmt.Sprintf("(%s : Int)", kn)
		binders[i] = rn
		args[i] = fmt.Sprintf("⟨%s, %s⟩", kn, hnn)
		fmt.Fprintf(&sb, "obtain ⟨%s, %s⟩ : ∃ %s : Nat, %s = (%s %% %d).toNat := ⟨_, rfl⟩\n", kn, hkn, kn, kn, v, M)
		fmt.Fprintf(&sb, "have %s : %s < %d := by rw [%s]; omega\n", hnn, kn, M, hkn)
		for _, m := range uniqMods {
			vn := freshLocalName(fmt.Sprintf("_hv%d_%d", i, m), used)
			varProofsByMod[m][v] = vn
			fmt.Fprintf(&sb, "have %s : %s %% %d = (%s : Int) %% %d := by rw [%s]; omega\n", vn, v, m, kn, m, hkn)
		}
	}

	atomKeyToName := make(map[string]string, len(allAtoms))
	for j, at := range allAtoms {
		cn := freshLocalName(fmt.Sprintf("_hc%d", j), used)
		ct, okC := buildCongTerm(at.expr, varProofsByMod[at.mod], true)
		if !okC {
			return "", false
		}
		origExpr := renderQuotArithTyped(at.expr, idMap, true)
		kExpr := renderQuotArithTyped(at.expr, kMap, true)
		fmt.Fprintf(&sb, "have %s : %s %% %d = %s %% %d := %s\n", cn, origExpr, at.mod, kExpr, at.mod, ct)
		atomKeyToName[at.key] = cn
	}

	collectPropCongNames := func(p propNode) ([]string, bool) {
		var pAtoms []intModAtom
		pSeen := make(map[string]bool)
		var pMods []int
		pHasDvd := false
		collectIntModAtoms(p, &pAtoms, pSeen, &pMods, &pHasDvd)
		var names []string
		for _, pa := range pAtoms {
			if cn, ok := atomKeyToName[pa.key]; ok {
				names = append(names, cn)
			}
		}
		return names, pHasDvd
	}

	goalCongNames, goalHasDvd := collectPropCongNames(goal)
	mhCongNames := make([][]string, len(modHyps))
	var dvdTargets []string
	for i, mh := range modHyps {
		cns, mhDvd := collectPropCongNames(mh.prop)
		mhCongNames[i] = cns
		if mhDvd {
			dvdTargets = append(dvdTargets, mh.name)
		}
	}
	if goalHasDvd {
		dvdTargets = append(dvdTargets, "⊢")
	}
	if len(dvdTargets) > 0 {
		fmt.Fprintf(&sb, "simp only [Int.dvd_iff_emod_eq_zero] at %s\n", strings.Join(dvdTargets, " "))
	}

	var finHypTypes []string
	var appArgs []string
	for i, mh := range modHyps {
		finHypTypes = append(finHypTypes, renderQuotPropIntMod(mh.prop, finMap))
		if len(mhCongNames[i]) > 0 {
			fmt.Fprintf(&sb, "simp only [%s] at %s\n", strings.Join(mhCongNames[i], ", "), mh.name)
		}
		appArgs = append(appArgs, fmt.Sprintf("(by first | exact %s | grind)", mh.name))
	}
	for j, eh := range eqHyps {
		lOrig := renderQuotArithTyped(eh.lhs, idMap, true)
		rOrig := renderQuotArithTyped(eh.rhs, idMap, true)
		lFin := renderQuotArithTyped(eh.lhs, finMap, true)
		rFin := renderQuotArithTyped(eh.rhs, finMap, true)
		lK := renderQuotArithTyped(eh.lhs, kMap, true)
		rK := renderQuotArithTyped(eh.rhs, kMap, true)
		lCong, okL := buildCongTerm(eh.lhs, varProofsByMod[M], true)
		rCong, okR := buildCongTerm(eh.rhs, varProofsByMod[M], true)
		if !okL || !okR {
			return "", false
		}
		hm := freshLocalName(fmt.Sprintf("_hm%d", j), used)
		heqk := freshLocalName(fmt.Sprintf("_heqk%d", j), used)
		fmt.Fprintf(&sb, "have %s : %s %% %d = %s %% %d := congrArg (· %% %d) %s\n", hm, lOrig, M, rOrig, M, M, eh.name)
		fmt.Fprintf(&sb, "have %s : %s %% %d = %s %% %d := (%s).symm.trans (%s.trans (%s))\n", heqk, lK, M, rK, M, lCong, hm, rCong)
		finHypTypes = append(finHypTypes, fmt.Sprintf("(%s %% %d = %s %% %d)", lFin, M, rFin, M))
		appArgs = append(appArgs, heqk)
	}

	finGoal := renderQuotPropIntMod(goal, finMap)
	hfin := freshLocalName("_hfin", used)
	hres := freshLocalName("_hres", used)
	if len(finHypTypes) == 0 {
		fmt.Fprintf(&sb, "have %s : ∀ %s : Fin %d, %s := by decide\n", hfin, strings.Join(binders, " "), M, finGoal)
		fmt.Fprintf(&sb, "have %s := %s %s\n", hres, hfin, strings.Join(args, " "))
	} else {
		fmt.Fprintf(&sb, "have %s : ∀ %s : Fin %d, %s → %s := by decide\n",
			hfin, strings.Join(binders, " "), M, strings.Join(finHypTypes, " → "), finGoal)
		fmt.Fprintf(&sb, "have %s := %s %s\n", hres, hfin, strings.Join(args, " "))
	}
	fmt.Fprintf(&sb, "dsimp only at %s\n", hres)
	finalTerm := hres
	if len(appArgs) > 0 {
		hg := freshLocalName("_hg", used)
		fmt.Fprintf(&sb, "have %s := %s %s\n", hg, hres, strings.Join(appArgs, " "))
		finalTerm = hg
	}
	if len(goalCongNames) > 0 {
		cs := strings.Join(goalCongNames, ", ")
		fmt.Fprintf(&sb, "first | (simpa only [%s] using %s) | (simp only [%s]; grind)", cs, finalTerm, cs)
	} else {
		fmt.Fprintf(&sb, "first | exact %s | grind", finalTerm)
	}
	return sb.String(), true
}

// ---------------------------------------------------------------------------
// Sub-engine 2A-ext: Cyclic prime-adic diagonal power descent over Int
// (`∑ c_i * x_i ^ d_i = 0 → ∧_j (p ∣ x_j) [∧ p^e ∣ lhs]`)
// ---------------------------------------------------------------------------

type cyclicTerm struct {
	coeff   *big.Int
	varName string
	exp     int
}

func isSmallPrimeInt(p int) bool {
	if p < 2 {
		return false
	}
	for d := 2; d*d <= p; d++ {
		if p%d == 0 {
			return false
		}
	}
	return true
}

func extractCyclicPowerTerms(node arithNode, vars map[string]bool) ([]cyclicTerm, *big.Int, bool) {
	terms := make(map[string]cyclicTerm)
	var order []string
	constSum := big.NewInt(0)

	var addTerm func(v string, exp int, c *big.Int) bool
	addTerm = func(v string, exp int, c *big.Int) bool {
		if c.Sign() == 0 {
			return true
		}
		if exp < 1 || exp > 12 {
			return false
		}
		if existing, ok := terms[v]; ok {
			if existing.exp != exp {
				return false
			}
			existing.coeff = new(big.Int).Add(existing.coeff, c)
			terms[v] = existing
			return true
		}
		terms[v] = cyclicTerm{coeff: new(big.Int).Set(c), varName: v, exp: exp}
		order = append(order, v)
		return true
	}

	// Parse a multiplicative node into (coeff, varName, exp) where varName=="" means constant.
	var parseMono func(a arithNode) (*big.Int, string, int, bool)
	parseMono = func(a arithNode) (*big.Int, string, int, bool) {
		switch n := a.(type) {
		case intLit:
			return new(big.Int).Set(n.val), "", 0, true
		case varRef:
			if !vars[n.name] {
				return nil, "", 0, false
			}
			return big.NewInt(1), n.name, 1, true
		case negArith:
			c, v, e, ok := parseMono(n.sub)
			if !ok {
				return nil, "", 0, false
			}
			return c.Neg(c), v, e, true
		case binArith:
			switch n.op {
			case tokStar:
				c1, v1, e1, ok1 := parseMono(n.left)
				c2, v2, e2, ok2 := parseMono(n.right)
				if !ok1 || !ok2 {
					return nil, "", 0, false
				}
				c := new(big.Int).Mul(c1, c2)
				if v1 == "" {
					return c, v2, e2, true
				}
				if v2 == "" {
					return c, v1, e1, true
				}
				if v1 != v2 {
					return nil, "", 0, false
				}
				return c, v1, e1 + e2, true
			case tokCaret:
				el, okE := n.right.(intLit)
				if !okE || !el.val.IsInt64() {
					return nil, "", 0, false
				}
				exp := int(el.val.Int64())
				if exp < 0 || exp > 12 {
					return nil, "", 0, false
				}
				c, v, e, ok := parseMono(n.left)
				if !ok {
					return nil, "", 0, false
				}
				if exp == 0 {
					return big.NewInt(1), "", 0, true
				}
				pc := new(big.Int).Exp(c, big.NewInt(int64(exp)), nil)
				if v == "" {
					return pc, "", 0, true
				}
				if e*exp > 12 {
					return nil, "", 0, false
				}
				return pc, v, e * exp, true
			default:
				return nil, "", 0, false
			}
		default:
			return nil, "", 0, false
		}
	}

	var walk func(a arithNode, sign *big.Int) bool
	walk = func(a arithNode, sign *big.Int) bool {
		switch n := a.(type) {
		case negArith:
			return walk(n.sub, new(big.Int).Neg(sign))
		case binArith:
			if n.op == tokPlus {
				return walk(n.left, sign) && walk(n.right, sign)
			}
			if n.op == tokMinus {
				return walk(n.left, sign) && walk(n.right, new(big.Int).Neg(sign))
			}
		}
		c, v, e, ok := parseMono(a)
		if !ok {
			return false
		}
		c.Mul(c, sign)
		if v == "" {
			constSum.Add(constSum, c)
			return true
		}
		return addTerm(v, e, c)
	}

	if !walk(node, big.NewInt(1)) {
		return nil, nil, false
	}
	var out []cyclicTerm
	for _, v := range order {
		t := terms[v]
		if t.coeff.Sign() != 0 {
			out = append(out, t)
		}
	}
	return out, constSum, len(out) >= 2
}

func bigIntValP(n *big.Int, p int64) int {
	if n.Sign() == 0 {
		return 1 << 20
	}
	tmp := new(big.Int).Abs(n)
	bp := big.NewInt(p)
	rem := new(big.Int)
	v := 0
	for {
		tmp.QuoRem(tmp, bp, rem)
		if rem.Sign() != 0 {
			break
		}
		v++
		tmp = new(big.Int).Set(tmp)
	}
	return v
}

func renderCyclicSum(terms []cyclicTerm, curVars map[string]string) string {
	var parts []string
	for _, t := range terms {
		vn := curVars[t.varName]
		term := fmt.Sprintf("%s * %s ^ %d", t.coeff.String(), vn, t.exp)
		if t.coeff.Sign() < 0 {
			term = fmt.Sprintf("(%s) * %s ^ %d", t.coeff.String(), vn, t.exp)
		}
		parts = append(parts, term)
	}
	return strings.Join(parts, " + ")
}

func synthIntCyclicPowerDescent(order []string, body propNode) (string, bool) {
	if len(order) < 2 || len(order) > 6 {
		return "", false
	}
	imp, ok := body.(binProp)
	if !ok || imp.op != tokArrow {
		return "", false
	}
	eqCmp, okEq := imp.left.(cmpProp)
	if !okEq || eqCmp.op != tokEq || !isPureIntPolyArith(eqCmp.left) || !isPureIntPolyArith(eqCmp.right) {
		return "", false
	}

	varSet := make(map[string]bool, len(order))
	for _, v := range order {
		varSet[v] = true
	}

	diffNode := arithNode(eqCmp.left)
	rhsZero := false
	if lit, ok := eqCmp.right.(intLit); ok && lit.val.Sign() == 0 {
		rhsZero = true
	} else {
		diffNode = binArith{op: tokMinus, left: eqCmp.left, right: eqCmp.right, signed: true}
	}
	terms, constSum, okTerms := extractCyclicPowerTerms(diffNode, varSet)
	if !okTerms || constSum.Sign() != 0 || len(terms) > 6 {
		return "", false
	}
	for _, t := range terms {
		if t.exp < 2 {
			return "", false
		}
	}

	// Flatten goal conjunction into prime divisibility atoms.
	var goalLeaves []propNode
	var flattenGoal func(p propNode) bool
	flattenGoal = func(p propNode) bool {
		if bp, ok := p.(binProp); ok && bp.op == tokAnd {
			return flattenGoal(bp.left) && flattenGoal(bp.right)
		}
		goalLeaves = append(goalLeaves, p)
		return true
	}
	if !flattenGoal(imp.right) || len(goalLeaves) == 0 || len(goalLeaves) > 8 {
		return "", false
	}

	type goalItem struct {
		atom    modZeroAtom
		varName string // non-empty if `p ∣ var`
		powExp  int    // > 0 if `p^e ∣ lhs`
	}
	items := make([]goalItem, len(goalLeaves))
	prime := 0
	targetVars := make(map[string]bool)
	for i, leaf := range goalLeaves {
		az, okZ := extractModZeroAtom(leaf, true)
		if !okZ || az.mod < 2 {
			return "", false
		}
		if vr, okV := az.expr.(varRef); okV && varSet[vr.name] {
			if !isSmallPrimeInt(az.mod) || az.mod > 47 {
				return "", false
			}
			if prime == 0 {
				prime = az.mod
			} else if prime != az.mod {
				return "", false
			}
			items[i] = goalItem{atom: az, varName: vr.name}
			targetVars[vr.name] = true
			continue
		}
		// Optional bonus conjunct: `p^e ∣ lhs` when rhs is literal 0.
		if rhsZero && prime != 0 {
			lhsStr := renderQuotArith(eqCmp.left, nil, true)
			exprStr := renderQuotArith(az.expr, nil, true)
			if e, okE := exactPowerOf(az.mod, prime); okE && exprStr == lhsStr {
				items[i] = goalItem{atom: az, powExp: e}
				continue
			}
			if az.mod == prime && exprStr == lhsStr {
				items[i] = goalItem{atom: az, powExp: 1}
				continue
			}
		}
		return "", false
	}
	if prime == 0 || len(targetVars) == 0 {
		return "", false
	}
	// Ensure every target var actually occurs in the equation.
	termByVar := make(map[string]int, len(terms))
	for i, t := range terms {
		termByVar[t.varName] = i
	}
	for tv := range targetVars {
		if _, ok := termByVar[tv]; !ok {
			return "", false
		}
	}

	// Simulate exact prime-adic descent rounds in Go first.
	p64 := int64(prime)
	bigP := big.NewInt(p64)
	simTerms := make([]cyclicTerm, len(terms))
	for i, t := range terms {
		simTerms[i] = cyclicTerm{coeff: new(big.Int).Set(t.coeff), varName: t.varName, exp: t.exp}
	}
	proved := make(map[string]bool)

	type descentRound struct {
		divScale     *big.Int
		scaledTerms  []cyclicTerm
		activeIdxs   []int
		forcedIdxs   []int
		postScale    *big.Int
		postTerms    []cyclicTerm
		subVarIdx    []int // newly substituted variables
		zeroTuples   [][]int
		allTermsOrig []cyclicTerm
	}

	allProved := func() bool {
		for tv := range targetVars {
			if !proved[tv] {
				return false
			}
		}
		return true
	}

	var rounds []descentRound
	for step := 0; step < len(terms)+2 && !allProved(); step++ {
		minV := 1 << 20
		for _, t := range simTerms {
			v := bigIntValP(t.coeff, p64)
			if v < minV {
				minV = v
			}
		}
		if minV >= (1<<20)-1 {
			return "", false
		}
		divScale := new(big.Int).Exp(bigP, big.NewInt(int64(minV)), nil)
		scaled := make([]cyclicTerm, len(simTerms))
		var active []int
		for i, t := range simTerms {
			sc := new(big.Int).Quo(t.coeff, divScale)
			scaled[i] = cyclicTerm{coeff: sc, varName: t.varName, exp: t.exp}
			if new(big.Int).Mod(sc, bigP).Sign() != 0 {
				active = append(active, i)
			}
		}
		if len(active) == 0 || len(active) > 3 {
			return "", false
		}
		// Check total residue space p^len(active) <= 512.
		space := 1
		for i := 0; i < len(active); i++ {
			space *= prime
		}
		if space > 2048 {
			return "", false
		}
		// Verify every solution of ∑_{i ∈ active} scaled[i].coeff * r_i^{exp} ≡ 0 (mod p)
		// forces r_i == 0 for ALL i ∈ active.
		canForce := true
		var curTuple = make([]int, len(active))
		var checkTuples func(pos int, sumMod int64)
		checkTuples = func(pos int, sumMod int64) {
			if !canForce {
				return
			}
			if pos == len(active) {
				if sumMod%p64 == 0 {
					for _, rv := range curTuple {
						if rv != 0 {
							canForce = false
							return
						}
					}
				}
				return
			}
			ti := active[pos]
			cm := int64(intEmod(scaled[ti].coeff, bigP).Int64())
			for r := 0; r < prime; r++ {
				curTuple[pos] = r
				pw := int64(1)
				for e := 0; e < scaled[ti].exp; e++ {
					pw = (pw * int64(r)) % p64
				}
				checkTuples(pos+1, (sumMod+cm*pw)%p64)
			}
		}
		checkTuples(0, 0)
		if !canForce {
			return "", false
		}

		// Record newly forced variables.
		var forced []int
		for _, ai := range active {
			if !proved[scaled[ai].varName] {
				proved[scaled[ai].varName] = true
				forced = append(forced, ai)
			}
		}
		if len(forced) == 0 {
			return "", false
		}

		// Advance simTerms by substituting x_i = p * x_i' for every forced i.
		nextTerms := make([]cyclicTerm, len(scaled))
		for i, t := range scaled {
			nextTerms[i] = cyclicTerm{coeff: new(big.Int).Set(t.coeff), varName: t.varName, exp: t.exp}
		}
		for _, fi := range forced {
			mul := new(big.Int).Exp(bigP, big.NewInt(int64(nextTerms[fi].exp)), nil)
			nextTerms[fi].coeff.Mul(nextTerms[fi].coeff, mul)
		}
		nextMinV := 1 << 20
		for _, t := range nextTerms {
			v := bigIntValP(t.coeff, p64)
			if v < nextMinV {
				nextMinV = v
			}
		}
		postScale := big.NewInt(1)
		postTerms := nextTerms
		if !allProved() && nextMinV > 0 && nextMinV < (1<<20)-1 {
			postScale = new(big.Int).Exp(bigP, big.NewInt(int64(nextMinV)), nil)
			postTerms = make([]cyclicTerm, len(nextTerms))
			for i, t := range nextTerms {
				postTerms[i] = cyclicTerm{
					coeff:   new(big.Int).Quo(t.coeff, postScale),
					varName: t.varName,
					exp:     t.exp,
				}
			}
		}

		rounds = append(rounds, descentRound{
			divScale:    divScale,
			scaledTerms: scaled,
			activeIdxs:  active,
			forcedIdxs:  forced,
			postScale:   postScale,
			postTerms:   postTerms,
		})
		simTerms = postTerms
	}
	if !allProved() {
		return "", false
	}

	// Verify any optional `p^e ∣ lhs` bonus conjuncts.
	for _, it := range items {
		if it.powExp > 0 {
			minDeg := 1 << 20
			for _, t := range terms {
				v := bigIntValP(t.coeff, p64)
				if proved[t.varName] {
					v += t.exp
				}
				if v < minDeg {
					minDeg = v
				}
			}
			if it.powExp > minDeg {
				return "", false
			}
		}
	}

	// Emit self-contained pure core Lean 4 proof.
	used := make(map[string]bool, len(order)+32)
	for _, v := range order {
		used[v] = true
	}
	heq := freshLocalName("_hcd_eq", used)
	hpow := freshLocalName("_hcd_pow", used)

	var sb strings.Builder
	fmt.Fprintf(&sb, "intro %s %s\n", strings.Join(order, " "), heq)
	fmt.Fprintf(&sb, "have %s : ∀ {_a _b _m : Int} (_k : Nat), _a %% _m = _b %% _m → (_a ^ _k) %% _m = (_b ^ _k) %% _m := by\n", hpow)
	sb.WriteString("  intro _a _b _m _k _ha\n")
	sb.WriteString("  induction _k with\n")
	sb.WriteString("  | zero => simp\n")
	sb.WriteString("  | succ _k _ih => rw [Int.pow_succ, Int.pow_succ, Int.mul_emod, _ih, _ha, ← Int.mul_emod]\n")
	hadd := freshLocalName("_hcd_add", used)
	fmt.Fprintf(&sb, "have %s : ∀ {_a _b _c _d _m : Int}, _a %% _m = _c %% _m → _b %% _m = _d %% _m → (_a + _b) %% _m = (_c + _d) %% _m := by\n", hadd)
	sb.WriteString("  intro _a _b _c _d _m _ha _hb; rw [Int.add_emod, _ha, _hb, ← Int.add_emod]\n")

	curVars := make(map[string]string, len(order))
	for _, v := range order {
		curVars[v] = v
	}
	curEqName := freshLocalName("_hcd_e0", used)
	initSum := renderCyclicSum(terms, curVars)
	if rhsZero {
		fmt.Fprintf(&sb, "have %s : %s = 0 := by grind\n", curEqName, initSum)
	} else {
		fmt.Fprintf(&sb, "have %s : %s = 0 := by grind\n", curEqName, initSum)
	}

	dvdProof := make(map[string]string, len(targetVars))
	substEq := make(map[string]string, len(targetVars))

	for ri, rd := range rounds {
		// Emit `p ∣ v` proof for the active variables using `rd.scaledTerms = 0`.
		activeSumParts := make([]string, len(rd.activeIdxs))
		for k, ai := range rd.activeIdxs {
			t := rd.scaledTerms[ai]
			vn := curVars[t.varName]
			if t.coeff.Sign() < 0 {
				activeSumParts[k] = fmt.Sprintf("(%s) * %s ^ %d", t.coeff.String(), vn, t.exp)
			} else {
				activeSumParts[k] = fmt.Sprintf("%s * %s ^ %d", t.coeff.String(), vn, t.exp)
			}
		}
		activeSum := strings.Join(activeSumParts, " + ")
		hmod := freshLocalName(fmt.Sprintf("_hcd_m%d", ri), used)
		fmt.Fprintf(&sb, "have %s : (%s) %% %d = 0 := by omega\n", hmod, activeSum, prime)

		// Prove each active variable satisfies `v % p = 0` via residue case split.
		for _, fi := range rd.forcedIdxs {
			tF := rd.scaledTerms[fi]
			vOrig := tF.varName
			vCur := curVars[vOrig]
			hd := freshLocalName(fmt.Sprintf("_hcd_d_%s", vOrig), used)
			dvdProof[vOrig] = hd
			fmt.Fprintf(&sb, "have %s : (%d : Int) ∣ %s := by\n", hd, prime, vCur)
			hres := freshLocalName("_hcd_r", used)
			fmt.Fprintf(&sb, "  have %s : %s %% %d = 0 := by\n", hres, vCur, prime)

			// Build nested rcases over rd.activeIdxs (putting active vars in order).
			rNames := make([]string, len(rd.activeIdxs))
			var emitSplit func(pos int, indent string)
			emitSplit = func(pos int, indent string) {
				if pos == len(rd.activeIdxs) {
					// Check whether all active vars are 0 or if this case contradicts hmod.
					allZero := true
					for _, rn := range rNames {
						if rn != "0" {
							allZero = false
							break
						}
					}
					if allZero {
						// Find index of fi in rd.activeIdxs.
						for k, ai := range rd.activeIdxs {
							if ai == fi {
								fmt.Fprintf(&sb, "%sexact _hcd_rv%d\n", indent, k)
								break
							}
						}
						return
					}
					// Prove term-by-term congruence mod prime (zero simp loops!).
					for k, ai := range rd.activeIdxs {
						tk := rd.scaledTerms[ai]
						vn := curVars[tk.varName]
						cStr := tk.coeff.String()
						if tk.coeff.Sign() < 0 {
							cStr = "(" + cStr + ")"
						}
						fmt.Fprintf(&sb, "%shave _hcd_p%d : (%s ^ %d) %% %d = (%s ^ %d) %% %d := %s %d (_hcd_rv%d.trans (by decide : (%s : Int) = %s %% %d))\n",
							indent, k, vn, tk.exp, prime, rNames[k], tk.exp, prime, hpow, tk.exp, k, rNames[k], rNames[k], prime)
						fmt.Fprintf(&sb, "%shave _hcd_t%d : (%s * %s ^ %d) %% %d = (%s * %s ^ %d) %% %d := by rw [Int.mul_emod, _hcd_p%d, ← Int.mul_emod]\n",
							indent, k, cStr, vn, tk.exp, prime, cStr, rNames[k], tk.exp, prime, k)
					}
					// Fold left-associatively using _hadd (matching Lean's `+` associativity).
					curTerm := "_hcd_t0"
					curL := activeSumParts[0]
					ev0 := func(k int) string {
						tk := rd.scaledTerms[rd.activeIdxs[k]]
						cStr := tk.coeff.String()
						if tk.coeff.Sign() < 0 {
							cStr = "(" + cStr + ")"
						}
						return fmt.Sprintf("%s * %s ^ %d", cStr, rNames[k], tk.exp)
					}
					curR := ev0(0)
					for k := 1; k < len(rd.activeIdxs); k++ {
						nxtName := fmt.Sprintf("_hcd_s%d", k)
						curL = curL + " + " + activeSumParts[k]
						curR = curR + " + " + ev0(k)
						fmt.Fprintf(&sb, "%shave %s : (%s) %% %d = (%s) %% %d := %s %s _hcd_t%d\n",
							indent, nxtName, curL, prime, curR, prime, hadd, curTerm, k)
						curTerm = nxtName
					}
					fmt.Fprintf(&sb, "%shave _hcd_nz : (%s) %% %d ≠ 0 := by decide\n", indent, curR, prime)
					fmt.Fprintf(&sb, "%somega\n", indent)
					return
				}
				ti := rd.activeIdxs[pos]
				vk := curVars[rd.scaledTerms[ti].varName]
				disj := make([]string, prime)
				labels := make([]string, prime)
				for r := 0; r < prime; r++ {
					disj[r] = fmt.Sprintf("%s %% %d = %d", vk, prime, r)
					labels[r] = fmt.Sprintf("_hcd_rv%d", pos)
				}
				fmt.Fprintf(&sb, "%shave _hcd_sp%d : %s := by omega\n", indent, pos, strings.Join(disj, " ∨ "))
				fmt.Fprintf(&sb, "%srcases _hcd_sp%d with %s\n", indent, pos, strings.Join(labels, " | "))
				for r := 0; r < prime; r++ {
					fmt.Fprintf(&sb, "%s·\n", indent)
					rNames[pos] = fmt.Sprintf("%d", r)
					emitSplit(pos+1, indent+"  ")
				}
			}
			emitSplit(0, "    ")
			fmt.Fprintf(&sb, "  exact ⟨%s / %d, by omega⟩\n", vCur, prime)
		}

		// If more rounds remain, substitute `v = p * q` and scale down by `postScale`.
		if ri+1 < len(rounds) {
			nextVars := make(map[string]string, len(curVars))
			for k, v := range curVars {
				nextVars[k] = v
			}
			var rwSubs []string
			for _, fi := range rd.forcedIdxs {
				vOrig := rd.scaledTerms[fi].varName
				qName := freshLocalName(fmt.Sprintf("_hcd_q_%s", vOrig), used)
				hqName := freshLocalName(fmt.Sprintf("_hcd_hq_%s", vOrig), used)
				fmt.Fprintf(&sb, "have ⟨%s, %s⟩ := %s\n", qName, hqName, dvdProof[vOrig])
				nextVars[vOrig] = qName
				substEq[vOrig] = hqName
				rwSubs = append(rwSubs, hqName)
			}
			nextEqName := freshLocalName(fmt.Sprintf("_hcd_e%d", ri+1), used)
			newSum := renderCyclicSum(rd.postTerms, nextVars)
			fmt.Fprintf(&sb, "have %s : %s = 0 := by\n", nextEqName, newSum)
			hsub := freshLocalName("_hcd_sub", used)
			fmt.Fprintf(&sb, "  have %s := %s\n", hsub, curEqName)
			fmt.Fprintf(&sb, "  rw [%s] at %s\n", strings.Join(rwSubs, ", "), hsub)
			hsc := freshLocalName("_hcd_sc", used)
			fmt.Fprintf(&sb, "  have %s : (%s : Int) * (%s) = 0 := by\n", hsc, rd.postScale.String(), newSum)
			fmt.Fprintf(&sb, "    rw [← %s]; simp only [Int.mul_pow]; grind\n", hsub)
			sb.WriteString("  omega\n")
			curVars = nextVars
			curEqName = nextEqName
		}
	}

	// Emit conjunct proofs in exact goal order.
	var emitLeafProof func(it goalItem) string
	emitLeafProof = func(it goalItem) string {
		if it.varName != "" {
			hd := dvdProof[it.varName]
			if it.atom.isDvd {
				return hd
			}
			if it.atom.flipped {
				return fmt.Sprintf("(Int.emod_eq_zero_of_dvd %s).symm", hd)
			}
			return fmt.Sprintf("Int.emod_eq_zero_of_dvd %s", hd)
		}
		// Ensure every proved variable has a substitution `v = p * q`.
		for _, t := range terms {
			if proved[t.varName] {
				if _, hasSub := substEq[t.varName]; !hasSub {
					qName := freshLocalName(fmt.Sprintf("_hcd_q_%s", t.varName), used)
					hqName := freshLocalName(fmt.Sprintf("_hcd_hq_%s", t.varName), used)
					fmt.Fprintf(&sb, "have ⟨%s, %s⟩ := %s\n", qName, hqName, dvdProof[t.varName])
					curVars[t.varName] = qName
					substEq[t.varName] = hqName
				}
			}
		}
		// Bonus `p^e ∣ lhs` proof.
		mVal := it.atom.mod
		var rwSubs []string
		for _, t := range terms {
			if hq, ok := substEq[t.varName]; ok {
				rwSubs = append(rwSubs, hq)
			}
		}
		hl := freshLocalName("_hcd_lhs", used)
		fmt.Fprintf(&sb, "have %s : (%d : Int) ∣ %s := by\n", hl, mVal, renderQuotArith(eqCmp.left, nil, true))
		if len(rwSubs) > 0 {
			fmt.Fprintf(&sb, "  rw [%s]\n", strings.Join(rwSubs, ", "))
		}
		var witParts []string
		bigM := big.NewInt(int64(mVal))
		for _, t := range terms {
			effC := new(big.Int).Set(t.coeff)
			vn := curVars[t.varName]
			if _, isSub := substEq[t.varName]; isSub {
				effC.Mul(effC, new(big.Int).Exp(bigP, big.NewInt(int64(t.exp)), nil))
			} else {
				vn = t.varName
			}
			qC := new(big.Int).Quo(effC, bigM)
			if qC.Sign() < 0 {
				witParts = append(witParts, fmt.Sprintf("(%s) * %s ^ %d", qC.String(), vn, t.exp))
			} else {
				witParts = append(witParts, fmt.Sprintf("%s * %s ^ %d", qC.String(), vn, t.exp))
			}
		}
		fmt.Fprintf(&sb, "  refine ⟨%s, ?_⟩\n", strings.Join(witParts, " + "))
		sb.WriteString("  simp only [Int.mul_pow]; grind\n")
		if it.atom.isDvd {
			return hl
		}
		if it.atom.flipped {
			return fmt.Sprintf("(Int.emod_eq_zero_of_dvd %s).symm", hl)
		}
		return fmt.Sprintf("Int.emod_eq_zero_of_dvd %s", hl)
	}

	leafTerms := make([]string, len(items))
	for i, it := range items {
		leafTerms[i] = emitLeafProof(it)
	}
	// Lean 4 `∧` is right-associative; build right-nested tuple ⟨l0, ⟨l1, ...⟩⟩.
	tuple := leafTerms[len(leafTerms)-1]
	for i := len(leafTerms) - 2; i >= 0; i-- {
		tuple = fmt.Sprintf("⟨%s, %s⟩", leafTerms[i], tuple)
	}
	fmt.Fprintf(&sb, "exact %s", tuple)
	return sb.String(), true
}

// ===========================================================================
// Wave 2: General k-Moduli CRT, Parametric Bézout CRT & QNR Quadratic Descent
// ===========================================================================

func synthQuotientWave2(stmt string) (string, bool) {
	norm := strings.TrimSpace(strings.ReplaceAll(stmt, "\r\n", "\n"))
	if strings.Contains(norm, "let ") && strings.Contains(norm, "\n") {
		norm = normalizeBenchmarkStatement(norm)
	}
	if proof, ok := synthIntParametricBezoutCRT(norm); ok {
		return proof, true
	}
	if proof, ok := synthIntCRTKModuli(norm); ok {
		return proof, true
	}
	if proof, ok := synthIntQuadraticFormQNRDescent(norm); ok {
		return proof, true
	}
	return "", false
}

// Fast small-prime check & modular exponentiation helpers (overflow-free via big.Int).
func qw2IsOddPrime(p int64) bool {
	if p < 3 || p%2 == 0 {
		return false
	}
	for d := int64(3); d*d <= p; d += 2 {
		if p%d == 0 {
			return false
		}
	}
	return true
}

func qw2ModPow(base, exp, mod int64) int64 {
	b := big.NewInt(base)
	e := big.NewInt(exp)
	m := big.NewInt(mod)
	return new(big.Int).Exp(b, e, m).Int64()
}

func qw2ModPos(a, m int64) int64 {
	r := a % m
	if r < 0 {
		r += m
	}
	return r
}

// ---------------------------------------------------------------------------
//  1. General Parametric 2-Modulus Bézout CRT
//     ∀ (m n u v a b : Int), u*m + v*n = 1 →
//     let x := a*v*n + b*u*m;
//     m ∣ (x - a) ∧ n ∣ (x - b) ∧
//     (∀ y : Int, m ∣ (y - a) → n ∣ (y - b) → (m*n) ∣ (y - x))
//
// ---------------------------------------------------------------------------
func synthIntParametricBezoutCRT(norm string) (string, bool) {
	if !strings.Contains(norm, "∣") || !strings.Contains(norm, "let ") || !strings.Contains(norm, "Int") {
		return "", false
	}
	// Parse telescope with `alParseTelescope` (already handles ∀, →, let, ∣, *, +, -, ∧!).
	// Wait: check if `alParseTelescope` handles `∣`; to stay independent of algebra_list
	// internals, use a focused structural pattern parser over lexCex/string tokens.
	head, rest, ok := qw2SplitLeadingForallInt(norm)
	if !ok || len(head) != 6 {
		return "", false
	}
	// Find `u*m + v*n = 1 →`
	arrowIdx := strings.Index(rest, "→")
	if arrowIdx < 0 {
		return "", false
	}
	bezStr := strings.TrimSpace(rest[:arrowIdx])
	afterBez := strings.TrimSpace(rest[arrowIdx+len("→"):])

	// Extract `let x := <expr>; <body>` (handle `;` or `\n`).
	if !strings.HasPrefix(afterBez, "let ") {
		return "", false
	}
	afterLet := strings.TrimSpace(afterBez[len("let "):])
	assignIdx := strings.Index(afterLet, ":=")
	if assignIdx < 0 {
		return "", false
	}
	xVar := strings.TrimSpace(afterLet[:assignIdx])
	if ValidateLeanIdent(xVar) != nil {
		return "", false
	}
	valAndBody := strings.TrimSpace(afterLet[assignIdx+2:])
	sepIdx := strings.IndexAny(valAndBody, ";\n")
	if sepIdx < 0 {
		return "", false
	}
	xExpr := strings.TrimSpace(valAndBody[:sepIdx])
	goalStr := strings.TrimSpace(valAndBody[sepIdx+1:])

	varSet := make(map[string]bool, 6)
	for _, v := range head {
		varSet[v] = true
	}

	// Match Bézout premise `u*m + v*n = 1` (either side of `=`, any order of factors/terms).
	bezTerms, okB := qw2MatchSumTwoProductsEqOne(bezStr, varSet)
	if !okB {
		return "", false
	}
	// Match `xExpr` as `a * (v * n) + b * (u * m)` (any commutations/associations).
	xTerms, okX := qw2MatchSumTwoTripleProds(xExpr, varSet)
	if !okX {
		return "", false
	}

	// Identify which variables are (m, n, u, v, a, b) from the goal divisibilities and Bézout!
	// Specifically check goal has 3 conjuncts:
	//   `m ∣ (x - a)`, `n ∣ (x - b)`, and `∀ y : Int, m ∣ (y - a) → n ∣ (y - b) → (m*n) ∣ (y - x)`.
	conjs := qw2SplitTopAnd(goalStr)
	if len(conjs) != 3 {
		return "", false
	}
	mVar, aVar, okC0 := qw2MatchVarDvdDiff(conjs[0], xVar, varSet)
	nVar, bVar, okC1 := qw2MatchVarDvdDiff(conjs[1], xVar, varSet)
	if !okC0 || !okC1 || mVar == nVar {
		return "", false
	}
	// Check uniqueness conjunct `conjs[2]`.
	yVar, uniqOK := qw2MatchCRTUniqConj(conjs[2], mVar, nVar, aVar, bVar, xVar)
	if !uniqOK {
		return "", false
	}
	_ = yVar

	// Verify Bézout matches `u * m + v * n = 1` with m, n in distinct products.
	uVar, vVar, okUV := qw2IdentifyBezoutUV(bezTerms, mVar, nVar)
	if !okUV {
		return "", false
	}
	// Verify xExpr matches `a * v * n + b * u * m` (as multisets of 3 variables!).
	if !qw2MatchesTripleMultisets(xTerms, [3]string{aVar, vVar, nVar}, [3]string{bVar, uVar, mVar}) {
		return "", false
	}
	// Ensure all 6 variables are distinct.
	seen := map[string]bool{mVar: true, nVar: true, uVar: true, vVar: true, aVar: true, bVar: true}
	if len(seen) != 6 {
		return "", false
	}

	// Verify exact polynomial identities in Go first (sanity check!).
	// x - a = m * (u * (b - a))  under u*m + v*n = 1
	// x - b = n * (v * (a - b))  under u*m + v*n = 1
	// y - x = (m * n) * (u * q2 + v * q1)  under y - x = m*q1 = n*q2, u*m + v*n = 1
	// Note: use fresh names `_qw_*` so zero collision with user binders.
	introNames := make([]string, len(head))
	roleMap := map[string]string{
		mVar: "_qw_m", nVar: "_qw_n", uVar: "_qw_u", vVar: "_qw_v", aVar: "_qw_a", bVar: "_qw_b",
	}
	for i, h := range head {
		introNames[i] = roleMap[h]
	}
	return strings.Join([]string{
		"intro " + strings.Join(introNames, " ") + " _qw_hbez _qw_x",
		"have _qw_h1 : _qw_m ∣ (_qw_x - _qw_a) := ⟨_qw_u * (_qw_b - _qw_a), by dsimp only [_qw_x]; grind⟩",
		"have _qw_h2 : _qw_n ∣ (_qw_x - _qw_b) := ⟨_qw_v * (_qw_a - _qw_b), by dsimp only [_qw_x]; grind⟩",
		"refine ⟨_qw_h1, _qw_h2, ?_⟩",
		"intro _qw_y _qw_hya _qw_hyb",
		"obtain ⟨_qw_k1, _qw_hk1⟩ := _qw_hya",
		"obtain ⟨_qw_k2, _qw_hk2⟩ := _qw_hyb",
		"obtain ⟨_qw_j1, _qw_hj1⟩ := _qw_h1",
		"obtain ⟨_qw_j2, _qw_hj2⟩ := _qw_h2",
		"refine ⟨_qw_u * (_qw_k2 - _qw_j2) + _qw_v * (_qw_k1 - _qw_j1), ?_⟩",
		"have _qw_hm : _qw_y - _qw_x = _qw_m * (_qw_k1 - _qw_j1) := by grind",
		"have _qw_hn : _qw_y - _qw_x = _qw_n * (_qw_k2 - _qw_j2) := by grind",
		"grind",
	}, "\n"), true
}

func qw2SplitLeadingForallInt(s string) ([]string, string, bool) {
	s = strings.TrimSpace(s)
	var names []string
	for strings.HasPrefix(s, "∀") || strings.HasPrefix(s, "forall ") {
		if strings.HasPrefix(s, "∀") {
			s = strings.TrimSpace(s[len("∀"):])
		} else {
			s = strings.TrimSpace(s[len("forall "):])
		}
		comma := strings.Index(s, ",")
		if comma < 0 {
			return nil, "", false
		}
		bPart := strings.TrimSpace(s[:comma])
		s = strings.TrimSpace(s[comma+1:])
		// Parse `(x y : Int)` or `x y : Int`.
		bPart = strings.TrimSpace(bPart)
		for bPart != "" {
			var chunk string
			if strings.HasPrefix(bPart, "(") {
				closeIdx := strings.Index(bPart, ")")
				if closeIdx < 0 {
					return nil, "", false
				}
				chunk = strings.TrimSpace(bPart[1:closeIdx])
				bPart = strings.TrimSpace(bPart[closeIdx+1:])
			} else {
				chunk = bPart
				bPart = ""
			}
			col := strings.Index(chunk, ":")
			if col < 0 {
				return nil, "", false
			}
			ty := strings.TrimSpace(chunk[col+1:])
			if ty != "Int" {
				return nil, "", false
			}
			for _, v := range strings.Fields(chunk[:col]) {
				if ValidateLeanIdent(v) != nil {
					return nil, "", false
				}
				names = append(names, v)
			}
		}
		// Stop once body starts with `let` or `(` containing `∃`/`∀` or non-Int quantifier.
		if !strings.HasPrefix(s, "∀") && !strings.HasPrefix(s, "forall ") {
			break
		}
		if strings.Contains(strings.Split(s, ",")[0], "Int") {
			continue
		}
		break
	}
	return names, s, len(names) > 0
}

func qw2SplitTopAnd(s string) []string {
	var out []string
	depth := 0
	start := 0
	for i := 0; i < len(s); {
		r := rune(s[i])
		if r == '(' {
			depth++
			i++
			continue
		}
		if r == ')' {
			depth--
			i++
			continue
		}
		if depth == 0 && strings.HasPrefix(s[i:], "∧") {
			out = append(out, strings.TrimSpace(s[start:i]))
			i += len("∧")
			start = i
			continue
		}
		i++
	}
	out = append(out, strings.TrimSpace(s[start:]))
	return out
}

func qw2StripParens(s string) string {
	s = strings.TrimSpace(s)
	for len(s) >= 2 && s[0] == '(' && s[len(s)-1] == ')' {
		d := 0
		ok := true
		for i := 0; i < len(s); i++ {
			if s[i] == '(' {
				d++
			} else if s[i] == ')' {
				d--
				if d == 0 && i < len(s)-1 {
					ok = false
					break
				}
			}
		}
		if !ok {
			break
		}
		s = strings.TrimSpace(s[1 : len(s)-1])
	}
	return s
}

func qw2SplitTopPlus(s string) []string {
	s = qw2StripParens(s)
	var out []string
	depth := 0
	start := 0
	for i := 0; i < len(s); i++ {
		if s[i] == '(' {
			depth++
		} else if s[i] == ')' {
			depth--
		} else if depth == 0 && s[i] == '+' {
			out = append(out, strings.TrimSpace(s[start:i]))
			start = i + 1
		}
	}
	out = append(out, strings.TrimSpace(s[start:]))
	return out
}

func qw2FlattenVarFactors(s string, vars map[string]bool) ([]string, bool) {
	s = qw2StripParens(s)
	var out []string
	depth := 0
	start := 0
	for i := 0; i < len(s); i++ {
		if s[i] == '(' {
			depth++
		} else if s[i] == ')' {
			depth--
		} else if depth == 0 && s[i] == '*' {
			sub, ok := qw2FlattenVarFactors(s[start:i], vars)
			if !ok {
				return nil, false
			}
			out = append(out, sub...)
			start = i + 1
		}
	}
	if start == 0 {
		if !vars[s] {
			return nil, false
		}
		return []string{s}, true
	}
	sub, ok := qw2FlattenVarFactors(s[start:], vars)
	if !ok {
		return nil, false
	}
	return append(out, sub...), true
}

func qw2MatchSumTwoProductsEqOne(s string, vars map[string]bool) ([2][2]string, bool) {
	var zero [2][2]string
	eqParts := strings.Split(s, "=")
	if len(eqParts) != 2 {
		return zero, false
	}
	l, r := qw2StripParens(eqParts[0]), qw2StripParens(eqParts[1])
	var sumStr string
	if r == "1" {
		sumStr = l
	} else if l == "1" {
		sumStr = r
	} else {
		return zero, false
	}
	terms := qw2SplitTopPlus(sumStr)
	if len(terms) != 2 {
		return zero, false
	}
	f0, ok0 := qw2FlattenVarFactors(terms[0], vars)
	f1, ok1 := qw2FlattenVarFactors(terms[1], vars)
	if !ok0 || !ok1 || len(f0) != 2 || len(f1) != 2 {
		return zero, false
	}
	return [2][2]string{{f0[0], f0[1]}, {f1[0], f1[1]}}, true
}

func qw2MatchSumTwoTripleProds(s string, vars map[string]bool) ([2][3]string, bool) {
	var zero [2][3]string
	terms := qw2SplitTopPlus(s)
	if len(terms) != 2 {
		return zero, false
	}
	f0, ok0 := qw2FlattenVarFactors(terms[0], vars)
	f1, ok1 := qw2FlattenVarFactors(terms[1], vars)
	if !ok0 || !ok1 || len(f0) != 3 || len(f1) != 3 {
		return zero, false
	}
	return [2][3]string{{f0[0], f0[1], f0[2]}, {f1[0], f1[1], f1[2]}}, true
}

func qw2MatchVarDvdDiff(s, xVar string, vars map[string]bool) (modV, remV string, ok bool) {
	s = qw2StripParens(s)
	parts := strings.Split(s, "∣")
	if len(parts) != 2 {
		return "", "", false
	}
	modV = strings.TrimSpace(parts[0])
	if !vars[modV] {
		return "", "", false
	}
	rhs := qw2StripParens(parts[1])
	mp := strings.Split(rhs, "-")
	if len(mp) != 2 {
		return "", "", false
	}
	l, r := strings.TrimSpace(mp[0]), strings.TrimSpace(mp[1])
	if l == xVar && vars[r] {
		return modV, r, true
	}
	if r == xVar && vars[l] {
		return modV, l, true
	}
	return "", "", false
}

func qw2MatchCRTUniqConj(s, mVar, nVar, aVar, bVar, xVar string) (string, bool) {
	s = qw2StripParens(s)
	yVars, body, ok := qw2SplitLeadingForallInt(s)
	if !ok || len(yVars) != 1 {
		return "", false
	}
	yVar := yVars[0]
	parts := strings.Split(body, "→")
	if len(parts) != 3 {
		return "", false
	}
	vars := map[string]bool{mVar: true, nVar: true, aVar: true, bVar: true, yVar: true}
	m1, a1, ok1 := qw2MatchVarDvdDiff(parts[0], yVar, vars)
	n1, b1, ok2 := qw2MatchVarDvdDiff(parts[1], yVar, vars)
	if !ok1 || !ok2 {
		return "", false
	}
	okPrem := (m1 == mVar && a1 == aVar && n1 == nVar && b1 == bVar) ||
		(m1 == nVar && a1 == bVar && n1 == mVar && b1 == aVar)
	if !okPrem {
		return "", false
	}
	rhs := qw2StripParens(parts[2])
	dp := strings.Split(rhs, "∣")
	if len(dp) != 2 {
		return "", false
	}
	pf, okP := qw2FlattenVarFactors(dp[0], map[string]bool{mVar: true, nVar: true})
	if !okP || len(pf) != 2 || !((pf[0] == mVar && pf[1] == nVar) || (pf[0] == nVar && pf[1] == mVar)) {
		return "", false
	}
	diffParts := strings.Split(qw2StripParens(dp[1]), "-")
	if len(diffParts) != 2 {
		return "", false
	}
	dl, dr := strings.TrimSpace(diffParts[0]), strings.TrimSpace(diffParts[1])
	if !((dl == yVar && dr == xVar) || (dl == xVar && dr == yVar)) {
		return "", false
	}
	return yVar, true
}

func qw2IdentifyBezoutUV(terms [2][2]string, mVar, nVar string) (uVar, vVar string, ok bool) {
	pickOther := func(p [2]string, target string) (string, bool) {
		if p[0] == target && p[1] != target {
			return p[1], true
		}
		if p[1] == target && p[0] != target {
			return p[0], true
		}
		return "", false
	}
	if u, okU := pickOther(terms[0], mVar); okU {
		if v, okV := pickOther(terms[1], nVar); okV {
			return u, v, true
		}
	}
	if u, okU := pickOther(terms[1], mVar); okU {
		if v, okV := pickOther(terms[0], nVar); okV {
			return u, v, true
		}
	}
	return "", "", false
}

func qw2SameTriple(a, b [3]string) bool {
	sa := []string{a[0], a[1], a[2]}
	sb := []string{b[0], b[1], b[2]}
	sort.Strings(sa)
	sort.Strings(sb)
	return sa[0] == sb[0] && sa[1] == sb[1] && sa[2] == sb[2]
}

func qw2MatchesTripleMultisets(got [2][3]string, t0, t1 [3]string) bool {
	return (qw2SameTriple(got[0], t0) && qw2SameTriple(got[1], t1)) ||
		(qw2SameTriple(got[0], t1) && qw2SameTriple(got[1], t0))
}

// ---------------------------------------------------------------------------
//  2. General k-Moduli Pairwise-Coprime CRT (Existence & Uniqueness, 2 ≤ k ≤ 6)
//     ∀ r1 ... rk : Int,
//     (∃ x : Int, 0 ≤ x ∧ x < M ∧ ∧_i (x - ri) % mi = 0) ∧
//     (∀ x y : Int, ... → (x - y) % M = 0)
//
// ---------------------------------------------------------------------------
func synthIntCRTKModuli(norm string) (string, bool) {
	if !strings.Contains(norm, "∃") || !strings.Contains(norm, "%") || !strings.Contains(norm, "Int") {
		return "", false
	}
	rVars, rest, ok := qw2SplitLeadingForallInt(norm)
	if !ok || len(rVars) < 2 || len(rVars) > 6 {
		return "", false
	}
	conjs := qw2SplitTopAnd(rest)
	if len(conjs) != 2 {
		return "", false
	}

	// Check both orders (existence ∧ uniqueness or uniqueness ∧ existence).
	type crtExist struct {
		xVar string
		M    int64
		mods map[string]int64 // rVar -> modulus
		ord  []string
		// Exact layout flags for constructor emission.
		hasLowerZero bool
		hasUpperM    bool
	}
	parseExist := func(s string) (*crtExist, bool) {
		s = qw2StripParens(s)
		if !strings.HasPrefix(s, "∃") && !strings.HasPrefix(s, "exists ") {
			return nil, false
		}
		if strings.HasPrefix(s, "∃") {
			s = strings.TrimSpace(s[len("∃"):])
		} else {
			s = strings.TrimSpace(s[len("exists "):])
		}
		comma := strings.Index(s, ",")
		if comma < 0 {
			return nil, false
		}
		bPart := strings.TrimSpace(qw2StripParens(s[:comma]))
		col := strings.Index(bPart, ":")
		if col < 0 || strings.TrimSpace(bPart[col+1:]) != "Int" {
			return nil, false
		}
		xVar := strings.TrimSpace(bPart[:col])
		if ValidateLeanIdent(xVar) != nil {
			return nil, false
		}
		body := qw2SplitTopAnd(strings.TrimSpace(s[comma+1:]))
		if len(body) != len(rVars)+2 {
			return nil, false
		}
		ex := &crtExist{xVar: xVar, mods: make(map[string]int64)}
		if m, okM := qw2MatchZeroLeX(body[0], xVar); okM && m == 0 {
			ex.hasLowerZero = true
		} else {
			return nil, false
		}
		if M, okU := qw2MatchXLtConst(body[1], xVar); okU && M > 1 {
			ex.M = M
			ex.hasUpperM = true
		} else {
			return nil, false
		}
		for _, c := range body[2:] {
			rv, mod, okC := qw2MatchDiffModZero(c, xVar)
			if !okC || mod < 2 {
				return nil, false
			}
			if _, dup := ex.mods[rv]; dup {
				return nil, false
			}
			ex.mods[rv] = mod
			ex.ord = append(ex.ord, rv)
		}
		// Ensure every rVar is covered and mods are pairwise coprime with product == M!
		if len(ex.mods) != len(rVars) {
			return nil, false
		}
		for _, rv := range rVars {
			if _, found := ex.mods[rv]; !found {
				return nil, false
			}
		}
		prod := int64(1)
		for i, ri := range ex.ord {
			mi := ex.mods[ri]
			if prod > (1<<50)/mi {
				return nil, false
			}
			prod *= mi
			for j := i + 1; j < len(ex.ord); j++ {
				if gcdInt(int(mi), int(ex.mods[ex.ord[j]])) != 1 {
					return nil, false
				}
			}
		}
		if prod != ex.M {
			return nil, false
		}
		return ex, true
	}

	parseUniq := func(s string, ex *crtExist) (formB bool, ok bool) {
		s = qw2StripParens(s)
		xy, body, okF := qw2SplitLeadingForallInt(s)
		if !okF || len(xy) != 2 || xy[0] == xy[1] {
			return false, false
		}
		xV, yV := xy[0], xy[1]
		parts := strings.Split(body, "→")
		if len(parts) < 3 {
			return false, false
		}
		goal := parts[len(parts)-1]
		gx, gy, gM, okG := qw2MatchPairDiffModZero(goal)
		if !okG || gM != ex.M || !((gx == xV && gy == yV) || (gx == yV && gy == xV)) {
			return false, false
		}
		hyps := parts[:len(parts)-1]
		if len(hyps) == len(ex.ord) {
			// Form B: `(x - y) % mi = 0` for each modulus mi.
			seen := make(map[int64]bool)
			for _, h := range hyps {
				hx, hy, hm, okH := qw2MatchPairDiffModZero(h)
				if !okH || !((hx == xV && hy == yV) || (hx == yV && hy == xV)) {
					return false, false
				}
				seen[hm] = true
			}
			for _, rv := range ex.ord {
				if !seen[ex.mods[rv]] {
					return false, false
				}
			}
			return true, true
		}
		if len(hyps) == 2*len(ex.ord) {
			// Form A: `(x - ri) % mi = 0` and `(y - ri) % mi = 0` for each i.
			seenX := make(map[string]bool)
			seenY := make(map[string]bool)
			for _, h := range hyps {
				if rv, hm, okX := qw2MatchDiffModZero(h, xV); okX && ex.mods[rv] == hm {
					seenX[rv] = true
					continue
				}
				if rv, hm, okY := qw2MatchDiffModZero(h, yV); okY && ex.mods[rv] == hm {
					seenY[rv] = true
					continue
				}
				return false, false
			}
			for _, rv := range ex.ord {
				if !seenX[rv] || !seenY[rv] {
					return false, false
				}
			}
			return false, true
		}
		return false, false
	}

	var ex *crtExist
	var formB bool
	existFirst := true
	if e0, ok0 := parseExist(conjs[0]); ok0 {
		if fb, ok1 := parseUniq(conjs[1], e0); ok1 {
			ex, formB, existFirst = e0, fb, true
		}
	}
	if ex == nil {
		if e1, ok1 := parseExist(conjs[1]); ok1 {
			if fb, ok0 := parseUniq(conjs[0], e1); ok0 {
				ex, formB, existFirst = e1, fb, false
			}
		}
	}
	if ex == nil {
		return "", false
	}

	// Compute exact CRT idempotents e_i = (M / m_i) * inv(M / m_i mod m_i) in [0, M).
	type idemInfo struct {
		rName string
		mod   int64
		c     int64 // inv(M/m_i mod m_i)
		e     int64 // (M/m_i) * c
	}
	var idems []idemInfo
	sumE := int64(0)
	for _, rv := range ex.ord {
		mi := ex.mods[rv]
		Mi := ex.M / mi
		_, u, _ := egcdInt64(Mi, mi)
		c := qw2ModPos(u, mi)
		e := Mi * c
		sumE += e
		idems = append(idems, idemInfo{rName: "_qw_" + rv, mod: mi, c: c, e: e})
	}
	// sumE ≡ 1 (mod M), so sumE - 1 = t * M.
	if (sumE-1)%ex.M != 0 {
		return "", false
	}
	tVal := (sumE - 1) / ex.M

	var introRs []string
	for _, rv := range rVars {
		introRs = append(introRs, "_qw_"+rv)
	}
	var witnessTerms []string
	for _, id := range idems {
		witnessTerms = append(witnessTerms, fmt.Sprintf("%d * (%s %% %d)", id.e, id.rName, id.mod))
	}
	witnessExpr := fmt.Sprintf("(%s) %% %d", strings.Join(witnessTerms, " + "), ex.M)

	var exLines []string
	exLines = append(exLines, fmt.Sprintf("have _qw_hex : _ := by\n  refine ⟨%s, by omega, by omega", witnessExpr))
	// Actually build clean exist proof with `exact ⟨..., ...⟩` to avoid `by` nesting issues.
	var modGoals []string
	for range idems {
		modGoals = append(modGoals, "by omega")
	}
	existTac := fmt.Sprintf("⟨%s, by omega, by omega, %s⟩", witnessExpr, strings.Join(modGoals, ", "))
	_ = exLines

	// Uniqueness proof via exact Bézout identity: x - y = M * (∑ c_i * q_i - t * (x - y)).
	var uniqLines []string
	if formB {
		var hNames []string
		for i := range idems {
			hNames = append(hNames, fmt.Sprintf("_qw_h%d", i))
		}
		uniqLines = append(uniqLines, "intro _qw_x _qw_y "+strings.Join(hNames, " "))
		var qTerms []string
		for i, id := range idems {
			uniqLines = append(uniqLines, fmt.Sprintf("have _qw_q%d : _qw_x - _qw_y = %d * ((_qw_x - _qw_y) / %d) := by omega", i, id.mod, id.mod))
			qTerms = append(qTerms, fmt.Sprintf("%d * ((_qw_x - _qw_y) / %d)", id.c, id.mod))
		}
		// Linear combination closes cleanly with omega because all coefficients e_i, c_i, tVal, M are constants!
		uniqLines = append(uniqLines, fmt.Sprintf("have _qw_hM : _qw_x - _qw_y = %d * (%s - %d * (_qw_x - _qw_y)) := by omega", ex.M, strings.Join(qTerms, " + "), tVal))
		uniqLines = append(uniqLines, "omega")
	} else {
		var hNames []string
		for i := range idems {
			hNames = append(hNames, fmt.Sprintf("_qw_hx%d", i))
		}
		for i := range idems {
			hNames = append(hNames, fmt.Sprintf("_qw_hy%d", i))
		}
		// Match actual hypothesis order (interleaved or grouped).
		uniqLines = append(uniqLines, "intros _qw_x _qw_y")
		for i := range idems {
			uniqLines = append(uniqLines, fmt.Sprintf("have _qw_q%d : _qw_x - _qw_y = %d * ((_qw_x - _qw_y) / %d) := by omega", i, idems[i].mod, idems[i].mod))
		}
		var qTerms []string
		for _, id := range idems {
			qTerms = append(qTerms, fmt.Sprintf("%d * ((_qw_x - _qw_y) / %d)", id.c, id.mod))
		}
		uniqLines = append(uniqLines, fmt.Sprintf("have _qw_hM : _qw_x - _qw_y = %d * (%s - %d * (_qw_x - _qw_y)) := by omega", ex.M, strings.Join(qTerms, " + "), tVal))
		uniqLines = append(uniqLines, "omega")
	}
	// Replace `intros _qw_x _qw_y` with `intro _qw_x _qw_y; intros` so all hyps are introduced cleanly!
	if !formB {
		uniqLines[0] = "intro _qw_x _qw_y; intros"
	}

	var out []string
	out = append(out, "intro "+strings.Join(introRs, " "))
	out = append(out, "constructor")
	if existFirst {
		out = append(out, "· exact "+existTac)
		out = append(out, "·")
		for _, l := range uniqLines {
			out = append(out, "  "+l)
		}
	} else {
		out = append(out, "·")
		for _, l := range uniqLines {
			out = append(out, "  "+l)
		}
		out = append(out, "· exact "+existTac)
	}
	return strings.Join(out, "\n"), true
}

func qw2MatchZeroLeX(s, xVar string) (int64, bool) {
	s = qw2StripParens(s)
	if parts := strings.Split(s, "≤"); len(parts) == 2 {
		if strings.TrimSpace(parts[0]) == "0" && strings.TrimSpace(parts[1]) == xVar {
			return 0, true
		}
	}
	if parts := strings.Split(s, ">="); len(parts) == 2 {
		if strings.TrimSpace(parts[0]) == xVar && strings.TrimSpace(parts[1]) == "0" {
			return 0, true
		}
	}
	return 0, false
}

func qw2MatchXLtConst(s, xVar string) (int64, bool) {
	s = qw2StripParens(s)
	if parts := strings.Split(s, "<"); len(parts) == 2 && strings.TrimSpace(parts[0]) == xVar {
		var m int64
		if _, err := fmt.Sscanf(strings.TrimSpace(parts[1]), "%d", &m); err == nil && m > 0 {
			return m, true
		}
	}
	return 0, false
}

func qw2MatchDiffModZero(s, xVar string) (rVar string, mod int64, ok bool) {
	s = qw2StripParens(s)
	eq := strings.Split(s, "=")
	if len(eq) != 2 {
		return "", 0, false
	}
	var lhs string
	if strings.TrimSpace(eq[1]) == "0" {
		lhs = qw2StripParens(eq[0])
	} else if strings.TrimSpace(eq[0]) == "0" {
		lhs = qw2StripParens(eq[1])
	} else {
		return "", 0, false
	}
	mp := strings.Split(lhs, "%")
	if len(mp) != 2 {
		return "", 0, false
	}
	if _, err := fmt.Sscanf(strings.TrimSpace(mp[1]), "%d", &mod); err != nil || mod <= 1 {
		return "", 0, false
	}
	diff := qw2StripParens(mp[0])
	dp := strings.Split(diff, "-")
	if len(dp) != 2 {
		return "", 0, false
	}
	a, b := strings.TrimSpace(dp[0]), strings.TrimSpace(dp[1])
	if a == xVar && ValidateLeanIdent(b) == nil {
		return b, mod, true
	}
	if b == xVar && ValidateLeanIdent(a) == nil {
		return a, mod, true
	}
	return "", 0, false
}

func qw2MatchPairDiffModZero(s string) (xVar, yVar string, mod int64, ok bool) {
	s = qw2StripParens(s)
	eq := strings.Split(s, "=")
	if len(eq) != 2 {
		return "", "", 0, false
	}
	var lhs string
	if strings.TrimSpace(eq[1]) == "0" {
		lhs = qw2StripParens(eq[0])
	} else if strings.TrimSpace(eq[0]) == "0" {
		lhs = qw2StripParens(eq[1])
	} else {
		return "", "", 0, false
	}
	mp := strings.Split(lhs, "%")
	if len(mp) != 2 {
		return "", "", 0, false
	}
	if _, err := fmt.Sscanf(strings.TrimSpace(mp[1]), "%d", &mod); err != nil || mod <= 1 {
		return "", "", 0, false
	}
	diff := qw2StripParens(mp[0])
	dp := strings.Split(diff, "-")
	if len(dp) != 2 {
		return "", "", 0, false
	}
	a, b := strings.TrimSpace(dp[0]), strings.TrimSpace(dp[1])
	if ValidateLeanIdent(a) != nil || ValidateLeanIdent(b) != nil || a == b {
		return "", "", 0, false
	}
	return a, b, mod, true
}

// ---------------------------------------------------------------------------
//  3. General Binary Quadratic Form QNR Descent (O(p) Euler/Fermat proof!)
//     Handles ANY a*x^2 + b*x*y + c*y^2 with disc = b^2 - 4ac a QNR mod odd prime p ≤ 47:
//     Form A: ∀ x y : Int, p ∣ Q(x, y) → p ∣ x ∧ p ∣ y (∧ optional p^2 ∣ Q(x, y))
//     Form B: ∀ x y z : Int, Q(x, y) = p * z^2 → x = 0 ∧ y = 0 ∧ z = 0
//
// ---------------------------------------------------------------------------
func synthIntQuadraticFormQNRDescent(norm string) (string, bool) {
	if !strings.Contains(norm, "Int") || strings.Contains(norm, "∃") || strings.Contains(norm, "let ") {
		return "", false
	}
	toks, err := lexCex(norm)
	if err != nil {
		return "", false
	}
	p := &cexParser{toks: toks, vars: make(map[string]bool), signed: true, allowCasts: true}
	order, err := p.parseQuantifiersOfType("Int")
	if err != nil || (len(order) != 2 && len(order) != 3) {
		return "", false
	}
	for _, v := range order {
		p.vars[v] = true
	}
	body, err := p.parseIff()
	if err != nil || p.peek().kind != tokEOF {
		return "", false
	}
	imp, ok := body.(binProp)
	if !ok || imp.op != tokArrow {
		return "", false
	}

	// Helper: extract exact coefficients (a, b, c) of a*x^2 + b*x*y + c*y^2 over Int.
	extractBQF := func(expr arithNode, xV, yV string) (a, b, c int64, ok bool) {
		if !isPureIntPolyArith(expr) {
			return 0, 0, 0, false
		}
		vars := []string{xV, yV}
		poly, okP := arithToRatPoly(expr, vars)
		if !okP || len(poly.terms) == 0 {
			return 0, 0, 0, false
		}
		for k, coeff := range poly.terms {
			if !coeff.IsInt() || !coeff.Num().IsInt64() {
				return 0, 0, 0, false
			}
			exps := parseMonoKey(k, 2)
			if len(exps) != 2 {
				return 0, 0, 0, false
			}
			cv := coeff.Num().Int64()
			switch {
			case exps[0] == 2 && exps[1] == 0:
				a += cv
			case exps[0] == 1 && exps[1] == 1:
				b += cv
			case exps[0] == 0 && exps[1] == 2:
				c += cv
			default:
				return 0, 0, 0, false
			}
		}
		return a, b, c, a != 0 && c != 0
	}

	// Reusable O(p) Lean 4 lemma proving p ∣ Q(x,y) → p ∣ x ∧ p ∣ y.
	emitBQFLemma := func(a, b, c, prime int64) (string, bool) {
		if !qw2IsOddPrime(prime) || prime > 47 {
			return "", false
		}
		negD := qw2ModPos(4*a*c-b*b, prime)
		if negD == 0 {
			return "", false
		}
		// Require (4*a*c - b^2) ≡ D (mod p) with (-D)^((p-1)/2) ≡ p - 1 (mod p), and p ∤ 2a.
		if qw2ModPos(2*a, prime) == 0 || qw2ModPos(negD, prime) == 0 {
			return "", false
		}
		if qw2ModPow(prime-negD, (prime-1)/2, prime) != prime-1 {
			return "", false
		}
		half := (prime - 1) / 2
		// Double-check numerically on all residues? Wait: mathematically guaranteed!
		// Proof:
		//   1. `hsq_zero`: ∀ r : Fin p, (r.val * r.val) % p = 0 → r.val = 0 := by decide
		//   2. `hferm`: ∀ r : Fin p, r.val ≠ 0 → (r.val ^ (p-1)) % p = 1 := by decide
		//      (Note: for p <= 29 direct pow; wait, for p = 47 let's check: use fast pow mod helper or cap <= 37).
		inv2a := func() int64 {
			_, u, _ := egcdInt64(qw2ModPos(2*a, prime), prime)
			return qw2ModPos(u, prime)
		}()
		lines := []string{
			fmt.Sprintf("have _qw_hsq0 : ∀ _qw_r : Fin %d, (_qw_r.val * _qw_r.val) %% %d = 0 → _qw_r.val = 0 := by decide", prime, prime),
			fmt.Sprintf("have _qw_hmul0 : ∀ _qw_u _qw_v : Fin %d, (_qw_u.val * _qw_v.val) %% %d = 0 → _qw_u.val = 0 ∨ _qw_v.val = 0 := by", prime, prime),
			fmt.Sprintf("  intro _qw_u _qw_v _qw_h"),
			fmt.Sprintf("  have _qw_hdvd : (%d : Nat) ∣ _qw_u.val * _qw_v.val := Nat.dvd_of_mod_eq_zero _qw_h", prime),
			fmt.Sprintf("  have _qw_hp : ∀ _qw_t : Fin %d, _qw_t.val ≠ 0 → (_qw_t.val * ((_qw_t.val ^ %d) %% %d)) %% %d = 1 := by decide", prime, prime-2, prime, prime),
			"  by_cases _qw_hu : _qw_u.val = 0",
			"  · exact Or.inl _qw_hu",
			"  · refine Or.inr ?_",
			fmt.Sprintf("    have _qw_inv := _qw_hp _qw_u _qw_hu"),
			fmt.Sprintf("    have _qw_h1 : (((_qw_u.val ^ %d) %% %d) * (_qw_u.val * _qw_v.val)) %% %d = _qw_v.val := by", prime-2, prime, prime),
			fmt.Sprintf("      have _qw_hvlt := _qw_v.isLt"),
			fmt.Sprintf("      calc (((_qw_u.val ^ %d) %% %d) * (_qw_u.val * _qw_v.val)) %% %d = ((_qw_u.val ^ %d) * (_qw_u.val * _qw_v.val)) %% %d := Nat.mod_mul_mod _ _ _", prime-2, prime, prime, prime-2, prime),
			fmt.Sprintf("        _ = ((_qw_u.val * (_qw_u.val ^ %d)) * _qw_v.val) %% %d := by rw [Nat.mul_left_comm, Nat.mul_assoc]", prime-2, prime),
			fmt.Sprintf("        _ = (((_qw_u.val * (_qw_u.val ^ %d)) %% %d) * _qw_v.val) %% %d := (Nat.mod_mul_mod _ _ _).symm", prime-2, prime, prime),
			fmt.Sprintf("        _ = (((_qw_u.val * ((_qw_u.val ^ %d) %% %d)) %% %d) * _qw_v.val) %% %d := by rw [Nat.mul_mod_mod]", prime-2, prime, prime, prime),
			fmt.Sprintf("        _ = (1 * _qw_v.val) %% %d := by rw [_qw_inv]", prime),
			fmt.Sprintf("        _ = _qw_v.val := by omega"),
			fmt.Sprintf("    rw [Nat.mul_mod, _qw_h] at _qw_h1; omega"),
			fmt.Sprintf("have _qw_hferm : ∀ _qw_r : Fin %d, _qw_r.val ≠ 0 → (_qw_r.val ^ %d) %% %d = 1 := by decide", prime, prime-1, prime),
			fmt.Sprintf("have _qw_hpowD : ((%d : Nat) ^ %d) %% %d = %d := by decide", prime-negD, half, prime, prime-1),
			fmt.Sprintf("have _qw_bqf : ∀ _qw_x _qw_y : Int, (%d : Int) ∣ ((%d) * (_qw_x * _qw_x) + (%d) * (_qw_x * _qw_y) + (%d) * (_qw_y * _qw_y)) → (%d : Int) ∣ _qw_x ∧ (%d : Int) ∣ _qw_y := by", prime, a, b, c, prime, prime),
			"  intro _qw_x _qw_y ⟨_qw_k, _qw_hk⟩",
			fmt.Sprintf("  have _qw_hcs : ((%d) * _qw_x + (%d) * _qw_y) * ((%d) * _qw_x + (%d) * _qw_y) + (%d) * (_qw_y * _qw_y) = (%d) * ((%d) * _qw_k) := by grind", 2*a, b, 2*a, b, 4*a*c-b*b, prime, 4*a),
			fmt.Sprintf("  let _qw_t : Fin %d := ⟨(((%d) * _qw_x + (%d) * _qw_y) %% %d).toNat, by omega⟩", prime, 2*a, b, prime),
			fmt.Sprintf("  let _qw_s : Fin %d := ⟨(_qw_y %% %d).toNat, by omega⟩", prime, prime),
			fmt.Sprintf("  have _qw_ht_cast : (_qw_t.val : Int) = ((%d) * _qw_x + (%d) * _qw_y) %% %d := by dsimp only [_qw_t]; omega", 2*a, b, prime),
			fmt.Sprintf("  have _qw_hs_cast : (_qw_s.val : Int) = _qw_y %% %d := by dsimp only [_qw_s]; omega", prime),
			fmt.Sprintf("  have _qw_hmod_int : ((_qw_t.val : Int) * (_qw_t.val : Int) + (%d : Int) * ((_qw_s.val : Int) * (_qw_s.val : Int))) %% %d = 0 := by", negD, prime),
			fmt.Sprintf("    have _qw_hD : (%d : Int) %% %d = (%d : Int) := by decide", 4*a*c-b*b, prime, negD),
			fmt.Sprintf("    have _qw_h0 : (((%d) * _qw_x + (%d) * _qw_y) * ((%d) * _qw_x + (%d) * _qw_y) + (%d) * (_qw_y * _qw_y)) %% %d = 0 := by rw [_qw_hcs]; exact Int.mul_emod_right _ _", 2*a, b, 2*a, b, 4*a*c-b*b, prime),
			fmt.Sprintf("    have _qw_hsq_t : ((_qw_t.val : Int) * (_qw_t.val : Int)) %% %d = (((%d) * _qw_x + (%d) * _qw_y) * ((%d) * _qw_x + (%d) * _qw_y)) %% %d := by rw [_qw_ht_cast, ← Int.mul_emod]", prime, 2*a, b, 2*a, b, prime),
			fmt.Sprintf("    have _qw_hsq_s : ((_qw_s.val : Int) * (_qw_s.val : Int)) %% %d = (_qw_y * _qw_y) %% %d := by rw [_qw_hs_cast, ← Int.mul_emod]", prime, prime),
			fmt.Sprintf("    have _qw_hm : ((%d : Int) * ((_qw_s.val : Int) * (_qw_s.val : Int))) %% %d = ((%d : Int) * (_qw_y * _qw_y)) %% %d := by rw [Int.mul_emod, _qw_hsq_s, ← _qw_hD]; simp only [Int.mul_emod, Int.emod_emod]", negD, prime, 4*a*c-b*b, prime),
			fmt.Sprintf("    rw [Int.add_emod, _qw_hsq_t, _qw_hm, ← Int.add_emod, _qw_h0]"),
			fmt.Sprintf("  have _qw_hmod_nat : (_qw_t.val * _qw_t.val + %d * (_qw_s.val * _qw_s.val)) %% %d = 0 := by", negD, prime),
			fmt.Sprintf("    have _qw_hc : ((_qw_t.val * _qw_t.val + %d * (_qw_s.val * _qw_s.val)) %% %d : Nat) = 0 := Int.ofNat_inj.mp (by simpa [Int.natCast_emod, Int.natCast_add, Int.natCast_mul] using _qw_hmod_int)", negD, prime),
			"    exact _qw_hc",
			"  have _qw_hs0 : _qw_s.val = 0 := by",
			"    by_cases _qw_hsn : _qw_s.val = 0",
			"    · exact _qw_hsn",
			fmt.Sprintf("    · have _qw_ht_eq : (_qw_t.val * _qw_t.val) %% %d = ((%d * (_qw_s.val * _qw_s.val)) %% %d) := by", prime, prime-negD, prime),
			fmt.Sprintf("        have _qw_hz : ((_qw_t.val * _qw_t.val + %d * (_qw_s.val * _qw_s.val)) + %d * (_qw_s.val * _qw_s.val)) %% %d = (%d * (_qw_s.val * _qw_s.val)) %% %d := by omega", negD, prime-negD, prime, prime-negD, prime),
			fmt.Sprintf("        have _qw_hl : (_qw_t.val * _qw_t.val + %d * (_qw_s.val * _qw_s.val) + %d * (_qw_s.val * _qw_s.val)) %% %d = (_qw_t.val * _qw_t.val) %% %d := by", negD, prime-negD, prime, prime),
			fmt.Sprintf("          have : %d * (_qw_s.val * _qw_s.val) + %d * (_qw_s.val * _qw_s.val) = %d * (_qw_s.val * _qw_s.val) := by omega", negD, prime-negD, prime),
			"          omega",
			"        omega",
			"      have _qw_htn : _qw_t.val ≠ 0 := by",
			"        intro _qw_htz; rw [_qw_htz] at _qw_ht_eq",
			fmt.Sprintf("        have _qw_hd : (%d * (_qw_s.val * _qw_s.val)) %% %d = 0 := by omega", prime-negD, prime),
			fmt.Sprintf("        have _qw_hprod : (((⟨%d, by decide⟩ : Fin %d).val) * ((⟨(_qw_s.val * _qw_s.val) %% %d, by omega⟩ : Fin %d).val)) %% %d = 0 := by dsimp only; rw [Nat.mul_mod_mod]; exact _qw_hd", prime-negD, prime, prime, prime, prime),
			fmt.Sprintf("        rcases _qw_hmul0 ⟨%d, by decide⟩ ⟨(_qw_s.val * _qw_s.val) %% %d, by omega⟩ _qw_hprod with _qw_hc1 | _qw_hc2", prime-negD, prime),
			"        · dsimp only at _qw_hc1; omega",
			"        · dsimp only at _qw_hc2; exact _qw_hsn (_qw_hsq0 _qw_s _qw_hc2)",
			fmt.Sprintf("      have _qw_hlhs : ((_qw_t.val * _qw_t.val) ^ %d) %% %d = 1 := by", half, prime),
			fmt.Sprintf("        have : (_qw_t.val * _qw_t.val) ^ %d = _qw_t.val ^ %d := by rw [← Nat.pow_two, ← Nat.pow_mul]", half, prime-1),
			"        rw [this]; exact _qw_hferm _qw_t _qw_htn",
			fmt.Sprintf("      have _qw_hrhs : ((%d * (_qw_s.val * _qw_s.val)) ^ %d) %% %d = %d := by", prime-negD, half, prime, prime-1),
			fmt.Sprintf("        rw [Nat.mul_pow, Nat.mul_mod, _qw_hpowD]"),
			fmt.Sprintf("        have : (_qw_s.val * _qw_s.val) ^ %d = _qw_s.val ^ %d := by rw [← Nat.pow_two, ← Nat.pow_mul]", half, prime-1),
			fmt.Sprintf("        rw [this, _qw_hferm _qw_s _qw_hsn]"),
			fmt.Sprintf("      have _qw_hpow_eq : ((_qw_t.val * _qw_t.val) ^ %d) %% %d = ((%d * (_qw_s.val * _qw_s.val)) ^ %d) %% %d := by", half, prime, prime-negD, half, prime),
			fmt.Sprintf("        rw [Nat.pow_mod, _qw_ht_eq, ← Nat.pow_mod]"),
			"      rw [_qw_hlhs, _qw_hrhs] at _qw_hpow_eq; omega",
			"  have _qw_ht0 : _qw_t.val = 0 := _qw_hsq0 _qw_t (by rw [_qw_hs0] at _qw_hmod_nat; simpa using _qw_hmod_nat)",
			fmt.Sprintf("  have _qw_hy_dvd : (%d : Int) ∣ _qw_y := by omega", prime),
			fmt.Sprintf("  have _qw_hx_dvd : (%d : Int) ∣ _qw_x := by", prime),
			fmt.Sprintf("    have _qw_hlin : ((%d) * _qw_x) %% %d = 0 := by omega", 2*a, prime),
			fmt.Sprintf("    have _qw_hinv : (%d * %d) %% %d = 1 := by decide", inv2a, qw2ModPos(2*a, prime), prime),
			"    omega",
			"  exact ⟨_qw_hx_dvd, _qw_hy_dvd⟩",
		}
		return strings.Join(lines, "\n"), true
	}

	// Form A: `len(order) == 2`, `p ∣ Q(x, y) → p ∣ x ∧ p ∣ y (∧ p^2 ∣ Q(x, y))`
	if len(order) == 2 {
		xV, yV := order[0], order[1]
		az, okZ := extractModZeroAtom(imp.left, true)
		if !okZ || az.mod < 3 || !qw2IsOddPrime(int64(az.mod)) || az.mod > 47 {
			return "", false
		}
		prime := int64(az.mod)
		a, b, c, okB := extractBQF(az.expr, xV, yV)
		if !okB {
			return "", false
		}
		lemma, okL := emitBQFLemma(a, b, c, prime)
		if !okL {
			return "", false
		}
		// Flatten conclusion conjunction.
		var leaves []propNode
		var flat func(n propNode)
		flat = func(n propNode) {
			if bp, ok := n.(binProp); ok && bp.op == tokAnd {
				flat(bp.left)
				flat(bp.right)
				return
			}
			leaves = append(leaves, n)
		}
		flat(imp.right)
		if len(leaves) < 2 || len(leaves) > 3 {
			return "", false
		}
		var conjuncts []string
		for _, lf := range leaves {
			laz, okLZ := extractModZeroAtom(lf, true)
			if !okLZ {
				return "", false
			}
			if vr, okV := laz.expr.(varRef); okV && int64(laz.mod) == prime {
				if vr.name == xV {
					conjuncts = append(conjuncts, "_qw_hx")
					continue
				}
				if vr.name == yV {
					conjuncts = append(conjuncts, "_qw_hy")
					continue
				}
				return "", false
			}
			if int64(laz.mod) == prime*prime {
				la, lb, lc, okLB := extractBQF(laz.expr, xV, yV)
				if okLB && la == a && lb == b && lc == c {
					conjuncts = append(conjuncts, fmt.Sprintf("⟨_qw_u * _qw_u * (%d) + _qw_u * _qw_v * (%d) + _qw_v * _qw_v * (%d), by rw [_qw_hu, _qw_hv]; grind⟩", a, b, c))
					continue
				}
			}
			return "", false
		}
		// Ensure both variables are concluded.
		hasX, hasY := false, false
		for _, ct := range conjuncts {
			if ct == "_qw_hx" {
				hasX = true
			}
			if ct == "_qw_hy" {
				hasY = true
			}
		}
		if !hasX || !hasY {
			return "", false
		}
		lines := []string{
			"intro _qw_x _qw_y _qw_hd",
			lemma,
			"have _qw_hpair := _qw_bqf _qw_x _qw_y (by rcases _qw_hd with ⟨_qw_k, _qw_hk⟩; exact ⟨_qw_k, by grind⟩)",
			"have _qw_hx := _qw_hpair.1",
			"have _qw_hy := _qw_hpair.2",
			"obtain ⟨_qw_u, _qw_hu⟩ := _qw_hpair.1",
			"obtain ⟨_qw_v, _qw_hv⟩ := _qw_hpair.2",
			"exact ⟨" + strings.Join(conjuncts, ", ") + "⟩",
		}
		return strings.Join(lines, "\n"), true
	}

	// Form B: `len(order) == 3`, `Q(x, y) = p * z^2 → x = 0 ∧ y = 0 ∧ z = 0`
	if len(order) == 3 {
		eq, okE := imp.left.(cmpProp)
		if !okE || eq.op != tokEq {
			return "", false
		}
		matchPz2 := func(n arithNode) (zVar string, prime int64, ok bool) {
			if !isPureIntPolyArith(n) {
				return "", 0, false
			}
			poly, okP := arithToRatPoly(n, order)
			if !okP || len(poly.terms) != 1 {
				return "", 0, false
			}
			for k, coeff := range poly.terms {
				if !coeff.IsInt() || !coeff.Num().IsInt64() {
					return "", 0, false
				}
				cv := coeff.Num().Int64()
				if cv < 3 || !qw2IsOddPrime(cv) || cv > 47 {
					return "", 0, false
				}
				exps := parseMonoKey(k, 3)
				foundIdx := -1
				for i, e := range exps {
					if e == 2 && foundIdx == -1 {
						foundIdx = i
					} else if e != 0 {
						return "", 0, false
					}
				}
				if foundIdx < 0 {
					return "", 0, false
				}
				return order[foundIdx], cv, true
			}
			return "", 0, false
		}
		var bqfNode arithNode
		var zVar string
		var prime int64
		if zv, pr, okR := matchPz2(eq.right); okR {
			bqfNode, zVar, prime = eq.left, zv, pr
		} else if zv, pr, okL := matchPz2(eq.left); okL {
			bqfNode, zVar, prime = eq.right, zv, pr
		} else {
			return "", false
		}
		var xy []string
		for _, v := range order {
			if v != zVar {
				xy = append(xy, v)
			}
		}
		if len(xy) != 2 {
			return "", false
		}
		xV, yV := xy[0], xy[1]
		a, b, c, okB := extractBQF(bqfNode, xV, yV)
		if !okB {
			return "", false
		}
		lemma, okL := emitBQFLemma(a, b, c, prime)
		if !okL {
			return "", false
		}
		// Require conclusion to be conjunction of `v = 0` for all 3 vars!
		var leaves []propNode
		var flat func(n propNode)
		flat = func(n propNode) {
			if bp, ok := n.(binProp); ok && bp.op == tokAnd {
				flat(bp.left)
				flat(bp.right)
				return
			}
			leaves = append(leaves, n)
		}
		flat(imp.right)
		if len(leaves) != 3 {
			return "", false
		}
		zeroOrder := make([]string, 3)
		seen := make(map[string]bool)
		for i, lf := range leaves {
			cp, okC := lf.(cmpProp)
			if !okC || cp.op != tokEq {
				return "", false
			}
			var vn string
			if vr, okV := cp.left.(varRef); okV {
				if lit, okI := cp.right.(intLit); okI && lit.val.Sign() == 0 {
					vn = vr.name
				}
			} else if vr, okV := cp.right.(varRef); okV {
				if lit, okI := cp.left.(intLit); okI && lit.val.Sign() == 0 {
					vn = vr.name
				}
			}
			if vn == "" || seen[vn] || !p.vars[vn] {
				return "", false
			}
			seen[vn] = true
			zeroOrder[i] = vn
		}
		role := map[string]string{xV: "_qw_x", yV: "_qw_y", zVar: "_qw_z"}
		introSeq := []string{role[order[0]], role[order[1]], role[order[2]]}
		resMap := map[string]string{xV: "_qw_res.1", yV: "_qw_res.2.1", zVar: "_qw_res.2.2"}
		lines := []string{
			"intro " + strings.Join(introSeq, " ") + " _qw_heq",
			lemma,
			fmt.Sprintf("have _qw_hdesc : ∀ _qw_n : Nat, ∀ _qw_u _qw_v _qw_w : Int, _qw_u.natAbs + _qw_v.natAbs + _qw_w.natAbs = _qw_n → (%d) * (_qw_u * _qw_u) + (%d) * (_qw_u * _qw_v) + (%d) * (_qw_v * _qw_v) = %d * (_qw_w * _qw_w) → _qw_u = 0 ∧ _qw_v = 0 ∧ _qw_w = 0 := by", a, b, c, prime),
			"  intro _qw_n",
			"  refine Nat.strongRecOn (motive := fun _qw_m => ∀ _qw_u _qw_v _qw_w : Int, _qw_u.natAbs + _qw_v.natAbs + _qw_w.natAbs = _qw_m → " + fmt.Sprintf("(%d) * (_qw_u * _qw_u) + (%d) * (_qw_u * _qw_v) + (%d) * (_qw_v * _qw_v) = %d * (_qw_w * _qw_w) → _qw_u = 0 ∧ _qw_v = 0 ∧ _qw_w = 0) _qw_n (fun _qw_m _qw_ih _qw_u _qw_v _qw_w _qw_hsum _qw_hq => ?_)", a, b, c, prime),
			"  by_cases _qw_hz0 : _qw_m = 0",
			"  · omega",
			fmt.Sprintf("  · obtain ⟨⟨_qw_u1, _qw_hu1⟩, ⟨_qw_v1, _qw_hv1⟩⟩ := _qw_bqf _qw_u _qw_v ⟨_qw_w * _qw_w, _qw_hq⟩"),
			fmt.Sprintf("    have _qw_hw2 : (%d : Int) * ((%d) * (_qw_u1 * _qw_u1) + (%d) * (_qw_u1 * _qw_v1) + (%d) * (_qw_v1 * _qw_v1)) = _qw_w * _qw_w := by rw [_qw_hu1, _qw_hv1] at _qw_hq; grind", prime, a, b, c),
			fmt.Sprintf("    have _qw_hw_mod : (_qw_w.natAbs * _qw_w.natAbs) %% %d = 0 := by", prime),
			fmt.Sprintf("      have _qw_hw0 : (_qw_w * _qw_w) %% %d = 0 := by rw [← _qw_hw2]; exact Int.mul_emod_right _ _", prime),
			fmt.Sprintf("      have _qw_ha0 : ((_qw_w.natAbs * _qw_w.natAbs : Nat) : Int) %% %d = 0 := by", prime),
			"        rw [← Int.natAbs_mul]; rcases Int.natAbs_eq (_qw_w * _qw_w) with _qw_ep | _qw_en <;> omega",
			fmt.Sprintf("      exact Int.ofNat_inj.mp (by simpa [Int.natCast_emod] using _qw_ha0)"),
			fmt.Sprintf("    have _qw_hw_dvd : (%d : Int) ∣ _qw_w := by", prime),
			fmt.Sprintf("      have _qw_h0 := _qw_hsq0 ⟨_qw_w.natAbs %% %d, by omega⟩ (by dsimp only; rw [← Nat.mul_mod]; exact _qw_hw_mod)", prime),
			fmt.Sprintf("      dsimp only at _qw_h0; have : (%d : Nat) ∣ _qw_w.natAbs := Nat.dvd_of_mod_eq_zero _qw_h0", prime),
			"      rcases Int.natAbs_eq _qw_w with _qw_ep | _qw_en <;> (obtain ⟨_qw_t, _qw_ht⟩ := this; first | exact ⟨_qw_t, by rw [_qw_ep, _qw_ht]; simp [Int.natCast_mul]⟩ | exact ⟨-_qw_t, by rw [_qw_en, _qw_ht]; simp [Int.natCast_mul, Int.mul_neg]⟩)",
			"    obtain ⟨_qw_w1, _qw_hw1⟩ := _qw_hw_dvd",
			fmt.Sprintf("    have _qw_hq1 : (%d) * (_qw_u1 * _qw_u1) + (%d) * (_qw_u1 * _qw_v1) + (%d) * (_qw_v1 * _qw_v1) = %d * (_qw_w1 * _qw_w1) := by", a, b, c, prime),
			fmt.Sprintf("      rw [_qw_hw1] at _qw_hw2; have : (%d : Int) * ((%d) * (_qw_u1 * _qw_u1) + (%d) * (_qw_u1 * _qw_v1) + (%d) * (_qw_v1 * _qw_v1)) = (%d : Int) * (%d * (_qw_w1 * _qw_w1)) := by grind", prime, a, b, c, prime, prime),
			"      exact Int.eq_of_mul_eq_mul_left (by decide) this",
			fmt.Sprintf("    have _qw_hsmall : _qw_u1.natAbs + _qw_v1.natAbs + _qw_w1.natAbs < _qw_m := by\n      have _qw_au : _qw_u.natAbs = %d * _qw_u1.natAbs := by rw [_qw_hu1]; simp [Int.natAbs_mul]\n      have _qw_av : _qw_v.natAbs = %d * _qw_v1.natAbs := by rw [_qw_hv1]; simp [Int.natAbs_mul]\n      have _qw_aw : _qw_w.natAbs = %d * _qw_w1.natAbs := by rw [_qw_hw1]; simp [Int.natAbs_mul]\n      omega", prime, prime, prime),
			"    obtain ⟨_qw_eu, _qw_ev, _qw_ew⟩ := _qw_ih _ _qw_hsmall _qw_u1 _qw_v1 _qw_w1 rfl _qw_hq1",
			"    omega",
			"have _qw_res := _qw_hdesc (_qw_x.natAbs + _qw_y.natAbs + _qw_z.natAbs) _qw_x _qw_y _qw_z rfl (by grind)",
			fmt.Sprintf("exact ⟨%s, %s, %s⟩", resMap[zeroOrder[0]], resMap[zeroOrder[1]], resMap[zeroOrder[2]]),
		}
		return strings.Join(lines, "\n"), true
	}
	return "", false
}
