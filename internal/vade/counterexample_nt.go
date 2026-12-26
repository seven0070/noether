package vade

import (
	"fmt"
	"math/big"
	"strconv"
	"strings"
)

// dvdProp evaluates Lean 4 Nat/Int divisibility (`a ∣ b`): 0 divides only 0; for a ≠ 0, b % a == 0.
type dvdProp struct {
	left, right arithNode
}

func (d dvdProp) eval(env map[string]*big.Int) (bool, error) {
	lv, err := d.left.eval(env)
	if err != nil {
		return false, err
	}
	rv, err := d.right.eval(env)
	if err != nil {
		if lv.Sign() != 0 && err == errCexOverflow {
			if rem, ok := evalArithModFast(d.right, env, new(big.Int).Abs(lv)); ok {
				return rem.Sign() == 0, nil
			}
		}
		return false, err
	}
	if lv.Sign() == 0 {
		return rv.Sign() == 0, nil
	}
	rem := new(big.Int).Rem(rv, lv)
	return rem.Sign() == 0, nil
}

// evalArithModFast evaluates a^e, a^e + c, or a^e - c modulo absMod (> 0) without
// materializing huge intermediate powers. For unsigned Nat subtraction `a^e - c`,
// it only triggers when a^e >= c is guaranteed (base >= 2 and exp >= 10 with small c)
// so saturating Nat subtraction semantics are strictly preserved.
func evalArithModFast(node arithNode, env map[string]*big.Int, absMod *big.Int) (*big.Int, bool) {
	if absMod == nil || absMod.Sign() <= 0 {
		return nil, false
	}
	switch n := node.(type) {
	case binArith:
		if n.op == tokCaret {
			// Flatten nested powers ((b ^ e1) ^ e2) without materializing b ^ e1.
			baseNode := n.left
			totalExp := big.NewInt(1)
			ev, err2 := n.right.eval(env)
			if err2 != nil || ev.Sign() < 0 || ev.BitLen() > 64 {
				return nil, false
			}
			totalExp.Set(ev)
			for {
				inner, isPow := baseNode.(binArith)
				if !isPow || inner.op != tokCaret {
					break
				}
				ie, errI := inner.right.eval(env)
				if errI != nil || ie.Sign() < 0 || ie.BitLen() > 64 {
					return nil, false
				}
				totalExp.Mul(totalExp, ie)
				if totalExp.BitLen() > 64 {
					return nil, false
				}
				baseNode = inner.left
			}
			bv, err1 := baseNode.eval(env)
			if err1 != nil {
				return nil, false
			}
			return modExpEuclidean(bv, totalExp, absMod), true
		}
		if n.op == tokPlus || n.op == tokMinus {
			if pow, ok := n.left.(binArith); ok && pow.op == tokCaret {
				pm, okP := evalArithModFast(pow, env, absMod)
				cv, err3 := n.right.eval(env)
				if !okP || err3 != nil {
					return nil, false
				}
				if n.op == tokMinus && !n.signed {
					bv, err1 := pow.left.eval(env)
					ev, err2 := pow.right.eval(env)
					// Ensure a^e >= c so Nat subtraction does not saturate.
					if err1 != nil || err2 != nil || bv.Cmp(big.NewInt(2)) < 0 || ev.Cmp(big.NewInt(16)) < 0 || cv.Cmp(big.NewInt(65535)) > 0 {
						return nil, false
					}
				}
				cm := euclideanMod(cv, absMod)
				res := new(big.Int)
				if n.op == tokPlus {
					res.Add(pm, cm)
				} else {
					res.Sub(pm, cm)
				}
				return euclideanMod(res, absMod), true
			}
		}
	}
	return nil, false
}

func euclideanMod(val, absMod *big.Int) *big.Int {
	r := new(big.Int).Rem(val, absMod)
	if r.Sign() < 0 {
		r.Add(r, absMod)
	}
	return r
}

func modExpEuclidean(base, exp, absMod *big.Int) *big.Int {
	if absMod.Cmp(big.NewInt(1)) == 0 {
		return big.NewInt(0)
	}
	bMod := euclideanMod(base, absMod)
	return new(big.Int).Exp(bMod, exp, absMod)
}

// primeProp evaluates Noether's pure Lean 4 primality predicate `NoetherPrime e`.
type primeProp struct {
	arg arithNode
}

func (p primeProp) eval(env map[string]*big.Int) (bool, error) {
	v, err := p.arg.eval(env)
	if err != nil {
		return false, err
	}
	return isBigPrime(v), nil
}

func isBigPrime(n *big.Int) bool {
	if n == nil || n.Sign() <= 0 || n.Cmp(big.NewInt(2)) < 0 {
		return false
	}
	return n.ProbablyPrime(20)
}

// smallestProperFactor finds a proper divisor d (1 < d < n) and cofactor q (d * q = n)
// for a composite positive integer n using fast bounded trial division (up to 100,000),
// covering small composites, Euler's 1681 = 41*41, Mersenne M_11 = 2047 = 23*89, and
// Fermat F_5 = 4294967297 = 641*6700417 in microseconds.
func smallestProperFactor(n *big.Int) (d, q *big.Int, ok bool) {
	if n == nil || n.Cmp(big.NewInt(4)) < 0 {
		return nil, nil, false
	}
	two := big.NewInt(2)
	rem := new(big.Int)
	quo := new(big.Int)
	if quo.QuoRem(n, two, rem); rem.Sign() == 0 {
		return two, quo, true
	}
	limit := int64(100000)
	cand := new(big.Int)
	sq := new(big.Int)
	for f := int64(3); f <= limit; f += 2 {
		cand.SetInt64(f)
		sq.Mul(cand, cand)
		if sq.Cmp(n) > 0 {
			return nil, nil, false
		}
		quo.QuoRem(n, cand, rem)
		if rem.Sign() == 0 {
			return new(big.Int).Set(cand), new(big.Int).Set(quo), true
		}
	}
	return nil, nil, false
}

// shrinkNatCounterexample minimizes a found Nat counterexample coordinate-by-coordinate
// (binary search + step-down toward 0, inspired by property-based test shrinking) so
// Lean 4 refutations run faster and report minimal human-readable witnesses.
func shrinkNatCounterexample(body propNode, order []string, cur []uint64) {
	if len(order) == 0 {
		return
	}
	env := make(map[string]*big.Int, len(order))
	for i, name := range order {
		env[name] = new(big.Int).SetUint64(cur[i])
	}
	isFalsifying := func() bool {
		for i, name := range order {
			env[name].SetUint64(cur[i])
		}
		res, err := body.eval(env)
		return err == nil && !res
	}

	// Up to 2 coordinate passes to capture joint reductions.
	for pass := 0; pass < 2; pass++ {
		improved := false
		for i := range cur {
			orig := cur[i]
			if orig == 0 {
				continue
			}
			// Fast check at 0 first.
			cur[i] = 0
			if isFalsifying() {
				improved = true
				continue
			}
			// Binary search for smallest value in [1, orig] that keeps the claim false.
			lo, hi := uint64(1), orig
			for lo < hi {
				mid := lo + (hi-lo)/2
				cur[i] = mid
				if isFalsifying() {
					hi = mid
				} else {
					lo = mid + 1
				}
			}
			cur[i] = hi
			if hi < orig {
				improved = true
			}
		}
		if !improved {
			break
		}
	}
}

func collectPrimeArgs(node propNode, out *[]arithNode) {
	switch n := node.(type) {
	case primeProp:
		*out = append(*out, n.arg)
	case notProp:
		collectPrimeArgs(n.sub, out)
	case binProp:
		collectPrimeArgs(n.left, out)
		collectPrimeArgs(n.right, out)
	}
}

func renderNatArith(node arithNode, assign map[string]uint64) (string, bool) {
	switch n := node.(type) {
	case intLit:
		return n.val.String(), true
	case varRef:
		v, ok := assign[n.name]
		if !ok {
			return "", false
		}
		return strconv.FormatUint(v, 10), true
	case binArith:
		l, okL := renderNatArith(n.left, assign)
		r, okR := renderNatArith(n.right, assign)
		if !okL || !okR {
			return "", false
		}
		var opStr string
		switch n.op {
		case tokPlus:
			opStr = "+"
		case tokMinus:
			opStr = "-"
		case tokStar:
			opStr = "*"
		case tokSlash:
			opStr = "/"
		case tokPercent:
			opStr = "%"
		case tokCaret:
			opStr = "^"
		default:
			return "", false
		}
		return fmt.Sprintf("(%s %s %s)", l, opStr, r), true
	case callArith:
		parts := make([]string, 0, len(n.args)+1)
		parts = append(parts, n.fn)
		for _, a := range n.args {
			s, ok := renderNatArith(a, assign)
			if !ok {
				return "", false
			}
			parts = append(parts, "("+s+")")
		}
		return "(" + strings.Join(parts, " ") + ")", true
	default:
		return "", false
	}
}

const cexNotPrimeHelperLean = `private theorem _noether_cex_not_prime_of_dvd : ∀ n d : Nat, 1 < d → d < n → d ∣ n → ¬ NoetherPrime n := by
  intro n d h1 h2 hd hp
  rcases hp.2 d hd with rfl | rfl <;> omega
`

const cexPrimeFinHelperLean = `private theorem _noether_cex_prime_of_fin : ∀ p : Nat, 2 ≤ p → (∀ d : Fin p, 2 ≤ d.val → p % d.val ≠ 0) → NoetherPrime p := by
  intro p hp hnd
  refine ⟨hp, fun d hd => ?_⟩
  rcases hd with ⟨k, hk⟩
  by_cases hd0 : d = 0
  · subst hd0; simp at hk; omega
  by_cases hd1 : d = 1
  · exact Or.inl hd1
  by_cases hdp : d = p
  · exact Or.inr hdp
  have hle : d ≤ p := by
    cases k with
    | zero => simp at hk; omega
    | succ m =>
      have : d * (m + 1) = d * m + d := Nat.mul_succ d m
      omega
  have hlt : d < p := by omega
  have hmod : p % d = 0 := by rw [hk]; exact Nat.mul_mod_right d k
  have hge2 : 2 ≤ d := by omega
  exact False.elim (hnd ⟨d, hlt⟩ hge2 hmod)
`

// buildPrimeRefutationCandidates generates a standalone pure-Lean-4 refutation proof
// for counterexamples involving the non-decidable `NoetherPrime` predicate by reducing
// each concrete `NoetherPrime <expr>` at the witness to `True` (via bounded `Fin p`) or
// `False` (via explicit proper divisor witness `(d, q)`).
func buildPrimeRefutationCandidates(refName, stmt, app string, cex CounterexampleResult) []string {
	if cex.IsSigned || !strings.Contains(stmt, "NoetherPrime") {
		return nil
	}
	toks, err := lexCex(stmt)
	if err != nil {
		return nil
	}
	p := &cexParser{toks: toks, vars: make(map[string]bool)}
	order, err := p.parseQuantifiers()
	if err != nil {
		return nil
	}
	for _, v := range order {
		p.vars[v] = true
	}
	body, err := p.parseIff()
	if err != nil || p.peek().kind != tokEOF {
		return nil
	}

	var args []arithNode
	collectPrimeArgs(body, &args)
	if len(args) == 0 {
		return nil
	}

	env := make(map[string]*big.Int, len(order))
	for _, v := range order {
		val, ok := cex.Assignments[v]
		if !ok {
			return nil
		}
		env[v] = new(big.Int).SetUint64(val)
	}

	var (
		needNotPrimeHelper bool
		needPrimeFinHelper bool
		haveLines          []string
		simpNames          []string
		seenVal            = make(map[string]bool)
		seenExpr           = make(map[string]bool)
	)

	for i, arg := range args {
		val, evalErr := arg.eval(env)
		if evalErr != nil || val.Sign() < 0 {
			return nil
		}
		valStr := val.String()
		instExpr, ok := renderNatArith(arg, cex.Assignments)
		if !ok {
			return nil
		}
		// Normalize bare integer literals so we don't emit redundant `have hv : 11 = 11`.
		trimmedExpr := strings.TrimPrefix(strings.TrimSuffix(instExpr, ")"), "(")
		if trimmedExpr != valStr && !seenExpr[instExpr] {
			seenExpr[instExpr] = true
			hvName := fmt.Sprintf("hv%d", i)
			haveLines = append(haveLines, fmt.Sprintf("  have %s : %s = %s := by decide", hvName, instExpr, valStr))
			simpNames = append(simpNames, hvName)
		}
		if seenVal[valStr] {
			continue
		}
		seenVal[valStr] = true
		hpName := fmt.Sprintf("hp%d", i)
		if val.Cmp(big.NewInt(2)) < 0 {
			haveLines = append(haveLines, fmt.Sprintf("  have %s : NoetherPrime %s ↔ False := iff_false_intro (fun hp => by have := hp.1; omega)", hpName, valStr))
			simpNames = append(simpNames, hpName)
		} else if isBigPrime(val) {
			if val.Cmp(big.NewInt(2000)) > 0 {
				return nil // Keep Fin p decide fast and predictable.
			}
			needPrimeFinHelper = true
			haveLines = append(haveLines, fmt.Sprintf("  have %s : NoetherPrime %s ↔ True := iff_true_intro (_noether_cex_prime_of_fin %s (by decide) (by decide))", hpName, valStr, valStr))
			simpNames = append(simpNames, hpName)
		} else {
			d, q, foundFactor := smallestProperFactor(val)
			if !foundFactor {
				return nil
			}
			needNotPrimeHelper = true
			haveLines = append(haveLines, fmt.Sprintf("  have %s : NoetherPrime %s ↔ False := iff_false_intro (_noether_cex_not_prime_of_dvd %s %s (by decide) (by decide) ⟨%s, by decide⟩)", hpName, valStr, valStr, d.String(), q.String()))
			simpNames = append(simpNames, hpName)
		}
	}

	if len(simpNames) == 0 {
		return nil
	}

	var sb strings.Builder
	if needNotPrimeHelper {
		sb.WriteString(cexNotPrimeHelperLean)
		sb.WriteByte('\n')
	}
	if needPrimeFinHelper {
		sb.WriteString(cexPrimeFinHelperLean)
		sb.WriteByte('\n')
	}
	var bodySb strings.Builder
	bodySb.WriteString("intro h\n")
	fmt.Fprintf(&bodySb, "have hcex := %s\n", app)
	for _, hl := range haveLines {
		bodySb.WriteString(strings.TrimPrefix(hl, "  "))
		bodySb.WriteByte('\n')
	}
	fmt.Fprintf(&bodySb, "simp only [%s] at hcex <;> exact absurd hcex (by decide)\n", strings.Join(simpNames, ", "))
	sb.WriteString(renderLeanNegatedTheorem(refName, stmt, bodySb.String()))

	return []string{sb.String()}
}

const cexModPowHelperLean = `private def _noether_modpow : Nat → Nat → Nat → Nat → Nat
  | 0, b, e, m => b ^ e % m
  | k + 1, b, e, m =>
    if e = 0 then 1 % m
    else
      let r := _noether_modpow k b (e / 2) m
      if e % 2 = 0 then (r * r) % m
      else (b * ((r * r) % m)) % m

private theorem _noether_modpow_eq (k b e m : Nat) : _noether_modpow k b e m = b ^ e % m := by
  induction k generalizing e with
  | zero => rfl
  | succ k ih =>
    simp only [_noether_modpow]
    split
    · subst_vars; simp
    · rw [ih]
      split
      · have he : e = e / 2 + e / 2 := by omega
        rw [← Nat.mul_mod, ← Nat.pow_add, ← he]
      · have he : e = (e / 2 + e / 2) + 1 := by omega
        rw [← Nat.mul_mod, ← Nat.pow_add, Nat.mul_mod_mod, Nat.mul_comm b, ← Nat.pow_succ, Nat.succ_eq_add_one, ← he]
`

type modPowSite struct {
	base, exp, mod arithNode
}

func collectLargeModPowSites(node propNode, env map[string]*big.Int, out *[]modPowSite) {
	var walkArith func(a arithNode)
	walkArith = func(a arithNode) {
		switch x := a.(type) {
		case binArith:
			if x.op == tokPercent && !x.signed {
				if pow, ok := x.left.(binArith); ok && pow.op == tokCaret && !pow.signed {
					ev, err := pow.right.eval(env)
					if err == nil && ev.Cmp(big.NewInt(200)) > 0 && ev.BitLen() <= 30 {
						*out = append(*out, modPowSite{base: pow.left, exp: pow.right, mod: x.right})
						return
					}
				}
			}
			walkArith(x.left)
			walkArith(x.right)
		case negArith:
			walkArith(x.sub)
		case castToIntArith:
			walkArith(x.sub)
		case castToNatArith:
			walkArith(x.sub)
		case toNatArith:
			walkArith(x.sub)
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
		collectLargeModPowSites(n.sub, env, out)
	case binProp:
		collectLargeModPowSites(n.left, env, out)
		collectLargeModPowSites(n.right, env, out)
	case cmpProp:
		walkArith(n.left)
		walkArith(n.right)
	case dvdProp:
		walkArith(n.left)
		walkArith(n.right)
	}
}

// buildModPowRefutationCandidates emits a fast, warning-free pure-core Lean 4
// refutation using structural binary modular exponentiation whenever a Nat
// counterexample involves `(b ^ e) % m` with exponent e > 200 (above Lean's 256
// kernel exponentiation threshold).
func buildModPowRefutationCandidates(refName, stmt, app string, cex CounterexampleResult) []string {
	if cex.IsSigned || !strings.Contains(stmt, "^") || !strings.Contains(stmt, "%") {
		return nil
	}
	toks, err := lexCex(stmt)
	if err != nil {
		return nil
	}
	p := &cexParser{toks: toks, vars: make(map[string]bool), varTypes: make(map[string]bool)}
	if err := p.parseLeadingLetRecs(); err != nil {
		return nil
	}
	order, err := p.parseQuantifiers()
	if err != nil {
		return nil
	}
	for _, v := range order {
		p.vars[v] = true
		p.varTypes[v] = false
	}
	body, err := p.parseIff()
	if err != nil || p.peek().kind != tokEOF {
		return nil
	}

	env := make(map[string]*big.Int, len(order))
	for _, v := range order {
		val, ok := cex.Assignments[v]
		if !ok {
			return nil
		}
		env[v] = new(big.Int).SetUint64(val)
	}

	var sites []modPowSite
	collectLargeModPowSites(body, env, &sites)
	if len(sites) == 0 {
		return nil
	}

	var bodySb strings.Builder
	bodySb.WriteString("intro h\n")
	fmt.Fprintf(&bodySb, "have hcex := %s\n", app)
	seen := make(map[string]bool)
	var rwNames []string
	for i, s := range sites {
		bv, err1 := s.base.eval(env)
		ev, err2 := s.exp.eval(env)
		mv, err3 := s.mod.eval(env)
		if err1 != nil || err2 != nil || err3 != nil || bv.Sign() < 0 || ev.Sign() < 0 || mv.Sign() < 0 {
			continue
		}
		key := bv.String() + "^" + ev.String() + "%" + mv.String()
		if seen[key] {
			continue
		}
		seen[key] = true
		fuel := ev.BitLen() + 2
		hName := fmt.Sprintf("hmp%d", i)
		fmt.Fprintf(&bodySb, "have %s : %s ^ %s %% %s = _noether_modpow %d %s %s %s := (_noether_modpow_eq %d %s %s %s).symm\n",
			hName, bv.String(), ev.String(), mv.String(), fuel, bv.String(), ev.String(), mv.String(), fuel, bv.String(), ev.String(), mv.String())
		rwNames = append(rwNames, hName)
	}
	if len(rwNames) == 0 {
		return nil
	}
	fmt.Fprintf(&bodySb, "rw [%s] at hcex\n", strings.Join(rwNames, ", "))
	bodySb.WriteString("revert hcex\ndecide\n")

	var sb strings.Builder
	sb.WriteString(cexModPowHelperLean)
	sb.WriteByte('\n')
	sb.WriteString(renderLeanNegatedTheorem(refName, stmt, bodySb.String()))
	return []string{sb.String()}
}

// flattenPowExpr extracts (base, totalExp, nested) for `b ^ e` or `((b ^ e1) ^ e2) ...`.
func flattenPowExpr(node arithNode, env map[string]*big.Int) (base, totalExp *big.Int, nested bool, ok bool) {
	pow, isPow := node.(binArith)
	if !isPow || pow.op != tokCaret || pow.signed {
		return nil, nil, false, false
	}
	ev, err := pow.right.eval(env)
	if err != nil || ev.Sign() < 0 || ev.BitLen() > 30 {
		return nil, nil, false, false
	}
	total := new(big.Int).Set(ev)
	cur := pow.left
	for {
		inner, isIn := cur.(binArith)
		if !isIn || inner.op != tokCaret || inner.signed {
			break
		}
		ie, errI := inner.right.eval(env)
		if errI != nil || ie.Sign() < 0 || ie.BitLen() > 30 {
			return nil, nil, false, false
		}
		total.Mul(total, ie)
		if total.BitLen() > 30 {
			return nil, nil, false, false
		}
		nested = true
		cur = inner.left
	}
	bv, errB := cur.eval(env)
	if errB != nil || bv.Sign() < 0 {
		return nil, nil, false, false
	}
	return bv, total, nested, true
}

// generateKorseltComposites returns odd composite integers m whose prime factors p
// satisfy (p - 1) ∣ E for any extracted exponent E > 1 (general Carmichael/Fermat
// pseudoprime construction, covering 561, 1105, 1729, 2465, 2821, 6601, ...).
func generateKorseltComposites(exponents []*big.Int) []int64 {
	seen := make(map[int64]bool)
	var out []int64
	add := func(m int64) {
		if m < 9 || m%2 == 0 || seen[m] {
			return
		}
		if !isBigPrime(big.NewInt(m)) {
			seen[m] = true
			out = append(out, m)
		}
	}

	for _, eBig := range exponents {
		if eBig == nil || eBig.Cmp(big.NewInt(4)) < 0 || eBig.Cmp(big.NewInt(1_000_000)) > 0 {
			continue
		}
		e := eBig.Int64()
		add(e + 1)
		// Collect odd primes p with (p - 1) ∣ E.
		var primes []int64
		for p := int64(3); p <= 2000 && len(primes) < 24; p += 2 {
			if e%(p-1) == 0 && isBigPrime(big.NewInt(p)) {
				primes = append(primes, p)
			}
		}
		// 2-factor and 3-factor squarefree products (smallest primes first).
		for i := 0; i < len(primes); i++ {
			for j := i + 1; j < len(primes); j++ {
				if primes[i] <= 1_000_000/primes[j] {
					add(primes[i] * primes[j])
				}
			}
		}
		for i := 0; i < len(primes) && i < 12; i++ {
			for j := i + 1; j < len(primes) && j < 14; j++ {
				pij := primes[i] * primes[j]
				if pij > 1_000_000 {
					continue
				}
				for k := j + 1; k < len(primes) && k < 16; k++ {
					if pij <= 1_000_000/primes[k] {
						add(pij * primes[k])
					}
				}
			}
		}
	}

	// Fallback: classic small Carmichael numbers up to 10000 via Korselt's criterion.
	for _, m := range []int64{341, 561, 645, 1105, 1387, 1729, 2047, 2465, 2821, 6601, 8911} {
		add(m)
	}
	return out
}

// huntModularPrimalityTrap disproves false multi-base Fermat/Carmichael primality
// claims of the general form:
//
//	∀ (m : Nat), H1 → ... → Hk → ∀ (d : Nat), d ∣ m → (d = 1 ∨ d = m)
//
// by constructing composite pseudoprime candidates via Korselt's criterion (from the
// exponents appearing in H1..Hk) and emitting a pure-core Lean 4 proof using
// structural binary modular exponentiation (`_noether_modpow_eq` + `Nat.pow_mul`).
func huntModularPrimalityTrap(stmt string) CounterexampleResult {
	toks, err := lexCex(stmt)
	if err != nil {
		return CounterexampleResult{Supported: false}
	}
	p := &cexParser{toks: toks, vars: make(map[string]bool), varTypes: make(map[string]bool)}
	outerVars, err := p.parseQuantifiersOfType("Nat")
	if err != nil || len(outerVars) != 1 {
		return CounterexampleResult{Supported: false}
	}
	mName := outerVars[0]
	p.vars[mName] = true
	p.varTypes[mName] = false

	// Parse outer hypotheses until nested `∀ (d : Nat),`.
	var hyps []propNode
	for p.peek().kind != tokForall {
		save := p.pos
		h, herr := p.parseOr()
		if herr != nil || p.peek().kind != tokArrow {
			p.pos = save
			return CounterexampleResult{Supported: false}
		}
		p.next() // →
		hyps = append(hyps, h)
	}
	if len(hyps) == 0 {
		return CounterexampleResult{Supported: false}
	}

	innerVars, err := p.parseQuantifiersOfType("Nat")
	if err != nil || len(innerVars) != 1 {
		return CounterexampleResult{Supported: false}
	}
	dName := innerVars[0]
	if dName == mName {
		return CounterexampleResult{Supported: false}
	}
	p.vars[dName] = true
	p.varTypes[dName] = false

	dvdH, err := p.parsePrimaryProp()
	if err != nil || p.peek().kind != tokArrow {
		return CounterexampleResult{Supported: false}
	}
	dp, okD := dvdH.(dvdProp)
	if !okD {
		return CounterexampleResult{Supported: false}
	}
	dl, okDL := dp.left.(varRef)
	dr, okDR := dp.right.(varRef)
	if !okDL || !okDR || dl.name != dName || dr.name != mName {
		return CounterexampleResult{Supported: false}
	}
	p.next() // →

	concl, err := p.parseIff()
	if err != nil || p.peek().kind != tokEOF {
		return CounterexampleResult{Supported: false}
	}
	// Verify conclusion is `d = 1 ∨ d = m` (in any order or equality orientation).
	orNode, okOr := concl.(binProp)
	if !okOr || orNode.op != tokOr {
		return CounterexampleResult{Supported: false}
	}
	isDEq1 := func(n propNode) bool {
		c, ok := n.(cmpProp)
		if !ok || c.op != tokEq {
			return false
		}
		l1, ok1 := c.left.(varRef)
		r1, ok2 := c.right.(intLit)
		if ok1 && ok2 && l1.name == dName && r1.val.Cmp(big.NewInt(1)) == 0 {
			return true
		}
		l2, ok3 := c.left.(intLit)
		r2, ok4 := c.right.(varRef)
		return ok3 && ok4 && r2.name == dName && l2.val.Cmp(big.NewInt(1)) == 0
	}
	isDEqM := func(n propNode) bool {
		c, ok := n.(cmpProp)
		if !ok || c.op != tokEq {
			return false
		}
		l1, ok1 := c.left.(varRef)
		r1, ok2 := c.right.(varRef)
		return ok1 && ok2 && ((l1.name == dName && r1.name == mName) || (l1.name == mName && r1.name == dName))
	}
	if !((isDEq1(orNode.left) && isDEqM(orNode.right)) || (isDEqM(orNode.left) && isDEq1(orNode.right))) {
		return CounterexampleResult{Supported: false}
	}

	// Extract all constant exponents E from hypotheses of form `((b ^ e1) ^ e2) % m = 1`.
	var exponents []*big.Int
	emptyEnv := map[string]*big.Int{}
	for _, h := range hyps {
		cmp, ok := h.(cmpProp)
		if !ok || cmp.op != tokEq {
			continue
		}
		for _, side := range []arithNode{cmp.left, cmp.right} {
			modNode, isMod := side.(binArith)
			if !isMod || modNode.op != tokPercent || modNode.signed {
				continue
			}
			if _, exp, _, okP := flattenPowExpr(modNode.left, emptyEnv); okP {
				exponents = append(exponents, exp)
			}
		}
	}

	// Test Korselt/Carmichael composites plus small odd composites.
	candidates := generateKorseltComposites(exponents)
	for m := int64(4); m <= 200; m++ {
		if !isBigPrime(big.NewInt(m)) {
			candidates = append(candidates, m)
		}
	}

	var foundM, foundD *big.Int
	for _, m := range candidates {
		mBig := big.NewInt(m)
		env := map[string]*big.Int{mName: mBig}
		allHold := true
		for _, h := range hyps {
			okH, errH := h.eval(env)
			if errH != nil || !okH {
				allHold = false
				break
			}
		}
		if !allHold {
			continue
		}
		d, _, hasFac := smallestProperFactor(mBig)
		if !hasFac {
			continue
		}
		foundM = mBig
		foundD = d
		break
	}
	if foundM == nil || foundD == nil {
		return CounterexampleResult{Supported: false}
	}

	// Build fast pure-core Lean 4 refutation preserving exact argument order:
	// `h <m> <hp0> <hp1> ... <d> <hdvd>`.
	mEnv := map[string]*big.Int{mName: foundM}
	var hypArgs []string
	for _, h := range hyps {
		proofTerm := "(by decide)"
		if cmp, ok := h.(cmpProp); ok && cmp.op == tokEq {
			var modNode binArith
			var rhsVal *big.Int
			var matched bool
			if mn, isM := cmp.left.(binArith); isM && mn.op == tokPercent && !mn.signed {
				if rv, errR := cmp.right.eval(mEnv); errR == nil {
					modNode, rhsVal, matched = mn, rv, true
				}
			} else if mn, isM := cmp.right.(binArith); isM && mn.op == tokPercent && !mn.signed {
				if lv, errL := cmp.left.eval(mEnv); errL == nil {
					modNode, rhsVal, matched = mn, lv, true
				}
			}
			if matched {
				if bv, exp, nested, okP := flattenPowExpr(modNode.left, mEnv); okP && exp.Cmp(big.NewInt(200)) > 0 {
					fuel := exp.BitLen() + 2
					if nested {
						proofTerm = fmt.Sprintf("(by repeat rw [← Nat.pow_mul]; simp only [Nat.reduceMul]; rw [← _noether_modpow_eq %d %s %s %s]; decide)",
							fuel, bv.String(), exp.String(), foundM.String())
					} else {
						proofTerm = fmt.Sprintf("(by rw [← _noether_modpow_eq %d %s %s %s]; decide)",
							fuel, bv.String(), exp.String(), foundM.String())
					}
					_ = rhsVal
				}
			}
		}
		hypArgs = append(hypArgs, proofTerm)
	}
	q := new(big.Int).Quo(foundM, foundD)
	var bodySb strings.Builder
	bodySb.WriteString("intro h\n")
	fmt.Fprintf(&bodySb, "have hcex := h %s %s %s ⟨%s, by decide⟩\n",
		foundM.String(), strings.Join(hypArgs, " "), foundD.String(), q.String())
	bodySb.WriteString("exact absurd hcex (by decide)\n")

	return CounterexampleResult{
		Supported:      true,
		Found:          true,
		Summary:        fmt.Sprintf("%s=%s, %s=%s", mName, foundM.String(), dName, foundD.String()),
		HelperPreamble: cexModPowHelperLean,
		CustomTactics: []string{
			bodySb.String(),
		},
	}
}
