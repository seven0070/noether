package vade

import (
	"fmt"
	"math/big"
	"strconv"
	"strings"
)

// dvdProp evaluates Lean 4 Nat divisibility (`a ∣ b`): 0 divides only 0; for a > 0, b % a == 0.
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
		return false, err
	}
	if lv.Sign() == 0 {
		return rv.Sign() == 0, nil
	}
	rem := new(big.Int).Rem(rv, lv)
	return rem.Sign() == 0, nil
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
	fmt.Fprintf(&sb, "theorem %s : ¬ (%s) := by\n", refName, stmt)
	sb.WriteString("  intro h\n")
	fmt.Fprintf(&sb, "  have hcex := %s\n", app)
	for _, hl := range haveLines {
		sb.WriteString(hl)
		sb.WriteByte('\n')
	}
	fmt.Fprintf(&sb, "  simp only [%s] at hcex <;> exact absurd hcex (by decide)\n", strings.Join(simpNames, ", "))

	return []string{sb.String()}
}
