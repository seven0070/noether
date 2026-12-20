package num

import (
	"errors"
	"fmt"
	"math"
	"math/big"
)

const (
	// maxCollatzU64 is floor((MaxUint64 - 1) / 3); strictly above this, 3*x+1 overflows uint64.
	maxCollatzU64 uint64 = (math.MaxUint64 - 1) / 3
	maxSieveK            = 20
)

var (
	errCollatzDomain = errors.New("num: collatz requires integer >= 1")
	errSieveK        = errors.New("num: collatz_sieve requires 1 <= k <= 20")
	errRuleInvalid   = errors.New("num: invalid collatz contraction rule")
)

// CollatzSteps returns the exact number of Collatz steps to reach 1 and the maximum peak value.
// Uses a fast uint64 path with checked overflow promotion to *big.Int — zero silent overflow.
func CollatzSteps(n *Int) (steps int, peak *Int, err error) {
	nv := n.bigVal()
	if nv.Sign() <= 0 {
		return 0, nil, fmt.Errorf("%w: got %s", errCollatzDomain, nv.String())
	}
	if nv.IsUint64() {
		s, pU64, overflowed, remBig, peakBig := collatzU64(nv.Uint64())
		if !overflowed {
			return s, NewIntFromUint64(pU64), nil
		}
		sRem, pFinal := collatzBig(remBig, peakBig)
		return s + sRem, NewIntFromBig(pFinal), nil
	}
	cur := new(big.Int).Set(nv)
	pk := new(big.Int).Set(nv)
	s, pFinal := collatzBig(cur, pk)
	return s, NewIntFromBig(pFinal), nil
}

func collatzU64(x uint64) (steps int, peak uint64, overflowed bool, remBig, peakBig *big.Int) {
	peak = x
	for x != 1 {
		if x&1 == 0 {
			x >>= 1
		} else {
			if x > maxCollatzU64 {
				return steps, peak, true, new(big.Int).SetUint64(x), new(big.Int).SetUint64(peak)
			}
			x = 3*x + 1
			if x > peak {
				peak = x
			}
		}
		steps++
	}
	return steps, peak, false, nil, nil
}

func collatzBig(cur, peak *big.Int) (int, *big.Int) {
	steps := 0
	for cur.Cmp(bigOne) != 0 {
		if cur.Bit(0) == 0 {
			cur.Rsh(cur, 1)
		} else {
			cur.Mul(cur, bigThree)
			cur.Add(cur, bigOne)
			if cur.Cmp(peak) > 0 {
				peak.Set(cur)
			}
		}
		steps++
		// Optional drop back down to uint64 once safely small.
		if cur.IsUint64() && cur.Uint64() <= maxCollatzU64 && peak.IsUint64() {
			s2, p2, ov, rb, pb := collatzU64(cur.Uint64())
			if !ov {
				if p2 > peak.Uint64() {
					peak.SetUint64(p2)
				}
				return steps + s2, peak
			}
			cur = rb
			if pb.Cmp(peak) > 0 {
				peak.Set(pb)
			}
			steps += s2
		}
	}
	return steps, peak
}

// CollatzSieve computes exact verified mod-2^k affine contraction rules.
// For n = 2^k*t + r, each returned rule proves that after Steps Collatz iterations
// the trajectory evaluates to A*t + B with A < 2^k and strictly decreases for all n >= 2
// in that residue class (for t >= 0 when r >= 2, and for t >= 1 when r <= 1).
func CollatzSieve(k int) ([]CollatzRule, error) {
	if k < 1 || k > maxSieveK {
		return nil, fmt.Errorf("%w: got %d", errSieveK, k)
	}
	mod := new(big.Int).Lsh(bigOne, uint(k))
	total := uint64(1) << uint(k)
	rules := make([]CollatzRule, 0)

	a := new(big.Int)
	b := new(big.Int)
	for r := uint64(0); r < total; r++ {
		rBig := new(big.Int).SetUint64(r)
		a.Set(mod)
		b.Set(rBig)
		steps := 0
		for a.Bit(0) == 0 {
			if b.Bit(0) == 0 {
				a.Rsh(a, 1)
				b.Rsh(b, 1)
			} else {
				a.Mul(a, bigThree)
				b.Mul(b, bigThree)
				b.Add(b, bigOne)
			}
			steps++
			if isContraction(a, b, mod, rBig) {
				rules = append(rules, CollatzRule{
					K:       k,
					Residue: NewIntFromUint64(r),
					Steps:   steps,
					A:       NewIntFromBig(a),
					B:       NewIntFromBig(b),
				})
				break
			}
		}
	}
	return rules, nil
}

// isContraction checks that A*t + B < 2^k*t + r holds for all valid t (corresponding to n >= 2).
func isContraction(a, b, mod, r *big.Int) bool {
	if a.Cmp(mod) >= 0 {
		return false
	}
	// If r >= 2, t = 0 is in domain (n = r >= 2), so we need B < r.
	if r.Cmp(bigTwo) >= 0 {
		return b.Cmp(r) < 0
	}
	// If r is 0 or 1, n >= 2 requires t >= 1, so we need A*1 + B < mod*1 + r.
	lhs := new(big.Int).Add(a, b)
	rhs := new(big.Int).Add(mod, r)
	return lhs.Cmp(rhs) < 0
}

// VerifyCollatzRule independently verifies that rule is a sound mod-2^k affine contraction rule.
func VerifyCollatzRule(rule CollatzRule) error {
	if rule.K < 1 || rule.K > maxSieveK {
		return fmt.Errorf("%w: k=%d out of range", errRuleInvalid, rule.K)
	}
	if rule.Steps < 1 {
		return fmt.Errorf("%w: steps=%d must be >= 1", errRuleInvalid, rule.Steps)
	}
	mod := new(big.Int).Lsh(bigOne, uint(rule.K))
	r := rule.Residue.bigVal()
	if r.Sign() < 0 || r.Cmp(mod) >= 0 {
		return fmt.Errorf("%w: residue %s out of [0, 2^%d)", errRuleInvalid, r.String(), rule.K)
	}
	a := new(big.Int).Set(mod)
	b := new(big.Int).Set(r)
	for s := 0; s < rule.Steps; s++ {
		if a.Bit(0) != 0 {
			return fmt.Errorf("%w: parity becomes ambiguous before step %d", errRuleInvalid, s+1)
		}
		if b.Bit(0) == 0 {
			a.Rsh(a, 1)
			b.Rsh(b, 1)
		} else {
			a.Mul(a, bigThree)
			b.Mul(b, bigThree)
			b.Add(b, bigOne)
		}
	}
	if a.Cmp(rule.A.bigVal()) != 0 || b.Cmp(rule.B.bigVal()) != 0 {
		return fmt.Errorf("%w: simulated (%s*t+%s) != claimed (%s*t+%s)", errRuleInvalid,
			a.String(), b.String(), rule.A.String(), rule.B.String())
	}
	if !isContraction(a, b, mod, r) {
		return fmt.Errorf("%w: rule (%s*t+%s) does not strictly contract mod 2^%d + %s",
			errRuleInvalid, a.String(), b.String(), rule.K, r.String())
	}
	return nil
}

// CollatzRange exhaustively verifies the Collatz stopping time and peak for all n in [lo, hi].
// Uses a fast uint64 path with checked overflow fallback to *big.Int.
func CollatzRange(lo, hi *Int) (*CollatzResult, error) {
	lv, hv := lo.bigVal(), hi.bigVal()
	if lv.Sign() <= 0 || hv.Sign() <= 0 {
		return nil, errCollatzDomain
	}
	if lv.Cmp(hv) > 0 {
		return nil, fmt.Errorf("num: collatz_range requires lo <= hi (got %s > %s)", lv.String(), hv.String())
	}

	res := &CollatzResult{
		Lo:       NewIntFromBig(lv),
		Hi:       NewIntFromBig(hv),
		MaxSteps: -1,
		MaxStepN: NewIntFromBig(lv),
		MaxPeak:  NewInt(0),
		MaxPeakN: NewIntFromBig(lv),
	}

	if hv.IsUint64() {
		loU := lv.Uint64()
		hiU := hv.Uint64()
		var maxPeakU uint64
		maxPeakBig := new(big.Int)
		useBigPeak := false
		for n := loU; ; n++ {
			s, pU, ov, rb, pb := collatzU64(n)
			var pBig *big.Int
			if ov {
				sRem, pFinal := collatzBig(rb, pb)
				s += sRem
				pBig = pFinal
			}
			if s > res.MaxSteps {
				res.MaxSteps = s
				res.MaxStepN = NewIntFromUint64(n)
			}
			if ov {
				if !useBigPeak {
					useBigPeak = true
					maxPeakBig.SetUint64(maxPeakU)
				}
				if pBig.Cmp(maxPeakBig) > 0 {
					maxPeakBig.Set(pBig)
					res.MaxPeakN = NewIntFromUint64(n)
				}
			} else if useBigPeak {
				if new(big.Int).SetUint64(pU).Cmp(maxPeakBig) > 0 {
					maxPeakBig.SetUint64(pU)
					res.MaxPeakN = NewIntFromUint64(n)
				}
			} else if pU > maxPeakU {
				maxPeakU = pU
				res.MaxPeakN = NewIntFromUint64(n)
			}
			if n == hiU {
				break
			}
		}
		if useBigPeak {
			res.MaxPeak = NewIntFromBig(maxPeakBig)
		} else {
			res.MaxPeak = NewIntFromUint64(maxPeakU)
		}
		return res, nil
	}

	// General arbitrary-precision loop.
	cur := new(big.Int).Set(lv)
	for cur.Cmp(hv) <= 0 {
		s, pk, err := CollatzSteps(&Int{V: cur})
		if err != nil {
			return nil, err
		}
		if s > res.MaxSteps {
			res.MaxSteps = s
			res.MaxStepN = NewIntFromBig(cur)
		}
		if pk.Cmp(res.MaxPeak) > 0 {
			res.MaxPeak = pk
			res.MaxPeakN = NewIntFromBig(cur)
		}
		cur.Add(cur, bigOne)
	}
	return res, nil
}
