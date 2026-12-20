package num

import (
	"errors"
	"fmt"
	"math/big"
)

var (
	errNilFunc    = errors.New("num: BisectRoot requires non-nil f")
	errInvalidTol = errors.New("num: BisectRoot requires positive tolerance")
	errNoRoot     = errors.New("num: no root verified in interval")
)

func oppositeSigns(a, b *Interval) bool {
	if a == nil || b == nil {
		return false
	}
	return (a.Hi.Sign() < 0 && b.Lo.Sign() > 0) || (a.Lo.Sign() > 0 && b.Hi.Sign() < 0)
}

func pointInterval(x *big.Float, prec uint) *Interval {
	return makeInterval(x, x, prec)
}

// BisectRoot isolates and certifies a root of f(x) = 0 in [lo, hi] to width <= tol
// using Interval Newton (with Kahan extended division) combined with sound bisection.
// Uniqueness is certified whenever N(X) = m - f([m])/F'(X) is strictly contained in X.
func BisectRoot(
	f func(*Interval) (*Interval, error),
	df func(*Interval) (*Interval, error),
	lo, hi, tol *big.Rat,
	prec uint,
	maxIters int,
) (*RootResult, error) {
	if f == nil {
		return nil, errNilFunc
	}
	if lo == nil || hi == nil || lo.Cmp(hi) > 0 {
		return nil, errInvalidInterval
	}
	if tol == nil || tol.Sign() <= 0 {
		return nil, errInvalidTol
	}
	p := normPrec(prec)
	if maxIters <= 0 {
		maxIters = 200
	}
	tolF := newLo(p).SetRat(tol)

	X, err := NewIntervalFromEndpoints(lo, hi, p)
	if err != nil {
		return nil, err
	}

	// Quick exclusion check on the whole bracket.
	fAll, err := f(X)
	if err != nil {
		return nil, err
	}
	if !fAll.ContainsZero() {
		return nil, fmt.Errorf("%w: f(%s) = %s does not contain 0", errNoRoot, X.String(), fAll.String())
	}

	fLo, err := f(pointInterval(X.Lo, p))
	if err != nil {
		return nil, err
	}
	fHi, err := f(pointInterval(X.Hi, p))
	if err != nil {
		return nil, err
	}
	verified := oppositeSigns(fLo, fHi) || (X.Lo.Cmp(X.Hi) == 0 && fAll.ContainsZero())
	unique := false

	// Contraction ratio threshold: accept Newton if it shrinks width to <= 75%.
	shrinkRatio := newHi(p).SetFloat64(0.75)

	iters := 0
	for iter := 1; iter <= maxIters; iter++ {
		iters = iter
		w := X.WidthBig()
		if w.Cmp(tolF) <= 0 {
			if !verified {
				fl, err1 := f(pointInterval(X.Lo, p))
				fh, err2 := f(pointInterval(X.Hi, p))
				if err1 == nil && err2 == nil && oppositeSigns(fl, fh) {
					verified = true
				} else {
					fX, err3 := f(X)
					if err3 == nil && !fX.ContainsZero() {
						return nil, fmt.Errorf("%w: narrowed enclosure excludes 0", errNoRoot)
					}
				}
			}
			return &RootResult{
				Root:     X,
				Width:    X.Width(),
				Iters:    iter - 1,
				Unique:   unique,
				Verified: verified,
			}, nil
		}

		m := X.MidpointInterval()
		fm, err := f(m)
		if err != nil {
			return nil, err
		}

		// Try Interval Newton step first when derivative is supplied.
		newtonAccepted := false
		if df != nil {
			dfX, dfErr := df(X)
			if dfErr == nil && dfX != nil {
				parts := fm.DivExtended(dfX)
				var cands []*Interval
				strictInside := false
				for _, part := range parts {
					nx := m.Sub(part)
					if inter, ok := nx.Intersect(X); ok {
						cands = append(cands, inter)
						if nx.IsStrictSubset(X) {
							strictInside = true
						}
					}
				}
				if len(cands) == 0 {
					return nil, fmt.Errorf("%w: Interval Newton proved no root in %s", errNoRoot, X.String())
				}
				if len(cands) == 1 {
					cand := cands[0]
					if strictInside {
						// Banach / Moore uniqueness theorem: N(X) strictly inside X proves a unique root!
						unique = true
						verified = true
					}
					maxAcceptable := newHi(p).Mul(w, shrinkRatio)
					if strictInside || cand.WidthBig().Cmp(maxAcceptable) <= 0 {
						X = cand
						newtonAccepted = true
					}
				} else if len(cands) == 2 {
					// Kahan split when 0 in f'(X): pick subinterval with verified sign change.
					for _, cand := range cands {
						cl, e1 := f(pointInterval(cand.Lo, p))
						ch, e2 := f(pointInterval(cand.Hi, p))
						if e1 == nil && e2 == nil && oppositeSigns(cl, ch) {
							X = cand
							verified = true
							newtonAccepted = true
							break
						}
					}
				}
			}
		}
		if newtonAccepted {
			continue
		}

		// Sound bisection fallback (gap-free using outward midpoint enclosure).
		left := makeInterval(X.Lo, m.Hi, p)
		right := makeInterval(m.Lo, X.Hi, p)
		if left.WidthBig().Cmp(w) >= 0 && right.WidthBig().Cmp(w) >= 0 {
			// Precision limit reached; cannot bisect further.
			break
		}

		fL, err := f(pointInterval(X.Lo, p))
		if err != nil {
			return nil, err
		}
		fR, err := f(pointInterval(X.Hi, p))
		if err != nil {
			return nil, err
		}

		if oppositeSigns(fL, fm) {
			X = left
			verified = true
			continue
		}
		if oppositeSigns(fm, fR) {
			X = right
			verified = true
			continue
		}
		// If fm straddles zero or no sign change is visible at endpoints, keep any half whose range contains 0.
		fLeftRange, eL := f(left)
		fRightRange, eR := f(right)
		leftHas := eL == nil && fLeftRange.ContainsZero()
		rightHas := eR == nil && fRightRange.ContainsZero()
		if leftHas && !rightHas {
			X = left
		} else if rightHas && !leftHas {
			X = right
		} else if leftHas && rightHas {
			// Prefer the side closer to zero midpoint sign or narrower enclosure.
			if left.WidthBig().Cmp(right.WidthBig()) <= 0 {
				X = left
			} else {
				X = right
			}
		} else {
			return nil, fmt.Errorf("%w: neither half of %s encloses 0", errNoRoot, X.String())
		}
	}

	if !verified {
		return nil, fmt.Errorf("%w: failed to verify root within %d iterations (final %s)", errNoRoot, iters, X.String())
	}
	return &RootResult{
		Root:     X,
		Width:    X.Width(),
		Iters:    iters,
		Unique:   unique,
		Verified: verified,
	}, nil
}
