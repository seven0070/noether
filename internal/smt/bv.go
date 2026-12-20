package smt

import (
	"fmt"
	"math/big"

	"noether/internal/sat"
	"noether/internal/sat/rup"
)

// BVExpr is a sealed fixed-width bitvector expression AST node (1 <= Width <= 64).
type BVExpr interface {
	isBVExpr()
	BVWidth() int
}

type BVVar struct {
	Name  string
	Width int
}

type BVConst struct {
	Val   uint64
	Width int
}

type BVNot struct{ X BVExpr }
type BVNeg struct{ X BVExpr }
type BVAdd struct{ L, R BVExpr }
type BVSub struct{ L, R BVExpr }
type BVAnd struct{ L, R BVExpr }
type BVOr struct{ L, R BVExpr }
type BVXor struct{ L, R BVExpr }
type BVShlConst struct {
	X     BVExpr
	Shift int
}
type BVLShrConst struct {
	X     BVExpr
	Shift int
}

func (BVVar) isBVExpr()       {}
func (BVConst) isBVExpr()     {}
func (BVNot) isBVExpr()       {}
func (BVNeg) isBVExpr()       {}
func (BVAdd) isBVExpr()       {}
func (BVSub) isBVExpr()       {}
func (BVAnd) isBVExpr()       {}
func (BVOr) isBVExpr()        {}
func (BVXor) isBVExpr()       {}
func (BVShlConst) isBVExpr()  {}
func (BVLShrConst) isBVExpr() {}

func (e BVVar) BVWidth() int       { return e.Width }
func (e BVConst) BVWidth() int     { return e.Width }
func (e BVNot) BVWidth() int       { return e.X.BVWidth() }
func (e BVNeg) BVWidth() int       { return e.X.BVWidth() }
func (e BVAdd) BVWidth() int       { return e.L.BVWidth() }
func (e BVSub) BVWidth() int       { return e.L.BVWidth() }
func (e BVAnd) BVWidth() int       { return e.L.BVWidth() }
func (e BVOr) BVWidth() int        { return e.L.BVWidth() }
func (e BVXor) BVWidth() int       { return e.L.BVWidth() }
func (e BVShlConst) BVWidth() int  { return e.X.BVWidth() }
func (e BVLShrConst) BVWidth() int { return e.X.BVWidth() }

// BVPred is a bitvector comparison predicate.
type BVPred struct {
	Kind string // "eq" | "neq" | "ult" | "ule" | "slt"
	L, R BVExpr
}

// BVResult holds the bit-blasted SAT/RUP verification result for a bitvector problem.
type BVResult struct {
	Status   Status
	Model    map[string]uint64
	CNF      sat.CNF
	RUPTrace []rup.Clause
	SatModel []bool
}

type bvEncoder struct {
	numVars   int
	clauses   []rup.Clause
	vars      map[string][]int32
	trueLit   int32
	falseLit  int32
	hasTrue   bool
	hasFalse  bool
}

func newBVEncoder() *bvEncoder {
	return &bvEncoder{vars: make(map[string][]int32)}
}

func (e *bvEncoder) newLit() int32 {
	v := e.numVars
	e.numVars++
	return rup.Lit(v, false)
}

func (e *bvEncoder) emit(lits ...int32) {
	e.clauses = append(e.clauses, rup.Clause(lits))
}

func (e *bvEncoder) constBit(b bool) int32 {
	if b {
		if !e.hasTrue {
			e.trueLit = e.newLit()
			e.emit(e.trueLit)
			e.hasTrue = true
		}
		return e.trueLit
	}
	if !e.hasFalse {
		e.falseLit = e.newLit()
		e.emit(rup.Neg(e.falseLit))
		e.hasFalse = true
	}
	return e.falseLit
}

func (e *bvEncoder) gateNot(a int32) int32 {
	return rup.Neg(a)
}

func (e *bvEncoder) gateAnd(a, b int32) int32 {
	g := e.newLit()
	e.emit(rup.Neg(g), a)
	e.emit(rup.Neg(g), b)
	e.emit(g, rup.Neg(a), rup.Neg(b))
	return g
}

func (e *bvEncoder) gateOr(a, b int32) int32 {
	g := e.newLit()
	e.emit(g, rup.Neg(a))
	e.emit(g, rup.Neg(b))
	e.emit(rup.Neg(g), a, b)
	return g
}

func (e *bvEncoder) gateXor(a, b int32) int32 {
	g := e.newLit()
	e.emit(rup.Neg(g), rup.Neg(a), rup.Neg(b))
	e.emit(rup.Neg(g), a, b)
	e.emit(g, rup.Neg(a), b)
	e.emit(g, a, rup.Neg(b))
	return g
}

func (e *bvEncoder) gateIff(a, b int32) int32 {
	return rup.Neg(e.gateXor(a, b))
}

func (e *bvEncoder) rippleAdd(a, b []int32, carryIn int32) []int32 {
	w := len(a)
	out := make([]int32, w)
	c := carryIn
	for i := 0; i < w; i++ {
		axb := e.gateXor(a[i], b[i])
		out[i] = e.gateXor(axb, c)
		c1 := e.gateAnd(a[i], b[i])
		c2 := e.gateAnd(axb, c)
		c = e.gateOr(c1, c2)
	}
	return out
}

func (e *bvEncoder) encode(expr BVExpr) ([]int32, error) {
	w := expr.BVWidth()
	if w <= 0 || w > 64 {
		return nil, fmt.Errorf("bv: invalid width %d (must be 1..64)", w)
	}
	switch n := expr.(type) {
	case BVVar:
		if bits, ok := e.vars[n.Name]; ok {
			if len(bits) != w {
				return nil, fmt.Errorf("bv: var %s width mismatch (%d vs %d)", n.Name, len(bits), w)
			}
			return bits, nil
		}
		bits := make([]int32, w)
		for i := 0; i < w; i++ {
			bits[i] = e.newLit()
		}
		e.vars[n.Name] = bits
		return bits, nil
	case BVConst:
		bits := make([]int32, w)
		for i := 0; i < w; i++ {
			bits[i] = e.constBit(((n.Val >> uint(i)) & 1) == 1)
		}
		return bits, nil
	case BVNot:
		x, err := e.encode(n.X)
		if err != nil {
			return nil, err
		}
		out := make([]int32, w)
		for i := 0; i < w; i++ {
			out[i] = e.gateNot(x[i])
		}
		return out, nil
	case BVNeg:
		x, err := e.encode(n.X)
		if err != nil {
			return nil, err
		}
		inv := make([]int32, w)
		zeros := make([]int32, w)
		z := e.constBit(false)
		for i := 0; i < w; i++ {
			inv[i] = e.gateNot(x[i])
			zeros[i] = z
		}
		return e.rippleAdd(inv, zeros, e.constBit(true)), nil
	case BVAdd:
		if n.L.BVWidth() != n.R.BVWidth() {
			return nil, fmt.Errorf("bv: add width mismatch")
		}
		l, err := e.encode(n.L)
		if err != nil {
			return nil, err
		}
		r, err := e.encode(n.R)
		if err != nil {
			return nil, err
		}
		return e.rippleAdd(l, r, e.constBit(false)), nil
	case BVSub:
		if n.L.BVWidth() != n.R.BVWidth() {
			return nil, fmt.Errorf("bv: sub width mismatch")
		}
		l, err := e.encode(n.L)
		if err != nil {
			return nil, err
		}
		r, err := e.encode(n.R)
		if err != nil {
			return nil, err
		}
		invR := make([]int32, w)
		for i := 0; i < w; i++ {
			invR[i] = e.gateNot(r[i])
		}
		return e.rippleAdd(l, invR, e.constBit(true)), nil
	case BVAnd:
		if n.L.BVWidth() != n.R.BVWidth() {
			return nil, fmt.Errorf("bv: and width mismatch")
		}
		l, err := e.encode(n.L)
		if err != nil {
			return nil, err
		}
		r, err := e.encode(n.R)
		if err != nil {
			return nil, err
		}
		out := make([]int32, w)
		for i := 0; i < w; i++ {
			out[i] = e.gateAnd(l[i], r[i])
		}
		return out, nil
	case BVOr:
		if n.L.BVWidth() != n.R.BVWidth() {
			return nil, fmt.Errorf("bv: or width mismatch")
		}
		l, err := e.encode(n.L)
		if err != nil {
			return nil, err
		}
		r, err := e.encode(n.R)
		if err != nil {
			return nil, err
		}
		out := make([]int32, w)
		for i := 0; i < w; i++ {
			out[i] = e.gateOr(l[i], r[i])
		}
		return out, nil
	case BVXor:
		if n.L.BVWidth() != n.R.BVWidth() {
			return nil, fmt.Errorf("bv: xor width mismatch")
		}
		l, err := e.encode(n.L)
		if err != nil {
			return nil, err
		}
		r, err := e.encode(n.R)
		if err != nil {
			return nil, err
		}
		out := make([]int32, w)
		for i := 0; i < w; i++ {
			out[i] = e.gateXor(l[i], r[i])
		}
		return out, nil
	case BVShlConst:
		x, err := e.encode(n.X)
		if err != nil {
			return nil, err
		}
		out := make([]int32, w)
		z := e.constBit(false)
		for i := 0; i < w; i++ {
			if i >= n.Shift && n.Shift >= 0 {
				out[i] = x[i-n.Shift]
			} else {
				out[i] = z
			}
		}
		return out, nil
	case BVLShrConst:
		x, err := e.encode(n.X)
		if err != nil {
			return nil, err
		}
		out := make([]int32, w)
		z := e.constBit(false)
		for i := 0; i < w; i++ {
			if n.Shift >= 0 && i+n.Shift < w {
				out[i] = x[i+n.Shift]
			} else {
				out[i] = z
			}
		}
		return out, nil
	default:
		return nil, fmt.Errorf("bv: unknown expr %T", expr)
	}
}

func (e *bvEncoder) encodeEq(l, r []int32) int32 {
	res := e.constBit(true)
	for i := range l {
		res = e.gateAnd(res, e.gateIff(l[i], r[i]))
	}
	return res
}

func (e *bvEncoder) encodeULt(l, r []int32) int32 {
	// Unsigned l < r: MSB-down recurrence.
	lt := e.constBit(false)
	for i := 0; i < len(l); i++ {
		notLAndR := e.gateAnd(rup.Neg(l[i]), r[i])
		eq := e.gateIff(l[i], r[i])
		lt = e.gateOr(notLAndR, e.gateAnd(eq, lt))
	}
	return lt
}

func (e *bvEncoder) encodeSLt(l, r []int32) int32 {
	// Signed l < r: flip sign bits then compare unsigned.
	w := len(l)
	lf := make([]int32, w)
	rf := make([]int32, w)
	copy(lf, l)
	copy(rf, r)
	lf[w-1] = rup.Neg(lf[w-1])
	rf[w-1] = rup.Neg(rf[w-1])
	return e.encodeULt(lf, rf)
}

// SolveBV bit-blasts a conjunction of bounded-width bitvector predicates to sat.CNF
// and solves it with optional RUP proof generation.
func SolveBV(preds []BVPred, emitProof bool) (BVResult, error) {
	enc := newBVEncoder()
	for _, p := range preds {
		if p.L.BVWidth() != p.R.BVWidth() {
			return BVResult{}, fmt.Errorf("bv: predicate width mismatch (%d vs %d)", p.L.BVWidth(), p.R.BVWidth())
		}
		l, err := enc.encode(p.L)
		if err != nil {
			return BVResult{}, err
		}
		r, err := enc.encode(p.R)
		if err != nil {
			return BVResult{}, err
		}
		switch p.Kind {
		case "eq":
			enc.emit(enc.encodeEq(l, r))
		case "neq":
			enc.emit(rup.Neg(enc.encodeEq(l, r)))
		case "ult":
			enc.emit(enc.encodeULt(l, r))
		case "ule":
			enc.emit(rup.Neg(enc.encodeULt(r, l)))
		case "slt":
			enc.emit(enc.encodeSLt(l, r))
		default:
			return BVResult{}, fmt.Errorf("bv: unknown predicate kind %q", p.Kind)
		}
	}

	cnf := sat.CNF{NumVars: enc.numVars, Clauses: enc.clauses}
	res := sat.Solve(cnf, emitProof)
	switch res.Status {
	case "SAT":
		model := make(map[string]uint64, len(enc.vars))
		for name, bits := range enc.vars {
			var v uint64
			for i, lit := range bits {
				if res.Model[rup.LitVar(lit)] != rup.LitNeg(lit) {
					v |= 1 << uint(i)
				}
			}
			model[name] = v
		}
		return BVResult{
			Status:   SAT,
			Model:    model,
			CNF:      cnf,
			SatModel: res.Model,
		}, nil
	case "UNSAT":
		return BVResult{
			Status:   UNSAT,
			CNF:      cnf,
			RUPTrace: res.RUPTrace,
		}, nil
	default:
		return BVResult{Status: UNKNOWN, CNF: cnf}, nil
	}
}

// LowerModEq lowers a ≡ b (mod m) (m > 0) to the linear integer equality
// a - b - m*q == 0 using fresh integer quotient variable qName.
func LowerModEq(a, b LinearExpr, m *big.Int, qName string) (LinearConstraint, error) {
	if m == nil || m.Sign() <= 0 {
		return LinearConstraint{}, fmt.Errorf("bv: modulus must be > 0")
	}
	expr := a.Sub(b)
	expr = expr.Add(LinearExpr{qName: new(big.Rat).SetInt(new(big.Int).Neg(m))})
	return LinearConstraint{
		Coeffs: expr,
		Op:     OpEQ,
		RHS:    new(big.Rat),
	}, nil
}

// LowerMod lowers r == a mod m (m > 0, with 0 <= r < m) to linear integer constraints
// a - m*q - r == 0, r >= 0, r <= m - 1 using fresh integer quotient variable qName.
func LowerMod(a LinearExpr, m *big.Int, r LinearExpr, qName string) ([]LinearConstraint, error) {
	if m == nil || m.Sign() <= 0 {
		return nil, fmt.Errorf("bv: modulus must be > 0")
	}
	eqExpr := a.Sub(r).Add(LinearExpr{qName: new(big.Rat).SetInt(new(big.Int).Neg(m))})
	mMinus1 := new(big.Rat).SetInt(new(big.Int).Sub(m, big.NewInt(1)))
	return []LinearConstraint{
		{Coeffs: eqExpr, Op: OpEQ, RHS: new(big.Rat)},
		{Coeffs: r.Clone(), Op: OpGE, RHS: new(big.Rat)},
		{Coeffs: r.Clone(), Op: OpLE, RHS: mMinus1},
	}, nil
}
