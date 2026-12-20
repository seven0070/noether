package types

import (
	"fmt"
	"math/big"
	"sort"
	"strings"

	"noether/internal/diag"
)

// VCKind categorizes the source of a verification condition.
type VCKind string

const (
	VCRefinement VCKind = "refinement"
	VCRequires   VCKind = "requires"
	VCEnsures    VCKind = "ensures"
	VCInvariant  VCKind = "invariant"
	VCDecreases  VCKind = "decreases"
	VCTheorem    VCKind = "theorem"
	VCProve      VCKind = "prove"
	VCCertify    VCKind = "certify"
	VCPartialOp  VCKind = "partial_op"
)

// PropExpr is a small logical/arithmetic formula IR used by the path-sensitive
// VC generator and the 4-tier discharge pipeline.
type PropExpr interface {
	String() string
	FreeVars() map[string]bool
	isPropExpr()
}

// PropBool is a boolean constant.
type PropBool struct{ Val bool }

func (p *PropBool) String() string {
	if p.Val {
		return "true"
	}
	return "false"
}
func (p *PropBool) FreeVars() map[string]bool { return nil }
func (p *PropBool) isPropExpr()               {}

// PropVar is a boolean propositional variable.
type PropVar struct{ Name string }

func (p *PropVar) String() string            { return p.Name }
func (p *PropVar) FreeVars() map[string]bool { return map[string]bool{p.Name: true} }
func (p *PropVar) isPropExpr()               {}

// PropNot is logical negation.
type PropNot struct{ X PropExpr }

func (p *PropNot) String() string            { return "!(" + p.X.String() + ")" }
func (p *PropNot) FreeVars() map[string]bool { return p.X.FreeVars() }
func (p *PropNot) isPropExpr()               {}

// PropAnd is logical conjunction.
type PropAnd struct{ A, B PropExpr }

func (p *PropAnd) String() string { return "(" + p.A.String() + " && " + p.B.String() + ")" }
func (p *PropAnd) FreeVars() map[string]bool {
	return mergeVarSets(p.A.FreeVars(), p.B.FreeVars())
}
func (p *PropAnd) isPropExpr() {}

// PropOr is logical disjunction.
type PropOr struct{ A, B PropExpr }

func (p *PropOr) String() string { return "(" + p.A.String() + " || " + p.B.String() + ")" }
func (p *PropOr) FreeVars() map[string]bool {
	return mergeVarSets(p.A.FreeVars(), p.B.FreeVars())
}
func (p *PropOr) isPropExpr() {}

// PropImplies is logical implication A => B.
type PropImplies struct{ A, B PropExpr }

func (p *PropImplies) String() string { return "(" + p.A.String() + " => " + p.B.String() + ")" }
func (p *PropImplies) FreeVars() map[string]bool {
	return mergeVarSets(p.A.FreeVars(), p.B.FreeVars())
}
func (p *PropImplies) isPropExpr() {}

// PropIff is logical biconditional A <=> B.
type PropIff struct{ A, B PropExpr }

func (p *PropIff) String() string { return "(" + p.A.String() + " <=> " + p.B.String() + ")" }
func (p *PropIff) FreeVars() map[string]bool {
	return mergeVarSets(p.A.FreeVars(), p.B.FreeVars())
}
func (p *PropIff) isPropExpr() {}

// PropCmp is an arithmetic comparison: LHS op RHS where op in {"==","!=","<","<=",">",">="}.
type PropCmp struct {
	Op  string
	LHS ArithExpr
	RHS ArithExpr
}

func (p *PropCmp) String() string {
	return fmt.Sprintf("%s %s %s", p.LHS.String(), p.Op, p.RHS.String())
}
func (p *PropCmp) FreeVars() map[string]bool {
	return mergeVarSets(p.LHS.FreeVars(), p.RHS.FreeVars())
}
func (p *PropCmp) isPropExpr() {}

// PropOpaque represents a formula outside the decidable fragments (forces honest UNKNOWN).
type PropOpaque struct{ Text string }

func (p *PropOpaque) String() string            { return p.Text }
func (p *PropOpaque) FreeVars() map[string]bool { return nil }
func (p *PropOpaque) isPropExpr()               {}

// ArithExpr represents a polynomial/linear arithmetic term over Q.
type ArithExpr interface {
	String() string
	FreeVars() map[string]bool
	isArithExpr()
}

// ArithConst is an exact rational constant.
type ArithConst struct{ Val *big.Rat }

func (a *ArithConst) String() string {
	if a.Val == nil {
		return "0"
	}
	return a.Val.RatString()
}
func (a *ArithConst) FreeVars() map[string]bool { return nil }
func (a *ArithConst) isArithExpr()              {}

// ArithVar is a named scalar variable.
type ArithVar struct{ Name string }

func (a *ArithVar) String() string            { return a.Name }
func (a *ArithVar) FreeVars() map[string]bool { return map[string]bool{a.Name: true} }
func (a *ArithVar) isArithExpr()              {}

// ArithCall is an uninterpreted pure call atom carrying its argument variable Deps
// so mutating any argument automatically havocs derived equalities.
type ArithCall struct {
	Name string
	Deps map[string]bool
}

func (a *ArithCall) String() string { return a.Name }
func (a *ArithCall) FreeVars() map[string]bool {
	out := map[string]bool{a.Name: true}
	for d := range a.Deps {
		out[d] = true
	}
	return out
}
func (a *ArithCall) isArithExpr() {}

// ArithBin is +, -, *, /, ^ on arithmetic terms.
type ArithBin struct {
	Op  string
	LHS ArithExpr
	RHS ArithExpr
}

func (a *ArithBin) String() string {
	return fmt.Sprintf("(%s %s %s)", a.LHS.String(), a.Op, a.RHS.String())
}
func (a *ArithBin) FreeVars() map[string]bool {
	return mergeVarSets(a.LHS.FreeVars(), a.RHS.FreeVars())
}
func (a *ArithBin) isArithExpr() {}

// ArithNeg is unary negation.
type ArithNeg struct{ X ArithExpr }

func (a *ArithNeg) String() string            { return "-(" + a.X.String() + ")" }
func (a *ArithNeg) FreeVars() map[string]bool { return a.X.FreeVars() }
func (a *ArithNeg) isArithExpr()              {}

// VC is a single emitted verification condition.
type VC struct {
	ID          string
	Span        diag.Span
	Kind        VCKind
	Assumptions []PropExpr
	Goal        PropExpr
	GoalText    string
	Strategy    string          // optional "auto"|"poly"|"farkas"|"interval"|"sat"|"rup"|"bounded"|"induction"|"eq"|"prime"
	Strict      bool            // true for theorem/prove/--strict: UNKNOWN is an error, never runtime-guarded
	IntVars     map[string]bool // variables known to have integer sort (Int)
	Weakened    bool            // true if path assumptions were over-approximated by branch/loop/call havoc
}

// PathContext tracks path-sensitive logical assumptions (Γ) and supports
// loop havoc (dropping assumptions that mention mutated variables).
type PathContext struct {
	Assumptions []PropExpr
	IntVars     map[string]bool
	Weakened    bool
}

func NewPathContext() *PathContext {
	return &PathContext{IntVars: make(map[string]bool)}
}

func (ctx *PathContext) Clone() *PathContext {
	cp := make([]PropExpr, len(ctx.Assumptions))
	copy(cp, ctx.Assumptions)
	ivs := make(map[string]bool, len(ctx.IntVars))
	for k, v := range ctx.IntVars {
		ivs[k] = v
	}
	return &PathContext{Assumptions: cp, IntVars: ivs, Weakened: ctx.Weakened}
}

func (ctx *PathContext) SetIntVar(name string, isInt bool) {
	if ctx.IntVars == nil {
		ctx.IntVars = make(map[string]bool)
	}
	if isInt {
		ctx.IntVars[name] = true
	} else {
		delete(ctx.IntVars, name)
	}
}

func (ctx *PathContext) Assume(p PropExpr) {
	if p == nil {
		return
	}
	if _, isOpaque := p.(*PropOpaque); isOpaque {
		return
	}
	if b, ok := p.(*PropBool); ok && b.Val {
		return
	}
	// Split top-level conjunctions into atomic assumptions.
	if and, ok := p.(*PropAnd); ok {
		ctx.Assume(and.A)
		ctx.Assume(and.B)
		return
	}
	ctx.Assumptions = append(ctx.Assumptions, p)
}

// Havoc removes every assumption that references any variable in mutated,
// preserving soundness across loop iterations, reassignments, or shadowing.
func (ctx *PathContext) Havoc(mutated map[string]bool) {
	if len(mutated) == 0 {
		return
	}
	kept := make([]PropExpr, 0, len(ctx.Assumptions))
	for _, a := range ctx.Assumptions {
		fvs := a.FreeVars()
		touches := false
		for v := range fvs {
			if mutated[v] {
				touches = true
				break
			}
		}
		if !touches {
			kept = append(kept, a)
		}
	}
	ctx.Assumptions = kept
}

// HavocAbstract removes assumptions touching mutated variables and marks the
// context as Weakened if any assumption was dropped (so PROVED stays sound
// while REFUTED is downgraded to honest UNKNOWN).
func (ctx *PathContext) HavocAbstract(mutated map[string]bool) {
	if len(mutated) == 0 {
		return
	}
	before := len(ctx.Assumptions)
	ctx.Havoc(mutated)
	if len(ctx.Assumptions) < before {
		ctx.Weakened = true
	}
}

// RenameVar alpha-renames oldName to newName in existing assumptions so prior
// constraints on a reassigned/shadowed variable remain usable without leaking
// onto the new binding. Assumptions mentioning oldName in uninterpreted call
// dependencies (Deps) or PropVars are dropped safely.
func (ctx *PathContext) RenameVar(oldName, newName string) {
	kept := make([]PropExpr, 0, len(ctx.Assumptions))
	for _, a := range ctx.Assumptions {
		if renamed, ok := renamePropVarSafe(a, oldName, newName); ok {
			kept = append(kept, renamed)
		}
	}
	ctx.Assumptions = kept
	if ctx.IntVars[oldName] {
		ctx.SetIntVar(newName, true)
	}
}

func renamePropVarSafe(p PropExpr, oldName, newName string) (PropExpr, bool) {
	if p == nil {
		return nil, false
	}
	switch t := p.(type) {
	case *PropBool:
		return t, true
	case *PropVar:
		if t.Name == oldName {
			return nil, false
		}
		return t, true
	case *PropNot:
		x, ok := renamePropVarSafe(t.X, oldName, newName)
		if !ok {
			return nil, false
		}
		return &PropNot{X: x}, true
	case *PropAnd:
		a, ok1 := renamePropVarSafe(t.A, oldName, newName)
		b, ok2 := renamePropVarSafe(t.B, oldName, newName)
		if !ok1 || !ok2 {
			return nil, false
		}
		return &PropAnd{A: a, B: b}, true
	case *PropOr:
		a, ok1 := renamePropVarSafe(t.A, oldName, newName)
		b, ok2 := renamePropVarSafe(t.B, oldName, newName)
		if !ok1 || !ok2 {
			return nil, false
		}
		return &PropOr{A: a, B: b}, true
	case *PropImplies:
		a, ok1 := renamePropVarSafe(t.A, oldName, newName)
		b, ok2 := renamePropVarSafe(t.B, oldName, newName)
		if !ok1 || !ok2 {
			return nil, false
		}
		return &PropImplies{A: a, B: b}, true
	case *PropIff:
		a, ok1 := renamePropVarSafe(t.A, oldName, newName)
		b, ok2 := renamePropVarSafe(t.B, oldName, newName)
		if !ok1 || !ok2 {
			return nil, false
		}
		return &PropIff{A: a, B: b}, true
	case *PropCmp:
		l, ok1 := renameArithVarSafe(t.LHS, oldName, newName)
		r, ok2 := renameArithVarSafe(t.RHS, oldName, newName)
		if !ok1 || !ok2 {
			return nil, false
		}
		return &PropCmp{Op: t.Op, LHS: l, RHS: r}, true
	default:
		return t, true
	}
}

func renameArithVarSafe(a ArithExpr, oldName, newName string) (ArithExpr, bool) {
	if a == nil {
		return nil, false
	}
	switch t := a.(type) {
	case *ArithConst:
		return t, true
	case *ArithVar:
		if t.Name == oldName {
			return &ArithVar{Name: newName}, true
		}
		return t, true
	case *ArithCall:
		if t.Deps[oldName] || t.Name == oldName {
			return nil, false
		}
		return t, true
	case *ArithNeg:
		x, ok := renameArithVarSafe(t.X, oldName, newName)
		if !ok {
			return nil, false
		}
		return &ArithNeg{X: x}, true
	case *ArithBin:
		l, ok1 := renameArithVarSafe(t.LHS, oldName, newName)
		r, ok2 := renameArithVarSafe(t.RHS, oldName, newName)
		if !ok1 || !ok2 {
			return nil, false
		}
		return &ArithBin{Op: t.Op, LHS: l, RHS: r}, true
	default:
		return a, true
	}
}

func mergeVarSets(a, b map[string]bool) map[string]bool {
	if len(a) == 0 && len(b) == 0 {
		return nil
	}
	out := make(map[string]bool, len(a)+len(b))
	for k := range a {
		out[k] = true
	}
	for k := range b {
		out[k] = true
	}
	return out
}

// --- Exact sparse multivariate polynomial over Q (for Tier C PolyEq) ---

// PolyTerm represents a monomial map (var -> positive integer exponent).
type polyQ struct {
	terms map[string]*big.Rat // canonical monomial key -> nonzero coeff
}

func newPolyQ() *polyQ {
	return &polyQ{terms: make(map[string]*big.Rat)}
}

func polyQConst(r *big.Rat) *polyQ {
	p := newPolyQ()
	if r != nil && r.Sign() != 0 {
		p.terms[""] = new(big.Rat).Set(r)
	}
	return p
}

func polyQVar(name string) *polyQ {
	p := newPolyQ()
	p.terms[name+"^1"] = big.NewRat(1, 1)
	return p
}

func (p *polyQ) isZero() bool { return p == nil || len(p.terms) == 0 }

func (p *polyQ) isConst() (*big.Rat, bool) {
	if p == nil || len(p.terms) == 0 {
		return big.NewRat(0, 1), true
	}
	if len(p.terms) == 1 {
		if c, ok := p.terms[""]; ok {
			return new(big.Rat).Set(c), true
		}
	}
	return nil, false
}

func (p *polyQ) add(q *polyQ) *polyQ {
	out := newPolyQ()
	for k, v := range p.terms {
		out.terms[k] = new(big.Rat).Set(v)
	}
	for k, v := range q.terms {
		if cur, ok := out.terms[k]; ok {
			cur.Add(cur, v)
			if cur.Sign() == 0 {
				delete(out.terms, k)
			}
		} else if v.Sign() != 0 {
			out.terms[k] = new(big.Rat).Set(v)
		}
	}
	return out
}

func (p *polyQ) neg() *polyQ {
	out := newPolyQ()
	for k, v := range p.terms {
		out.terms[k] = new(big.Rat).Neg(v)
	}
	return out
}

func (p *polyQ) sub(q *polyQ) *polyQ {
	return p.add(q.neg())
}

func (p *polyQ) mul(q *polyQ) *polyQ {
	out := newPolyQ()
	if p.isZero() || q.isZero() {
		return out
	}
	for k1, v1 := range p.terms {
		m1 := parseMonomial(k1)
		for k2, v2 := range q.terms {
			m2 := parseMonomial(k2)
			key := formatMonomial(mulMonomials(m1, m2))
			prod := new(big.Rat).Mul(v1, v2)
			if cur, ok := out.terms[key]; ok {
				cur.Add(cur, prod)
				if cur.Sign() == 0 {
					delete(out.terms, key)
				}
			} else if prod.Sign() != 0 {
				out.terms[key] = prod
			}
		}
	}
	return out
}

func (p *polyQ) powInt(n int) (*polyQ, bool) {
	if n < 0 || n > 12 {
		return nil, false
	}
	res := polyQConst(big.NewRat(1, 1))
	base := p
	for n > 0 {
		if n&1 == 1 {
			res = res.mul(base)
		}
		n >>= 1
		if n > 0 {
			base = base.mul(base)
		}
	}
	return res, true
}

func parseMonomial(key string) map[string]int {
	if key == "" {
		return nil
	}
	parts := strings.Split(key, "*")
	m := make(map[string]int, len(parts))
	for _, pt := range parts {
		idx := strings.LastIndex(pt, "^")
		if idx < 0 {
			m[pt]++
			continue
		}
		var exp int
		fmt.Sscanf(pt[idx+1:], "%d", &exp)
		if exp > 0 {
			m[pt[:idx]] += exp
		}
	}
	return m
}

func mulMonomials(a, b map[string]int) map[string]int {
	if len(a) == 0 && len(b) == 0 {
		return nil
	}
	out := make(map[string]int, len(a)+len(b))
	for k, v := range a {
		out[k] += v
	}
	for k, v := range b {
		out[k] += v
	}
	return out
}

func formatMonomial(m map[string]int) string {
	if len(m) == 0 {
		return ""
	}
	keys := make([]string, 0, len(m))
	for k, v := range m {
		if v > 0 {
			keys = append(keys, k)
		}
	}
	sort.Strings(keys)
	parts := make([]string, len(keys))
	for i, k := range keys {
		parts[i] = fmt.Sprintf("%s^%d", k, m[k])
	}
	return strings.Join(parts, "*")
}

func arithToPolyQ(e ArithExpr, subst map[string]*polyQ) (*polyQ, bool) {
	if e == nil {
		return nil, false
	}
	switch t := e.(type) {
	case *ArithConst:
		return polyQConst(t.Val), true
	case *ArithVar:
		if subst != nil {
			if p, ok := subst[t.Name]; ok {
				return p, true
			}
		}
		return polyQVar(t.Name), true
	case *ArithCall:
		if subst != nil {
			if p, ok := subst[t.Name]; ok {
				return p, true
			}
		}
		return polyQVar(t.Name), true
	case *ArithNeg:
		p, ok := arithToPolyQ(t.X, subst)
		if !ok {
			return nil, false
		}
		return p.neg(), true
	case *ArithBin:
		switch t.Op {
		case "+":
			l, ok1 := arithToPolyQ(t.LHS, subst)
			r, ok2 := arithToPolyQ(t.RHS, subst)
			if !ok1 || !ok2 {
				return nil, false
			}
			return l.add(r), true
		case "-":
			l, ok1 := arithToPolyQ(t.LHS, subst)
			r, ok2 := arithToPolyQ(t.RHS, subst)
			if !ok1 || !ok2 {
				return nil, false
			}
			return l.sub(r), true
		case "*":
			l, ok1 := arithToPolyQ(t.LHS, subst)
			r, ok2 := arithToPolyQ(t.RHS, subst)
			if !ok1 || !ok2 {
				return nil, false
			}
			return l.mul(r), true
		case "/":
			l, ok1 := arithToPolyQ(t.LHS, subst)
			r, ok2 := arithToPolyQ(t.RHS, subst)
			if !ok1 || !ok2 {
				return nil, false
			}
			rc, isC := r.isConst()
			if !isC || rc.Sign() == 0 {
				return nil, false
			}
			inv := new(big.Rat).Inv(rc)
			return l.mul(polyQConst(inv)), true
		case "^":
			l, ok1 := arithToPolyQ(t.LHS, subst)
			rc, ok2 := t.RHS.(*ArithConst)
			if !ok1 || !ok2 || !rc.Val.IsInt() || !rc.Val.Num().IsInt64() {
				return nil, false
			}
			return l.powInt(int(rc.Val.Num().Int64()))
		}
	}
	return nil, false
}

// arithToLin extracts (coeffs, constOffset) such that expr == sum coeffs[v]*v + constOffset.
func arithToLin(e ArithExpr) (map[string]*big.Rat, *big.Rat, bool) {
	if e == nil {
		return nil, nil, false
	}
	switch t := e.(type) {
	case *ArithConst:
		return map[string]*big.Rat{}, ratCopy(t.Val), true
	case *ArithVar:
		return map[string]*big.Rat{t.Name: big.NewRat(1, 1)}, big.NewRat(0, 1), true
	case *ArithCall:
		return map[string]*big.Rat{t.Name: big.NewRat(1, 1)}, big.NewRat(0, 1), true
	case *ArithNeg:
		c, k, ok := arithToLin(t.X)
		if !ok {
			return nil, nil, false
		}
		nc := make(map[string]*big.Rat, len(c))
		for v, r := range c {
			nc[v] = new(big.Rat).Neg(r)
		}
		return nc, new(big.Rat).Neg(k), true
	case *ArithBin:
		lc, lk, ok1 := arithToLin(t.LHS)
		rc, rk, ok2 := arithToLin(t.RHS)
		if !ok1 || !ok2 {
			return nil, nil, false
		}
		switch t.Op {
		case "+":
			out := make(map[string]*big.Rat, len(lc)+len(rc))
			for v, r := range lc {
				out[v] = new(big.Rat).Set(r)
			}
			for v, r := range rc {
				if cur, ok := out[v]; ok {
					cur.Add(cur, r)
					if cur.Sign() == 0 {
						delete(out, v)
					}
				} else {
					out[v] = new(big.Rat).Set(r)
				}
			}
			return out, new(big.Rat).Add(lk, rk), true
		case "-":
			out := make(map[string]*big.Rat, len(lc)+len(rc))
			for v, r := range lc {
				out[v] = new(big.Rat).Set(r)
			}
			for v, r := range rc {
				if cur, ok := out[v]; ok {
					cur.Sub(cur, r)
					if cur.Sign() == 0 {
						delete(out, v)
					}
				} else {
					out[v] = new(big.Rat).Neg(r)
				}
			}
			return out, new(big.Rat).Sub(lk, rk), true
		case "*":
			// Linear only if one side is constant.
			if len(lc) == 0 {
				out := make(map[string]*big.Rat, len(rc))
				if lk.Sign() != 0 {
					for v, r := range rc {
						out[v] = new(big.Rat).Mul(lk, r)
					}
				}
				return out, new(big.Rat).Mul(lk, rk), true
			}
			if len(rc) == 0 {
				out := make(map[string]*big.Rat, len(lc))
				if rk.Sign() != 0 {
					for v, r := range lc {
						out[v] = new(big.Rat).Mul(rk, r)
					}
				}
				return out, new(big.Rat).Mul(lk, rk), true
			}
			return nil, nil, false
		case "/":
			if len(rc) == 0 && rk.Sign() != 0 {
				inv := new(big.Rat).Inv(rk)
				out := make(map[string]*big.Rat, len(lc))
				for v, r := range lc {
					out[v] = new(big.Rat).Mul(r, inv)
				}
				return out, new(big.Rat).Mul(lk, inv), true
			}
			return nil, nil, false
		}
	}
	return nil, nil, false
}
