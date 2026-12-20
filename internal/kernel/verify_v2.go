package kernel

import (
	"fmt"
	"math"
	"math/big"
	"sort"
	"strconv"
	"strings"

	"noether/internal/sat/rup"
)

const (
	maxBBSplitDepth     = 64
	maxOdeOrder         = 32
	maxOdeSteps         = 100_000
	defaultKrawczykPrec = 256
	defaultOdePrec      = 256
	defaultQuantumPrec  = 128
	defaultQuantumTol   = 1e-12
	maxQuantumTol       = 0.1
	maxPdeMonitorTol    = 1.0
	maxMatrixDim        = 256
)

// ============================================================================
// 1 & 2. RuleGrobnerIdeal & RuleNullstellensatz (exact Q multivariate kPoly)
// ============================================================================

func verifyIdealCombo(o *Obligation, targetExpr string, gens, cofactors, vars []string) error {
	if o.Status != StatusProved {
		return certErr(errCertPromotionForbidden, o.ID, fmt.Sprintf("%s requires status PROVED, got %s", o.Rule, o.Status))
	}
	if len(gens) == 0 {
		return certErr(errCertInvalid, o.ID, fmt.Sprintf("%s requires at least one generator", o.Rule))
	}
	if len(cofactors) != len(gens) {
		return certErr(errCertInvalid, o.ID, fmt.Sprintf("%s generator/cofactor count mismatch: %d != %d", o.Rule, len(gens), len(cofactors)))
	}
	allowed := map[string]bool{}
	for _, v := range vars {
		allowed[v] = true
	}
	checkVars := func(e *kExpr, label string) error {
		if len(allowed) == 0 {
			return nil
		}
		used := map[string]bool{}
		collectVars(e, used)
		for v := range used {
			if !allowed[v] {
				return fmt.Errorf("%s uses undeclared variable %q", label, v)
			}
		}
		return nil
	}
	tExpr, err := parseKExpr(targetExpr)
	if err != nil {
		return certErr(errCertInvalid, o.ID, fmt.Sprintf("%s invalid target %q: %v", o.Rule, targetExpr, err))
	}
	if err := checkVars(tExpr, "target"); err != nil {
		return certErr(errCertInvalid, o.ID, fmt.Sprintf("%s: %v", o.Rule, err))
	}
	target, err := exprToPoly(tExpr)
	if err != nil {
		return certErr(errCertInvalid, o.ID, fmt.Sprintf("%s target is not a polynomial: %v", o.Rule, err))
	}
	sum := newKPolyZero()
	for i := range gens {
		gExpr, err := parseKExpr(gens[i])
		if err != nil {
			return certErr(errCertInvalid, o.ID, fmt.Sprintf("%s invalid gen[%d]: %v", o.Rule, i, err))
		}
		if err := checkVars(gExpr, fmt.Sprintf("gen[%d]", i)); err != nil {
			return certErr(errCertInvalid, o.ID, fmt.Sprintf("%s: %v", o.Rule, err))
		}
		g, err := exprToPoly(gExpr)
		if err != nil {
			return certErr(errCertInvalid, o.ID, fmt.Sprintf("%s gen[%d] is not a polynomial: %v", o.Rule, i, err))
		}
		cExpr, err := parseKExpr(cofactors[i])
		if err != nil {
			return certErr(errCertInvalid, o.ID, fmt.Sprintf("%s invalid cofactor[%d]: %v", o.Rule, i, err))
		}
		if err := checkVars(cExpr, fmt.Sprintf("cofactor[%d]", i)); err != nil {
			return certErr(errCertInvalid, o.ID, fmt.Sprintf("%s: %v", o.Rule, err))
		}
		c, err := exprToPoly(cExpr)
		if err != nil {
			return certErr(errCertInvalid, o.ID, fmt.Sprintf("%s cofactor[%d] is not a polynomial: %v", o.Rule, i, err))
		}
		prod, err := c.mul(g)
		if err != nil {
			return certErr(errCertInvalid, o.ID, fmt.Sprintf("%s expansion failed at index %d: %v", o.Rule, i, err))
		}
		sum = sum.add(prod)
	}
	residual := target.sub(sum)
	if !residual.isZero() {
		return certErr(errCertInvalid, o.ID, fmt.Sprintf("%s identity failed: target - Σ cofactors[j]*gens[j] != 0", o.Rule))
	}
	return nil
}

func polysEqualStr(a, b string) bool {
	na := strings.Join(strings.Fields(a), "")
	nb := strings.Join(strings.Fields(b), "")
	if na == nb {
		return true
	}
	ea, err1 := parseKExpr(a)
	eb, err2 := parseKExpr(b)
	if err1 != nil || err2 != nil {
		return false
	}
	pa, err1 := exprToPoly(ea)
	pb, err2 := exprToPoly(eb)
	if err1 != nil || err2 != nil {
		return false
	}
	return pa.sub(pb).isZero()
}

func checkGoalBindsIdeal(o *Obligation, targetStr string, gens []string) error {
	goal := strings.TrimSpace(o.Goal)
	if goal == "" {
		return certErr(errCertInvalid, o.ID, fmt.Sprintf("%s requires non-empty goal binding target and generators", o.Rule))
	}
	var lhs, rhs string
	if idx := strings.Index(goal, "∈"); idx >= 0 {
		lhs = strings.TrimSpace(goal[:idx])
		rhs = strings.TrimSpace(goal[idx+len("∈"):])
	} else if idx := strings.Index(strings.ToLower(goal), " in "); idx >= 0 {
		lhs = strings.TrimSpace(goal[:idx])
		rhs = strings.TrimSpace(goal[idx+len(" in "):])
	} else {
		return certErr(errCertInvalid, o.ID, fmt.Sprintf("%s goal %q does not match ideal membership form '<target> in <gens>'", o.Rule, o.Goal))
	}
	if !polysEqualStr(lhs, targetStr) {
		return certErr(errCertInvalid, o.ID, fmt.Sprintf("%s goal target %q does not match evidence target %q", o.Rule, lhs, targetStr))
	}
	var inner string
	switch {
	case strings.HasPrefix(rhs, "⟨") && strings.HasSuffix(rhs, "⟩"):
		inner = strings.TrimSpace(rhs[len("⟨") : len(rhs)-len("⟩")])
	case strings.HasPrefix(rhs, "<") && strings.HasSuffix(rhs, ">"):
		inner = strings.TrimSpace(rhs[1 : len(rhs)-1])
	default:
		return certErr(errCertInvalid, o.ID, fmt.Sprintf("%s goal ideal %q must be delimited by <...> or ⟨...⟩", o.Rule, rhs))
	}
	if inner == "" {
		return certErr(errCertInvalid, o.ID, fmt.Sprintf("%s goal ideal generator list is empty", o.Rule))
	}
	parts := strings.Split(inner, ",")
	if len(parts) != len(gens) {
		return certErr(errCertInvalid, o.ID, fmt.Sprintf("%s goal generator count %d does not match evidence gens %d", o.Rule, len(parts), len(gens)))
	}
	for i, p := range parts {
		if !polysEqualStr(strings.TrimSpace(p), gens[i]) {
			return certErr(errCertInvalid, o.ID, fmt.Sprintf("%s goal generator[%d] %q does not match evidence gens[%d] %q", o.Rule, i, strings.TrimSpace(p), i, gens[i]))
		}
	}
	return nil
}

func verifyGrobnerIdeal(o *Obligation) error {
	var ev GrobnerIdealEvidence
	if err := decodeEvidence(o, &ev); err != nil {
		return err
	}
	if strings.TrimSpace(ev.Target) == "" {
		return certErr(errCertInvalid, o.ID, "GrobnerIdeal requires non-empty target")
	}
	if err := verifyIdealCombo(o, ev.Target, ev.Gens, ev.Cofactors, ev.Vars); err != nil {
		return err
	}
	return checkGoalBindsIdeal(o, ev.Target, ev.Gens)
}

func verifyNullstellensatz(o *Obligation) error {
	var ev NullstellensatzEvidence
	if err := decodeEvidence(o, &ev); err != nil {
		return err
	}
	if err := verifyIdealCombo(o, "1", ev.Gens, ev.Cofactors, ev.Vars); err != nil {
		return err
	}
	return checkGoalBindsIdeal(o, "1", ev.Gens)
}

// ============================================================================
// 3 & 4. RuleSmtUnsat & RuleSmtModel (DPLL(T) lemmas + EUF + exact *big.Rat)
// ============================================================================

func ratFloor(r *big.Rat) *big.Int {
	// big.Int.Div is Euclidean division; since r.Denom() > 0, it equals exact floor(r).
	return new(big.Int).Div(r.Num(), r.Denom())
}

func checkLitInBounds(l int32, numVars int) bool {
	return l >= 0 && int(l>>1) < numVars
}

func clauseContains(c rup.Clause, lit int32) bool {
	for _, x := range c {
		if x == lit {
			return true
		}
	}
	return false
}

// parseLinIneq normalizes a linear comparison expr into coeffs^T x <= b (or < b when strict).
// For equalities ("==" / "="), isEq is true and callers may use both + and - orientations.
func parseLinIneq(expr string) (coeffs map[string]*big.Rat, rhs *big.Rat, strict bool, isEq bool, err error) {
	e, err := parseKExpr(expr)
	if err != nil {
		return nil, nil, false, false, err
	}
	if e.kind != keBin {
		return nil, nil, false, false, fmt.Errorf("expected linear comparison, got %q", expr)
	}
	var flip bool
	switch e.op {
	case "<=":
		strict, flip = false, false
	case "<":
		strict, flip = true, false
	case ">=":
		strict, flip = false, true
	case ">":
		strict, flip = true, true
	case "==", "=":
		isEq, strict, flip = true, false, false
	default:
		return nil, nil, false, false, fmt.Errorf("unsupported linear operator %q", e.op)
	}
	diffExpr := &kExpr{kind: keBin, op: "-", lhs: e.lhs, rhs: e.rhs}
	if flip {
		diffExpr = &kExpr{kind: keBin, op: "-", lhs: e.rhs, rhs: e.lhs}
	}
	p, err := exprToPoly(diffExpr)
	if err != nil {
		return nil, nil, false, false, fmt.Errorf("linear expr %q not polynomial: %w", expr, err)
	}
	coeffs = map[string]*big.Rat{}
	rhs = new(big.Rat)
	for key, c := range p.terms {
		if key == "" {
			rhs.Neg(c)
			continue
		}
		m := decodeMono(key)
		if len(m) != 1 {
			return nil, nil, false, false, fmt.Errorf("nonlinear monomial %q in %q", key, expr)
		}
		for v, deg := range m {
			if deg != 1 {
				return nil, nil, false, false, fmt.Errorf("nonlinear monomial %q in %q", key, expr)
			}
			coeffs[v] = new(big.Rat).Set(c)
		}
	}
	return coeffs, rhs, strict, isEq, nil
}

// linConstraint represents coeffs^T x <= rhs (or < rhs if strict).
type linConstraint struct {
	coeffs map[string]*big.Rat
	rhs    *big.Rat
	strict bool
}

func negateLinIneq(coeffs map[string]*big.Rat, rhs *big.Rat, strict bool) linConstraint {
	neg := make(map[string]*big.Rat, len(coeffs))
	for k, v := range coeffs {
		neg[k] = new(big.Rat).Neg(v)
	}
	return linConstraint{
		coeffs: neg,
		rhs:    new(big.Rat).Neg(rhs),
		strict: !strict,
	}
}

func atomConstraintsWhenAssumed(atom SmtAtom, positive bool) ([]linConstraint, error) {
	if atom.Kind != "lra" && atom.Kind != "lia" {
		return nil, fmt.Errorf("atom var %d has non-linear kind %q", atom.Var, atom.Kind)
	}
	coeffs, rhs, strict, isEq, err := parseLinIneq(atom.Expr)
	if err != nil {
		return nil, err
	}
	if isEq {
		if !positive {
			return nil, fmt.Errorf("negated equality atom %q is disjunctive", atom.Expr)
		}
		neg := make(map[string]*big.Rat, len(coeffs))
		for k, v := range coeffs {
			neg[k] = new(big.Rat).Neg(v)
		}
		return []linConstraint{
			{coeffs: coeffs, rhs: rhs, strict: false},
			{coeffs: neg, rhs: new(big.Rat).Neg(rhs), strict: false},
		}, nil
	}
	if positive {
		return []linConstraint{{coeffs: coeffs, rhs: rhs, strict: strict}}, nil
	}
	return []linConstraint{negateLinIneq(coeffs, rhs, strict)}, nil
}

func linRowMatchesConstraint(aRow []*big.Rat, bVal *big.Rat, rowStrict bool, vars []string, c linConstraint) bool {
	if len(aRow) != len(vars) {
		return false
	}
	// Premise strict implies non-strict row, never vice versa.
	if rowStrict && !c.strict {
		return false
	}
	// Check exact positive rational scaling: aRow == s * c.coeffs and bVal == s * c.rhs with s > 0.
	var scale *big.Rat
	varSeen := make(map[string]bool, len(vars))
	for j, v := range vars {
		varSeen[v] = true
		cv := c.coeffs[v]
		if cv == nil {
			cv = new(big.Rat)
		}
		av := aRow[j]
		if av.Sign() == 0 && cv.Sign() == 0 {
			continue
		}
		if av.Sign() == 0 || cv.Sign() == 0 {
			return false
		}
		ratio := new(big.Rat).Quo(av, cv)
		if ratio.Sign() <= 0 {
			return false
		}
		if scale == nil {
			scale = ratio
		} else if scale.Cmp(ratio) != 0 {
			return false
		}
	}
	// Ensure constraint has no nonzero variable missing from vars.
	for v, cv := range c.coeffs {
		if cv.Sign() != 0 && !varSeen[v] {
			return false
		}
	}
	if scale == nil {
		// Both coefficient vectors are identically zero; check constant RHS entailment.
		if bVal.Sign() == c.rhs.Sign() {
			if c.rhs.Sign() == 0 {
				return true
			}
			// 0 <= c.rhs entails 0 <= bVal iff c.rhs <= bVal (or c.rhs == bVal).
			if c.rhs.Cmp(bVal) <= 0 {
				return true
			}
		}
		return false
	}
	scaledRHS := new(big.Rat).Mul(scale, c.rhs)
	return bVal.Cmp(scaledRHS) == 0
}

func parseLinArithMatrix(ev *LinArithEvidence) (A [][]*big.Rat, B []*big.Rat, y []*big.Rat, err error) {
	if ev == nil {
		return nil, nil, nil, fmt.Errorf("nil Farkas evidence")
	}
	m := len(ev.A)
	if m == 0 || len(ev.B) != m {
		return nil, nil, nil, fmt.Errorf("dimension mismatch: len(A)=%d, len(B)=%d", m, len(ev.B))
	}
	if len(ev.Strict) > 0 && len(ev.Strict) != m {
		return nil, nil, nil, fmt.Errorf("strict length mismatch: %d != %d", len(ev.Strict), m)
	}
	if len(ev.FarkasY) != m {
		return nil, nil, nil, fmt.Errorf("farkas_y length mismatch: %d != %d", len(ev.FarkasY), m)
	}
	cols := len(ev.A[0])
	A = make([][]*big.Rat, m)
	B = make([]*big.Rat, m)
	y = make([]*big.Rat, m)
	hasStrictPos := false
	for i := 0; i < m; i++ {
		if len(ev.A[i]) != cols {
			return nil, nil, nil, fmt.Errorf("row %d width %d != %d", i, len(ev.A[i]), cols)
		}
		A[i] = make([]*big.Rat, cols)
		for j := 0; j < cols; j++ {
			r, err := parseRat(ev.A[i][j])
			if err != nil {
				return nil, nil, nil, fmt.Errorf("A[%d][%d]: %w", i, j, err)
			}
			A[i][j] = r
		}
		br, err := parseRat(ev.B[i])
		if err != nil {
			return nil, nil, nil, fmt.Errorf("B[%d]: %w", i, err)
		}
		B[i] = br
		yr, err := parseRat(ev.FarkasY[i])
		if err != nil {
			return nil, nil, nil, fmt.Errorf("farkas_y[%d]: %w", i, err)
		}
		if yr.Sign() < 0 {
			return nil, nil, nil, fmt.Errorf("negative Farkas weight y[%d]=%s", i, yr.RatString())
		}
		y[i] = yr
		if i < len(ev.Strict) && ev.Strict[i] && yr.Sign() > 0 {
			hasStrictPos = true
		}
	}
	for j := 0; j < cols; j++ {
		acc := new(big.Rat)
		for i := 0; i < m; i++ {
			if y[i].Sign() != 0 && A[i][j].Sign() != 0 {
				acc.Add(acc, new(big.Rat).Mul(y[i], A[i][j]))
			}
		}
		if acc.Sign() != 0 {
			return nil, nil, nil, fmt.Errorf("y^T A[%d] = %s != 0", j, acc.RatString())
		}
	}
	yb := new(big.Rat)
	for i := 0; i < m; i++ {
		if y[i].Sign() != 0 && B[i].Sign() != 0 {
			yb.Add(yb, new(big.Rat).Mul(y[i], B[i]))
		}
	}
	if yb.Sign() > 0 || (yb.Sign() == 0 && !hasStrictPos) {
		return nil, nil, nil, fmt.Errorf("Farkas contradiction failed: y^T b = %s (strictPos=%v)", yb.RatString(), hasStrictPos)
	}
	return A, B, y, nil
}

func collectClauseConstraints(clause rup.Clause, atomMap map[int]SmtAtom) []linConstraint {
	var out []linConstraint
	for _, l := range clause {
		neg := rup.Neg(l)
		a, ok := atomMap[rup.LitVar(neg)]
		if !ok {
			continue
		}
		cs, err := atomConstraintsWhenAssumed(a, !rup.LitNeg(neg))
		if err != nil {
			continue
		}
		out = append(out, cs...)
	}
	return out
}

func rowMatchesAny(aRow []*big.Rat, bVal *big.Rat, rowStrict bool, vars []string, allowed []linConstraint) bool {
	for _, c := range allowed {
		if linRowMatchesConstraint(aRow, bVal, rowStrict, vars, c) {
			return true
		}
	}
	return false
}

func checkRowJustifiedByLit(rowIdx int, aRow []*big.Rat, bVal *big.Rat, rowStrict bool, vars []string, rowLits []int32, clause rup.Clause, atomMap map[int]SmtAtom, extra []linConstraint) error {
	if len(rowLits) > rowIdx && rowLits[rowIdx] >= 0 {
		l := rowLits[rowIdx]
		if !clauseContains(clause, l) {
			return fmt.Errorf("row %d references literal %d not in lemma clause", rowIdx, l)
		}
		neg := rup.Neg(l)
		a, ok := atomMap[rup.LitVar(neg)]
		if !ok {
			return fmt.Errorf("row %d literal %d has no atom definition", rowIdx, l)
		}
		cs, err := atomConstraintsWhenAssumed(a, !rup.LitNeg(neg))
		if err != nil {
			return fmt.Errorf("row %d literal %d: %w", rowIdx, l, err)
		}
		if !rowMatchesAny(aRow, bVal, rowStrict, vars, cs) {
			return fmt.Errorf("row %d does not match assumed literal %d (%s)", rowIdx, neg, a.Expr)
		}
		return nil
	}
	allowed := append(collectClauseConstraints(clause, atomMap), extra...)
	if !rowMatchesAny(aRow, bVal, rowStrict, vars, allowed) {
		return fmt.Errorf("row %d is not justified by any negated literal in lemma clause or active branch bound", rowIdx)
	}
	return nil
}

func verifyFarkasLemma(l *TLemma, atomMap map[int]SmtAtom) error {
	if l.Farkas == nil {
		return fmt.Errorf("farkas lemma missing farkas payload")
	}
	if len(atomMap) == 0 {
		return fmt.Errorf("farkas lemma requires atom definitions to bind clause literals")
	}
	A, B, y, err := parseLinArithMatrix(l.Farkas)
	if err != nil {
		return err
	}
	cols := len(A[0])
	if len(l.Vars) != cols {
		return fmt.Errorf("farkas lemma vars length %d != matrix width %d", len(l.Vars), cols)
	}
	if len(l.RowLits) > 0 && len(l.RowLits) != len(A) {
		return fmt.Errorf("farkas lemma row_lits length %d != row count %d", len(l.RowLits), len(A))
	}
	for i := range A {
		if y[i].Sign() == 0 {
			continue
		}
		rStrict := i < len(l.Farkas.Strict) && l.Farkas.Strict[i]
		if err := checkRowJustifiedByLit(i, A[i], B[i], rStrict, l.Vars, l.RowLits, l.Clause, atomMap, nil); err != nil {
			return err
		}
	}
	return nil
}

func normTermKey(s string) string {
	e, err := parseKExpr(s)
	if err != nil {
		return normNoSpace(s)
	}
	return formatKExprCanon(e)
}

func formatKExprCanon(e *kExpr) string {
	if e == nil {
		return ""
	}
	switch e.kind {
	case keNum:
		return e.num.RatString()
	case keBool:
		if e.bval {
			return "true"
		}
		return "false"
	case keVar:
		return e.name
	case keNeg:
		return "-(" + formatKExprCanon(e.lhs) + ")"
	case keNot:
		return "!(" + formatKExprCanon(e.lhs) + ")"
	case keBin:
		return "(" + formatKExprCanon(e.lhs) + e.op + formatKExprCanon(e.rhs) + ")"
	case keCall:
		args := make([]string, len(e.args))
		for i, a := range e.args {
			args[i] = formatKExprCanon(a)
		}
		return e.name + "(" + strings.Join(args, ",") + ")"
	default:
		return ""
	}
}

func splitDiseq(s string) (lhs, rhs string, ok bool) {
	s = stripOuterParens(s)
	depth := 0
	for i := 0; i+1 < len(s); i++ {
		switch s[i] {
		case '(':
			depth++
		case ')':
			depth--
		case '!':
			if depth == 0 && s[i+1] == '=' {
				return strings.TrimSpace(s[:i]), strings.TrimSpace(s[i+2:]), true
			}
		}
	}
	return "", "", false
}

type eqPair struct{ a, b string }

func makeEqPair(u, v string) eqPair {
	nu, nv := normTermKey(u), normTermKey(v)
	if nu > nv {
		return eqPair{nv, nu}
	}
	return eqPair{nu, nv}
}

func parseEqAtom(a SmtAtom) (lhs, rhs string, isDiseq bool, err error) {
	if a.Kind == "eq" {
		l, r, ok := splitEquality(a.Expr)
		if !ok || l == "" || r == "" {
			return "", "", false, fmt.Errorf("eq atom %q must be 'lhs == rhs'", a.Expr)
		}
		return l, r, false, nil
	}
	if a.Kind == "neq" {
		l, r, ok := splitDiseq(a.Expr)
		if ok && l != "" && r != "" {
			return l, r, true, nil
		}
		l, r, ok = splitEquality(a.Expr)
		if ok && l != "" && r != "" {
			return l, r, false, nil
		}
		return "", "", false, fmt.Errorf("neq atom %q must be 'lhs != rhs'", a.Expr)
	}
	return "", "", false, fmt.Errorf("atom %d is not eq/neq (kind=%q)", a.Var, a.Kind)
}

func verifyEufLemma(l *TLemma, numVars int, atomMap map[int]SmtAtom) error {
	if l.Euf == nil {
		return fmt.Errorf("euf lemma missing euf payload")
	}
	if len(atomMap) == 0 {
		return fmt.Errorf("euf lemma requires atom definitions")
	}
	ep := l.Euf
	proven := map[eqPair]bool{}
	premiseSet := map[eqPair]bool{}
	var disEqAssumed []eqPair

	for _, p := range ep.Premises {
		if !checkLitInBounds(p, numVars) {
			return fmt.Errorf("euf premise literal %d out of bounds", p)
		}
		if !clauseContains(l.Clause, rup.Neg(p)) {
			return fmt.Errorf("euf premise %d not negated in lemma clause", p)
		}
		atom, ok := atomMap[rup.LitVar(p)]
		if !ok {
			return fmt.Errorf("euf premise %d missing atom definition", p)
		}
		lhs, rhs, isDiseq, err := parseEqAtom(atom)
		if err != nil {
			return err
		}
		pair := makeEqPair(lhs, rhs)
		effNeg := rup.LitNeg(p)
		if isDiseq {
			effNeg = !effNeg
		}
		if !effNeg {
			proven[pair] = true
			premiseSet[pair] = true
		} else {
			disEqAssumed = append(disEqAssumed, pair)
		}
	}

	stepPairs := make([]eqPair, len(ep.Steps))
	hasPair := func(p eqPair) bool {
		if p.a == p.b {
			return true
		}
		return proven[p]
	}
	for i, st := range ep.Steps {
		lhsN, rhsN := normTermKey(st.LHS), normTermKey(st.RHS)
		if lhsN == "" || rhsN == "" {
			return fmt.Errorf("euf step %d has empty term", i)
		}
		pair := makeEqPair(st.LHS, st.RHS)
		switch st.Kind {
		case "refl":
			if lhsN != rhsN {
				return fmt.Errorf("euf refl step %d: %q != %q", i, st.LHS, st.RHS)
			}
		case "premise":
			if !premiseSet[pair] {
				return fmt.Errorf("euf premise step %d: %q == %q is not in lemma premises", i, st.LHS, st.RHS)
			}
		case "sym":
			if len(st.From) != 1 || st.From[0] < 0 || st.From[0] >= i {
				return fmt.Errorf("euf sym step %d invalid antecedent", i)
			}
			if stepPairs[st.From[0]] != pair {
				return fmt.Errorf("euf sym step %d does not reverse step %d", i, st.From[0])
			}
		case "trans":
			if len(st.From) < 2 {
				return fmt.Errorf("euf trans step %d requires >= 2 antecedents", i)
			}
			cur := lhsN
			for _, idx := range st.From {
				if idx < 0 || idx >= i {
					return fmt.Errorf("euf trans step %d antecedent %d out of range", i, idx)
				}
				sp := stepPairs[idx]
				if sp.a == cur {
					cur = sp.b
				} else if sp.b == cur {
					cur = sp.a
				} else {
					return fmt.Errorf("euf trans step %d chain break at step %d (expected %q)", i, idx, cur)
				}
			}
			if cur != rhsN {
				return fmt.Errorf("euf trans step %d ends at %q, want %q", i, cur, rhsN)
			}
		case "cong":
			if st.Func == "" {
				return fmt.Errorf("euf cong step %d missing func", i)
			}
			le, err1 := parseKExpr(st.LHS)
			re, err2 := parseKExpr(st.RHS)
			if err1 != nil || err2 != nil || le.kind != keCall || re.kind != keCall || le.name != st.Func || re.name != st.Func {
				return fmt.Errorf("euf cong step %d terms must be calls to %q", i, st.Func)
			}
			if len(le.args) == 0 || len(le.args) != len(re.args) {
				return fmt.Errorf("euf cong step %d arity mismatch", i)
			}
			if len(st.From) > 0 && len(st.From) != len(le.args) {
				return fmt.Errorf("euf cong step %d from count %d != arity %d", i, len(st.From), len(le.args))
			}
			for j := range le.args {
				argPair := makeEqPair(formatKExprCanon(le.args[j]), formatKExprCanon(re.args[j]))
				if len(st.From) > 0 {
					idx := st.From[j]
					if idx == -1 {
						if argPair.a != argPair.b {
							return fmt.Errorf("euf cong step %d arg %d not reflexive", i, j)
						}
					} else if idx < 0 || idx >= i {
						return fmt.Errorf("euf cong step %d antecedent %d out of range", i, idx)
					} else if stepPairs[idx] != argPair {
						return fmt.Errorf("euf cong step %d arg %d mismatch against step %d", i, j, idx)
					}
				} else if !hasPair(argPair) {
					return fmt.Errorf("euf cong step %d arg %d equality not established", i, j)
				}
			}
		case "axiom":
			if lhsN != rhsN {
				return fmt.Errorf("euf axiom step %d cannot assert non-identical terms %q == %q", i, st.LHS, st.RHS)
			}
		default:
			return fmt.Errorf("euf step %d unknown kind %q", i, st.Kind)
		}
		proven[pair] = true
		stepPairs[i] = pair
	}

	if ep.ConclLit >= 0 {
		if !checkLitInBounds(ep.ConclLit, numVars) {
			return fmt.Errorf("euf concl_lit %d out of bounds", ep.ConclLit)
		}
		if !clauseContains(l.Clause, ep.ConclLit) {
			return fmt.Errorf("euf concl_lit %d not present in lemma clause", ep.ConclLit)
		}
		atom, ok := atomMap[rup.LitVar(ep.ConclLit)]
		if !ok {
			return fmt.Errorf("euf concl_lit %d missing atom definition", ep.ConclLit)
		}
		lhs, rhs, isDiseq, err := parseEqAtom(atom)
		if err != nil {
			return err
		}
		effNeg := rup.LitNeg(ep.ConclLit)
		if isDiseq {
			effNeg = !effNeg
		}
		if !effNeg {
			if !hasPair(makeEqPair(lhs, rhs)) {
				return fmt.Errorf("euf conclusion %s == %s was not derived", lhs, rhs)
			}
			return nil
		}
		// Negated equality conclusion: must contradict a proven equality.
		for _, dp := range disEqAssumed {
			if hasPair(dp) {
				return nil
			}
		}
		return fmt.Errorf("euf negated conclusion %d has no contradiction", ep.ConclLit)
	}
	// Conflict clause (ConclLit < 0): some assumed disequality must now be proven equal.
	for _, dp := range disEqAssumed {
		if hasPair(dp) {
			return nil
		}
	}
	return fmt.Errorf("euf conflict proof did not derive any contradiction against assumed disequalities")
}

func verifyBBSplitNode(node *BBSplitNode, vars []string, intVars map[string]bool, base []linConstraint, clause rup.Clause, atomMap map[int]SmtAtom, branchBounds []linConstraint, depth int) error {
	if depth > maxBBSplitDepth {
		return fmt.Errorf("bb_split tree depth exceeds limit %d", maxBBSplitDepth)
	}
	if node == nil {
		return fmt.Errorf("bb_split nil node")
	}
	if node.Left == nil && node.Right == nil {
		if node.Farkas == nil {
			return fmt.Errorf("bb_split leaf missing farkas certificate")
		}
		A, B, y, err := parseLinArithMatrix(node.Farkas)
		if err != nil {
			return fmt.Errorf("bb_split leaf: %w", err)
		}
		if len(A[0]) != len(vars) {
			return fmt.Errorf("bb_split leaf width %d != %d", len(A[0]), len(vars))
		}
		extra := append([]linConstraint(nil), base...)
		extra = append(extra, branchBounds...)
		for i := range A {
			if y[i].Sign() == 0 {
				continue
			}
			rStrict := i < len(node.Farkas.Strict) && node.Farkas.Strict[i]
			if err := checkRowJustifiedByLit(i, A[i], B[i], rStrict, vars, node.RowLits, clause, atomMap, extra); err != nil {
				return fmt.Errorf("bb_split leaf: %w", err)
			}
		}
		return nil
	}
	if node.Left == nil || node.Right == nil {
		return fmt.Errorf("bb_split internal node must have both left and right children")
	}
	if !intVars[node.Var] {
		return fmt.Errorf("bb_split cannot branch on non-integer variable %q", node.Var)
	}
	fl, err := parseBigInt(node.Floor)
	if err != nil {
		return fmt.Errorf("bb_split floor %q: %w", node.Floor, err)
	}
	leftBound := linConstraint{
		coeffs: map[string]*big.Rat{node.Var: big.NewRat(1, 1)},
		rhs:    new(big.Rat).SetInt(fl),
		strict: false,
	}
	ceil := new(big.Int).Add(fl, big.NewInt(1))
	rightBound := linConstraint{
		coeffs: map[string]*big.Rat{node.Var: big.NewRat(-1, 1)},
		rhs:    new(big.Rat).SetInt(new(big.Int).Neg(ceil)),
		strict: false,
	}
	leftBB := append(append([]linConstraint(nil), branchBounds...), leftBound)
	rightBB := append(append([]linConstraint(nil), branchBounds...), rightBound)
	if err := verifyBBSplitNode(node.Left, vars, intVars, base, clause, atomMap, leftBB, depth+1); err != nil {
		return err
	}
	return verifyBBSplitNode(node.Right, vars, intVars, base, clause, atomMap, rightBB, depth+1)
}

func verifyBBSplitLemma(l *TLemma, atomMap map[int]SmtAtom, intVars map[string]bool) error {
	if l.BBSplit == nil {
		return fmt.Errorf("bb_split lemma missing bb_split tree")
	}
	if len(atomMap) == 0 {
		return fmt.Errorf("bb_split lemma requires atom definitions")
	}
	if len(l.Vars) == 0 {
		return fmt.Errorf("bb_split lemma requires vars")
	}
	base := collectClauseConstraints(l.Clause, atomMap)
	return verifyBBSplitNode(l.BBSplit, l.Vars, intVars, base, l.Clause, atomMap, nil, 0)
}

func verifyCGCutLemma(l *TLemma, atomMap map[int]SmtAtom, globalIntVars map[string]bool) error {
	if l.CGCut == nil {
		return fmt.Errorf("cg_cut lemma missing cg_cut payload")
	}
	if len(atomMap) == 0 {
		return fmt.Errorf("cg_cut lemma requires atom definitions")
	}
	cg := l.CGCut
	m := len(cg.A)
	n := len(cg.Vars)
	if m == 0 || n == 0 || len(cg.B) != m || len(cg.Y) != m || len(cg.CutCoeffs) != n {
		return fmt.Errorf("cg_cut dimension mismatch")
	}
	if len(cg.Strict) > 0 && len(cg.Strict) != m {
		return fmt.Errorf("cg_cut strict length mismatch")
	}
	if len(cg.RowLits) > 0 && len(cg.RowLits) != m {
		return fmt.Errorf("cg_cut row_lits length mismatch")
	}
	intSet := map[string]bool{}
	for v := range globalIntVars {
		intSet[v] = true
	}
	for _, v := range cg.IntVars {
		if !globalIntVars[v] {
			return fmt.Errorf("cg_cut int_var %q is not declared in evidence int_vars", v)
		}
	}
	A := make([][]*big.Rat, m)
	B := make([]*big.Rat, m)
	y := make([]*big.Rat, m)
	hasStrictPos := false
	for i := 0; i < m; i++ {
		if len(cg.A[i]) != n {
			return fmt.Errorf("cg_cut row %d width %d != %d", i, len(cg.A[i]), n)
		}
		A[i] = make([]*big.Rat, n)
		for j := 0; j < n; j++ {
			r, err := parseRat(cg.A[i][j])
			if err != nil {
				return fmt.Errorf("cg_cut A[%d][%d]: %w", i, j, err)
			}
			A[i][j] = r
		}
		br, err := parseRat(cg.B[i])
		if err != nil {
			return fmt.Errorf("cg_cut B[%d]: %w", i, err)
		}
		B[i] = br
		yr, err := parseRat(cg.Y[i])
		if err != nil {
			return fmt.Errorf("cg_cut Y[%d]: %w", i, err)
		}
		if yr.Sign() < 0 {
			return fmt.Errorf("cg_cut negative weight y[%d]=%s", i, yr.RatString())
		}
		y[i] = yr
		if i < len(cg.Strict) && cg.Strict[i] && yr.Sign() > 0 {
			hasStrictPos = true
		}
	}
	// Verify every active row is justified by a negated literal in lemma.Clause.
	for i := 0; i < m; i++ {
		if y[i].Sign() == 0 {
			continue
		}
		rStrict := i < len(cg.Strict) && cg.Strict[i]
		if err := checkRowJustifiedByLit(i, A[i], B[i], rStrict, cg.Vars, cg.RowLits, l.Clause, atomMap, nil); err != nil {
			return fmt.Errorf("cg_cut: %w", err)
		}
	}
	cutCoeffs := make([]*big.Rat, n)
	cutMap := map[string]*big.Rat{}
	for j := 0; j < n; j++ {
		cj, err := parseRat(cg.CutCoeffs[j])
		if err != nil {
			return fmt.Errorf("cg_cut cut_coeffs[%d]: %w", j, err)
		}
		if !cj.IsInt() {
			return fmt.Errorf("cg_cut coefficient %s for %s is not an integer", cj.RatString(), cg.Vars[j])
		}
		acc := new(big.Rat)
		for i := 0; i < m; i++ {
			if y[i].Sign() != 0 && A[i][j].Sign() != 0 {
				acc.Add(acc, new(big.Rat).Mul(y[i], A[i][j]))
			}
		}
		if acc.Cmp(cj) != 0 {
			return fmt.Errorf("cg_cut y^T A[%d]=%s != cut_coeffs[%d]=%s", j, acc.RatString(), j, cj.RatString())
		}
		if cj.Sign() != 0 && !intSet[cg.Vars[j]] {
			return fmt.Errorf("cg_cut variable %q has nonzero coeff %s but is not declared integer", cg.Vars[j], cj.RatString())
		}
		cutCoeffs[j] = cj
		if cj.Sign() != 0 {
			cutMap[cg.Vars[j]] = cj
		}
	}
	yB := new(big.Rat)
	for i := 0; i < m; i++ {
		if y[i].Sign() != 0 && B[i].Sign() != 0 {
			yB.Add(yB, new(big.Rat).Mul(y[i], B[i]))
		}
	}
	tightRHS := ratFloor(yB)
	if hasStrictPos && yB.IsInt() {
		tightRHS.Sub(tightRHS, big.NewInt(1))
	}
	cutRHS, err := parseRat(cg.CutRHS)
	if err != nil {
		return fmt.Errorf("cg_cut cut_rhs: %w", err)
	}
	if !cutRHS.IsInt() {
		return fmt.Errorf("cg_cut cut_rhs %s is not an integer", cutRHS.RatString())
	}
	if cutRHS.Num().Cmp(tightRHS) < 0 {
		return fmt.Errorf("cg_cut invalid RHS %s < tight floor %s", cutRHS.RatString(), tightRHS.String())
	}
	// Verify lemma.Clause actually carries the derived cut literal (positive in clause).
	cutLitFound := false
	for _, lit := range l.Clause {
		atom, ok := atomMap[rup.LitVar(lit)]
		if !ok {
			continue
		}
		cs, err := atomConstraintsWhenAssumed(atom, !rup.LitNeg(lit))
		if err != nil {
			continue
		}
		for _, c := range cs {
			if linRowMatchesConstraint(cutCoeffs, cutRHS, false, cg.Vars, c) {
				cutLitFound = true
				break
			}
		}
		if cutLitFound {
			break
		}
	}
	if !cutLitFound {
		return fmt.Errorf("cg_cut derived inequality is not present in lemma clause")
	}
	return nil
}

func clauseKey(c rup.Clause) string {
	cp := make([]int, len(c))
	for i, l := range c {
		cp[i] = int(l)
	}
	sort.Ints(cp)
	parts := make([]string, len(cp))
	for i, v := range cp {
		parts[i] = strconv.Itoa(v)
	}
	return strings.Join(parts, ",")
}

func verifyBVBlastLemma(l *TLemma, numVars int, orig []rup.Clause) error {
	if l.BVBlast == nil {
		return fmt.Errorf("bv_blast lemma missing bv_blast payload")
	}
	bvb := l.BVBlast
	if bvb.NumVars < numVars || bvb.NumVars > 1_000_000 {
		return fmt.Errorf("bv_blast num_vars %d out of range [%d, 1000000]", bvb.NumVars, numVars)
	}
	allowedBase := map[string]bool{}
	for _, c := range orig {
		allowedBase[clauseKey(c)] = true
	}
	for _, lit := range l.Clause {
		if !checkLitInBounds(lit, numVars) {
			return fmt.Errorf("bv_blast clause lit %d out of range", lit)
		}
		allowedBase[clauseKey(rup.Clause{rup.Neg(lit)})] = true
	}
	for i, c := range bvb.Clauses {
		if len(c) == 0 {
			return fmt.Errorf("bv_blast clause %d is empty (forged trivial UNSAT)", i)
		}
		for _, lit := range c {
			if !checkLitInBounds(lit, bvb.NumVars) {
				return fmt.Errorf("bv_blast clause %d lit %d out of range", i, lit)
			}
			if rup.LitVar(lit) >= numVars {
				return fmt.Errorf("bv_blast clause %d uses unconstrained auxiliary variable %d (no verified Tseitin gate definition)", i, rup.LitVar(lit))
			}
		}
		if !allowedBase[clauseKey(c)] {
			return fmt.Errorf("bv_blast clause %d is not in orig or negated lemma clause", i)
		}
	}
	return rup.VerifyUNSAT(bvb.NumVars, bvb.Clauses, bvb.Trace)
}

func verifySmtUnsat(o *Obligation) error {
	if o.Status != StatusProved && o.Status != StatusRefuted {
		return certErr(errCertPromotionForbidden, o.ID, fmt.Sprintf("SmtUnsat status must be PROVED or REFUTED, got %s", o.Status))
	}
	upperGoal := strings.ToUpper(strings.TrimSpace(o.Goal))
	if o.Status == StatusProved && (upperGoal == "SAT" || strings.HasPrefix(upperGoal, "SAT:") || strings.HasPrefix(upperGoal, "SAT ")) {
		return certErr(errCertInvalid, o.ID, fmt.Sprintf("SmtUnsat PROVED conflicts with SAT goal %q", o.Goal))
	}
	var ev SmtUnsatEvidence
	if err := decodeEvidence(o, &ev); err != nil {
		return err
	}
	if ev.NumVars < 0 || ev.NumVars > 1_000_000 {
		return certErr(errCertInvalid, o.ID, fmt.Sprintf("SmtUnsat invalid num_vars %d", ev.NumVars))
	}
	atomMap := make(map[int]SmtAtom, len(ev.Atoms))
	for _, a := range ev.Atoms {
		if a.Var < 0 || a.Var >= ev.NumVars {
			return certErr(errCertInvalid, o.ID, fmt.Sprintf("SmtUnsat atom var %d out of range", a.Var))
		}
		if _, dup := atomMap[a.Var]; dup {
			return certErr(errCertInvalid, o.ID, fmt.Sprintf("SmtUnsat duplicate atom for var %d", a.Var))
		}
		atomMap[a.Var] = a
	}
	intVars := map[string]bool{}
	for _, v := range ev.IntVars {
		intVars[v] = true
	}
	combined := make([]rup.Clause, 0, len(ev.Clauses)+len(ev.Lemmas))
	combined = append(combined, ev.Clauses...)
	for i := range ev.Lemmas {
		l := &ev.Lemmas[i]
		for _, lit := range l.Clause {
			if !checkLitInBounds(lit, ev.NumVars) {
				return certErr(errCertInvalid, o.ID, fmt.Sprintf("SmtUnsat lemma %d lit %d out of range", i, lit))
			}
		}
		var err error
		switch l.Theory {
		case "farkas":
			err = verifyFarkasLemma(l, atomMap)
		case "euf":
			err = verifyEufLemma(l, ev.NumVars, atomMap)
		case "bb_split":
			err = verifyBBSplitLemma(l, atomMap, intVars)
		case "cg_cut":
			err = verifyCGCutLemma(l, atomMap, intVars)
		case "bv_blast":
			err = verifyBVBlastLemma(l, ev.NumVars, ev.Clauses)
		default:
			err = fmt.Errorf("unknown TLemma theory %q", l.Theory)
		}
		if err != nil {
			return certErr(errCertInvalid, o.ID, fmt.Sprintf("SmtUnsat lemma %d (%s): %v", i, l.Theory, err))
		}
		combined = append(combined, l.Clause)
	}
	if err := rup.VerifyUNSAT(ev.NumVars, combined, ev.Trace); err != nil {
		return certErr(errCertInvalid, o.ID, fmt.Sprintf("SmtUnsat RUP verification failed: %v", err))
	}
	return nil
}

func verifySmtModel(o *Obligation) error {
	if o.Status != StatusProved && o.Status != StatusRefuted {
		return certErr(errCertPromotionForbidden, o.ID, fmt.Sprintf("SmtModel status must be PROVED or REFUTED, got %s", o.Status))
	}
	var ev SmtModelEvidence
	if err := decodeEvidence(o, &ev); err != nil {
		return err
	}
	if err := rup.VerifyModel(ev.NumVars, ev.Clauses, ev.Model); err != nil {
		return certErr(errCertInvalid, o.ID, fmt.Sprintf("SmtModel SAT check failed: %v", err))
	}
	ratEnv := make(map[string]*big.Rat, len(ev.RatEnv))
	for k, v := range ev.RatEnv {
		r, err := parseRat(v)
		if err != nil {
			return certErr(errCertInvalid, o.ID, fmt.Sprintf("SmtModel rat_env[%q]: %v", k, err))
		}
		ratEnv[k] = r
	}
	intVarSet := make(map[string]bool, len(ev.IntVars))
	for _, iv := range ev.IntVars {
		r, ok := ratEnv[iv]
		if !ok {
			return certErr(errCertInvalid, o.ID, fmt.Sprintf("SmtModel int_var %q missing from rat_env", iv))
		}
		if !r.IsInt() {
			return certErr(errCertInvalid, o.ID, fmt.Sprintf("SmtModel int_var %q has non-integer value %s", iv, r.RatString()))
		}
		intVarSet[iv] = true
	}
	// Build disjoint EUF equivalence classes and check full transitive congruence closure
	// (including nested function-application subterms not explicitly listed in euf_classes).
	classID := map[string]int{}
	valToClass := map[string]int{}
	seenCall := map[string]bool{}
	var callTerms []*kExpr
	var collectCalls func(e *kExpr)
	collectCalls = func(e *kExpr) {
		if e == nil {
			return
		}
		if e.kind == keCall {
			ck := formatKExprCanon(e)
			if !seenCall[ck] {
				seenCall[ck] = true
				callTerms = append(callTerms, e)
			}
			for _, a := range e.args {
				collectCalls(a)
			}
			return
		}
		collectCalls(e.lhs)
		collectCalls(e.rhs)
		for _, a := range e.args {
			collectCalls(a)
		}
	}
	ufParent := map[string]string{}
	var ufFind func(k string) string
	ufFind = func(k string) string {
		p, ok := ufParent[k]
		if !ok {
			ufParent[k] = k
			return k
		}
		if p != k {
			ufParent[k] = ufFind(p)
		}
		return ufParent[k]
	}
	ufUnion := func(a, b string) bool {
		ra, rb := ufFind(a), ufFind(b)
		if ra == rb {
			return false
		}
		ufParent[ra] = rb
		return true
	}
	ratTermRep := map[string]string{}
	registerRatTerm := func(key string, rv *big.Rat) {
		vk := rv.RatString()
		if rep, ok := ratTermRep[vk]; ok {
			ufUnion(rep, key)
		} else {
			ratTermRep[vk] = key
		}
	}
	for ci, cls := range ev.EufClasses {
		if len(cls) == 0 {
			return certErr(errCertInvalid, o.ID, fmt.Sprintf("SmtModel euf_classes[%d] is empty", ci))
		}
		var classVal *big.Rat
		var classValTerm string
		var firstKey string
		for ti, raw := range cls {
			key := normTermKey(raw)
			if prev, exists := classID[key]; exists && prev != ci {
				return certErr(errCertInvalid, o.ID, fmt.Sprintf("SmtModel term %q appears in multiple EUF classes (%d and %d)", raw, prev, ci))
			}
			classID[key] = ci
			if ti == 0 {
				firstKey = key
				ufFind(key)
			} else {
				ufUnion(firstKey, key)
			}
			if e, err := parseKExpr(raw); err == nil {
				collectCalls(e)
				if rv, rerr := evalRatExpr(e, ratEnv); rerr == nil {
					if classVal == nil {
						classVal = rv
						classValTerm = raw
						valKey := rv.RatString()
						if prevCI, exists := valToClass[valKey]; exists && prevCI != ci {
							return certErr(errCertInvalid, o.ID, fmt.Sprintf("SmtModel EUF classes %d and %d both contain rational value %s", prevCI, ci, valKey))
						}
						valToClass[valKey] = ci
					} else if classVal.Cmp(rv) != 0 {
						return certErr(errCertInvalid, o.ID, fmt.Sprintf("SmtModel EUF class %d equates %q (%s) and %q (%s) with unequal rational values", ci, classValTerm, classVal.RatString(), raw, rv.RatString()))
					}
					registerRatTerm(key, rv)
				}
			}
		}
	}
	// Also collect nested call terms referenced in eq/neq atoms so unlisted terms participate in congruence closure.
	for _, a := range ev.Atoms {
		if a.Kind != "eq" && a.Kind != "neq" {
			continue
		}
		lhs, rhs, _, err := parseEqAtom(a)
		if err != nil {
			continue
		}
		if le, err1 := parseKExpr(lhs); err1 == nil {
			collectCalls(le)
			if rv, rerr := evalRatExpr(le, ratEnv); rerr == nil {
				registerRatTerm(formatKExprCanon(le), rv)
			}
		}
		if re, err2 := parseKExpr(rhs); err2 == nil {
			collectCalls(re)
			if rv, rerr := evalRatExpr(re, ratEnv); rerr == nil {
				registerRatTerm(formatKExprCanon(re), rv)
			}
		}
	}
	// Fixed-point congruence closure across all collected function calls (including nested subterms).
	for changed := true; changed; {
		changed = false
		for i := 0; i < len(callTerms); i++ {
			for j := i + 1; j < len(callTerms); j++ {
				a, b := callTerms[i], callTerms[j]
				if a.name != b.name || len(a.args) != len(b.args) {
					continue
				}
				argsEq := true
				for k := range a.args {
					if ufFind(formatKExprCanon(a.args[k])) != ufFind(formatKExprCanon(b.args[k])) {
						argsEq = false
						break
					}
				}
				if argsEq && ufUnion(formatKExprCanon(a), formatKExprCanon(b)) {
					changed = true
				}
			}
		}
	}
	// Verify distinct declared EUF classes were never merged by congruence closure.
	rootToDeclared := map[string]int{}
	for key, ci := range classID {
		r := ufFind(key)
		if prev, ok := rootToDeclared[r]; ok && prev != ci {
			return certErr(errCertInvalid, o.ID, fmt.Sprintf("SmtModel EUF congruence violated: classes %d and %d forced equal", prev, ci))
		}
		rootToDeclared[r] = ci
	}
	// Verify distinct rational values were never merged by congruence closure.
	rootToRat := map[string]string{}
	for vk, rep := range ratTermRep {
		r := ufFind(rep)
		if prev, ok := rootToRat[r]; ok && prev != vk {
			return certErr(errCertInvalid, o.ID, fmt.Sprintf("SmtModel EUF congruence violated: rational values %s and %s forced equal", prev, vk))
		}
		rootToRat[r] = vk
	}
	termsEqual := func(u, v string) bool {
		nu, nv := normTermKey(u), normTermKey(v)
		if nu == nv {
			return true
		}
		return ufFind(nu) == ufFind(nv)
	}
	seenAtomVar := make(map[int]bool, len(ev.Atoms))
	for i, a := range ev.Atoms {
		if a.Var < 0 || a.Var >= ev.NumVars {
			return certErr(errCertInvalid, o.ID, fmt.Sprintf("SmtModel atom %d var %d out of range", i, a.Var))
		}
		if seenAtomVar[a.Var] {
			return certErr(errCertInvalid, o.ID, fmt.Sprintf("SmtModel duplicate atom var %d at atom %d", a.Var, i))
		}
		seenAtomVar[a.Var] = true
		truth := ev.Model[a.Var]
		switch a.Kind {
		case "bool":
			// Verified by rup.VerifyModel.
		case "lra", "lia":
			e, err := parseKExpr(a.Expr)
			if err != nil {
				return certErr(errCertInvalid, o.ID, fmt.Sprintf("SmtModel atom %d invalid expr: %v", i, err))
			}
			if a.Kind == "lia" {
				vars := map[string]bool{}
				collectVars(e, vars)
				for v := range vars {
					if !intVarSet[v] {
						return certErr(errCertInvalid, o.ID, fmt.Sprintf("SmtModel lia atom %d var %q missing from int_vars", i, v))
					}
				}
			}
			got, err := evalBoolExpr(e, ratEnv)
			if err != nil {
				return certErr(errCertInvalid, o.ID, fmt.Sprintf("SmtModel atom %d eval failed: %v", i, err))
			}
			if got != truth {
				return certErr(errCertInvalid, o.ID, fmt.Sprintf("SmtModel atom %d (%s) evaluates to %v, model has %v", i, a.Expr, got, truth))
			}
		case "eq", "neq":
			lhs, rhs, isDiseq, err := parseEqAtom(a)
			if err != nil {
				return certErr(errCertInvalid, o.ID, fmt.Sprintf("SmtModel atom %d: %v", i, err))
			}
			var eq bool
			le, err1 := parseKExpr(lhs)
			re, err2 := parseKExpr(rhs)
			if err1 == nil && err2 == nil {
				lv, e1 := evalRatExpr(le, ratEnv)
				rv, e2 := evalRatExpr(re, ratEnv)
				if e1 == nil && e2 == nil {
					eq = lv.Cmp(rv) == 0
				} else {
					eq = termsEqual(lhs, rhs)
				}
			} else {
				eq = termsEqual(lhs, rhs)
			}
			got := eq
			if isDiseq {
				got = !eq
			}
			if got != truth {
				return certErr(errCertInvalid, o.ID, fmt.Sprintf("SmtModel eq atom %d (%s) evaluates to %v, model has %v", i, a.Expr, got, truth))
			}
		case "bv":
			return certErr(errCertInvalid, o.ID, fmt.Sprintf("SmtModel atom %d: bitvector ('bv') atoms cannot be evaluated via rational arithmetic", i))
		default:
			return certErr(errCertInvalid, o.ID, fmt.Sprintf("SmtModel atom %d unknown kind %q", i, a.Kind))
		}
	}
	return nil
}

// ============================================================================
// 5. RuleMatCert (exact Q linear algebra + outward-rounded Krawczyk)
// ============================================================================

func parseRatMatrix(raw [][]string, name string) ([][]*big.Rat, int, int, error) {
	rows := len(raw)
	if rows == 0 || rows > maxMatrixDim {
		return nil, 0, 0, fmt.Errorf("%s row count %d out of range [1, %d]", name, rows, maxMatrixDim)
	}
	cols := len(raw[0])
	if cols == 0 || cols > maxMatrixDim {
		return nil, 0, 0, fmt.Errorf("%s col count %d out of range [1, %d]", name, cols, maxMatrixDim)
	}
	M := make([][]*big.Rat, rows)
	for i := 0; i < rows; i++ {
		if len(raw[i]) != cols {
			return nil, 0, 0, fmt.Errorf("%s row %d width %d != %d", name, i, len(raw[i]), cols)
		}
		M[i] = make([]*big.Rat, cols)
		for j := 0; j < cols; j++ {
			r, err := parseRat(raw[i][j])
			if err != nil {
				return nil, 0, 0, fmt.Errorf("%s[%d][%d]: %w", name, i, j, err)
			}
			M[i][j] = r
		}
	}
	return M, rows, cols, nil
}

func parseRatVec(raw []string, name string) ([]*big.Rat, error) {
	out := make([]*big.Rat, len(raw))
	for i, s := range raw {
		r, err := parseRat(s)
		if err != nil {
			return nil, fmt.Errorf("%s[%d]: %w", name, i, err)
		}
		out[i] = r
	}
	return out, nil
}

func kMatMulRat(A, B [][]*big.Rat) [][]*big.Rat {
	m, k, n := len(A), len(B), len(B[0])
	C := make([][]*big.Rat, m)
	for i := 0; i < m; i++ {
		C[i] = make([]*big.Rat, n)
		for j := 0; j < n; j++ {
			acc := new(big.Rat)
			for p := 0; p < k; p++ {
				if A[i][p].Sign() != 0 && B[p][j].Sign() != 0 {
					acc.Add(acc, new(big.Rat).Mul(A[i][p], B[p][j]))
				}
			}
			C[i][j] = acc
		}
	}
	return C
}

func kMatIsIdentityRat(M [][]*big.Rat) bool {
	n := len(M)
	one := big.NewRat(1, 1)
	for i := 0; i < n; i++ {
		if len(M[i]) != n {
			return false
		}
		for j := 0; j < n; j++ {
			if i == j {
				if M[i][j].Cmp(one) != 0 {
					return false
				}
			} else if M[i][j].Sign() != 0 {
				return false
			}
		}
	}
	return true
}

func kMatDetRat(src [][]*big.Rat) (*big.Rat, error) {
	n := len(src)
	M := make([][]*big.Rat, n)
	for i := 0; i < n; i++ {
		M[i] = make([]*big.Rat, n)
		for j := 0; j < n; j++ {
			M[i][j] = new(big.Rat).Set(src[i][j])
		}
	}
	det := big.NewRat(1, 1)
	for col := 0; col < n; col++ {
		piv := -1
		for r := col; r < n; r++ {
			if M[r][col].Sign() != 0 {
				piv = r
				break
			}
		}
		if piv < 0 {
			return new(big.Rat), nil
		}
		if piv != col {
			M[col], M[piv] = M[piv], M[col]
			det.Neg(det)
		}
		pv := M[col][col]
		det.Mul(det, pv)
		for r := col + 1; r < n; r++ {
			if M[r][col].Sign() == 0 {
				continue
			}
			f := new(big.Rat).Quo(M[r][col], pv)
			for c := col; c < n; c++ {
				M[r][c].Sub(M[r][c], new(big.Rat).Mul(f, M[col][c]))
			}
		}
	}
	return det, nil
}

func kMatRankRat(src [][]*big.Rat) int {
	m := len(src)
	if m == 0 {
		return 0
	}
	n := len(src[0])
	M := make([][]*big.Rat, m)
	for i := 0; i < m; i++ {
		M[i] = make([]*big.Rat, n)
		for j := 0; j < n; j++ {
			M[i][j] = new(big.Rat).Set(src[i][j])
		}
	}
	rank := 0
	for col := 0; col < n && rank < m; col++ {
		piv := -1
		for r := rank; r < m; r++ {
			if M[r][col].Sign() != 0 {
				piv = r
				break
			}
		}
		if piv < 0 {
			continue
		}
		M[rank], M[piv] = M[piv], M[rank]
		pv := M[rank][col]
		for r := rank + 1; r < m; r++ {
			if M[r][col].Sign() == 0 {
				continue
			}
			f := new(big.Rat).Quo(M[r][col], pv)
			for c := col; c < n; c++ {
				M[r][c].Sub(M[r][c], new(big.Rat).Mul(f, M[rank][c]))
			}
		}
		rank++
	}
	return rank
}

func kMatInvRat(src [][]*big.Rat) ([][]*big.Rat, error) {
	n := len(src)
	aug := make([][]*big.Rat, n)
	for i := 0; i < n; i++ {
		aug[i] = make([]*big.Rat, 2*n)
		for j := 0; j < n; j++ {
			aug[i][j] = new(big.Rat).Set(src[i][j])
			if i == j {
				aug[i][n+j] = big.NewRat(1, 1)
			} else {
				aug[i][n+j] = new(big.Rat)
			}
		}
	}
	for col := 0; col < n; col++ {
		piv := -1
		for r := col; r < n; r++ {
			if aug[r][col].Sign() != 0 {
				piv = r
				break
			}
		}
		if piv < 0 {
			return nil, fmt.Errorf("singular matrix")
		}
		if piv != col {
			aug[col], aug[piv] = aug[piv], aug[col]
		}
		pv := new(big.Rat).Set(aug[col][col])
		for c := 0; c < 2*n; c++ {
			aug[col][c].Quo(aug[col][c], pv)
		}
		for r := 0; r < n; r++ {
			if r == col || aug[r][col].Sign() == 0 {
				continue
			}
			f := new(big.Rat).Set(aug[r][col])
			for c := 0; c < 2*n; c++ {
				aug[r][c].Sub(aug[r][c], new(big.Rat).Mul(f, aug[col][c]))
			}
		}
	}
	inv := make([][]*big.Rat, n)
	for i := 0; i < n; i++ {
		inv[i] = aug[i][n:]
	}
	return inv, nil
}

func verifyLU(A [][]*big.Rat, lu *MatLUWitness) (*big.Rat, error) {
	if lu == nil {
		return nil, fmt.Errorf("missing LU witness")
	}
	n := len(A)
	if n == 0 || len(A[0]) != n {
		return nil, fmt.Errorf("LU requires square matrix")
	}
	if len(lu.P) != n {
		return nil, fmt.Errorf("LU permutation length %d != %d", len(lu.P), n)
	}
	seen := make([]bool, n)
	for i, p := range lu.P {
		if p < 0 || p >= n || seen[p] {
			return nil, fmt.Errorf("LU invalid permutation entry P[%d]=%d", i, p)
		}
		seen[p] = true
	}
	invCount := 0
	for i := 0; i < n; i++ {
		for j := i + 1; j < n; j++ {
			if lu.P[i] > lu.P[j] {
				invCount++
			}
		}
	}
	L, lr, lc, err := parseRatMatrix(lu.L, "L")
	if err != nil || lr != n || lc != n {
		return nil, fmt.Errorf("LU invalid L matrix: %v", err)
	}
	U, ur, uc, err := parseRatMatrix(lu.U, "U")
	if err != nil || ur != n || uc != n {
		return nil, fmt.Errorf("LU invalid U matrix: %v", err)
	}
	one := big.NewRat(1, 1)
	for i := 0; i < n; i++ {
		if L[i][i].Cmp(one) != 0 {
			return nil, fmt.Errorf("LU L[%d][%d]=%s != 1", i, i, L[i][i].RatString())
		}
		for j := i + 1; j < n; j++ {
			if L[i][j].Sign() != 0 {
				return nil, fmt.Errorf("LU L[%d][%d]=%s != 0 (not lower triangular)", i, j, L[i][j].RatString())
			}
		}
		for j := 0; j < i; j++ {
			if U[i][j].Sign() != 0 {
				return nil, fmt.Errorf("LU U[%d][%d]=%s != 0 (not upper triangular)", i, j, U[i][j].RatString())
			}
		}
	}
	LU := kMatMulRat(L, U)
	for i := 0; i < n; i++ {
		pi := lu.P[i]
		for j := 0; j < n; j++ {
			if LU[i][j].Cmp(A[pi][j]) != 0 {
				return nil, fmt.Errorf("LU mismatch at (%d,%d): (L*U)=%s != (P*A)=%s", i, j, LU[i][j].RatString(), A[pi][j].RatString())
			}
		}
	}
	det := big.NewRat(1, 1)
	if invCount%2 == 1 {
		det.Neg(det)
	}
	for i := 0; i < n; i++ {
		det.Mul(det, U[i][i])
	}
	return det, nil
}

func verifyKrawczyk(o *Obligation, ev *MatCertEvidence) error {
	if o.Status != StatusCertified {
		return certErr(errCertPromotionForbidden, o.ID, fmt.Sprintf("MatCert krawczyk MUST have status CERTIFIED, got %s", o.Status))
	}
	prec := ev.Prec
	if prec == 0 {
		prec = defaultKrawczykPrec
	}
	if prec < minIntervalPrec || prec > maxIntervalPrec {
		return certErr(errCertInvalid, o.ID, fmt.Sprintf("MatCert krawczyk prec=%d out of range [%d, %d]", prec, minIntervalPrec, maxIntervalPrec))
	}
	n := len(ev.AIv)
	if n == 0 || n > maxMatrixDim || len(ev.BIv) != n || len(ev.XBox) != n {
		return certErr(errCertInvalid, o.ID, "MatCert krawczyk dimension mismatch")
	}
	parseIv := func(pair [2]string, label string) (kIv, *big.Rat, *big.Rat, error) {
		lo, err := parseRat(pair[0])
		if err != nil {
			return kIv{}, nil, nil, fmt.Errorf("%s lo: %w", label, err)
		}
		hi, err := parseRat(pair[1])
		if err != nil {
			return kIv{}, nil, nil, fmt.Errorf("%s hi: %w", label, err)
		}
		if lo.Cmp(hi) > 0 {
			return kIv{}, nil, nil, fmt.Errorf("%s lo > hi", label)
		}
		return kIvHull(lo, hi, prec), lo, hi, nil
	}
	AIv := make([][]kIv, n)
	AMid := make([][]*big.Rat, n)
	half := big.NewRat(1, 2)
	for i := 0; i < n; i++ {
		if len(ev.AIv[i]) != n {
			return certErr(errCertInvalid, o.ID, fmt.Sprintf("MatCert krawczyk row %d width != %d", i, n))
		}
		AIv[i] = make([]kIv, n)
		AMid[i] = make([]*big.Rat, n)
		for j := 0; j < n; j++ {
			iv, lo, hi, err := parseIv(ev.AIv[i][j], fmt.Sprintf("a_iv[%d][%d]", i, j))
			if err != nil {
				return certErr(errCertInvalid, o.ID, err.Error())
			}
			AIv[i][j] = iv
			AMid[i][j] = new(big.Rat).Mul(new(big.Rat).Add(lo, hi), half)
		}
	}
	BIv := make([]kIv, n)
	XBox := make([]kIv, n)
	xMid := make([]kIv, n)
	for i := 0; i < n; i++ {
		biv, _, _, err := parseIv(ev.BIv[i], fmt.Sprintf("b_iv[%d]", i))
		if err != nil {
			return certErr(errCertInvalid, o.ID, err.Error())
		}
		BIv[i] = biv
		xiv, xlo, xhi, err := parseIv(ev.XBox[i], fmt.Sprintf("x_box[%d]", i))
		if err != nil {
			return certErr(errCertInvalid, o.ID, err.Error())
		}
		XBox[i] = xiv
		mid := new(big.Rat).Mul(new(big.Rat).Add(xlo, xhi), half)
		xMid[i] = kIvFromRat(mid, prec)
	}
	var Rrat [][]*big.Rat
	var err error
	if len(ev.RApprox) > 0 {
		Rrat, _, _, err = parseRatMatrix(ev.RApprox, "r_approx")
		if err != nil || len(Rrat) != n || len(Rrat[0]) != n {
			return certErr(errCertInvalid, o.ID, fmt.Sprintf("MatCert krawczyk invalid r_approx: %v", err))
		}
	} else {
		Rrat, err = kMatInvRat(AMid)
		if err != nil {
			return certErr(errCertInvalid, o.ID, fmt.Sprintf("MatCert krawczyk mid(A) inversion failed: %v", err))
		}
	}
	R := make([][]kIv, n)
	for i := 0; i < n; i++ {
		R[i] = make([]kIv, n)
		for j := 0; j < n; j++ {
			R[i][j] = kIvFromRat(Rrat[i][j], prec)
		}
	}
	// res = A * xMid - b
	res := make([]kIv, n)
	for i := 0; i < n; i++ {
		acc := kIvFromInt(0, prec)
		for j := 0; j < n; j++ {
			p, err := kIvMul(AIv[i][j], xMid[j])
			if err != nil {
				return certErr(errCertInvalid, o.ID, err.Error())
			}
			acc, err = kIvAdd(acc, p)
			if err != nil {
				return certErr(errCertInvalid, o.ID, err.Error())
			}
		}
		res[i], err = kIvSub(acc, BIv[i])
		if err != nil {
			return certErr(errCertInvalid, o.ID, err.Error())
		}
	}
	// dx = XBox - xMid
	dx := make([]kIv, n)
	for i := 0; i < n; i++ {
		dx[i], err = kIvSub(XBox[i], xMid[i])
		if err != nil {
			return certErr(errCertInvalid, o.ID, err.Error())
		}
	}
	// K[i] = xMid[i] - (R*res)[i] + ((I - R*A)*dx)[i]
	for i := 0; i < n; i++ {
		rRes := kIvFromInt(0, prec)
		for j := 0; j < n; j++ {
			p, err := kIvMul(R[i][j], res[j])
			if err != nil {
				return certErr(errCertInvalid, o.ID, err.Error())
			}
			rRes, err = kIvAdd(rRes, p)
			if err != nil {
				return certErr(errCertInvalid, o.ID, err.Error())
			}
		}
		corr := kIvFromInt(0, prec)
		for j := 0; j < n; j++ {
			ra := kIvFromInt(0, prec)
			for k := 0; k < n; k++ {
				p, err := kIvMul(R[i][k], AIv[k][j])
				if err != nil {
					return certErr(errCertInvalid, o.ID, err.Error())
				}
				ra, err = kIvAdd(ra, p)
				if err != nil {
					return certErr(errCertInvalid, o.ID, err.Error())
				}
			}
			id := kIvFromInt(0, prec)
			if i == j {
				id = kIvFromInt(1, prec)
			}
			eij, err := kIvSub(id, ra)
			if err != nil {
				return certErr(errCertInvalid, o.ID, err.Error())
			}
			term, err := kIvMul(eij, dx[j])
			if err != nil {
				return certErr(errCertInvalid, o.ID, err.Error())
			}
			corr, err = kIvAdd(corr, term)
			if err != nil {
				return certErr(errCertInvalid, o.ID, err.Error())
			}
		}
		ki, err := kIvSub(xMid[i], rRes)
		if err != nil {
			return certErr(errCertInvalid, o.ID, err.Error())
		}
		ki, err = kIvAdd(ki, corr)
		if err != nil {
			return certErr(errCertInvalid, o.ID, err.Error())
		}
		// Strict containment K(X) ⊆_strict X
		if ki.lo.Cmp(XBox[i].lo) <= 0 || ki.hi.Cmp(XBox[i].hi) >= 0 {
			return certErr(errCertInvalid, o.ID, fmt.Sprintf("MatCert krawczyk failed strict inclusion at index %d: K=[%s,%s] not strictly inside X=[%s,%s]", i, fmtIvBound(ki.lo), fmtIvBound(ki.hi), fmtIvBound(XBox[i].lo), fmtIvBound(XBox[i].hi)))
		}
	}
	return nil
}

func verifyMatCert(o *Obligation) error {
	var ev MatCertEvidence
	if err := decodeEvidence(o, &ev); err != nil {
		return err
	}
	if ev.Op == "krawczyk" {
		return verifyKrawczyk(o, &ev)
	}
	if o.Status != StatusProved {
		return certErr(errCertPromotionForbidden, o.ID, fmt.Sprintf("MatCert %s requires status PROVED, got %s", ev.Op, o.Status))
	}
	A, m, n, err := parseRatMatrix(ev.A, "a")
	if err != nil {
		return certErr(errCertInvalid, o.ID, fmt.Sprintf("MatCert %s: %v", ev.Op, err))
	}
	switch ev.Op {
	case "inv":
		if m != n {
			return certErr(errCertInvalid, o.ID, "MatCert inv requires square matrix")
		}
		B, br, bc, err := parseRatMatrix(ev.B, "b")
		if err != nil || br != n || bc != n {
			return certErr(errCertInvalid, o.ID, fmt.Sprintf("MatCert inv invalid B: %v", err))
		}
		if !kMatIsIdentityRat(kMatMulRat(A, B)) || !kMatIsIdentityRat(kMatMulRat(B, A)) {
			return certErr(errCertInvalid, o.ID, "MatCert inv failed: A*B != I")
		}
		return nil
	case "solve":
		b, err := parseRatVec(ev.RHS, "rhs")
		if err != nil || len(b) != m {
			return certErr(errCertInvalid, o.ID, fmt.Sprintf("MatCert solve invalid rhs: %v", err))
		}
		x, err := parseRatVec(ev.X, "x")
		if err != nil || len(x) != n {
			return certErr(errCertInvalid, o.ID, fmt.Sprintf("MatCert solve invalid x: %v", err))
		}
		for i := 0; i < m; i++ {
			acc := new(big.Rat)
			for j := 0; j < n; j++ {
				acc.Add(acc, new(big.Rat).Mul(A[i][j], x[j]))
			}
			if acc.Cmp(b[i]) != 0 {
				return certErr(errCertInvalid, o.ID, fmt.Sprintf("MatCert solve mismatch at row %d: %s != %s", i, acc.RatString(), b[i].RatString()))
			}
		}
		return nil
	case "nullspace":
		N, nr, k, err := parseRatMatrix(ev.N, "n")
		if err != nil || nr != n {
			return certErr(errCertInvalid, o.ID, fmt.Sprintf("MatCert nullspace invalid N: %v", err))
		}
		AN := kMatMulRat(A, N)
		for i := 0; i < m; i++ {
			for j := 0; j < k; j++ {
				if AN[i][j].Sign() != 0 {
					return certErr(errCertInvalid, o.ID, fmt.Sprintf("MatCert nullspace A*N[%d][%d]=%s != 0", i, j, AN[i][j].RatString()))
				}
			}
		}
		if len(ev.Pivots) != k {
			return certErr(errCertInvalid, o.ID, fmt.Sprintf("MatCert nullspace requires %d pivot row indices, got %d", k, len(ev.Pivots)))
		}
		seen := map[int]bool{}
		sub := make([][]*big.Rat, k)
		for i, p := range ev.Pivots {
			if p < 0 || p >= n || seen[p] {
				return certErr(errCertInvalid, o.ID, fmt.Sprintf("MatCert nullspace invalid/duplicate pivot %d", p))
			}
			seen[p] = true
			sub[i] = make([]*big.Rat, k)
			copy(sub[i], N[p])
		}
		detSub, err := kMatDetRat(sub)
		if err != nil || detSub.Sign() == 0 {
			return certErr(errCertInvalid, o.ID, "MatCert nullspace columns are not linearly independent on pivot rows")
		}
		rank := kMatRankRat(A)
		nullity := n - rank
		if k != nullity {
			return certErr(errCertInvalid, o.ID, fmt.Sprintf("MatCert nullspace basis has %d cols, expected nullity %d (cols=%d, rank=%d)", k, nullity, n, rank))
		}
		return nil
	case "det":
		if m != n {
			return certErr(errCertInvalid, o.ID, "MatCert det requires square matrix")
		}
		claimed, err := parseRat(ev.Det)
		if err != nil {
			return certErr(errCertInvalid, o.ID, fmt.Sprintf("MatCert det invalid det: %v", err))
		}
		want, err := verifyLU(A, ev.LU)
		if err != nil {
			return certErr(errCertInvalid, o.ID, fmt.Sprintf("MatCert det LU invalid: %v", err))
		}
		if claimed.Cmp(want) != 0 {
			return certErr(errCertInvalid, o.ID, fmt.Sprintf("MatCert det mismatch: claimed %s != LU %s", claimed.RatString(), want.RatString()))
		}
		return nil
	case "rref":
		E, er, ec, err := parseRatMatrix(ev.E, "e")
		if err != nil || er != m || ec != m {
			return certErr(errCertInvalid, o.ID, fmt.Sprintf("MatCert rref invalid E: %v", err))
		}
		EInv, ir, ic, err := parseRatMatrix(ev.EInv, "e_inv")
		if err != nil || ir != m || ic != m {
			return certErr(errCertInvalid, o.ID, fmt.Sprintf("MatCert rref invalid E_inv: %v", err))
		}
		R, rr, rc, err := parseRatMatrix(ev.R, "r")
		if err != nil || rr != m || rc != n {
			return certErr(errCertInvalid, o.ID, fmt.Sprintf("MatCert rref invalid R: %v", err))
		}
		if !kMatIsIdentityRat(kMatMulRat(EInv, E)) {
			return certErr(errCertInvalid, o.ID, "MatCert rref failed: E_inv*E != I")
		}
		EA := kMatMulRat(E, A)
		for i := 0; i < m; i++ {
			for j := 0; j < n; j++ {
				if EA[i][j].Cmp(R[i][j]) != 0 {
					return certErr(errCertInvalid, o.ID, fmt.Sprintf("MatCert rref E*A != R at (%d,%d)", i, j))
				}
			}
		}
		one := big.NewRat(1, 1)
		lastPivot := -1
		seenZeroRow := false
		for i := 0; i < m; i++ {
			piv := -1
			for j := 0; j < n; j++ {
				if R[i][j].Sign() != 0 {
					piv = j
					break
				}
			}
			if piv < 0 {
				seenZeroRow = true
				continue
			}
			if seenZeroRow {
				return certErr(errCertInvalid, o.ID, fmt.Sprintf("MatCert rref nonzero row %d below zero row", i))
			}
			if R[i][piv].Cmp(one) != 0 {
				return certErr(errCertInvalid, o.ID, fmt.Sprintf("MatCert rref pivot at (%d,%d) is %s != 1", i, piv, R[i][piv].RatString()))
			}
			if piv <= lastPivot {
				return certErr(errCertInvalid, o.ID, fmt.Sprintf("MatCert rref pivot column %d not strictly increasing", piv))
			}
			for r := 0; r < m; r++ {
				if r != i && R[r][piv].Sign() != 0 {
					return certErr(errCertInvalid, o.ID, fmt.Sprintf("MatCert rref pivot column %d nonzero at row %d", piv, r))
				}
			}
			lastPivot = piv
		}
		return nil
	case "charpoly":
		if m != n {
			return certErr(errCertInvalid, o.ID, "MatCert charpoly requires square matrix")
		}
		if len(ev.Coeffs) != n+1 {
			return certErr(errCertInvalid, o.ID, fmt.Sprintf("MatCert charpoly coeffs length %d != %d", len(ev.Coeffs), n+1))
		}
		coeffs, err := parseRatVec(ev.Coeffs, "coeffs")
		if err != nil {
			return certErr(errCertInvalid, o.ID, fmt.Sprintf("MatCert charpoly: %v", err))
		}
		if coeffs[n].Cmp(big.NewRat(1, 1)) != 0 {
			return certErr(errCertInvalid, o.ID, fmt.Sprintf("MatCert charpoly must be monic (coeffs[%d]=%s != 1)", n, coeffs[n].RatString()))
		}
		if len(ev.CharEvals) < n+1 {
			return certErr(errCertInvalid, o.ID, fmt.Sprintf("MatCert charpoly requires at least %d distinct lambda witnesses, got %d", n+1, len(ev.CharEvals)))
		}
		seenLam := map[string]bool{}
		for wi, w := range ev.CharEvals {
			lam, err := parseRat(w.Lambda)
			if err != nil {
				return certErr(errCertInvalid, o.ID, fmt.Sprintf("MatCert charpoly witness %d lambda: %v", wi, err))
			}
			lk := lam.RatString()
			if seenLam[lk] {
				return certErr(errCertInvalid, o.ID, fmt.Sprintf("MatCert charpoly duplicate lambda %s", lk))
			}
			seenLam[lk] = true
			// M = lambda*I - A
			M := make([][]*big.Rat, n)
			for i := 0; i < n; i++ {
				M[i] = make([]*big.Rat, n)
				for j := 0; j < n; j++ {
					val := new(big.Rat).Neg(A[i][j])
					if i == j {
						val.Add(val, lam)
					}
					M[i][j] = val
				}
			}
			detM, err := verifyLU(M, &w.LU)
			if err != nil {
				return certErr(errCertInvalid, o.ID, fmt.Sprintf("MatCert charpoly witness %d LU failed: %v", wi, err))
			}
			// Horner eval of P(lambda) = sum_{k=0}^n coeffs[k]*lambda^k
			pLam := new(big.Rat).Set(coeffs[n])
			for k := n - 1; k >= 0; k-- {
				pLam.Mul(pLam, lam)
				pLam.Add(pLam, coeffs[k])
			}
			if strings.TrimSpace(w.Value) != "" {
				wv, err := parseRat(w.Value)
				if err != nil || wv.Cmp(pLam) != 0 {
					return certErr(errCertInvalid, o.ID, fmt.Sprintf("MatCert charpoly witness %d value mismatch", wi))
				}
			}
			if detM.Cmp(pLam) != 0 {
				return certErr(errCertInvalid, o.ID, fmt.Sprintf("MatCert charpoly mismatch at lambda=%s: det=%s != P(lambda)=%s", lk, detM.RatString(), pLam.RatString()))
			}
		}
		return nil
	default:
		return certErr(errCertInvalid, o.ID, fmt.Sprintf("unknown MatCert op %q", ev.Op))
	}
}

// ============================================================================
// 6. RuleOdeEnclosure (Picard-Lindelöf + interval Taylor AD jets)
// ============================================================================

func taylorZero(n int, prec uint) []kIv {
	out := make([]kIv, n)
	for i := 0; i < n; i++ {
		out[i] = kIvFromInt(0, prec)
	}
	return out
}

func taylorMul(a, b []kIv, order int, prec uint) ([]kIv, error) {
	out := taylorZero(order+1, prec)
	for k := 0; k <= order; k++ {
		acc := kIvFromInt(0, prec)
		for j := 0; j <= k; j++ {
			p, err := kIvMul(a[j], b[k-j])
			if err != nil {
				return nil, err
			}
			acc, err = kIvAdd(acc, p)
			if err != nil {
				return nil, err
			}
		}
		out[k] = acc
	}
	return out, nil
}

func taylorSquare(a []kIv, order int, prec uint) ([]kIv, error) {
	two := kIvFromInt(2, prec)
	out := taylorZero(order+1, prec)
	for k := 0; k <= order; k++ {
		acc := kIvFromInt(0, prec)
		if k > 0 {
			half := (k - 1) / 2
			for j := 0; j <= half; j++ {
				p, err := kIvMul(a[j], a[k-j])
				if err != nil {
					return nil, err
				}
				acc, err = kIvAdd(acc, p)
				if err != nil {
					return nil, err
				}
			}
			var err error
			acc, err = kIvMul(acc, two)
			if err != nil {
				return nil, err
			}
		}
		if k%2 == 0 {
			sq, err := kIvPowInt(a[k/2], 2)
			if err != nil {
				return nil, err
			}
			acc, err = kIvAdd(acc, sq)
			if err != nil {
				return nil, err
			}
		}
		out[k] = acc
	}
	return out, nil
}

func taylorDiv(a, b []kIv, order int, prec uint) ([]kIv, error) {
	if b[0].lo.Sign() <= 0 && b[0].hi.Sign() >= 0 {
		return nil, fmt.Errorf("interval Taylor division by interval containing zero")
	}
	out := taylorZero(order+1, prec)
	for k := 0; k <= order; k++ {
		acc := a[k]
		for j := 1; j <= k; j++ {
			p, err := kIvMul(b[j], out[k-j])
			if err != nil {
				return nil, err
			}
			acc, err = kIvSub(acc, p)
			if err != nil {
				return nil, err
			}
		}
		var err error
		out[k], err = kIvDiv(acc, b[0])
		if err != nil {
			return nil, err
		}
	}
	return out, nil
}

func taylorPowInt(a []kIv, exp int64, order int, prec uint) ([]kIv, error) {
	if exp == 0 {
		out := taylorZero(order+1, prec)
		out[0] = kIvFromInt(1, prec)
		return out, nil
	}
	if exp < 0 {
		if exp == math.MinInt64 {
			return nil, fmt.Errorf("exponent overflow")
		}
		pos, err := taylorPowInt(a, -exp, order, prec)
		if err != nil {
			return nil, err
		}
		one := taylorZero(order+1, prec)
		one[0] = kIvFromInt(1, prec)
		return taylorDiv(one, pos, order, prec)
	}
	res := taylorZero(order+1, prec)
	res[0] = kIvFromInt(1, prec)
	base := a
	for exp > 0 {
		var err error
		if exp&1 == 1 {
			res, err = taylorMul(res, base, order, prec)
			if err != nil {
				return nil, err
			}
		}
		exp >>= 1
		if exp > 0 {
			base, err = taylorSquare(base, order, prec)
			if err != nil {
				return nil, err
			}
		}
	}
	return res, nil
}

func evalTaylorExpr(e *kExpr, env map[string][]kIv, order int, prec uint) ([]kIv, error) {
	switch e.kind {
	case keNum:
		out := taylorZero(order+1, prec)
		out[0] = kIvFromRat(e.num, prec)
		if !out[0].isFinite() {
			return nil, fmt.Errorf("non-finite literal")
		}
		return out, nil
	case keVar:
		j, ok := env[e.name]
		if !ok {
			return nil, fmt.Errorf("unbound variable %q in ODE RHS", e.name)
		}
		return j, nil
	case keNeg:
		a, err := evalTaylorExpr(e.lhs, env, order, prec)
		if err != nil {
			return nil, err
		}
		out := make([]kIv, order+1)
		for k := 0; k <= order; k++ {
			out[k], err = kIvNeg(a[k])
			if err != nil {
				return nil, err
			}
		}
		return out, nil
	case keBin:
		a, err := evalTaylorExpr(e.lhs, env, order, prec)
		if err != nil {
			return nil, err
		}
		if e.op == "*" && e.lhs.kind == keVar && e.rhs.kind == keVar && e.lhs.name == e.rhs.name {
			return taylorSquare(a, order, prec)
		}
		b, err := evalTaylorExpr(e.rhs, env, order, prec)
		if err != nil {
			return nil, err
		}
		switch e.op {
		case "+":
			out := make([]kIv, order+1)
			for k := 0; k <= order; k++ {
				out[k], err = kIvAdd(a[k], b[k])
				if err != nil {
					return nil, err
				}
			}
			return out, nil
		case "-":
			out := make([]kIv, order+1)
			for k := 0; k <= order; k++ {
				out[k], err = kIvSub(a[k], b[k])
				if err != nil {
					return nil, err
				}
			}
			return out, nil
		case "*":
			return taylorMul(a, b, order, prec)
		case "/":
			return taylorDiv(a, b, order, prec)
		case "^":
			if e.rhs.kind == keNum && e.rhs.num.IsInt() && e.rhs.num.Num().IsInt64() {
				return taylorPowInt(a, e.rhs.num.Num().Int64(), order, prec)
			}
			return nil, fmt.Errorf("ODE Taylor power requires integer constant exponent")
		default:
			return nil, fmt.Errorf("unsupported ODE operator %q", e.op)
		}
	case keCall:
		if e.name == "pow" && len(e.args) == 2 {
			return evalTaylorExpr(&kExpr{kind: keBin, op: "^", lhs: e.args[0], rhs: e.args[1]}, env, order, prec)
		}
		if len(e.args) != 1 {
			return nil, fmt.Errorf("ODE function %q expects 1 argument", e.name)
		}
		u, err := evalTaylorExpr(e.args[0], env, order, prec)
		if err != nil {
			return nil, err
		}
		switch e.name {
		case "exp":
			out := taylorZero(order+1, prec)
			out[0], err = kIvExp(u[0])
			if err != nil {
				return nil, err
			}
			for k := 1; k <= order; k++ {
				acc := kIvFromInt(0, prec)
				for j := 1; j <= k; j++ {
					t, err := kIvMul(kIvFromInt(int64(j), prec), u[j])
					if err != nil {
						return nil, err
					}
					t, err = kIvMul(t, out[k-j])
					if err != nil {
						return nil, err
					}
					acc, err = kIvAdd(acc, t)
					if err != nil {
						return nil, err
					}
				}
				out[k], err = kIvDiv(acc, kIvFromInt(int64(k), prec))
				if err != nil {
					return nil, err
				}
			}
			return out, nil
		case "sin", "cos":
			s := taylorZero(order+1, prec)
			c := taylorZero(order+1, prec)
			s[0], err = kIvSin(u[0])
			if err != nil {
				return nil, err
			}
			c[0], err = kIvCos(u[0])
			if err != nil {
				return nil, err
			}
			for k := 1; k <= order; k++ {
				accS := kIvFromInt(0, prec)
				accC := kIvFromInt(0, prec)
				for j := 1; j <= k; j++ {
					ju, err := kIvMul(kIvFromInt(int64(j), prec), u[j])
					if err != nil {
						return nil, err
					}
					ts, err := kIvMul(ju, c[k-j])
					if err != nil {
						return nil, err
					}
					tc, err := kIvMul(ju, s[k-j])
					if err != nil {
						return nil, err
					}
					accS, err = kIvAdd(accS, ts)
					if err != nil {
						return nil, err
					}
					accC, err = kIvSub(accC, tc)
					if err != nil {
						return nil, err
					}
				}
				kd := kIvFromInt(int64(k), prec)
				s[k], err = kIvDiv(accS, kd)
				if err != nil {
					return nil, err
				}
				c[k], err = kIvDiv(accC, kd)
				if err != nil {
					return nil, err
				}
			}
			if e.name == "sin" {
				return s, nil
			}
			return c, nil
		case "tan":
			sn, err := evalTaylorExpr(&kExpr{kind: keCall, name: "sin", args: e.args}, env, order, prec)
			if err != nil {
				return nil, err
			}
			cs, err := evalTaylorExpr(&kExpr{kind: keCall, name: "cos", args: e.args}, env, order, prec)
			if err != nil {
				return nil, err
			}
			return taylorDiv(sn, cs, order, prec)
		case "ln":
			out := taylorZero(order+1, prec)
			out[0], err = kIvLn(u[0])
			if err != nil {
				return nil, err
			}
			for k := 1; k <= order; k++ {
				acc := u[k]
				for j := 1; j < k; j++ {
					t, err := kIvMul(kIvFromInt(int64(j), prec), out[j])
					if err != nil {
						return nil, err
					}
					t, err = kIvMul(t, u[k-j])
					if err != nil {
						return nil, err
					}
					t, err = kIvDiv(t, kIvFromInt(int64(k), prec))
					if err != nil {
						return nil, err
					}
					acc, err = kIvSub(acc, t)
					if err != nil {
						return nil, err
					}
				}
				out[k], err = kIvDiv(acc, u[0])
				if err != nil {
					return nil, err
				}
			}
			return out, nil
		case "sqrt":
			out := taylorZero(order+1, prec)
			out[0], err = kIvSqrt(u[0])
			if err != nil {
				return nil, err
			}
			if order >= 1 && out[0].lo.Sign() <= 0 {
				return nil, fmt.Errorf("ODE Taylor sqrt at interval containing zero")
			}
			twoS0, err := kIvMul(kIvFromInt(2, prec), out[0])
			if err != nil {
				return nil, err
			}
			for k := 1; k <= order; k++ {
				acc := u[k]
				for j := 1; j < k; j++ {
					p, err := kIvMul(out[j], out[k-j])
					if err != nil {
						return nil, err
					}
					acc, err = kIvSub(acc, p)
					if err != nil {
						return nil, err
					}
				}
				out[k], err = kIvDiv(acc, twoS0)
				if err != nil {
					return nil, err
				}
			}
			return out, nil
		default:
			return nil, fmt.Errorf("unsupported ODE Taylor function %q", e.name)
		}
	default:
		return nil, fmt.Errorf("unsupported ODE expression node")
	}
}

func kIvSubset(inner, outer kIv) bool {
	return outer.lo.Cmp(inner.lo) <= 0 && outer.hi.Cmp(inner.hi) >= 0
}

func verifyOdeEnclosure(o *Obligation) error {
	if o.Status != StatusCertified {
		return certErr(errCertPromotionForbidden, o.ID, fmt.Sprintf("OdeEnclosure MUST have status CERTIFIED, got %s", o.Status))
	}
	var ev OdeEnclosureEvidence
	if err := decodeEvidence(o, &ev); err != nil {
		return err
	}
	prec := ev.Prec
	if prec == 0 {
		prec = defaultOdePrec
	}
	if prec < minIntervalPrec || prec > maxIntervalPrec {
		return certErr(errCertInvalid, o.ID, fmt.Sprintf("OdeEnclosure prec=%d out of range", prec))
	}
	dim := len(ev.Vars)
	if dim == 0 || len(ev.RHS) != dim || len(ev.Steps) == 0 {
		return certErr(errCertInvalid, o.ID, "OdeEnclosure requires non-empty vars, matching rhs, and at least 1 step")
	}
	if len(ev.Steps) > maxOdeSteps {
		return certErr(errCertInvalid, o.ID, fmt.Sprintf("OdeEnclosure step count %d exceeds limit %d", len(ev.Steps), maxOdeSteps))
	}
	tVar := strings.TrimSpace(ev.TVar)
	if tVar == "" {
		tVar = "t"
	}
	seenVars := map[string]bool{tVar: true}
	for _, v := range ev.Vars {
		if v == "" || seenVars[v] {
			return certErr(errCertInvalid, o.ID, fmt.Sprintf("OdeEnclosure duplicate/invalid var %q", v))
		}
		seenVars[v] = true
	}
	rhsExprs := make([]*kExpr, dim)
	for i, s := range ev.RHS {
		e, err := parseKExpr(s)
		if err != nil {
			return certErr(errCertInvalid, o.ID, fmt.Sprintf("OdeEnclosure rhs[%d]: %v", i, err))
		}
		rhsExprs[i] = e
	}
	parseIv := func(pair [2]string, label string) (kIv, error) {
		lo, err := parseRat(pair[0])
		if err != nil {
			return kIv{}, fmt.Errorf("%s lo: %w", label, err)
		}
		hi, err := parseRat(pair[1])
		if err != nil {
			return kIv{}, fmt.Errorf("%s hi: %w", label, err)
		}
		if lo.Cmp(hi) > 0 {
			return kIv{}, fmt.Errorf("%s lo > hi", label)
		}
		return kIvHull(lo, hi, prec), nil
	}
	var prevT1 kIv
	var prevYOut []kIv
	for si, st := range ev.Steps {
		if st.Order < 1 || st.Order > maxOdeOrder {
			return certErr(errCertInvalid, o.ID, fmt.Sprintf("OdeEnclosure step %d order %d out of range [1, %d]", si, st.Order, maxOdeOrder))
		}
		if len(st.YIn) != dim || len(st.YHull) != dim || len(st.YOut) != dim {
			return certErr(errCertInvalid, o.ID, fmt.Sprintf("OdeEnclosure step %d state vector length mismatch", si))
		}
		t0, err := parseIv(st.T0, fmt.Sprintf("step[%d].t0", si))
		if err != nil {
			return certErr(errCertInvalid, o.ID, err.Error())
		}
		t1, err := parseIv(st.T1, fmt.Sprintf("step[%d].t1", si))
		if err != nil {
			return certErr(errCertInvalid, o.ID, err.Error())
		}
		if t1.lo.Cmp(t0.hi) < 0 {
			return certErr(errCertInvalid, o.ID, fmt.Sprintf("OdeEnclosure step %d time interval t1 overlaps or moves backward relative to t0", si))
		}
		yIn := make([]kIv, dim)
		yHull := make([]kIv, dim)
		yOut := make([]kIv, dim)
		for i := 0; i < dim; i++ {
			yIn[i], err = parseIv(st.YIn[i], fmt.Sprintf("step[%d].y_in[%d]", si, i))
			if err != nil {
				return certErr(errCertInvalid, o.ID, err.Error())
			}
			yHull[i], err = parseIv(st.YHull[i], fmt.Sprintf("step[%d].y_hull[%d]", si, i))
			if err != nil {
				return certErr(errCertInvalid, o.ID, err.Error())
			}
			yOut[i], err = parseIv(st.YOut[i], fmt.Sprintf("step[%d].y_out[%d]", si, i))
			if err != nil {
				return certErr(errCertInvalid, o.ID, err.Error())
			}
		}
		if si > 0 {
			if !kIvSubset(prevT1, t0) {
				return certErr(errCertInvalid, o.ID, fmt.Sprintf("OdeEnclosure step %d time discontinuity (prev.t1 not inside step.t0)", si))
			}
			for i := 0; i < dim; i++ {
				if !kIvSubset(prevYOut[i], yIn[i]) {
					return certErr(errCertInvalid, o.ID, fmt.Sprintf("OdeEnclosure step %d state discontinuity at var %s", si, ev.Vars[i]))
				}
			}
		}
		// Picard-Lindelöf enclosure check: y_in + [0, h] * F([t0, t1], y_hull) ⊆ y_hull
		tSpan := kIv{lo: t0.lo, hi: t1.hi, prec: prec}
		hMax := new(big.Float).SetPrec(prec).SetMode(big.ToPositiveInf).Sub(t1.hi, t0.lo)
		h0 := kIv{lo: new(big.Float).SetPrec(prec).SetInt64(0), hi: hMax, prec: prec}
		plEnv := map[string]kIv{tVar: tSpan}
		for i, v := range ev.Vars {
			plEnv[v] = yHull[i]
		}
		for i := 0; i < dim; i++ {
			fi, err := evalIvExpr(rhsExprs[i], plEnv, prec)
			if err != nil {
				return certErr(errCertInvalid, o.ID, fmt.Sprintf("OdeEnclosure step %d Picard RHS[%d]: %v", si, i, err))
			}
			stepProd, err := kIvMul(h0, fi)
			if err != nil {
				return certErr(errCertInvalid, o.ID, err.Error())
			}
			pi, err := kIvAdd(yIn[i], stepProd)
			if err != nil {
				return certErr(errCertInvalid, o.ID, err.Error())
			}
			if !kIvSubset(pi, yHull[i]) {
				return certErr(errCertInvalid, o.ID, fmt.Sprintf("OdeEnclosure step %d Picard-Lindelof failed for %s: [%s,%s] not inside y_hull [%s,%s]", si, ev.Vars[i], fmtIvBound(pi.lo), fmtIvBound(pi.hi), fmtIvBound(yHull[i].lo), fmtIvBound(yHull[i].hi)))
			}
		}
		// Recompute Taylor jet at (t0, yIn) up to Order and remainder jet at ([t0,t1], yHull) at Order+1.
		p := st.Order
		yJet := make([][]kIv, dim)
		yRem := make([][]kIv, dim)
		for i := 0; i < dim; i++ {
			yJet[i] = taylorZero(p+2, prec)
			yJet[i][0] = yIn[i]
			yRem[i] = taylorZero(p+2, prec)
			yRem[i][0] = yHull[i]
		}
		tJet := taylorZero(p+2, prec)
		tJet[0] = t0
		tJet[1] = kIvFromInt(1, prec)
		tRem := taylorZero(p+2, prec)
		tRem[0] = tSpan
		tRem[1] = kIvFromInt(1, prec)

		jetEnv := map[string][]kIv{tVar: tJet}
		remEnv := map[string][]kIv{tVar: tRem}
		for i, v := range ev.Vars {
			jetEnv[v] = yJet[i]
			remEnv[v] = yRem[i]
		}
		for k := 0; k < p; k++ {
			for i := 0; i < dim; i++ {
				fk, err := evalTaylorExpr(rhsExprs[i], jetEnv, k, prec)
				if err != nil {
					return certErr(errCertInvalid, o.ID, fmt.Sprintf("OdeEnclosure step %d Taylor order %d RHS[%d]: %v", si, k, i, err))
				}
				yJet[i][k+1], err = kIvDiv(fk[k], kIvFromInt(int64(k+1), prec))
				if err != nil {
					return certErr(errCertInvalid, o.ID, err.Error())
				}
			}
		}
		for k := 0; k <= p; k++ {
			for i := 0; i < dim; i++ {
				fk, err := evalTaylorExpr(rhsExprs[i], remEnv, k, prec)
				if err != nil {
					return certErr(errCertInvalid, o.ID, fmt.Sprintf("OdeEnclosure step %d remainder order %d RHS[%d]: %v", si, k, i, err))
				}
				yRem[i][k+1], err = kIvDiv(fk[k], kIvFromInt(int64(k+1), prec))
				if err != nil {
					return certErr(errCertInvalid, o.ID, err.Error())
				}
			}
		}
		h, err := kIvSub(t1, t0)
		if err != nil {
			return certErr(errCertInvalid, o.ID, err.Error())
		}
		hPow, err := kIvPowInt(h, int64(p+1))
		if err != nil {
			return certErr(errCertInvalid, o.ID, err.Error())
		}
		for i := 0; i < dim; i++ {
			// Horner evaluation of sum_{k=0}^p yJet[i][k] * h^k
			polyVal := yJet[i][p]
			for k := p - 1; k >= 0; k-- {
				polyVal, err = kIvMul(polyVal, h)
				if err != nil {
					return certErr(errCertInvalid, o.ID, err.Error())
				}
				polyVal, err = kIvAdd(polyVal, yJet[i][k])
				if err != nil {
					return certErr(errCertInvalid, o.ID, err.Error())
				}
			}
			remTerm, err := kIvMul(yRem[i][p+1], hPow)
			if err != nil {
				return certErr(errCertInvalid, o.ID, err.Error())
			}
			enc, err := kIvAdd(polyVal, remTerm)
			if err != nil {
				return certErr(errCertInvalid, o.ID, err.Error())
			}
			// Valid rigorous intersection: enc ∩ yHull[i]
			lo := enc.lo
			if yHull[i].lo.Cmp(lo) > 0 {
				lo = yHull[i].lo
			}
			hi := enc.hi
			if yHull[i].hi.Cmp(hi) < 0 {
				hi = yHull[i].hi
			}
			if lo.Cmp(hi) > 0 {
				return certErr(errCertInvalid, o.ID, fmt.Sprintf("OdeEnclosure step %d empty enclosure intersection for %s", si, ev.Vars[i]))
			}
			tight := kIv{lo: lo, hi: hi, prec: prec}
			if !kIvSubset(tight, yOut[i]) {
				return certErr(errCertInvalid, o.ID, fmt.Sprintf("OdeEnclosure step %d y_out for %s does not enclose Taylor bound [%s,%s]", si, ev.Vars[i], fmtIvBound(tight.lo), fmtIvBound(tight.hi)))
			}
		}
		prevT1 = t1
		prevYOut = yOut
	}
	return nil
}

// ============================================================================
// 7. RuleQuantumCert (ComplexRat -> PROVED, ComplexIV -> CERTIFIED, float64 -> CHECKED)
// ============================================================================

type kcRat struct{ re, im *big.Rat }

func kcRatAdd(a, b kcRat) kcRat {
	return kcRat{new(big.Rat).Add(a.re, b.re), new(big.Rat).Add(a.im, b.im)}
}
func kcRatSub(a, b kcRat) kcRat {
	return kcRat{new(big.Rat).Sub(a.re, b.re), new(big.Rat).Sub(a.im, b.im)}
}
func kcRatMul(a, b kcRat) kcRat {
	re := new(big.Rat).Sub(new(big.Rat).Mul(a.re, b.re), new(big.Rat).Mul(a.im, b.im))
	im := new(big.Rat).Add(new(big.Rat).Mul(a.re, b.im), new(big.Rat).Mul(a.im, b.re))
	return kcRat{re, im}
}
func kcRatConj(a kcRat) kcRat {
	return kcRat{new(big.Rat).Set(a.re), new(big.Rat).Neg(a.im)}
}
func kcRatZero() kcRat { return kcRat{new(big.Rat), new(big.Rat)} }
func kcRatEq(a, b kcRat) bool {
	return a.re.Cmp(b.re) == 0 && a.im.Cmp(b.im) == 0
}
func kcRatAbs2(a kcRat) *big.Rat {
	return new(big.Rat).Add(new(big.Rat).Mul(a.re, a.re), new(big.Rat).Mul(a.im, a.im))
}

func parseCRatMat(raw [][]ComplexRatEntry, name string) ([][]kcRat, int, error) {
	n := len(raw)
	if n == 0 || n > maxMatrixDim {
		return nil, 0, fmt.Errorf("%s invalid matrix size %d", name, n)
	}
	M := make([][]kcRat, n)
	for i := 0; i < n; i++ {
		if len(raw[i]) != n {
			return nil, 0, fmt.Errorf("%s must be square (row %d len %d != %d)", name, i, len(raw[i]), n)
		}
		M[i] = make([]kcRat, n)
		for j := 0; j < n; j++ {
			re, err := parseRat(raw[i][j][0])
			if err != nil {
				return nil, 0, fmt.Errorf("%s[%d][%d].re: %w", name, i, j, err)
			}
			im, err := parseRat(raw[i][j][1])
			if err != nil {
				return nil, 0, fmt.Errorf("%s[%d][%d].im: %w", name, i, j, err)
			}
			M[i][j] = kcRat{re, im}
		}
	}
	return M, n, nil
}

func kcRatMatMul(A, B [][]kcRat) [][]kcRat {
	n := len(A)
	C := make([][]kcRat, n)
	for i := 0; i < n; i++ {
		C[i] = make([]kcRat, n)
		for j := 0; j < n; j++ {
			acc := kcRatZero()
			for k := 0; k < n; k++ {
				acc = kcRatAdd(acc, kcRatMul(A[i][k], B[k][j]))
			}
			C[i][j] = acc
		}
	}
	return C
}

func kcRatDag(A [][]kcRat) [][]kcRat {
	n := len(A)
	D := make([][]kcRat, n)
	for i := 0; i < n; i++ {
		D[i] = make([]kcRat, n)
		for j := 0; j < n; j++ {
			D[i][j] = kcRatConj(A[j][i])
		}
	}
	return D
}

func kcRatExpect(A [][]kcRat, psi []kcRat) kcRat {
	n := len(psi)
	acc := kcRatZero()
	for i := 0; i < n; i++ {
		row := kcRatZero()
		for j := 0; j < n; j++ {
			row = kcRatAdd(row, kcRatMul(A[i][j], psi[j]))
		}
		acc = kcRatAdd(acc, kcRatMul(kcRatConj(psi[i]), row))
	}
	return acc
}

func kcRatIsHermitian(A [][]kcRat) bool {
	n := len(A)
	for i := 0; i < n; i++ {
		for j := 0; j < n; j++ {
			if !kcRatEq(kcRatConj(A[j][i]), A[i][j]) {
				return false
			}
		}
	}
	return true
}

func kcRatIsUnitary(U [][]kcRat) bool {
	n := len(U)
	P1 := kcRatMatMul(kcRatDag(U), U)
	P2 := kcRatMatMul(U, kcRatDag(U))
	one := kcRat{big.NewRat(1, 1), new(big.Rat)}
	zero := kcRatZero()
	for i := 0; i < n; i++ {
		for j := 0; j < n; j++ {
			target := zero
			if i == j {
				target = one
			}
			if !kcRatEq(P1[i][j], target) || !kcRatEq(P2[i][j], target) {
				return false
			}
		}
	}
	return true
}

func verifyQuantumRat(o *Obligation, ev *QuantumCertEvidence) error {
	if o.Status != StatusProved && o.Status != StatusRefuted {
		return certErr(errCertPromotionForbidden, o.ID, fmt.Sprintf("QuantumCert ComplexRat status must be PROVED or REFUTED, got %s", o.Status))
	}
	A, n, err := parseCRatMat(ev.A, "a")
	if err != nil {
		return certErr(errCertInvalid, o.ID, err.Error())
	}
	var holds bool
	switch ev.Kind {
	case "hermitian":
		holds = kcRatIsHermitian(A)
	case "unitary":
		holds = kcRatIsUnitary(A)
	case "commutator":
		B, nb, err := parseCRatMat(ev.B, "b")
		if err != nil || nb != n {
			return certErr(errCertInvalid, o.ID, fmt.Sprintf("QuantumCert commutator invalid b: %v", err))
		}
		C, nc, err := parseCRatMat(ev.C, "c")
		if err != nil || nc != n {
			return certErr(errCertInvalid, o.ID, fmt.Sprintf("QuantumCert commutator invalid c: %v", err))
		}
		AB, BA := kcRatMatMul(A, B), kcRatMatMul(B, A)
		holds = true
		for i := 0; i < n; i++ {
			for j := 0; j < n; j++ {
				if !kcRatEq(kcRatSub(AB[i][j], BA[i][j]), C[i][j]) {
					holds = false
					break
				}
			}
		}
	case "heisenberg":
		B, nb, err := parseCRatMat(ev.B, "b")
		if err != nil || nb != n {
			return certErr(errCertInvalid, o.ID, fmt.Sprintf("QuantumCert heisenberg invalid b: %v", err))
		}
		if !kcRatIsHermitian(A) || !kcRatIsHermitian(B) {
			return certErr(errCertInvalid, o.ID, "QuantumCert heisenberg requires Hermitian operators A and B")
		}
		if len(ev.Psi) != n {
			return certErr(errCertInvalid, o.ID, fmt.Sprintf("QuantumCert heisenberg psi len %d != %d", len(ev.Psi), n))
		}
		psi := make([]kcRat, n)
		norm2 := new(big.Rat)
		for i := 0; i < n; i++ {
			re, err1 := parseRat(ev.Psi[i][0])
			im, err2 := parseRat(ev.Psi[i][1])
			if err1 != nil || err2 != nil {
				return certErr(errCertInvalid, o.ID, fmt.Sprintf("QuantumCert psi[%d] invalid", i))
			}
			psi[i] = kcRat{re, im}
			norm2.Add(norm2, kcRatAbs2(psi[i]))
		}
		if norm2.Cmp(big.NewRat(1, 1)) != 0 {
			return certErr(errCertInvalid, o.ID, fmt.Sprintf("QuantumCert heisenberg state not normalized: ||psi||^2=%s != 1", norm2.RatString()))
		}
		expA := kcRatExpect(A, psi)
		expB := kcRatExpect(B, psi)
		expA2 := kcRatExpect(kcRatMatMul(A, A), psi)
		expB2 := kcRatExpect(kcRatMatMul(B, B), psi)
		varA := new(big.Rat).Sub(expA2.re, new(big.Rat).Mul(expA.re, expA.re))
		varB := new(big.Rat).Sub(expB2.re, new(big.Rat).Mul(expB.re, expB.re))
		lhs := new(big.Rat).Mul(varA, varB)
		AB, BA := kcRatMatMul(A, B), kcRatMatMul(B, A)
		comm := make([][]kcRat, n)
		for i := 0; i < n; i++ {
			comm[i] = make([]kcRat, n)
			for j := 0; j < n; j++ {
				comm[i][j] = kcRatSub(AB[i][j], BA[i][j])
			}
		}
		expComm := kcRatExpect(comm, psi)
		rhs := new(big.Rat).Mul(big.NewRat(1, 4), kcRatAbs2(expComm))
		holds = lhs.Cmp(rhs) >= 0
	default:
		return certErr(errCertInvalid, o.ID, fmt.Sprintf("unknown QuantumCert kind %q", ev.Kind))
	}
	if o.Status == StatusProved && !holds {
		return certErr(errCertInvalid, o.ID, fmt.Sprintf("QuantumCert ComplexRat %s check failed", ev.Kind))
	}
	if o.Status == StatusRefuted && holds {
		return certErr(errCertInvalid, o.ID, fmt.Sprintf("QuantumCert ComplexRat %s actually holds (cannot be REFUTED)", ev.Kind))
	}
	return nil
}

type kcIv struct{ re, im kIv }

func kcIvAdd(a, b kcIv) (kcIv, error) {
	re, err := kIvAdd(a.re, b.re)
	if err != nil {
		return kcIv{}, err
	}
	im, err := kIvAdd(a.im, b.im)
	return kcIv{re, im}, err
}
func kcIvSub(a, b kcIv) (kcIv, error) {
	re, err := kIvSub(a.re, b.re)
	if err != nil {
		return kcIv{}, err
	}
	im, err := kIvSub(a.im, b.im)
	return kcIv{re, im}, err
}
func kcIvMul(a, b kcIv) (kcIv, error) {
	rr, err := kIvMul(a.re, b.re)
	if err != nil {
		return kcIv{}, err
	}
	ii, err := kIvMul(a.im, b.im)
	if err != nil {
		return kcIv{}, err
	}
	ri, err := kIvMul(a.re, b.im)
	if err != nil {
		return kcIv{}, err
	}
	ir, err := kIvMul(a.im, b.re)
	if err != nil {
		return kcIv{}, err
	}
	re, err := kIvSub(rr, ii)
	if err != nil {
		return kcIv{}, err
	}
	im, err := kIvAdd(ri, ir)
	return kcIv{re, im}, err
}
func kcIvConj(a kcIv) (kcIv, error) {
	nim, err := kIvNeg(a.im)
	return kcIv{a.re, nim}, err
}
func kcIvAbs2(a kcIv) (kIv, error) {
	r2, err := kIvPowInt(a.re, 2)
	if err != nil {
		return kIv{}, err
	}
	i2, err := kIvPowInt(a.im, 2)
	if err != nil {
		return kIv{}, err
	}
	return kIvAdd(r2, i2)
}
func kcIvContainsZeroWithin(a kcIv, tol *big.Float) bool {
	if a.re.lo.Sign() > 0 || a.re.hi.Sign() < 0 || a.im.lo.Sign() > 0 || a.im.hi.Sign() < 0 {
		return false
	}
	absR, err1 := kIvAbs(a.re)
	absI, err2 := kIvAbs(a.im)
	return err1 == nil && err2 == nil && absR.hi.Cmp(tol) <= 0 && absI.hi.Cmp(tol) <= 0
}

func parseCIvMat(raw [][]ComplexIVEntry, name string, prec uint) ([][]kcIv, int, error) {
	n := len(raw)
	if n == 0 || n > maxMatrixDim {
		return nil, 0, fmt.Errorf("%s invalid matrix size %d", name, n)
	}
	M := make([][]kcIv, n)
	for i := 0; i < n; i++ {
		if len(raw[i]) != n {
			return nil, 0, fmt.Errorf("%s must be square", name)
		}
		M[i] = make([]kcIv, n)
		for j := 0; j < n; j++ {
			rl, e1 := parseRat(raw[i][j].Re[0])
			rh, e2 := parseRat(raw[i][j].Re[1])
			il, e3 := parseRat(raw[i][j].Im[0])
			ih, e4 := parseRat(raw[i][j].Im[1])
			if e1 != nil || e2 != nil || e3 != nil || e4 != nil || rl.Cmp(rh) > 0 || il.Cmp(ih) > 0 {
				return nil, 0, fmt.Errorf("%s[%d][%d] invalid interval", name, i, j)
			}
			M[i][j] = kcIv{kIvHull(rl, rh, prec), kIvHull(il, ih, prec)}
			if !M[i][j].re.isFinite() || !M[i][j].im.isFinite() {
				return nil, 0, fmt.Errorf("%s[%d][%d] non-finite interval", name, i, j)
			}
		}
	}
	return M, n, nil
}

func kcIvMatMul(A, B [][]kcIv, prec uint) ([][]kcIv, error) {
	n := len(A)
	C := make([][]kcIv, n)
	z := kIvFromInt(0, prec)
	for i := 0; i < n; i++ {
		C[i] = make([]kcIv, n)
		for j := 0; j < n; j++ {
			acc := kcIv{z, z}
			for k := 0; k < n; k++ {
				p, err := kcIvMul(A[i][k], B[k][j])
				if err != nil {
					return nil, err
				}
				acc, err = kcIvAdd(acc, p)
				if err != nil {
					return nil, err
				}
			}
			C[i][j] = acc
		}
	}
	return C, nil
}

func kcIvDag(A [][]kcIv) ([][]kcIv, error) {
	n := len(A)
	D := make([][]kcIv, n)
	for i := 0; i < n; i++ {
		D[i] = make([]kcIv, n)
		for j := 0; j < n; j++ {
			var err error
			D[i][j], err = kcIvConj(A[j][i])
			if err != nil {
				return nil, err
			}
		}
	}
	return D, nil
}

func kcIvExpect(A [][]kcIv, psi []kcIv, prec uint) (kcIv, error) {
	n := len(psi)
	z := kIvFromInt(0, prec)
	acc := kcIv{z, z}
	for i := 0; i < n; i++ {
		row := kcIv{z, z}
		for j := 0; j < n; j++ {
			p, err := kcIvMul(A[i][j], psi[j])
			if err != nil {
				return kcIv{}, err
			}
			row, err = kcIvAdd(row, p)
			if err != nil {
				return kcIv{}, err
			}
		}
		cp, err := kcIvConj(psi[i])
		if err != nil {
			return kcIv{}, err
		}
		t, err := kcIvMul(cp, row)
		if err != nil {
			return kcIv{}, err
		}
		acc, err = kcIvAdd(acc, t)
		if err != nil {
			return kcIv{}, err
		}
	}
	return acc, nil
}

func verifyQuantumIV(o *Obligation, ev *QuantumCertEvidence) error {
	if o.Status != StatusCertified && o.Status != StatusRefuted {
		return certErr(errCertPromotionForbidden, o.ID, fmt.Sprintf("QuantumCert ComplexIV status must be CERTIFIED or REFUTED, got %s", o.Status))
	}
	prec := ev.Prec
	if prec == 0 {
		prec = defaultQuantumPrec
	}
	if prec < minIntervalPrec || prec > maxIntervalPrec {
		return certErr(errCertInvalid, o.ID, fmt.Sprintf("QuantumCert prec=%d out of range", prec))
	}
	tolF := ev.Tol
	if tolF == 0 && !math.Signbit(tolF) {
		tolF = defaultQuantumTol
	}
	if math.IsNaN(tolF) || math.IsInf(tolF, 0) || tolF <= 0 || tolF > maxQuantumTol {
		return certErr(errCertInvalid, o.ID, fmt.Sprintf("QuantumCert invalid tol %v (must be in (0, %g])", tolF, maxQuantumTol))
	}
	tol := new(big.Float).SetPrec(prec).SetMode(big.ToPositiveInf).SetFloat64(tolF)
	A, n, err := parseCIvMat(ev.AIv, "a_iv", prec)
	if err != nil {
		return certErr(errCertInvalid, o.ID, err.Error())
	}
	isHermitianSym := func(M [][]kcIv) bool {
		for i := 0; i < n; i++ {
			for j := 0; j < n; j++ {
				cj, err := kcIvConj(M[j][i])
				if err != nil {
					return false
				}
				if M[i][j].re.lo.Cmp(cj.re.lo) != 0 || M[i][j].re.hi.Cmp(cj.re.hi) != 0 ||
					M[i][j].im.lo.Cmp(cj.im.lo) != 0 || M[i][j].im.hi.Cmp(cj.im.hi) != 0 {
					return false
				}
			}
		}
		return true
	}
	isHermitianDisjoint := func(M [][]kcIv) bool {
		for i := 0; i < n; i++ {
			for j := 0; j < n; j++ {
				cj, err := kcIvConj(M[j][i])
				if err != nil {
					return false
				}
				d, err := kcIvSub(M[i][j], cj)
				if err != nil {
					return false
				}
				if d.re.lo.Sign() > 0 || d.re.hi.Sign() < 0 || d.im.lo.Sign() > 0 || d.im.hi.Sign() < 0 {
					return true
				}
			}
		}
		return false
	}
	switch ev.Kind {
	case "hermitian":
		if o.Status == StatusCertified && !isHermitianSym(A) {
			return certErr(errCertInvalid, o.ID, "QuantumCert ComplexIV hermitian requires conjugate-symmetric interval matrix")
		}
		if o.Status == StatusRefuted && !isHermitianDisjoint(A) {
			return certErr(errCertInvalid, o.ID, "QuantumCert ComplexIV hermitian REFUTED requires strictly disjoint conjugate entries")
		}
		return nil
	case "unitary":
		dag, err := kcIvDag(A)
		if err != nil {
			return certErr(errCertInvalid, o.ID, err.Error())
		}
		P, err := kcIvMatMul(dag, A, prec)
		if err != nil {
			return certErr(errCertInvalid, o.ID, err.Error())
		}
		one := kcIv{kIvFromInt(1, prec), kIvFromInt(0, prec)}
		zero := kcIv{kIvFromInt(0, prec), kIvFromInt(0, prec)}
		allOk, anyDisjoint := true, false
		for i := 0; i < n; i++ {
			for j := 0; j < n; j++ {
				tgt := zero
				if i == j {
					tgt = one
				}
				d, err := kcIvSub(P[i][j], tgt)
				if err != nil {
					return certErr(errCertInvalid, o.ID, err.Error())
				}
				if !kcIvContainsZeroWithin(d, tol) {
					allOk = false
				}
				if d.re.lo.Sign() > 0 || d.re.hi.Sign() < 0 || d.im.lo.Sign() > 0 || d.im.hi.Sign() < 0 {
					anyDisjoint = true
				}
			}
		}
		if o.Status == StatusCertified && !allOk {
			return certErr(errCertInvalid, o.ID, "QuantumCert ComplexIV unitary check failed")
		}
		if o.Status == StatusRefuted && !anyDisjoint {
			return certErr(errCertInvalid, o.ID, "QuantumCert ComplexIV unitary REFUTED not strictly violated")
		}
		return nil
	case "commutator":
		B, nb, err := parseCIvMat(ev.BIv, "b_iv", prec)
		if err != nil || nb != n {
			return certErr(errCertInvalid, o.ID, fmt.Sprintf("QuantumCert ComplexIV commutator invalid b_iv: %v", err))
		}
		C, nc, err := parseCIvMat(ev.CIv, "c_iv", prec)
		if err != nil || nc != n {
			return certErr(errCertInvalid, o.ID, fmt.Sprintf("QuantumCert ComplexIV commutator invalid c_iv: %v", err))
		}
		AB, err := kcIvMatMul(A, B, prec)
		if err != nil {
			return certErr(errCertInvalid, o.ID, err.Error())
		}
		BA, err := kcIvMatMul(B, A, prec)
		if err != nil {
			return certErr(errCertInvalid, o.ID, err.Error())
		}
		allOk, anyDisjoint := true, false
		for i := 0; i < n; i++ {
			for j := 0; j < n; j++ {
				abmba, err := kcIvSub(AB[i][j], BA[i][j])
				if err != nil {
					return certErr(errCertInvalid, o.ID, err.Error())
				}
				d, err := kcIvSub(abmba, C[i][j])
				if err != nil {
					return certErr(errCertInvalid, o.ID, err.Error())
				}
				if !kcIvContainsZeroWithin(d, tol) {
					allOk = false
				}
				if d.re.lo.Sign() > 0 || d.re.hi.Sign() < 0 || d.im.lo.Sign() > 0 || d.im.hi.Sign() < 0 {
					anyDisjoint = true
				}
			}
		}
		if o.Status == StatusCertified && !allOk {
			return certErr(errCertInvalid, o.ID, "QuantumCert ComplexIV commutator check failed")
		}
		if o.Status == StatusRefuted && !anyDisjoint {
			return certErr(errCertInvalid, o.ID, "QuantumCert ComplexIV commutator REFUTED not strictly violated")
		}
		return nil
	case "heisenberg":
		B, nb, err := parseCIvMat(ev.BIv, "b_iv", prec)
		if err != nil || nb != n {
			return certErr(errCertInvalid, o.ID, fmt.Sprintf("QuantumCert ComplexIV heisenberg invalid b_iv: %v", err))
		}
		if !isHermitianSym(A) || !isHermitianSym(B) {
			return certErr(errCertInvalid, o.ID, "QuantumCert ComplexIV heisenberg requires conjugate-symmetric Hermitian A and B")
		}
		if len(ev.PsiIv) != n {
			return certErr(errCertInvalid, o.ID, "QuantumCert ComplexIV heisenberg psi_iv length mismatch")
		}
		psi := make([]kcIv, n)
		norm2 := kIvFromInt(0, prec)
		for i := 0; i < n; i++ {
			rl, e1 := parseRat(ev.PsiIv[i].Re[0])
			rh, e2 := parseRat(ev.PsiIv[i].Re[1])
			il, e3 := parseRat(ev.PsiIv[i].Im[0])
			ih, e4 := parseRat(ev.PsiIv[i].Im[1])
			if e1 != nil || e2 != nil || e3 != nil || e4 != nil || rl.Cmp(rh) > 0 || il.Cmp(ih) > 0 {
				return certErr(errCertInvalid, o.ID, fmt.Sprintf("QuantumCert psi_iv[%d] invalid", i))
			}
			psi[i] = kcIv{kIvHull(rl, rh, prec), kIvHull(il, ih, prec)}
			if !psi[i].re.isFinite() || !psi[i].im.isFinite() {
				return certErr(errCertInvalid, o.ID, fmt.Sprintf("QuantumCert psi_iv[%d] non-finite interval", i))
			}
			a2, err := kcIvAbs2(psi[i])
			if err != nil {
				return certErr(errCertInvalid, o.ID, err.Error())
			}
			norm2, err = kIvAdd(norm2, a2)
			if err != nil {
				return certErr(errCertInvalid, o.ID, err.Error())
			}
		}
		diffNorm, err := kIvSub(norm2, kIvFromInt(1, prec))
		if err != nil {
			return certErr(errCertInvalid, o.ID, err.Error())
		}
		if !kcIvContainsZeroWithin(kcIv{diffNorm, kIvFromInt(0, prec)}, tol) {
			return certErr(errCertInvalid, o.ID, "QuantumCert ComplexIV heisenberg state not normalized")
		}
		expA, err := kcIvExpect(A, psi, prec)
		if err != nil {
			return certErr(errCertInvalid, o.ID, err.Error())
		}
		expB, err := kcIvExpect(B, psi, prec)
		if err != nil {
			return certErr(errCertInvalid, o.ID, err.Error())
		}
		A2, err := kcIvMatMul(A, A, prec)
		if err != nil {
			return certErr(errCertInvalid, o.ID, err.Error())
		}
		B2, err := kcIvMatMul(B, B, prec)
		if err != nil {
			return certErr(errCertInvalid, o.ID, err.Error())
		}
		expA2, err := kcIvExpect(A2, psi, prec)
		if err != nil {
			return certErr(errCertInvalid, o.ID, err.Error())
		}
		expB2, err := kcIvExpect(B2, psi, prec)
		if err != nil {
			return certErr(errCertInvalid, o.ID, err.Error())
		}
		eAsq, err := kIvPowInt(expA.re, 2)
		if err != nil {
			return certErr(errCertInvalid, o.ID, err.Error())
		}
		eBsq, err := kIvPowInt(expB.re, 2)
		if err != nil {
			return certErr(errCertInvalid, o.ID, err.Error())
		}
		varA, err := kIvSub(expA2.re, eAsq)
		if err != nil {
			return certErr(errCertInvalid, o.ID, err.Error())
		}
		varB, err := kIvSub(expB2.re, eBsq)
		if err != nil {
			return certErr(errCertInvalid, o.ID, err.Error())
		}
		lhs, err := kIvMul(varA, varB)
		if err != nil {
			return certErr(errCertInvalid, o.ID, err.Error())
		}
		AB, err := kcIvMatMul(A, B, prec)
		if err != nil {
			return certErr(errCertInvalid, o.ID, err.Error())
		}
		BA, err := kcIvMatMul(B, A, prec)
		if err != nil {
			return certErr(errCertInvalid, o.ID, err.Error())
		}
		comm := make([][]kcIv, n)
		for i := 0; i < n; i++ {
			comm[i] = make([]kcIv, n)
			for j := 0; j < n; j++ {
				comm[i][j], err = kcIvSub(AB[i][j], BA[i][j])
				if err != nil {
					return certErr(errCertInvalid, o.ID, err.Error())
				}
			}
		}
		expComm, err := kcIvExpect(comm, psi, prec)
		if err != nil {
			return certErr(errCertInvalid, o.ID, err.Error())
		}
		cAbs2, err := kcIvAbs2(expComm)
		if err != nil {
			return certErr(errCertInvalid, o.ID, err.Error())
		}
		rhs, err := kIvMul(kIvFromRat(big.NewRat(1, 4), prec), cAbs2)
		if err != nil {
			return certErr(errCertInvalid, o.ID, err.Error())
		}
		if o.Status == StatusCertified && lhs.lo.Cmp(rhs.hi) < 0 {
			return certErr(errCertInvalid, o.ID, fmt.Sprintf("QuantumCert ComplexIV heisenberg not certified: LHS=[%s,%s], RHS=[%s,%s]", fmtIvBound(lhs.lo), fmtIvBound(lhs.hi), fmtIvBound(rhs.lo), fmtIvBound(rhs.hi)))
		}
		if o.Status == StatusRefuted && lhs.hi.Cmp(rhs.lo) >= 0 {
			return certErr(errCertInvalid, o.ID, "QuantumCert ComplexIV heisenberg REFUTED not strictly violated")
		}
		return nil
	default:
		return certErr(errCertInvalid, o.ID, fmt.Sprintf("unknown QuantumCert kind %q", ev.Kind))
	}
}

func parseCF64Mat(raw [][]ComplexRatEntry, name string) ([][]complex128, int, error) {
	n := len(raw)
	if n == 0 || n > maxMatrixDim {
		return nil, 0, fmt.Errorf("%s invalid matrix size %d", name, n)
	}
	M := make([][]complex128, n)
	for i := 0; i < n; i++ {
		if len(raw[i]) != n {
			return nil, 0, fmt.Errorf("%s must be square", name)
		}
		M[i] = make([]complex128, n)
		for j := 0; j < n; j++ {
			re, e1 := strconv.ParseFloat(strings.TrimSpace(raw[i][j][0]), 64)
			im, e2 := strconv.ParseFloat(strings.TrimSpace(raw[i][j][1]), 64)
			if e1 != nil || e2 != nil || math.IsNaN(re) || math.IsInf(re, 0) || math.IsNaN(im) || math.IsInf(im, 0) {
				return nil, 0, fmt.Errorf("%s[%d][%d] invalid float64 complex entry", name, i, j)
			}
			M[i][j] = complex(re, im)
		}
	}
	return M, n, nil
}

func cf64MatMul(A, B [][]complex128) [][]complex128 {
	n := len(A)
	C := make([][]complex128, n)
	for i := 0; i < n; i++ {
		C[i] = make([]complex128, n)
		for j := 0; j < n; j++ {
			var acc complex128
			for k := 0; k < n; k++ {
				acc += A[i][k] * B[k][j]
			}
			C[i][j] = acc
		}
	}
	return C
}

func cf64Abs(z complex128) float64 {
	return math.Hypot(real(z), imag(z))
}

func cf64Expect(A [][]complex128, psi []complex128) complex128 {
	n := len(psi)
	var acc complex128
	for i := 0; i < n; i++ {
		var row complex128
		for j := 0; j < n; j++ {
			row += A[i][j] * psi[j]
		}
		acc += complex(real(psi[i]), -imag(psi[i])) * row
	}
	return acc
}

func verifyQuantumFloat64(o *Obligation, ev *QuantumCertEvidence) error {
	if o.Status == StatusProved || o.Status == StatusCertified {
		return certErr(errCertPromotionForbidden, o.ID, fmt.Sprintf("QuantumCert float64 CANNOT be promoted to %s (only CHECKED or REFUTED)", o.Status))
	}
	if o.Status != StatusChecked && o.Status != StatusRefuted {
		return certErr(errCertPromotionForbidden, o.ID, fmt.Sprintf("QuantumCert float64 status must be CHECKED or REFUTED, got %s", o.Status))
	}
	tol := ev.Tol
	if math.IsNaN(tol) || math.IsInf(tol, 0) || tol <= 0 || tol > maxQuantumTol {
		return certErr(errCertInvalid, o.ID, fmt.Sprintf("QuantumCert float64 requires finite tol in (0, %g], got %v", maxQuantumTol, tol))
	}
	A, n, err := parseCF64Mat(ev.A, "a")
	if err != nil {
		return certErr(errCertInvalid, o.ID, err.Error())
	}
	conj := func(z complex128) complex128 { return complex(real(z), -imag(z)) }
	cf64Finite := func(z complex128) bool {
		return !math.IsNaN(real(z)) && !math.IsInf(real(z), 0) && !math.IsNaN(imag(z)) && !math.IsInf(imag(z), 0)
	}
	f64Finite := func(x float64) bool {
		return !math.IsNaN(x) && !math.IsInf(x, 0)
	}
	maxHermErr := func(M [][]complex128) (float64, bool) {
		mx := 0.0
		for i := 0; i < n; i++ {
			for j := 0; j < n; j++ {
				d := cf64Abs(conj(M[j][i]) - M[i][j])
				if !f64Finite(d) {
					return 0, false
				}
				if d > mx {
					mx = d
				}
			}
		}
		return mx, true
	}
	var holds bool
	switch ev.Kind {
	case "hermitian":
		mx, ok := maxHermErr(A)
		if !ok {
			return certErr(errCertInvalid, o.ID, "QuantumCert float64 hermitian produced non-finite value")
		}
		holds = mx <= tol
	case "unitary":
		dag := make([][]complex128, n)
		for i := 0; i < n; i++ {
			dag[i] = make([]complex128, n)
			for j := 0; j < n; j++ {
				dag[i][j] = conj(A[j][i])
			}
		}
		P := cf64MatMul(dag, A)
		mx := 0.0
		for i := 0; i < n; i++ {
			for j := 0; j < n; j++ {
				tgt := complex(0, 0)
				if i == j {
					tgt = complex(1, 0)
				}
				if !cf64Finite(P[i][j]) {
					return certErr(errCertInvalid, o.ID, "QuantumCert float64 unitary produced non-finite value")
				}
				d := cf64Abs(P[i][j] - tgt)
				if !f64Finite(d) {
					return certErr(errCertInvalid, o.ID, "QuantumCert float64 unitary error is non-finite")
				}
				if d > mx {
					mx = d
				}
			}
		}
		holds = mx <= tol
	case "commutator":
		B, nb, err := parseCF64Mat(ev.B, "b")
		if err != nil || nb != n {
			return certErr(errCertInvalid, o.ID, fmt.Sprintf("QuantumCert float64 commutator invalid b: %v", err))
		}
		C, nc, err := parseCF64Mat(ev.C, "c")
		if err != nil || nc != n {
			return certErr(errCertInvalid, o.ID, fmt.Sprintf("QuantumCert float64 commutator invalid c: %v", err))
		}
		AB, BA := cf64MatMul(A, B), cf64MatMul(B, A)
		mx := 0.0
		for i := 0; i < n; i++ {
			for j := 0; j < n; j++ {
				if !cf64Finite(AB[i][j]) || !cf64Finite(BA[i][j]) || !cf64Finite(C[i][j]) {
					return certErr(errCertInvalid, o.ID, "QuantumCert float64 commutator produced non-finite entry")
				}
				d := cf64Abs((AB[i][j] - BA[i][j]) - C[i][j])
				if !f64Finite(d) {
					return certErr(errCertInvalid, o.ID, "QuantumCert float64 commutator error is non-finite")
				}
				if d > mx {
					mx = d
				}
			}
		}
		holds = mx <= tol
	case "heisenberg":
		B, nb, err := parseCF64Mat(ev.B, "b")
		if err != nil || nb != n {
			return certErr(errCertInvalid, o.ID, fmt.Sprintf("QuantumCert float64 heisenberg invalid b: %v", err))
		}
		hA, okA := maxHermErr(A)
		hB, okB := maxHermErr(B)
		if !okA || !okB {
			return certErr(errCertInvalid, o.ID, "QuantumCert float64 heisenberg Hermitian check produced non-finite value")
		}
		if hA > tol || hB > tol {
			return certErr(errCertInvalid, o.ID, "QuantumCert float64 heisenberg requires Hermitian A and B within tol")
		}
		if len(ev.Psi) != n {
			return certErr(errCertInvalid, o.ID, "QuantumCert float64 heisenberg psi length mismatch")
		}
		psi := make([]complex128, n)
		norm2 := 0.0
		for i := 0; i < n; i++ {
			re, e1 := strconv.ParseFloat(strings.TrimSpace(ev.Psi[i][0]), 64)
			im, e2 := strconv.ParseFloat(strings.TrimSpace(ev.Psi[i][1]), 64)
			if e1 != nil || e2 != nil || !f64Finite(re) || !f64Finite(im) {
				return certErr(errCertInvalid, o.ID, fmt.Sprintf("QuantumCert float64 psi[%d] invalid", i))
			}
			psi[i] = complex(re, im)
			norm2 += re*re + im*im
			if !f64Finite(norm2) {
				return certErr(errCertInvalid, o.ID, "QuantumCert float64 heisenberg state norm overflowed")
			}
		}
		if math.Abs(norm2-1.0) > tol {
			return certErr(errCertInvalid, o.ID, fmt.Sprintf("QuantumCert float64 heisenberg state not normalized (|norm^2-1|=%g > %g)", math.Abs(norm2-1.0), tol))
		}
		eAc := cf64Expect(A, psi)
		eBc := cf64Expect(B, psi)
		eA2c := cf64Expect(cf64MatMul(A, A), psi)
		eB2c := cf64Expect(cf64MatMul(B, B), psi)
		if !cf64Finite(eAc) || !cf64Finite(eBc) || !cf64Finite(eA2c) || !cf64Finite(eB2c) {
			return certErr(errCertInvalid, o.ID, "QuantumCert float64 heisenberg expectation produced non-finite value")
		}
		expA, expB := real(eAc), real(eBc)
		expA2, expB2 := real(eA2c), real(eB2c)
		varA := expA2 - expA*expA
		varB := expB2 - expB*expB
		lhs := varA * varB
		if !f64Finite(varA) || !f64Finite(varB) || !f64Finite(lhs) {
			return certErr(errCertInvalid, o.ID, "QuantumCert float64 heisenberg variance produced non-finite value")
		}
		AB, BA := cf64MatMul(A, B), cf64MatMul(B, A)
		comm := make([][]complex128, n)
		for i := 0; i < n; i++ {
			comm[i] = make([]complex128, n)
			for j := 0; j < n; j++ {
				if !cf64Finite(AB[i][j]) || !cf64Finite(BA[i][j]) {
					return certErr(errCertInvalid, o.ID, "QuantumCert float64 heisenberg commutator produced non-finite entry")
				}
				comm[i][j] = AB[i][j] - BA[i][j]
				if !cf64Finite(comm[i][j]) {
					return certErr(errCertInvalid, o.ID, "QuantumCert float64 heisenberg commutator entry is non-finite")
				}
			}
		}
		ec := cf64Expect(comm, psi)
		if !cf64Finite(ec) {
			return certErr(errCertInvalid, o.ID, "QuantumCert float64 heisenberg commutator expectation is non-finite")
		}
		rhs := 0.25 * (real(ec)*real(ec) + imag(ec)*imag(ec))
		if !f64Finite(rhs) || !f64Finite(lhs+tol) {
			return certErr(errCertInvalid, o.ID, "QuantumCert float64 heisenberg bound produced non-finite value")
		}
		holds = lhs+tol >= rhs
	default:
		return certErr(errCertInvalid, o.ID, fmt.Sprintf("unknown QuantumCert kind %q", ev.Kind))
	}
	if o.Status == StatusChecked && !holds {
		return certErr(errCertInvalid, o.ID, fmt.Sprintf("QuantumCert float64 %s check exceeded tol %g", ev.Kind, tol))
	}
	if o.Status == StatusRefuted && holds {
		return certErr(errCertInvalid, o.ID, fmt.Sprintf("QuantumCert float64 %s holds within tol %g (cannot be REFUTED)", ev.Kind, tol))
	}
	return nil
}

func verifyQuantumCert(o *Obligation) error {
	var ev QuantumCertEvidence
	if err := decodeEvidence(o, &ev); err != nil {
		return err
	}
	switch ev.Mode {
	case "ComplexRat":
		return verifyQuantumRat(o, &ev)
	case "ComplexIV":
		return verifyQuantumIV(o, &ev)
	case "float64", "ComplexFloat":
		return verifyQuantumFloat64(o, &ev)
	default:
		return certErr(errCertInvalid, o.ID, fmt.Sprintf("unknown QuantumCert mode %q", ev.Mode))
	}
}

// ============================================================================
// 8. RulePdeMonitor (CHECKED ONLY)
// ============================================================================

func verifyPdeMonitor(o *Obligation) error {
	if o.Status != StatusChecked {
		return certErr(errCertPromotionForbidden, o.ID, fmt.Sprintf("PdeMonitor MUST have status CHECKED ONLY (never %s)", o.Status))
	}
	var ev PdeMonitorEvidence
	if err := decodeEvidence(o, &ev); err != nil {
		return err
	}
	if strings.TrimSpace(ev.Scheme) == "" {
		return certErr(errCertInvalid, o.ID, "PdeMonitor requires non-empty scheme")
	}
	finite := func(x float64) bool { return !math.IsNaN(x) && !math.IsInf(x, 0) }
	if !finite(ev.CFL) || !finite(ev.CFLLimit) || !finite(ev.MaxDiv) ||
		!finite(ev.EnergyRatio) || !finite(ev.NormErr) || !finite(ev.Tol) {
		return certErr(errCertInvalid, o.ID, "PdeMonitor metrics must all be finite")
	}
	if ev.CFLLimit <= 0 || ev.CFL < 0 || ev.Tol <= 0 || ev.Tol > maxPdeMonitorTol {
		return certErr(errCertInvalid, o.ID, fmt.Sprintf("PdeMonitor requires cfl >= 0, cfl_limit > 0, and 0 < tol <= %g (got tol=%g)", maxPdeMonitorTol, ev.Tol))
	}
	if ev.CFL > ev.CFLLimit {
		return certErr(errCertInvalid, o.ID, fmt.Sprintf("PdeMonitor CFL violation: cfl=%g > cfl_limit=%g", ev.CFL, ev.CFLLimit))
	}
	if ev.MaxDiv < 0 || ev.MaxDiv > ev.Tol {
		return certErr(errCertInvalid, o.ID, fmt.Sprintf("PdeMonitor max_div=%g exceeds tol=%g", ev.MaxDiv, ev.Tol))
	}
	if ev.NormErr < 0 || ev.NormErr > ev.Tol {
		return certErr(errCertInvalid, o.ID, fmt.Sprintf("PdeMonitor norm_err=%g exceeds tol=%g", ev.NormErr, ev.Tol))
	}
	if ev.EnergyRatio < 0 || ev.EnergyRatio > 1.0+ev.Tol {
		return certErr(errCertInvalid, o.ID, fmt.Sprintf("PdeMonitor energy_ratio=%g exceeds 1+tol (%g)", ev.EnergyRatio, 1.0+ev.Tol))
	}
	return nil
}

// ============================================================================
// 9. RuleBmcCert (refuted trace / bounded unrolling / k_induction)
// ============================================================================

func isNextStateKey(k string) bool {
	return strings.HasSuffix(k, "_next") || strings.HasPrefix(k, "next_") || strings.HasSuffix(k, "_p")
}

func exprVarSet(exprs ...string) map[string]bool {
	out := map[string]bool{}
	for _, s := range exprs {
		if e, err := parseKExpr(s); err == nil {
			collectVars(e, out)
		}
	}
	return out
}

func normGoalText(s string) string {
	return strings.ToLower(strings.Join(strings.Fields(s), ""))
}

func goalContainsAny(goal string, keywords []string, formulas ...string) bool {
	low := strings.ToLower(strings.TrimSpace(goal))
	if low == "" {
		return false
	}
	for _, kw := range keywords {
		if strings.Contains(low, strings.ToLower(kw)) {
			return true
		}
	}
	ng := normGoalText(goal)
	for _, f := range formulas {
		nf := normGoalText(f)
		if nf != "" && strings.Contains(ng, nf) {
			return true
		}
	}
	return false
}

func kStripTrivialIdent(e *kExpr) *kExpr {
	if e == nil {
		return nil
	}
	e = kNormRatLit(e)
	cp := *e
	cp.lhs = kStripTrivialIdent(e.lhs)
	cp.rhs = kStripTrivialIdent(e.rhs)
	if len(e.args) > 0 {
		cp.args = make([]*kExpr, len(e.args))
		for i, a := range e.args {
			cp.args[i] = kStripTrivialIdent(a)
		}
	}
	isRatVal := func(x *kExpr, num, den int64) bool {
		return x != nil && x.kind == keNum && x.num != nil && x.num.Cmp(big.NewRat(num, den)) == 0
	}
	if cp.kind == keBin {
		switch cp.op {
		case "+":
			if isRatVal(cp.rhs, 0, 1) {
				return cp.lhs
			}
			if isRatVal(cp.lhs, 0, 1) {
				return cp.rhs
			}
		case "-":
			if isRatVal(cp.rhs, 0, 1) {
				return cp.lhs
			}
		case "*":
			if isRatVal(cp.rhs, 1, 1) {
				return cp.lhs
			}
			if isRatVal(cp.lhs, 1, 1) {
				return cp.rhs
			}
			if isRatVal(cp.lhs, 0, 1) || isRatVal(cp.rhs, 0, 1) {
				return &kExpr{kind: keNum, num: big.NewRat(0, 1)}
			}
		case "/":
			if isRatVal(cp.rhs, 1, 1) {
				return cp.lhs
			}
		case "^":
			if isRatVal(cp.rhs, 1, 1) {
				return cp.lhs
			}
		}
	}
	return &cp
}

func isBareKeywordGoal(goal string, keywords []string) bool {
	ng := normGoalText(goal)
	if ng == "" {
		return true
	}
	for _, kw := range keywords {
		if ng == normGoalText(kw) {
			return true
		}
	}
	return false
}

func collectFormulaAtoms(formulas []string) []string {
	seen := map[string]bool{}
	var out []string
	add := func(s string) {
		ns := normGoalText(s)
		if ns != "" && !seen[ns] {
			seen[ns] = true
			out = append(out, ns)
		}
	}
	var walk func(e *kExpr)
	walk = func(e *kExpr) {
		if e == nil {
			return
		}
		if e.kind == keBin && (e.op == "&&" || e.op == "||") {
			walk(e.lhs)
			walk(e.rhs)
			return
		}
		add(formatKExprCanon(e))
		if e.kind == keBin {
			ls := formatKExprCanon(e.lhs)
			rs := formatKExprCanon(e.rhs)
			switch e.op {
			case ">=":
				add(ls + "<" + rs)
			case "<":
				add(ls + ">=" + rs)
			case "<=":
				add(ls + ">" + rs)
			case ">":
				add(ls + "<=" + rs)
			case "==":
				add(ls + "!=" + rs)
				add(rs + "==" + ls)
				add(rs + "!=" + ls)
			case "!=":
				add(ls + "==" + rs)
				add(rs + "!=" + ls)
				add(rs + "==" + ls)
			}
		}
	}
	for _, f := range formulas {
		add(f)
		if e, err := parseKExpr(f); err == nil {
			walk(e)
		}
	}
	return out
}

func collectFormulaTextAtoms(formulas []string) []string {
	seen := map[string]bool{}
	var out []string
	add := func(s string) {
		ns := normGoalText(s)
		if ns != "" && !seen[ns] {
			seen[ns] = true
			out = append(out, ns)
		}
	}
	for _, f := range formulas {
		add(f)
		// Also split raw text on top-level && / || so user whitespace/syntax matches goal strings directly.
		splitTop := func(s, sep string) []string {
			var res []string
			depth, start := 0, 0
			for i := 0; i < len(s); i++ {
				if s[i] == '(' {
					depth++
				} else if s[i] == ')' {
					depth--
				} else if depth == 0 && strings.HasPrefix(s[i:], sep) {
					res = append(res, strings.TrimSpace(s[start:i]))
					i += len(sep) - 1
					start = i + 1
				}
			}
			if start < len(s) {
				res = append(res, strings.TrimSpace(s[start:]))
			}
			return res
		}
		for _, c := range splitTop(f, "&&") {
			for _, d := range splitTop(c, "||") {
				add(stripOuterParens(d))
			}
		}
	}
	return out
}

func goalContainsFormula(goal string, formulas ...string) bool {
	ng := normGoalText(goal)
	if ng == "" {
		return false
	}
	for _, a := range collectFormulaTextAtoms(formulas) {
		if a != "" && strings.Contains(ng, a) {
			return true
		}
	}
	return false
}

func atomMatchesFormula(atomExpr string, formulas []string, allowSideMatch bool) bool {
	ae, err := parseKExpr(atomExpr)
	if err != nil {
		return false
	}
	if ae.kind == keNot && ae.lhs != nil {
		ae = ae.lhs
	}
	canonAtom := normGoalText(formatKExprCanon(ae))
	rawAtom := normGoalText(atomExpr)
	for _, fa := range collectFormulaAtoms(formulas) {
		if fa == canonAtom || fa == rawAtom {
			return true
		}
	}
	for _, fa := range collectFormulaTextAtoms(formulas) {
		if fa == rawAtom {
			return true
		}
	}
	if allowSideMatch && ae.kind == keBin && (ae.op == "==" || ae.op == "!=") {
		sides := map[string]bool{}
		for _, f := range formulas {
			if fe, ferr := parseKExpr(f); ferr == nil {
				sides[normGoalText(formatKExprCanon(fe))] = true
				if fe.kind == keBin && (fe.op == "==" || fe.op == "!=") {
					sides[normGoalText(formatKExprCanon(fe.lhs))] = true
					sides[normGoalText(formatKExprCanon(fe.rhs))] = true
				}
			}
		}
		ls := normGoalText(formatKExprCanon(ae.lhs))
		rs := normGoalText(formatKExprCanon(ae.rhs))
		if sides[ls] && sides[rs] {
			return true
		}
	}
	return false
}

func baseStateVarCount(vars map[string]bool) int {
	count := 0
	for v := range vars {
		if !isNextStateKey(v) {
			count++
		}
	}
	return count
}

func checkSubProofBinds(sp *Obligation, requiredVars map[string]bool, role string, keywords []string, allowSatRup bool, allowPolyEq bool, allowSideMatch bool, minRupVars int, formulas ...string) error {
	switch sp.Rule {
	case RuleSmtUnsat:
		var sev SmtUnsatEvidence
		if err := decodeEvidence(sp, &sev); err != nil {
			return err
		}
		if len(sev.Atoms) == 0 {
			return certErr(errCertInvalid, sp.ID, fmt.Sprintf("%s SmtUnsat sub-proof must bind atoms to formula (empty atoms)", role))
		}
		if len(requiredVars) == 0 {
			return nil
		}
		atomVars := map[string]bool{}
		atomMatchedFormula := false
		for _, a := range sev.Atoms {
			if strings.TrimSpace(a.Expr) == "" {
				continue
			}
			if e, err := parseKExpr(a.Expr); err == nil {
				collectVars(e, atomVars)
			}
			if atomMatchesFormula(a.Expr, formulas, allowSideMatch) {
				atomMatchedFormula = true
			}
		}
		matched := false
		for v := range requiredVars {
			if atomVars[v] {
				matched = true
				break
			}
		}
		if !matched {
			return certErr(errCertInvalid, sp.ID, fmt.Sprintf("%s SmtUnsat sub-proof atoms do not reference any formula variable", role))
		}
		if !atomMatchedFormula {
			return certErr(errCertInvalid, sp.ID, fmt.Sprintf("%s SmtUnsat sub-proof atoms do not match any role formula", role))
		}
		if !goalContainsFormula(sp.Goal, formulas...) {
			return certErr(errCertInvalid, sp.ID, fmt.Sprintf("%s SmtUnsat sub-proof goal %q does not reference any role formula", role, sp.Goal))
		}
		return nil
	case RuleSatUnsatRup:
		if !allowSatRup {
			return certErr(errCertInvalid, sp.ID, fmt.Sprintf("%s does not allow unbound SatUnsatRup sub-proof", role))
		}
		if isBareKeywordGoal(sp.Goal, keywords) {
			return certErr(errCertInvalid, sp.ID, fmt.Sprintf("%s SatUnsatRup sub-proof goal %q is only a bare keyword", role, sp.Goal))
		}
		var rev SatUnsatRupEvidence
		if err := decodeEvidence(sp, &rev); err != nil {
			return err
		}
		usedVars := map[int32]bool{}
		for _, cl := range rev.Clauses {
			for _, lit := range cl {
				if lit >= 0 {
					usedVars[lit/2] = true
				}
			}
		}
		if minRupVars > 0 && (rev.NumVars < minRupVars || len(usedVars) < minRupVars) {
			return certErr(errCertInvalid, sp.ID, fmt.Sprintf("%s SatUnsatRup sub-proof uses %d vars (num_vars=%d), below required minimum %d for model variables", role, len(usedVars), rev.NumVars, minRupVars))
		}
		if minRupVars > 0 && len(rev.Clauses) < minRupVars+1 {
			return certErr(errCertInvalid, sp.ID, fmt.Sprintf("%s SatUnsatRup sub-proof has %d clauses, below required minimum %d", role, len(rev.Clauses), minRupVars+1))
		}
		return nil
	case RuleBoundedForall:
		var bev BoundedForallEvidence
		if err := decodeEvidence(sp, &bev); err != nil {
			return err
		}
		if len(requiredVars) == 0 {
			return certErr(errCertInvalid, sp.ID, fmt.Sprintf("%s BoundedForall sub-proof has no formula variables to bind", role))
		}
		bVars := map[string]bool{}
		if bev.Var != "" {
			bVars[bev.Var] = true
		}
		if e, err := parseKExpr(bev.Expr); err == nil {
			collectVars(e, bVars)
		}
		matched := false
		for v := range requiredVars {
			if bVars[v] {
				matched = true
				break
			}
		}
		if !matched {
			return certErr(errCertInvalid, sp.ID, fmt.Sprintf("%s BoundedForall sub-proof does not reference any formula variable", role))
		}
		if !goalContainsFormula(sp.Goal, formulas...) {
			return certErr(errCertInvalid, sp.ID, fmt.Sprintf("%s BoundedForall sub-proof goal %q does not reference any role formula", role, sp.Goal))
		}
		return nil
	case RulePolyEq:
		if !allowPolyEq {
			return certErr(errCertInvalid, sp.ID, fmt.Sprintf("%s does not allow PolyEq sub-proof", role))
		}
		var pev PolyEqEvidence
		if err := decodeEvidence(sp, &pev); err != nil {
			return err
		}
		if normGoalText(pev.LHS) == normGoalText(pev.RHS) {
			return certErr(errCertInvalid, sp.ID, fmt.Sprintf("%s PolyEq sub-proof is syntactically trivial (%s == %s)", role, pev.LHS, pev.RHS))
		}
		le, err1 := parseKExpr(pev.LHS)
		re, err2 := parseKExpr(pev.RHS)
		if err1 != nil || err2 != nil {
			return certErr(errCertInvalid, sp.ID, fmt.Sprintf("%s PolyEq sub-proof has invalid expr (%s == %s)", role, pev.LHS, pev.RHS))
		}
		if kExprEqual(kStripTrivialIdent(le), kStripTrivialIdent(re)) {
			return certErr(errCertInvalid, sp.ID, fmt.Sprintf("%s PolyEq sub-proof is a trivial identity (%s == %s)", role, pev.LHS, pev.RHS))
		}
		if !atomMatchesFormula(pev.LHS+" == "+pev.RHS, formulas, false) {
			return certErr(errCertInvalid, sp.ID, fmt.Sprintf("%s PolyEq sub-proof (%s == %s) does not match any role formula", role, pev.LHS, pev.RHS))
		}
		if !goalContainsFormula(sp.Goal, formulas...) {
			return certErr(errCertInvalid, sp.ID, fmt.Sprintf("%s PolyEq sub-proof goal %q does not reference any role formula", role, sp.Goal))
		}
		return nil
	default:
		return certErr(errCertInvalid, sp.ID, fmt.Sprintf("%s sub-proof rule %s cannot be semantically bound to formula variables", role, sp.Rule))
	}
}

func verifyBmcCert(o *Obligation, depth int) error {
	var ev BmcCertEvidence
	if err := decodeEvidence(o, &ev); err != nil {
		return err
	}
	if ev.K < 0 {
		return certErr(errCertInvalid, o.ID, fmt.Sprintf("BmcCert invalid k=%d", ev.K))
	}
	if strings.TrimSpace(ev.Init) == "" || strings.TrimSpace(ev.Trans) == "" || strings.TrimSpace(ev.Safe) == "" {
		return certErr(errCertInvalid, o.ID, "BmcCert requires non-empty init, trans, and safe")
	}
	switch ev.Mode {
	case "refuted":
		if o.Status != StatusRefuted {
			return certErr(errCertPromotionForbidden, o.ID, fmt.Sprintf("BmcCert refuted mode requires status REFUTED, got %s", o.Status))
		}
		if len(ev.Trace) == 0 || len(ev.Trace) > ev.K+1 {
			return certErr(errCertInvalid, o.ID, fmt.Sprintf("BmcCert trace length %d out of range [1, %d]", len(ev.Trace), ev.K+1))
		}
		initExpr, err := parseKExpr(ev.Init)
		if err != nil {
			return certErr(errCertInvalid, o.ID, fmt.Sprintf("BmcCert init: %v", err))
		}
		transExpr, err := parseKExpr(ev.Trans)
		if err != nil {
			return certErr(errCertInvalid, o.ID, fmt.Sprintf("BmcCert trans: %v", err))
		}
		safeExpr, err := parseKExpr(ev.Safe)
		if err != nil {
			return certErr(errCertInvalid, o.ID, fmt.Sprintf("BmcCert safe: %v", err))
		}
		states := make([]map[string]*big.Rat, len(ev.Trace))
		for i, st := range ev.Trace {
			if st.Step != i {
				return certErr(errCertInvalid, o.ID, fmt.Sprintf("BmcCert trace step %d expected index %d", st.Step, i))
			}
			env := make(map[string]*big.Rat, len(st.State))
			for k, v := range st.State {
				r, err := parseRat(v)
				if err != nil {
					return certErr(errCertInvalid, o.ID, fmt.Sprintf("BmcCert step %d var %q: %v", i, k, err))
				}
				env[k] = r
			}
			states[i] = env
		}
		okInit, err := evalBoolExpr(initExpr, states[0])
		if err != nil || !okInit {
			return certErr(errCertInvalid, o.ID, fmt.Sprintf("BmcCert trace step 0 fails Init: %v", err))
		}
		for i := 0; i < len(states)-1; i++ {
			tenv := make(map[string]*big.Rat, len(states[i])*3)
			for k, v := range states[i] {
				if isNextStateKey(k) {
					continue
				}
				tenv[k] = v
			}
			for k, v := range states[i+1] {
				if isNextStateKey(k) {
					continue
				}
				tenv[k+"_next"] = v
				tenv["next_"+k] = v
				tenv[k+"_p"] = v
			}
			okT, err := evalBoolExpr(transExpr, tenv)
			if err != nil || !okT {
				return certErr(errCertInvalid, o.ID, fmt.Sprintf("BmcCert transition %d->%d fails Trans: %v", i, i+1, err))
			}
		}
		okSafe, err := evalBoolExpr(safeExpr, states[len(states)-1])
		if err != nil || okSafe {
			return certErr(errCertInvalid, o.ID, fmt.Sprintf("BmcCert final trace step %d does not violate Safe (ok=%v, err=%v)", len(states)-1, okSafe, err))
		}
		return nil
	case "bounded":
		if o.Status != StatusBounded {
			return certErr(errCertPromotionForbidden, o.ID, fmt.Sprintf("BmcCert bounded mode MUST have status BOUNDED (never %s)", o.Status))
		}
		if _, err := parseKExpr(ev.Init); err != nil {
			return certErr(errCertInvalid, o.ID, fmt.Sprintf("BmcCert init: %v", err))
		}
		if _, err := parseKExpr(ev.Trans); err != nil {
			return certErr(errCertInvalid, o.ID, fmt.Sprintf("BmcCert trans: %v", err))
		}
		if _, err := parseKExpr(ev.Safe); err != nil {
			return certErr(errCertInvalid, o.ID, fmt.Sprintf("BmcCert safe: %v", err))
		}
		if len(o.SubProofs) != 1 {
			return certErr(errCertInvalid, o.ID, fmt.Sprintf("BmcCert bounded requires exactly 1 sub-proof, got %d", len(o.SubProofs)))
		}
		sp := &o.SubProofs[0]
		if sp.Rule != RuleSmtUnsat && sp.Rule != RuleSatUnsatRup {
			return certErr(errCertInvalid, o.ID, fmt.Sprintf("BmcCert bounded sub-proof must be SmtUnsat or SatUnsatRup, got %s", sp.Rule))
		}
		if sp.Status != StatusProved && sp.Status != StatusRefuted {
			return certErr(errCertPromotionForbidden, o.ID, fmt.Sprintf("BmcCert bounded sub-proof must be PROVED or REFUTED, got %s", sp.Status))
		}
		if !goalContainsAny(sp.Goal, []string{"bmc", "unroll", fmt.Sprintf("k=%d", ev.K)}, ev.Init, ev.Trans, ev.Safe) {
			return certErr(errCertInvalid, o.ID, fmt.Sprintf("BmcCert bounded sub-proof goal %q does not bind to BMC model/bound", sp.Goal))
		}
		if err := verifyObligationDepth(sp, depth+1); err != nil {
			return err
		}
		modelVars := exprVarSet(ev.Init, ev.Trans, ev.Safe)
		minRupVars := baseStateVarCount(modelVars) * (ev.K + 1)
		if len(modelVars) > minRupVars {
			minRupVars = len(modelVars)
		}
		return checkSubProofBinds(sp, modelVars, "BmcCert bounded", []string{"bmc", "unroll", fmt.Sprintf("k=%d", ev.K)}, true, false, false, minRupVars, ev.Init, ev.Trans, ev.Safe)
	case "k_induction":
		if o.Status != StatusProved {
			return certErr(errCertPromotionForbidden, o.ID, fmt.Sprintf("BmcCert k_induction requires status PROVED, got %s", o.Status))
		}
		if _, err := parseKExpr(ev.Init); err != nil {
			return certErr(errCertInvalid, o.ID, fmt.Sprintf("BmcCert init: %v", err))
		}
		if _, err := parseKExpr(ev.Trans); err != nil {
			return certErr(errCertInvalid, o.ID, fmt.Sprintf("BmcCert trans: %v", err))
		}
		if _, err := parseKExpr(ev.Safe); err != nil {
			return certErr(errCertInvalid, o.ID, fmt.Sprintf("BmcCert safe: %v", err))
		}
		if len(o.SubProofs) != 3 {
			return certErr(errCertInvalid, o.ID, fmt.Sprintf("BmcCert k_induction requires exactly 3 sub-proofs (base, step, safety), got %d", len(o.SubProofs)))
		}
		roles := []struct {
			name     string
			keywords []string
			formulas []string
		}{
			{"base", []string{"base", "init"}, []string{ev.Init, ev.Safe}},
			{"step", []string{"step", "ind", "trans"}, []string{ev.Trans, ev.Safe}},
			{"safety", []string{"safe", "inv"}, []string{ev.Safe}},
		}
		modelVars := exprVarSet(ev.Init, ev.Trans, ev.Safe)
		minRupVars := baseStateVarCount(modelVars) * (ev.K + 1)
		if len(modelVars) > minRupVars {
			minRupVars = len(modelVars)
		}
		for i := range o.SubProofs {
			sp := &o.SubProofs[i]
			if sp.Status != StatusProved {
				return certErr(errCertPromotionForbidden, o.ID, fmt.Sprintf("BmcCert k_induction sub-proof %d (%s) must be PROVED, got %s", i, sp.ID, sp.Status))
			}
			if sp.Rule != RuleSmtUnsat && sp.Rule != RuleSatUnsatRup {
				return certErr(errCertInvalid, o.ID, fmt.Sprintf("BmcCert k_induction %s sub-proof (%s) must be SmtUnsat or SatUnsatRup, got %s", roles[i].name, sp.ID, sp.Rule))
			}
			if !goalContainsAny(sp.Goal, roles[i].keywords, roles[i].formulas...) {
				return certErr(errCertInvalid, o.ID, fmt.Sprintf("BmcCert k_induction %s sub-proof goal %q does not bind to role/model", roles[i].name, sp.Goal))
			}
			if err := verifyObligationDepth(sp, depth+1); err != nil {
				return err
			}
			if err := checkSubProofBinds(sp, modelVars, "BmcCert "+roles[i].name, roles[i].keywords, true, false, false, minRupVars, roles[i].formulas...); err != nil {
				return err
			}
		}
		return nil
	default:
		return certErr(errCertInvalid, o.ID, fmt.Sprintf("unknown BmcCert mode %q", ev.Mode))
	}
}

// ============================================================================
// 10. RuleSynthCert (smt -> PROVED, bounded -> BOUNDED ONLY)
// ============================================================================

func verifySynthCert(o *Obligation, depth int) error {
	var ev SynthCertEvidence
	if err := decodeEvidence(o, &ev); err != nil {
		return err
	}
	if strings.TrimSpace(ev.Spec) == "" || strings.TrimSpace(ev.Candidate) == "" {
		return certErr(errCertInvalid, o.ID, "SynthCert requires non-empty spec and candidate")
	}
	switch ev.Mode {
	case "smt":
		if o.Status != StatusProved {
			return certErr(errCertPromotionForbidden, o.ID, fmt.Sprintf("SynthCert smt mode requires status PROVED, got %s", o.Status))
		}
		if _, err := parseKExpr(ev.Spec); err != nil {
			return certErr(errCertInvalid, o.ID, fmt.Sprintf("SynthCert spec: %v", err))
		}
		if _, err := parseKExpr(ev.Candidate); err != nil {
			return certErr(errCertInvalid, o.ID, fmt.Sprintf("SynthCert candidate: %v", err))
		}
		if len(o.SubProofs) != 1 {
			return certErr(errCertInvalid, o.ID, fmt.Sprintf("SynthCert smt requires exactly 1 SmtUnsat sub-proof, got %d", len(o.SubProofs)))
		}
		sp := &o.SubProofs[0]
		if sp.Rule != RuleSmtUnsat {
			return certErr(errCertInvalid, o.ID, fmt.Sprintf("SynthCert smt sub-proof must be SmtUnsat, got %s", sp.Rule))
		}
		if sp.Status != StatusProved {
			return certErr(errCertPromotionForbidden, o.ID, fmt.Sprintf("SynthCert smt sub-proof must be PROVED, got %s", sp.Status))
		}
		if !goalContainsAny(sp.Goal, []string{"spec", "candidate", "synth"}, ev.Spec, ev.Candidate) {
			return certErr(errCertInvalid, o.ID, fmt.Sprintf("SynthCert smt sub-proof goal %q does not bind to spec/candidate", sp.Goal))
		}
		if err := verifyObligationDepth(sp, depth+1); err != nil {
			return err
		}
		return checkSubProofBinds(sp, exprVarSet(ev.Spec, ev.Candidate), "SynthCert smt", []string{"spec", "candidate", "synth"}, false, false, true, 0, ev.Spec, ev.Candidate)
	case "bounded":
		if o.Status != StatusBounded {
			return certErr(errCertPromotionForbidden, o.ID, fmt.Sprintf("SynthCert bounded mode MUST have status BOUNDED (never %s)", o.Status))
		}
		if len(ev.Inputs) == 0 {
			return certErr(errCertInvalid, o.ID, "SynthCert bounded requires at least 1 test input")
		}
		specExpr, err := parseKExpr(ev.Spec)
		if err != nil {
			return certErr(errCertInvalid, o.ID, fmt.Sprintf("SynthCert spec: %v", err))
		}
		candExpr, err := parseKExpr(ev.Candidate)
		if err != nil {
			return certErr(errCertInvalid, o.ID, fmt.Sprintf("SynthCert candidate: %v", err))
		}
		rv := strings.TrimSpace(ev.ResultVar)
		if rv == "" {
			rv = "res"
		}
		for i, inp := range ev.Inputs {
			env := make(map[string]*big.Rat, len(inp)+2)
			for k, v := range inp {
				if k == "result" || k == rv {
					return certErr(errCertInvalid, o.ID, fmt.Sprintf("SynthCert input %d must not supply reserved result variable %q", i, k))
				}
				r, err := parseRat(v)
				if err != nil {
					return certErr(errCertInvalid, o.ID, fmt.Sprintf("SynthCert input %d var %q: %v", i, k, err))
				}
				env[k] = r
			}
			cv, err := evalRatExpr(candExpr, env)
			if err != nil {
				return certErr(errCertInvalid, o.ID, fmt.Sprintf("SynthCert candidate eval failed on input %d: %v", i, err))
			}
			env[rv] = cv
			env["result"] = cv
			ok, err := evalBoolExpr(specExpr, env)
			if err != nil || !ok {
				return certErr(errCertInvalid, o.ID, fmt.Sprintf("SynthCert candidate falsified spec on input %d (ok=%v, err=%v)", i, ok, err))
			}
		}
		return nil
	default:
		return certErr(errCertInvalid, o.ID, fmt.Sprintf("unknown SynthCert mode %q", ev.Mode))
	}
}

// ============================================================================
// 11. RuleLoopInvariant (base, step, post, optional termination; honest Combine)
// ============================================================================

func verifyLoopInvariant(o *Obligation, depth int) error {
	var ev LoopInvariantEvidence
	if err := decodeEvidence(o, &ev); err != nil {
		return err
	}
	if strings.TrimSpace(ev.Pre) == "" || strings.TrimSpace(ev.Cond) == "" ||
		strings.TrimSpace(ev.Trans) == "" || strings.TrimSpace(ev.Inv) == "" ||
		strings.TrimSpace(ev.Post) == "" {
		return certErr(errCertInvalid, o.ID, "LoopInvariant requires non-empty pre, cond, trans, inv, and post")
	}
	if len(o.SubProofs) < 3 {
		return certErr(errCertInvalid, o.ID, fmt.Sprintf("LoopInvariant requires at least 3 sub-proofs (base, step, post), got %d", len(o.SubProofs)))
	}
	byID := make(map[string]int, len(o.SubProofs))
	for i := range o.SubProofs {
		sp := &o.SubProofs[i]
		if sp.ID != "" {
			if _, dup := byID[sp.ID]; dup {
				return certErr(errCertInvalid, o.ID, fmt.Sprintf("LoopInvariant duplicate sub-proof id %q", sp.ID))
			}
			byID[sp.ID] = i
		}
		if err := verifyObligationDepth(sp, depth+1); err != nil {
			return err
		}
	}
	var baseIdx, stepIdx, postIdx, termIdx int
	hasTerm := false
	if ev.BaseID != "" || ev.StepID != "" || ev.PostID != "" || ev.TermID != "" {
		if ev.BaseID == "" || ev.StepID == "" || ev.PostID == "" {
			return certErr(errCertInvalid, o.ID, "LoopInvariant explicit role ids require base_id, step_id, and post_id")
		}
		req := []string{ev.BaseID, ev.StepID, ev.PostID}
		if ev.TermID != "" {
			req = append(req, ev.TermID)
		}
		seen := map[string]bool{}
		for _, id := range req {
			if seen[id] {
				return certErr(errCertInvalid, o.ID, fmt.Sprintf("LoopInvariant role id %q reused", id))
			}
			seen[id] = true
			if _, ok := byID[id]; !ok {
				return certErr(errCertInvalid, o.ID, fmt.Sprintf("LoopInvariant missing required sub-proof id %q", id))
			}
		}
		baseIdx, stepIdx, postIdx = byID[ev.BaseID], byID[ev.StepID], byID[ev.PostID]
		if ev.TermID != "" {
			termIdx = byID[ev.TermID]
			hasTerm = true
		}
	} else {
		if len(o.SubProofs) > 4 {
			return certErr(errCertInvalid, o.ID, fmt.Sprintf("LoopInvariant expects 3 or 4 sub-proofs when role ids are omitted, got %d", len(o.SubProofs)))
		}
		baseIdx, stepIdx, postIdx = 0, 1, 2
		if len(o.SubProofs) == 4 {
			termIdx = 3
			hasTerm = true
		}
	}
	expected := computeOverallStatus(o.SubProofs)
	if o.Status != expected {
		return certErr(errCertPromotionForbidden, o.ID, fmt.Sprintf("LoopInvariant status %q does not match honest Combine %q of sub-proofs", o.Status, expected))
	}
	type loopRole struct {
		idx      int
		name     string
		keywords []string
		formulas []string
	}
	roles := []loopRole{
		{baseIdx, "base", []string{"base", "pre", "inv"}, []string{ev.Pre, ev.Inv}},
		{stepIdx, "step", []string{"step", "cond", "trans", "inv"}, []string{ev.Cond, ev.Trans, ev.Inv}},
		{postIdx, "post", []string{"post", "exit", "inv"}, []string{ev.Post, ev.Inv}},
	}
	if hasTerm {
		roles = append(roles, loopRole{termIdx, "term", []string{"term", "variant", "dec"}, []string{ev.Variant, ev.Cond}})
	}
	for _, r := range roles {
		sp := &o.SubProofs[r.idx]
		if strings.TrimSpace(sp.Goal) == "" {
			return certErr(errCertInvalid, o.ID, fmt.Sprintf("LoopInvariant %s sub-proof (%s) has empty goal", r.name, sp.ID))
		}
		if !goalContainsAny(sp.Goal, r.keywords, r.formulas...) {
			return certErr(errCertInvalid, o.ID, fmt.Sprintf("LoopInvariant %s sub-proof goal %q does not bind to role/formula", r.name, sp.Goal))
		}
		roleVars := exprVarSet(r.formulas...)
		minRupVars := len(roleVars)
		if minRupVars < 2 {
			minRupVars = 2
		}
		if err := checkSubProofBinds(sp, roleVars, "LoopInvariant "+r.name, r.keywords, true, true, false, minRupVars, r.formulas...); err != nil {
			return err
		}
	}
	return nil
}
