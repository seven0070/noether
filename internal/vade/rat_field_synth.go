package vade

import (
	"fmt"
	"math/big"
	"sort"
	"strconv"
	"strings"
	"unicode"
	"unicode/utf8"

	"noether/internal/kernel"
)

// SynthesizeRatFieldProof is Noether Engine #8 (`rat_field`): a 100% general,
// zero-hardcoding symbolic proof synthesizer for exact rational field (Q)
// identities and fractional inequalities over Lean 4 core `Rat`.
//
// Supported theorem classes (pure core Lean 4.37.1, zero Mathlib, zero sorryAx):
//   - Engine Q1: Rational field identities (`LHS = RHS` over `Rat`), verifying
//     exact cleared-denominator polynomial identity `N1*D2 - N2*D1 = 0` (including
//     modulo equality hypotheses) and certifying every denominator factor `d_i ≠ 0`.
//   - Engine Q2: Fractional inequalities (`≤`, `<`, `≥`, `>` over `Rat`), verifying
//     strict positivity `0 < d_i` of every denominator factor, reducing via term-mode
//     fraction clearing to a cleared polynomial `diff ∈ Q[vars]`, and certifying
//     `diff ≥ 0` (or `diff > 0`) via a 7-tier algebraic positivity ladder:
//     1. Direct positive/nonnegative orthant polynomial cone (multivariate Horner)
//     2. Direct exact rational Gram-SOS (`SynthesizeSOS` / sparse connected blocks /
//     Newton-polytope symmetry-orbit SDP)
//     3. Exact rational-function LDL^T weighted-SOS over `Q(P)` (`W(P)*diff = ∑ A_k(P)*Q_k(S,P)^2`),
//     solving arbitrary k-variable Titu / Engel / weighted Cauchy-Schwarz inequalities
//     4. Monomial-grouped positive-weighted SOS over `P`
//     5. Symmetric Gap-Cone (`S_2..S_5`) directly over `Rat` (Nesbitt, AM-HM, Muirhead, Schur)
//     6. Cyclic Gap-Cone (`C_3`, `C_4` with arbitrary binder ordering) over `Rat`
//     7. Asymmetric 2- and 3-variable Gap-Cone over `Rat` + equality homogenization / substitution.
//
// Every candidate conjecture first passes an exact `*big.Rat` evaluation soundness
// guard under Lean 4 total division semantics (`x / 0 = 0`), rejecting false claims
// and missing positivity/nonzero hypotheses before synthesis.
func SynthesizeRatFieldProof(stmt string) (string, bool) {
	if strings.Contains(stmt, "let rec") && strings.Contains(stmt, "Rat") {
		if body, ok := synthLetRecRatInduction(stmt); ok {
			return body, true
		}
	}
	if strings.Contains(stmt, "let ") && strings.Contains(stmt, "if ") && strings.Contains(stmt, "Rat") {
		if body, ok := synthRatPiecewiseLetIf(stmt); ok {
			return body, true
		}
	}
	if strings.Contains(stmt, "∧") || strings.Contains(stmt, "/\\") {
		if body, ok := synthRatFieldConjunction(stmt); ok {
			return body, true
		}
	}

	parsed, ok := parseRatFieldStmt(stmt)
	if !ok {
		return "", false
	}

	isEq := parsed.conc.op == rfOpEq
	if !rfSoundnessCheck(parsed, isEq) {
		return "", false
	}

	if isEq {
		return synthRatFieldIdentity(parsed)
	}
	return synthRatFieldInequality(parsed)
}

// ============================================================================
// Section 1: Lexer & Recursive-Descent Parser for Lean 4 `Rat` Statements
// ============================================================================

type rfTokKind int

const (
	rftEOF rfTokKind = iota
	rftForall
	rftArrow
	rftAnd
	rftNot
	rftLParen
	rftRParen
	rftComma
	rftColon
	rftEq
	rftNe
	rftLe
	rftGe
	rftLt
	rftGt
	rftPlus
	rftMinus
	rftStar
	rftSlash
	rftCaret
	rftInv
	rftInt
	rftIdent
)

type rfTok struct {
	kind rfTokKind
	text string
}

func rfLex(src string) ([]rfTok, error) {
	var toks []rfTok
	for i := 0; i < len(src); {
		r, sz := utf8.DecodeRuneInString(src[i:])
		if unicode.IsSpace(r) {
			i += sz
			continue
		}
		switch r {
		case '∀':
			toks = append(toks, rfTok{rftForall, "∀"})
			i += sz
		case '→':
			toks = append(toks, rfTok{rftArrow, "→"})
			i += sz
		case '∧':
			toks = append(toks, rfTok{rftAnd, "∧"})
			i += sz
		case '¬':
			toks = append(toks, rfTok{rftNot, "¬"})
			i += sz
		case '≠':
			toks = append(toks, rfTok{rftNe, "≠"})
			i += sz
		case '≤':
			toks = append(toks, rfTok{rftLe, "≤"})
			i += sz
		case '≥':
			toks = append(toks, rfTok{rftGe, "≥"})
			i += sz
		case '⁻':
			if strings.HasPrefix(src[i:], "⁻¹") {
				toks = append(toks, rfTok{rftInv, "⁻¹"})
				i += len("⁻¹")
			} else {
				return nil, fmt.Errorf("unexpected rune %q", r)
			}
		case '(':
			toks = append(toks, rfTok{rftLParen, "("})
			i++
		case ')':
			toks = append(toks, rfTok{rftRParen, ")"})
			i++
		case ',':
			toks = append(toks, rfTok{rftComma, ","})
			i++
		case ':':
			toks = append(toks, rfTok{rftColon, ":"})
			i++
		case '+':
			toks = append(toks, rfTok{rftPlus, "+"})
			i++
		case '*':
			toks = append(toks, rfTok{rftStar, "*"})
			i++
		case '^':
			toks = append(toks, rfTok{rftCaret, "^"})
			i++
		case '=':
			toks = append(toks, rfTok{rftEq, "="})
			i++
		case '-':
			if i+1 < len(src) && src[i+1] == '>' {
				toks = append(toks, rfTok{rftArrow, "->"})
				i += 2
			} else {
				toks = append(toks, rfTok{rftMinus, "-"})
				i++
			}
		case '/':
			if i+1 < len(src) && src[i+1] == '\\' {
				toks = append(toks, rfTok{rftAnd, "/\\"})
				i += 2
			} else {
				toks = append(toks, rfTok{rftSlash, "/"})
				i++
			}
		case '!':
			if i+1 < len(src) && src[i+1] == '=' {
				toks = append(toks, rfTok{rftNe, "!="})
				i += 2
			} else {
				return nil, fmt.Errorf("unexpected '!'")
			}
		case '<':
			if i+1 < len(src) && src[i+1] == '=' {
				toks = append(toks, rfTok{rftLe, "<="})
				i += 2
			} else {
				toks = append(toks, rfTok{rftLt, "<"})
				i++
			}
		case '>':
			if i+1 < len(src) && src[i+1] == '=' {
				toks = append(toks, rfTok{rftGe, ">="})
				i += 2
			} else {
				toks = append(toks, rfTok{rftGt, ">"})
				i++
			}
		default:
			if unicode.IsDigit(r) {
				j := i
				for j < len(src) && src[j] >= '0' && src[j] <= '9' {
					j++
				}
				toks = append(toks, rfTok{rftInt, src[i:j]})
				i = j
			} else if unicode.IsLetter(r) || r == '_' {
				j := i
				for j < len(src) {
					rj, szj := utf8.DecodeRuneInString(src[j:])
					if unicode.IsLetter(rj) || unicode.IsDigit(rj) || rj == '_' || rj == '\'' {
						j += szj
					} else {
						break
					}
				}
				word := src[i:j]
				switch word {
				case "forall":
					toks = append(toks, rfTok{rftForall, word})
				case "not":
					toks = append(toks, rfTok{rftNot, word})
				default:
					toks = append(toks, rfTok{rftIdent, word})
				}
				i = j
			} else {
				return nil, fmt.Errorf("unexpected rune %q", r)
			}
		}
	}
	toks = append(toks, rfTok{rftEOF, ""})
	return toks, nil
}

type rfExprKind int

const (
	rfeConst rfExprKind = iota
	rfeVar
	rfeNeg
	rfeAdd
	rfeSub
	rfeMul
	rfeDiv
	rfeInv
	rfePow
)

type rfExpr struct {
	kind  rfExprKind
	val   *big.Int // for rfeConst (nonneg integer literal)
	name  string   // for rfeVar
	left  *rfExpr  // for binary ops or unary sub
	right *rfExpr  // for binary ops
	exp   int      // for rfePow
}

func rfRenderExpr(e *rfExpr) string {
	switch e.kind {
	case rfeConst:
		return fmt.Sprintf("(%s : Rat)", e.val.String())
	case rfeVar:
		return e.name
	case rfeNeg:
		return fmt.Sprintf("(-(%s))", rfRenderExpr(e.left))
	case rfeAdd:
		return fmt.Sprintf("(%s + %s)", rfRenderExpr(e.left), rfRenderExpr(e.right))
	case rfeSub:
		return fmt.Sprintf("(%s - %s)", rfRenderExpr(e.left), rfRenderExpr(e.right))
	case rfeMul:
		return fmt.Sprintf("(%s * %s)", rfRenderExpr(e.left), rfRenderExpr(e.right))
	case rfeDiv:
		return fmt.Sprintf("(%s / %s)", rfRenderExpr(e.left), rfRenderExpr(e.right))
	case rfeInv:
		return fmt.Sprintf("(%s)⁻¹", rfRenderExpr(e.left))
	case rfePow:
		return fmt.Sprintf("(%s ^ %d)", rfRenderExpr(e.left), e.exp)
	default:
		return "(0 : Rat)"
	}
}

type rfCmpOp int

const (
	rfOpEq rfCmpOp = iota
	rfOpNe
	rfOpLe
	rfOpGe
	rfOpLt
	rfOpGt
)

type rfCmp struct {
	op    rfCmpOp
	left  *rfExpr
	right *rfExpr
}

type rfPropKind int

const (
	rfPropCmp rfPropKind = iota
	rfPropAnd
	rfPropImp
)

type rfProp struct {
	kind  rfPropKind
	cmp   rfCmp
	left  *rfProp
	right *rfProp
}

type rfParser struct {
	toks []rfTok
	pos  int
	vars map[string]bool
}

func (p *rfParser) peek() rfTok { return p.toks[p.pos] }
func (p *rfParser) next() rfTok { t := p.toks[p.pos]; p.pos++; return t }

func (p *rfParser) parseForallRatVars() ([]string, error) {
	var order []string
	seen := make(map[string]bool)
	for p.peek().kind == rftForall {
		p.next()
		groupCount := 0
		for {
			if p.peek().kind == rftLParen {
				p.next()
				var group []string
				for p.peek().kind == rftIdent {
					group = append(group, p.next().text)
				}
				if len(group) == 0 || p.peek().kind != rftColon {
					return nil, fmt.Errorf("expected typed Rat binder inside parens")
				}
				p.next() // ':'
				ty := p.next()
				if ty.kind != rftIdent || ty.text != "Rat" {
					return nil, fmt.Errorf("non-Rat binder type %q", ty.text)
				}
				if p.next().kind != rftRParen {
					return nil, fmt.Errorf("expected ')' after Rat binder")
				}
				for _, v := range group {
					if seen[v] {
						return nil, fmt.Errorf("duplicate binder %q", v)
					}
					seen[v] = true
					order = append(order, v)
				}
				groupCount++
				if p.peek().kind == rftComma {
					p.next()
					break
				}
				continue
			}
			if p.peek().kind == rftIdent {
				var group []string
				for p.peek().kind == rftIdent {
					group = append(group, p.next().text)
				}
				if p.peek().kind != rftColon {
					return nil, fmt.Errorf("expected ':' after binder variables")
				}
				p.next()
				ty := p.next()
				if ty.kind != rftIdent || ty.text != "Rat" {
					return nil, fmt.Errorf("non-Rat binder type %q", ty.text)
				}
				for _, v := range group {
					if seen[v] {
						return nil, fmt.Errorf("duplicate binder %q", v)
					}
					seen[v] = true
					order = append(order, v)
				}
				groupCount++
				if p.next().kind != rftComma {
					return nil, fmt.Errorf("expected ',' after Rat quantifier")
				}
				break
			}
			return nil, fmt.Errorf("unexpected token %q in quantifier", p.peek().text)
		}
		if groupCount == 0 {
			return nil, fmt.Errorf("empty quantifier")
		}
	}
	if len(order) == 0 || len(order) > 10 {
		return nil, fmt.Errorf("variable count %d outside [1,10]", len(order))
	}
	return order, nil
}

func (p *rfParser) parseImp() (*rfProp, error) {
	lhs, err := p.parseAnd()
	if err != nil {
		return nil, err
	}
	if p.peek().kind == rftArrow {
		p.next()
		rhs, err := p.parseImp()
		if err != nil {
			return nil, err
		}
		return &rfProp{kind: rfPropImp, left: lhs, right: rhs}, nil
	}
	return lhs, nil
}

func (p *rfParser) parseAnd() (*rfProp, error) {
	lhs, err := p.parseAtomProp()
	if err != nil {
		return nil, err
	}
	if p.peek().kind == rftAnd {
		p.next()
		rhs, err := p.parseAnd()
		if err != nil {
			return nil, err
		}
		return &rfProp{kind: rfPropAnd, left: lhs, right: rhs}, nil
	}
	return lhs, nil
}

func (p *rfParser) parseAtomProp() (*rfProp, error) {
	if p.peek().kind == rftNot {
		p.next()
		sub, err := p.parseAtomProp()
		if err != nil {
			return nil, err
		}
		if sub.kind == rfPropCmp && sub.cmp.op == rfOpEq {
			return &rfProp{kind: rfPropCmp, cmp: rfCmp{op: rfOpNe, left: sub.cmp.left, right: sub.cmp.right}}, nil
		}
		return nil, fmt.Errorf("unsupported negation in Rat proposition")
	}

	// Disambiguate parenthesized proposition `(0 < a ∧ 0 < b)` vs parenthesized arithmetic `(a + b) / 2 ≤ ...`.
	if p.peek().kind == rftLParen {
		saved := p.pos
		p.next()
		if sub, err := p.parseImp(); err == nil && p.peek().kind == rftRParen {
			p.next()
			// Only accept as parenthesized proposition if the next token is NOT an arithmetic or comparison continuation.
			k := p.peek().kind
			if k == rftEOF || k == rftArrow || k == rftAnd || k == rftRParen {
				return sub, nil
			}
		}
		p.pos = saved
	}

	lhs, err := p.parseAdd()
	if err != nil {
		return nil, err
	}
	var op rfCmpOp
	switch p.peek().kind {
	case rftEq:
		op = rfOpEq
	case rftNe:
		op = rfOpNe
	case rftLe:
		op = rfOpLe
	case rftGe:
		op = rfOpGe
	case rftLt:
		op = rfOpLt
	case rftGt:
		op = rfOpGt
	default:
		return nil, fmt.Errorf("expected comparison operator, got %q", p.peek().text)
	}
	p.next()
	rhs, err := p.parseAdd()
	if err != nil {
		return nil, err
	}
	return &rfProp{kind: rfPropCmp, cmp: rfCmp{op: op, left: lhs, right: rhs}}, nil
}

func (p *rfParser) parseAdd() (*rfExpr, error) {
	lhs, err := p.parseMul()
	if err != nil {
		return nil, err
	}
	for {
		switch p.peek().kind {
		case rftPlus:
			p.next()
			rhs, err := p.parseMul()
			if err != nil {
				return nil, err
			}
			lhs = &rfExpr{kind: rfeAdd, left: lhs, right: rhs}
		case rftMinus:
			p.next()
			rhs, err := p.parseMul()
			if err != nil {
				return nil, err
			}
			lhs = &rfExpr{kind: rfeSub, left: lhs, right: rhs}
		default:
			return lhs, nil
		}
	}
}

func (p *rfParser) parseMul() (*rfExpr, error) {
	lhs, err := p.parseUnary()
	if err != nil {
		return nil, err
	}
	for {
		switch p.peek().kind {
		case rftStar:
			p.next()
			rhs, err := p.parseUnary()
			if err != nil {
				return nil, err
			}
			lhs = &rfExpr{kind: rfeMul, left: lhs, right: rhs}
		case rftSlash:
			p.next()
			rhs, err := p.parseUnary()
			if err != nil {
				return nil, err
			}
			lhs = &rfExpr{kind: rfeDiv, left: lhs, right: rhs}
		default:
			return lhs, nil
		}
	}
}

func (p *rfParser) parseUnary() (*rfExpr, error) {
	if p.peek().kind == rftPlus {
		p.next()
		return p.parseUnary()
	}
	if p.peek().kind == rftMinus {
		p.next()
		sub, err := p.parseUnary()
		if err != nil {
			return nil, err
		}
		return &rfExpr{kind: rfeNeg, left: sub}, nil
	}
	return p.parsePow()
}

func (p *rfParser) parsePow() (*rfExpr, error) {
	base, err := p.parsePostfix()
	if err != nil {
		return nil, err
	}
	if p.peek().kind == rftCaret {
		p.next()
		tok := p.next()
		if tok.kind != rftInt {
			return nil, fmt.Errorf("expected nonneg integer exponent, got %q", tok.text)
		}
		exp, err := strconv.Atoi(tok.text)
		if err != nil || exp < 0 || exp > 8 {
			return nil, fmt.Errorf("unsupported exponent %q", tok.text)
		}
		return &rfExpr{kind: rfePow, left: base, exp: exp}, nil
	}
	return base, nil
}

func (p *rfParser) parsePostfix() (*rfExpr, error) {
	base, err := p.parseAtomExpr()
	if err != nil {
		return nil, err
	}
	for p.peek().kind == rftInv {
		p.next()
		base = &rfExpr{kind: rfeInv, left: base}
	}
	return base, nil
}

func (p *rfParser) parseAtomExpr() (*rfExpr, error) {
	tok := p.next()
	switch tok.kind {
	case rftInt:
		v, ok := new(big.Int).SetString(tok.text, 10)
		if !ok {
			return nil, fmt.Errorf("invalid integer %q", tok.text)
		}
		return &rfExpr{kind: rfeConst, val: v}, nil
	case rftIdent:
		if !p.vars[tok.text] {
			return nil, fmt.Errorf("unbound identifier %q", tok.text)
		}
		return &rfExpr{kind: rfeVar, name: tok.text}, nil
	case rftLParen:
		sub, err := p.parseAdd()
		if err != nil {
			return nil, err
		}
		if p.peek().kind == rftColon {
			p.next()
			ty := p.next()
			if ty.kind != rftIdent || ty.text != "Rat" {
				return nil, fmt.Errorf("unsupported type ascription %q", ty.text)
			}
		}
		if p.next().kind != rftRParen {
			return nil, fmt.Errorf("missing ')' in Rat expression")
		}
		return sub, nil
	default:
		return nil, fmt.Errorf("unexpected token %q in Rat expression", tok.text)
	}
}

type rfNamedHyp struct {
	name string
	cmp  rfCmp
}

type rfParsedStmt struct {
	vars        []string
	topHypNames []string
	rcasesLines []string
	hyps        []rfNamedHyp
	conc        rfCmp
	used        map[string]bool
}

func parseRatFieldStmt(stmt string) (*rfParsedStmt, bool) {
	if !strings.Contains(stmt, "Rat") {
		return nil, false
	}
	for _, bad := range []string{"∃", "exists", "NoetherPrime", "∣", "%", "List", "Nat.gcd", "↔", "<->", "∨", "\\/", "fun ", "let ", "match ", " if ", "(if "} {
		if strings.Contains(stmt, bad) {
			return nil, false
		}
	}
	toks, err := rfLex(stmt)
	if err != nil {
		return nil, false
	}
	p := &rfParser{toks: toks, vars: make(map[string]bool)}
	order, err := p.parseForallRatVars()
	if err != nil {
		return nil, false
	}
	for _, v := range order {
		p.vars[v] = true
	}
	prop, err := p.parseImp()
	if err != nil || p.peek().kind != rftEOF {
		return nil, false
	}

	used := make(map[string]bool, len(order)+64)
	for _, v := range order {
		used[v] = true
	}

	var topHypNames []string
	var rcasesLines []string
	var hyps []rfNamedHyp

	var flattenAnd func(hName string, pr *rfProp) bool
	flattenAnd = func(hName string, pr *rfProp) bool {
		switch pr.kind {
		case rfPropCmp:
			hyps = append(hyps, rfNamedHyp{name: hName, cmp: pr.cmp})
			return true
		case rfPropAnd:
			hL := freshLocalName("_hl", used)
			hR := freshLocalName("_hr", used)
			rcasesLines = append(rcasesLines, fmt.Sprintf("rcases %s with ⟨%s, %s⟩", hName, hL, hR))
			return flattenAnd(hL, pr.left) && flattenAnd(hR, pr.right)
		default:
			return false
		}
	}

	cur := prop
	for cur.kind == rfPropImp {
		hName := freshLocalName(fmt.Sprintf("_hh%d", len(topHypNames)), used)
		topHypNames = append(topHypNames, hName)
		if !flattenAnd(hName, cur.left) {
			return nil, false
		}
		cur = cur.right
	}
	if cur.kind != rfPropCmp || cur.cmp.op == rfOpNe {
		return nil, false
	}
	return &rfParsedStmt{
		vars:        order,
		topHypNames: topHypNames,
		rcasesLines: rcasesLines,
		hyps:        hyps,
		conc:        cur.cmp,
		used:        used,
	}, true
}

// ============================================================================
// Section 2: Exact *big.Rat Evaluation & Strict Soundness Guard
// ============================================================================

type rfEvalResult struct {
	val       *big.Rat
	denValues []*big.Rat
}

// rfEvalExprLean evaluates e under Lean 4 total division semantics (`x / 0 = 0`)
// while recording every denominator value encountered.
func rfEvalExprLean(e *rfExpr, env map[string]*big.Rat) rfEvalResult {
	switch e.kind {
	case rfeConst:
		return rfEvalResult{val: new(big.Rat).SetInt(e.val)}
	case rfeVar:
		return rfEvalResult{val: new(big.Rat).Set(env[e.name])}
	case rfeNeg:
		sub := rfEvalExprLean(e.left, env)
		return rfEvalResult{val: new(big.Rat).Neg(sub.val), denValues: sub.denValues}
	case rfeAdd:
		l := rfEvalExprLean(e.left, env)
		r := rfEvalExprLean(e.right, env)
		return rfEvalResult{
			val:       new(big.Rat).Add(l.val, r.val),
			denValues: append(l.denValues, r.denValues...),
		}
	case rfeSub:
		l := rfEvalExprLean(e.left, env)
		r := rfEvalExprLean(e.right, env)
		return rfEvalResult{
			val:       new(big.Rat).Sub(l.val, r.val),
			denValues: append(l.denValues, r.denValues...),
		}
	case rfeMul:
		l := rfEvalExprLean(e.left, env)
		r := rfEvalExprLean(e.right, env)
		return rfEvalResult{
			val:       new(big.Rat).Mul(l.val, r.val),
			denValues: append(l.denValues, r.denValues...),
		}
	case rfeDiv:
		l := rfEvalExprLean(e.left, env)
		r := rfEvalExprLean(e.right, env)
		dens := append(append([]*big.Rat{}, l.denValues...), r.denValues...)
		dens = append(dens, new(big.Rat).Set(r.val))
		var q *big.Rat
		if r.val.Sign() == 0 {
			q = new(big.Rat) // Lean total division: x / 0 = 0
		} else {
			q = new(big.Rat).Quo(l.val, r.val)
		}
		return rfEvalResult{val: q, denValues: dens}
	case rfeInv:
		sub := rfEvalExprLean(e.left, env)
		dens := append(append([]*big.Rat{}, sub.denValues...), new(big.Rat).Set(sub.val))
		var inv *big.Rat
		if sub.val.Sign() == 0 {
			inv = new(big.Rat) // Lean total inverse: 0⁻¹ = 0
		} else {
			inv = new(big.Rat).Inv(sub.val)
		}
		return rfEvalResult{val: inv, denValues: dens}
	case rfePow:
		sub := rfEvalExprLean(e.left, env)
		res := big.NewRat(1, 1)
		for i := 0; i < e.exp; i++ {
			res.Mul(res, sub.val)
		}
		return rfEvalResult{val: res, denValues: sub.denValues}
	default:
		return rfEvalResult{val: new(big.Rat)}
	}
}

func rfEvalCmp(c rfCmp, env map[string]*big.Rat) (bool, []*big.Rat) {
	l := rfEvalExprLean(c.left, env)
	r := rfEvalExprLean(c.right, env)
	dens := append(l.denValues, r.denValues...)
	cmp := l.val.Cmp(r.val)
	switch c.op {
	case rfOpEq:
		return cmp == 0, dens
	case rfOpNe:
		return cmp != 0, dens
	case rfOpLe:
		return cmp <= 0, dens
	case rfOpGe:
		return cmp >= 0, dens
	case rfOpLt:
		return cmp < 0, dens
	case rfOpGt:
		return cmp > 0, dens
	default:
		return false, dens
	}
}

func rfSoundnessCheck(parsed *rfParsedStmt, isEq bool) bool {
	nv := len(parsed.vars)
	// Quickly detect simple per-variable sign bounds so our grid generates valid points.
	posHint := make(map[string]bool)
	nonnegHint := make(map[string]bool)
	for _, h := range parsed.hyps {
		if v, ok := rfMatchSimpleVarLowerBound(h.cmp); ok {
			if v.strict && v.bound.Sign() >= 0 || (!v.strict && v.bound.Sign() > 0) {
				posHint[v.varName] = true
				nonnegHint[v.varName] = true
			} else if !v.strict && v.bound.Sign() >= 0 {
				nonnegHint[v.varName] = true
			}
		}
	}

	testPoint := func(vals []*big.Rat) bool {
		env := make(map[string]*big.Rat, nv)
		for i, v := range parsed.vars {
			env[v] = vals[i]
		}
		for _, h := range parsed.hyps {
			okH, _ := rfEvalCmp(h.cmp, env)
			if !okH {
				return true // hypotheses not satisfied at this point
			}
		}
		okC, concDens := rfEvalCmp(parsed.conc, env)
		if !okC {
			return false // counterexample found!
		}
		if !isEq {
			// For inequalities, reject if ANY denominator can be <= 0 on a valid point.
			for _, d := range concDens {
				if d.Sign() <= 0 {
					return false
				}
			}
		}
		return true
	}

	// Build candidate values per variable.
	candFor := func(v string, small bool) []*big.Rat {
		if posHint[v] {
			if small {
				return []*big.Rat{big.NewRat(1, 1), big.NewRat(2, 1), big.NewRat(1, 2), big.NewRat(3, 1)}
			}
			return []*big.Rat{big.NewRat(1, 1), big.NewRat(2, 1), big.NewRat(1, 2), big.NewRat(3, 1), big.NewRat(1, 3), big.NewRat(5, 2)}
		}
		if nonnegHint[v] {
			if small {
				return []*big.Rat{big.NewRat(0, 1), big.NewRat(1, 1), big.NewRat(2, 1), big.NewRat(1, 2)}
			}
			return []*big.Rat{big.NewRat(0, 1), big.NewRat(1, 1), big.NewRat(2, 1), big.NewRat(1, 2), big.NewRat(3, 1)}
		}
		if small {
			return []*big.Rat{big.NewRat(0, 1), big.NewRat(1, 1), big.NewRat(-1, 1), big.NewRat(2, 1)}
		}
		return []*big.Rat{big.NewRat(0, 1), big.NewRat(1, 1), big.NewRat(-1, 1), big.NewRat(2, 1), big.NewRat(-2, 1), big.NewRat(1, 2), big.NewRat(-1, 2), big.NewRat(3, 1)}
	}

	// Structured boundary points (all equal, simplex 1/nv, zero/negative probes, extremes).
	bases := []*big.Rat{big.NewRat(1, 1), big.NewRat(2, 1), big.NewRat(1, 2), big.NewRat(0, 1), big.NewRat(-1, 1)}
	if nv >= 3 {
		bases = append(bases, big.NewRat(1, int64(nv)))
	}
	for _, base := range bases {
		pt := make([]*big.Rat, nv)
		for i := range pt {
			pt[i] = base
		}
		if !testPoint(pt) {
			return false
		}
		// Perturb one coordinate at a time to catch missing variable guards (e.g. a=0 or a=-1).
		for idx := 0; idx < nv; idx++ {
			for _, alt := range []*big.Rat{big.NewRat(0, 1), big.NewRat(-1, 1), big.NewRat(-2, 1), big.NewRat(1, 1), big.NewRat(2, 1), big.NewRat(3, 1), big.NewRat(1, 3), big.NewRat(10, 1)} {
				pt2 := make([]*big.Rat, nv)
				copy(pt2, pt)
				pt2[idx] = alt
				if !testPoint(pt2) {
					return false
				}
			}
		}
	}

	// Full small grid for <= 4 variables.
	if nv <= 4 {
		small := nv >= 3
		cands := make([][]*big.Rat, nv)
		for i, v := range parsed.vars {
			cands[i] = candFor(v, small)
		}
		assign := make([]*big.Rat, nv)
		var dfs func(idx int) bool
		dfs = func(idx int) bool {
			if idx == nv {
				return testPoint(assign)
			}
			for _, c := range cands[idx] {
				assign[idx] = c
				if !dfs(idx + 1) {
					return false
				}
			}
			return true
		}
		if !dfs(0) {
			return false
		}
	}

	// Deterministic LCG sweep (400 points) for high-dimension coverage.
	var seed uint64 = 0x9e3779b97f4a7c15
	nextU := func() uint64 {
		seed = seed*6364136223846793005 + 1442695040888963407
		return seed >> 16
	}
	pools := make([][]*big.Rat, nv)
	for i, v := range parsed.vars {
		pools[i] = candFor(v, false)
	}
	pt := make([]*big.Rat, nv)
	for trial := 0; trial < 400; trial++ {
		for i := 0; i < nv; i++ {
			pt[i] = pools[i][int(nextU()%uint64(len(pools[i])))]
		}
		if !testPoint(pt) {
			return false
		}
	}
	return true
}

type rfSimpleVarLB struct {
	varName string
	bound   *big.Rat
	strict  bool
}

func rfMatchSimpleVarLowerBound(c rfCmp) (rfSimpleVarLB, bool) {
	check := func(vExpr, cExpr *rfExpr, strict bool) (rfSimpleVarLB, bool) {
		if vExpr.kind != rfeVar {
			return rfSimpleVarLB{}, false
		}
		val, ok := rfEvalConstExpr(cExpr)
		if !ok {
			return rfSimpleVarLB{}, false
		}
		return rfSimpleVarLB{varName: vExpr.name, bound: val, strict: strict}, true
	}
	switch c.op {
	case rfOpLt:
		return check(c.right, c.left, true)
	case rfOpGt:
		return check(c.left, c.right, true)
	case rfOpLe:
		return check(c.right, c.left, false)
	case rfOpGe:
		return check(c.left, c.right, false)
	default:
		return rfSimpleVarLB{}, false
	}
}

func rfEvalConstExpr(e *rfExpr) (*big.Rat, bool) {
	switch e.kind {
	case rfeConst:
		return new(big.Rat).SetInt(e.val), true
	case rfeNeg:
		s, ok := rfEvalConstExpr(e.left)
		if !ok {
			return nil, false
		}
		return new(big.Rat).Neg(s), true
	case rfeAdd:
		l, okL := rfEvalConstExpr(e.left)
		r, okR := rfEvalConstExpr(e.right)
		if !okL || !okR {
			return nil, false
		}
		return new(big.Rat).Add(l, r), true
	case rfeSub:
		l, okL := rfEvalConstExpr(e.left)
		r, okR := rfEvalConstExpr(e.right)
		if !okL || !okR {
			return nil, false
		}
		return new(big.Rat).Sub(l, r), true
	case rfeMul:
		l, okL := rfEvalConstExpr(e.left)
		r, okR := rfEvalConstExpr(e.right)
		if !okL || !okR {
			return nil, false
		}
		return new(big.Rat).Mul(l, r), true
	case rfeDiv:
		l, okL := rfEvalConstExpr(e.left)
		r, okR := rfEvalConstExpr(e.right)
		if !okL || !okR || r.Sign() == 0 {
			return nil, false
		}
		return new(big.Rat).Quo(l, r), true
	case rfeInv:
		s, ok := rfEvalConstExpr(e.left)
		if !ok || s.Sign() == 0 {
			return nil, false
		}
		return new(big.Rat).Inv(s), true
	case rfePow:
		s, ok := rfEvalConstExpr(e.left)
		if !ok {
			return nil, false
		}
		res := big.NewRat(1, 1)
		for i := 0; i < e.exp; i++ {
			res.Mul(res, s)
		}
		return res, true
	default:
		return nil, false
	}
}

// ============================================================================
// Section 3: Multivariate `ratPoly` Algebra & Exact Rational Function Field
// ============================================================================

func rfPolyIsZero(p *ratPoly) bool {
	return p == nil || len(p.terms) == 0
}

func rfPolyIsConst(p *ratPoly) (*big.Rat, bool) {
	if p == nil || len(p.terms) == 0 {
		return new(big.Rat), true
	}
	if len(p.terms) > 1 {
		return nil, false
	}
	c, ok := p.terms[monoKey(make([]int, len(p.vars)))]
	if !ok {
		return nil, false
	}
	return new(big.Rat).Set(c), true
}

func rfPolyEqual(a, b *ratPoly) bool {
	return len(a.sub(b).terms) == 0
}

func rfPolyScale(p *ratPoly, s *big.Rat) *ratPoly {
	out := newRatPoly(p.vars)
	if s == nil || s.Sign() == 0 {
		return out
	}
	for k, c := range p.terms {
		out.terms[k] = new(big.Rat).Mul(c, s)
	}
	return out
}

func rfPolyPow(p *ratPoly, exp int) *ratPoly {
	res := newRatPolyConst(p.vars, big.NewRat(1, 1))
	for i := 0; i < exp; i++ {
		res = res.mul(p)
	}
	return res
}

func rfPolyVar(vars []string, idx int) *ratPoly {
	p := newRatPoly(vars)
	e := make([]int, len(vars))
	e[idx] = 1
	p.setExp(e, big.NewRat(1, 1))
	return p
}

func rfCompareExpsLex(a, b []int) int {
	for i := 0; i < len(a); i++ {
		if a[i] != b[i] {
			if a[i] > b[i] {
				return 1
			}
			return -1
		}
	}
	return 0
}

func rfLeadingTerm(p *ratPoly) ([]int, *big.Rat, bool) {
	if len(p.terms) == 0 {
		return nil, nil, false
	}
	nv := len(p.vars)
	var bestE []int
	var bestC *big.Rat
	for k, c := range p.terms {
		e := parseMonoKey(k, nv)
		if bestE == nil || rfCompareExpsLex(e, bestE) > 0 {
			bestE = e
			bestC = c
		}
	}
	return bestE, new(big.Rat).Set(bestC), true
}

// rfPolySplitMono splits p = x^{mins} * prim where prim has no common variable factor.
func rfPolySplitMono(p *ratPoly) ([]int, *ratPoly) {
	nv := len(p.vars)
	mins := make([]int, nv)
	if len(p.terms) == 0 {
		return mins, newRatPoly(p.vars)
	}
	first := true
	for k := range p.terms {
		e := parseMonoKey(k, nv)
		if first {
			copy(mins, e)
			first = false
		} else {
			for i := 0; i < nv; i++ {
				if e[i] < mins[i] {
					mins[i] = e[i]
				}
			}
		}
	}
	prim := newRatPoly(p.vars)
	for k, c := range p.terms {
		e := parseMonoKey(k, nv)
		pe := make([]int, nv)
		for i := 0; i < nv; i++ {
			pe[i] = e[i] - mins[i]
		}
		prim.terms[monoKey(pe)] = new(big.Rat).Set(c)
	}
	return mins, prim
}

func rfPolyMulMono(p *ratPoly, exps []int) *ratPoly {
	out := newRatPoly(p.vars)
	nv := len(p.vars)
	for k, c := range p.terms {
		e := parseMonoKey(k, nv)
		ne := make([]int, nv)
		for i := 0; i < nv; i++ {
			ne[i] = e[i] + exps[i]
		}
		out.terms[monoKey(ne)] = new(big.Rat).Set(c)
	}
	return out
}

// rfPolyDivExact returns q such that a = q * b in Q[vars], or (nil, false) if b does not divide a.
func rfPolyDivExact(a, b *ratPoly) (*ratPoly, bool) {
	if rfPolyIsZero(b) {
		return nil, false
	}
	if rfPolyIsZero(a) {
		return newRatPoly(a.vars), true
	}
	nv := len(a.vars)
	lbE, lbC, okB := rfLeadingTerm(b)
	if !okB {
		return nil, false
	}
	rem := a.clone()
	q := newRatPoly(a.vars)
	for step := 0; step < 1500 && len(rem.terms) > 0; step++ {
		laE, laC, okA := rfLeadingTerm(rem)
		if !okA {
			break
		}
		de := make([]int, nv)
		for i := 0; i < nv; i++ {
			if laE[i] < lbE[i] {
				return nil, false
			}
			de[i] = laE[i] - lbE[i]
		}
		dc := new(big.Rat).Quo(laC, lbC)
		q.addExp(de, dc)
		qt := newRatPoly(a.vars)
		qt.setExp(de, dc)
		rem = rem.sub(qt.mul(b))
	}
	if len(rem.terms) != 0 {
		return nil, false
	}
	return q, true
}

func rfPolyIsProportional(a, b *ratPoly) (*big.Rat, bool) {
	q, ok := rfPolyDivExact(a, b)
	if !ok {
		return nil, false
	}
	c, okC := rfPolyIsConst(q)
	if !okC || c.Sign() == 0 {
		return nil, false
	}
	return c, true
}

// rfPolyContentClear multiplies p by a positive rational scale so every
// coefficient is an integer with overall content GCD = 1.
func rfPolyContentClear(p *ratPoly) (cleared *ratPoly, scale *big.Rat) {
	if len(p.terms) == 0 {
		return newRatPoly(p.vars), big.NewRat(1, 1)
	}
	lcmDen := big.NewInt(1)
	for _, c := range p.terms {
		lcmDen = bigLCM(lcmDen, c.Denom())
	}
	lcmRat := new(big.Rat).SetInt(lcmDen)
	scaled := rfPolyScale(p, lcmRat)
	var g *big.Int
	for _, c := range scaled.terms {
		an := new(big.Int).Abs(c.Num())
		if g == nil {
			g = an
		} else {
			g = new(big.Int).GCD(nil, nil, g, an)
		}
	}
	if g != nil && g.Cmp(big.NewInt(1)) > 0 {
		invG := new(big.Rat).SetFrac(big.NewInt(1), g)
		scaled = rfPolyScale(scaled, invG)
		lcmRat = new(big.Rat).Mul(lcmRat, invG)
	}
	return scaled, lcmRat
}

func rfPolyUsedVars(p *ratPoly) []string {
	nv := len(p.vars)
	used := make([]bool, nv)
	for k := range p.terms {
		e := parseMonoKey(k, nv)
		for i, ex := range e {
			if ex > 0 {
				used[i] = true
			}
		}
	}
	var out []string
	for i, v := range p.vars {
		if used[i] {
			out = append(out, v)
		}
	}
	return out
}

func rfPolyRestrict(p *ratPoly, subVars []string) (*ratPoly, bool) {
	idxMap := make([]int, len(p.vars))
	subIdx := make(map[string]int, len(subVars))
	for i, v := range subVars {
		subIdx[v] = i
	}
	for i, v := range p.vars {
		if j, ok := subIdx[v]; ok {
			idxMap[i] = j
		} else {
			idxMap[i] = -1
		}
	}
	out := newRatPoly(subVars)
	nv := len(p.vars)
	for k, c := range p.terms {
		e := parseMonoKey(k, nv)
		ne := make([]int, len(subVars))
		for i, ex := range e {
			if ex == 0 {
				continue
			}
			if idxMap[i] < 0 {
				return nil, false
			}
			ne[idxMap[i]] = ex
		}
		out.addExp(ne, c)
	}
	return out, true
}

func rfPolyAllCoeffsNonneg(p *ratPoly) bool {
	for _, c := range p.terms {
		if c.Sign() < 0 {
			return false
		}
	}
	return true
}

func rfPolyPermute(p *ratPoly, permVars []string) *ratPoly {
	// permVars[i] is the variable name at new slot i.
	oldIdx := make(map[string]int, len(p.vars))
	for i, v := range p.vars {
		oldIdx[v] = i
	}
	out := newRatPoly(permVars)
	nv := len(p.vars)
	for k, c := range p.terms {
		e := parseMonoKey(k, nv)
		ne := make([]int, len(permVars))
		for i, v := range permVars {
			ne[i] = e[oldIdx[v]]
		}
		out.terms[monoKey(ne)] = new(big.Rat).Set(c)
	}
	return out
}

// rfIsPolyCyclic4 reports whether a 4-variable polynomial is invariant under the
// cyclic shift (x0, x1, x2, x3) -> (x1, x2, x3, x0).
func rfIsPolyCyclic4(p *ratPoly) bool {
	if len(p.vars) != 4 {
		return false
	}
	for k, c := range p.terms {
		e := parseMonoKey(k, 4)
		// (x0,x1,x2,x3) -> (x1,x2,x3,x0) maps x0^e0 x1^e1 x2^e2 x3^e3 to x1^e0 x2^e1 x3^e2 x0^e3.
		shifted := []int{e[3], e[0], e[1], e[2]}
		c2, ok := p.terms[monoKey(shifted)]
		if !ok || c.Cmp(c2) != 0 {
			return false
		}
	}
	return true
}

// rfFindCyclic4Order checks all 3 distinct 4-cycle orders on 4 variables so binder
// reordering (e.g. `∀ a c b d : Rat, ...`) is handled automatically.
func rfFindCyclic4Order(p *ratPoly) (*ratPoly, []string, bool) {
	if len(p.vars) != 4 {
		return nil, nil, false
	}
	orders := [][4]int{
		{0, 1, 2, 3},
		{0, 1, 3, 2},
		{0, 2, 1, 3},
	}
	for _, ord := range orders {
		pv := []string{p.vars[ord[0]], p.vars[ord[1]], p.vars[ord[2]], p.vars[ord[3]]}
		pp := rfPolyPermute(p, pv)
		if rfIsPolyCyclic4(pp) {
			return pp, pv, true
		}
	}
	return nil, nil, false
}

// Exact rational function num / den in Q(vars).
type rfSymFrac struct {
	num *ratPoly
	den *ratPoly
}

func rfReduceFrac(num, den *ratPoly, pool []*ratPoly) rfSymFrac {
	if rfPolyIsZero(num) {
		return rfSymFrac{num: newRatPoly(num.vars), den: newRatPolyConst(num.vars, big.NewRat(1, 1))}
	}
	nv := len(num.vars)
	eN, pN := rfPolySplitMono(num)
	eD, pD := rfPolySplitMono(den)
	for i := 0; i < nv; i++ {
		m := eN[i]
		if eD[i] < m {
			m = eD[i]
		}
		eN[i] -= m
		eD[i] -= m
	}
	if q, ok := rfPolyDivExact(pN, pD); ok {
		pN = q
		pD = newRatPolyConst(num.vars, big.NewRat(1, 1))
	} else if q2, ok2 := rfPolyDivExact(pD, pN); ok2 {
		pN = newRatPolyConst(num.vars, big.NewRat(1, 1))
		pD = q2
	} else {
		for _, f := range pool {
			if len(f.terms) <= 1 {
				continue
			}
			for {
				qn, okN := rfPolyDivExact(pN, f)
				if !okN {
					break
				}
				qd, okD := rfPolyDivExact(pD, f)
				if !okD {
					break
				}
				pN, pD = qn, qd
			}
		}
	}
	num2 := rfPolyMulMono(pN, eN)
	den2 := rfPolyMulMono(pD, eD)
	// Normalize denominator leading coefficient to be positive.
	if _, lc, ok := rfLeadingTerm(den2); ok && lc.Sign() < 0 {
		num2 = num2.neg()
		den2 = den2.neg()
	}
	// Clear scalar denominators from den2 and scale num2 identically so den2 is integer primitive.
	denClean, dScale := rfPolyContentClear(den2)
	numClean := rfPolyScale(num2, dScale)
	return rfSymFrac{num: numClean, den: denClean}
}

func rfFracAdd(a, b rfSymFrac, pool []*ratPoly) rfSymFrac {
	if q, ok := rfPolyDivExact(a.den, b.den); ok {
		return rfReduceFrac(a.num.add(b.num.mul(q)), a.den, pool)
	}
	if q, ok := rfPolyDivExact(b.den, a.den); ok {
		return rfReduceFrac(a.num.mul(q).add(b.num), b.den, pool)
	}
	return rfReduceFrac(a.num.mul(b.den).add(b.num.mul(a.den)), a.den.mul(b.den), pool)
}

func rfFracSub(a, b rfSymFrac, pool []*ratPoly) rfSymFrac {
	return rfFracAdd(a, rfSymFrac{num: b.num.neg(), den: b.den}, pool)
}

func rfFracMul(a, b rfSymFrac, pool []*ratPoly) rfSymFrac {
	return rfReduceFrac(a.num.mul(b.num), a.den.mul(b.den), pool)
}

func rfFracDiv(a, b rfSymFrac, pool []*ratPoly) (rfSymFrac, bool) {
	if rfPolyIsZero(b.num) {
		return rfSymFrac{}, false
	}
	return rfReduceFrac(a.num.mul(b.den), a.den.mul(b.num), pool), true
}

// rfPolyLCM computes a compact common multiple of a and b using monomial LCM and pool factors.
func rfPolyLCM(a, b *ratPoly, pool []*ratPoly) *ratPoly {
	if rfPolyIsZero(a) || rfPolyIsZero(b) {
		return newRatPolyConst(a.vars, big.NewRat(1, 1))
	}
	if _, ok := rfPolyDivExact(a, b); ok {
		return a
	}
	if _, ok := rfPolyDivExact(b, a); ok {
		return b
	}
	nv := len(a.vars)
	eA, pA := rfPolySplitMono(a)
	eB, pB := rfPolySplitMono(b)
	maxE := make([]int, nv)
	for i := 0; i < nv; i++ {
		if eA[i] >= eB[i] {
			maxE[i] = eA[i]
		} else {
			maxE[i] = eB[i]
		}
	}
	// Divide out shared pool factors between pA and pB.
	common := newRatPolyConst(a.vars, big.NewRat(1, 1))
	rA, rB := pA, pB
	if _, ok := rfPolyDivExact(rA, rB); ok {
		return rfPolyMulMono(rA, maxE)
	}
	if _, ok := rfPolyDivExact(rB, rA); ok {
		return rfPolyMulMono(rB, maxE)
	}
	for _, f := range pool {
		if len(f.terms) <= 1 {
			continue
		}
		for {
			qa, okA := rfPolyDivExact(rA, f)
			if !okA {
				break
			}
			qb, okB := rfPolyDivExact(rB, f)
			if !okB {
				break
			}
			common = common.mul(f)
			rA, rB = qa, qb
		}
	}
	lcmPrim := common.mul(rA).mul(rB)
	out, _ := rfPolyContentClear(rfPolyMulMono(lcmPrim, maxE))
	if _, lc, ok := rfLeadingTerm(out); ok && lc.Sign() < 0 {
		out = out.neg()
	}
	return out
}

type rfRawDenom struct {
	expr *rfExpr
	frac rfSymFrac
}

// rfExprToSymFrac reduces a rfExpr to an exact symbolic fraction N / D and collects
// every denominator encountered anywhere inside the expression.
func rfExprToSymFrac(e *rfExpr, vars []string) (rfSymFrac, []rfRawDenom, bool) {
	varIdx := make(map[string]int, len(vars))
	for i, v := range vars {
		varIdx[v] = i
	}
	var dens []rfRawDenom
	var pool []*ratPoly

	var rec func(n *rfExpr) (rfSymFrac, bool)
	rec = func(n *rfExpr) (rfSymFrac, bool) {
		switch n.kind {
		case rfeConst:
			return rfSymFrac{
				num: newRatPolyConst(vars, new(big.Rat).SetInt(n.val)),
				den: newRatPolyConst(vars, big.NewRat(1, 1)),
			}, true
		case rfeVar:
			idx, ok := varIdx[n.name]
			if !ok {
				return rfSymFrac{}, false
			}
			return rfSymFrac{
				num: rfPolyVar(vars, idx),
				den: newRatPolyConst(vars, big.NewRat(1, 1)),
			}, true
		case rfeNeg:
			s, ok := rec(n.left)
			if !ok {
				return rfSymFrac{}, false
			}
			return rfSymFrac{num: s.num.neg(), den: s.den}, true
		case rfeAdd:
			l, okL := rec(n.left)
			r, okR := rec(n.right)
			if !okL || !okR {
				return rfSymFrac{}, false
			}
			return rfFracAdd(l, r, pool), true
		case rfeSub:
			l, okL := rec(n.left)
			r, okR := rec(n.right)
			if !okL || !okR {
				return rfSymFrac{}, false
			}
			return rfFracSub(l, r, pool), true
		case rfeMul:
			l, okL := rec(n.left)
			r, okR := rec(n.right)
			if !okL || !okR {
				return rfSymFrac{}, false
			}
			return rfFracMul(l, r, pool), true
		case rfeDiv:
			l, okL := rec(n.left)
			r, okR := rec(n.right)
			if !okL || !okR || rfPolyIsZero(r.num) {
				return rfSymFrac{}, false
			}
			dens = append(dens, rfRawDenom{expr: n.right, frac: r})
			_, pr := rfPolySplitMono(r.num)
			if len(pr.terms) > 1 {
				pool = append(pool, pr)
			}
			q, okQ := rfFracDiv(l, r, pool)
			return q, okQ
		case rfeInv:
			s, okS := rec(n.left)
			if !okS || rfPolyIsZero(s.num) {
				return rfSymFrac{}, false
			}
			dens = append(dens, rfRawDenom{expr: n.left, frac: s})
			_, pr := rfPolySplitMono(s.num)
			if len(pr.terms) > 1 {
				pool = append(pool, pr)
			}
			one := rfSymFrac{num: newRatPolyConst(vars, big.NewRat(1, 1)), den: newRatPolyConst(vars, big.NewRat(1, 1))}
			return rfFracDiv(one, s, pool)
		case rfePow:
			s, okS := rec(n.left)
			if !okS {
				return rfSymFrac{}, false
			}
			return rfReduceFrac(rfPolyPow(s.num, n.exp), rfPolyPow(s.den, n.exp), pool), true
		default:
			return rfSymFrac{}, false
		}
	}
	f, ok := rec(e)
	return f, dens, ok
}

// rfFormatRatPoly renders an integer-coefficient ratPoly into clean Lean 4 `Rat` syntax.
func rfFormatRatPoly(p *ratPoly, varMap map[string]string) string {
	keys := sortedMonoKeys(p)
	if len(keys) == 0 {
		return "(0 : Rat)"
	}
	nv := len(p.vars)
	var sb strings.Builder
	for idx, k := range keys {
		c := p.terms[k]
		neg := c.Sign() < 0
		absC := new(big.Rat).Abs(c)
		exps := parseMonoKey(k, nv)

		var factors []string
		for i, e := range exps {
			vExpr := p.vars[i]
			if varMap != nil {
				if rep, ok := varMap[vExpr]; ok {
					vExpr = rep
				}
			}
			for j := 0; j < e; j++ {
				factors = append(factors, vExpr)
			}
		}

		var coeffStr string
		if absC.IsInt() {
			coeffStr = fmt.Sprintf("(%s : Rat)", absC.Num().String())
		} else {
			coeffStr = fmt.Sprintf("((%s : Rat) / (%s : Rat))", absC.Num().String(), absC.Denom().String())
		}

		var termStr string
		if len(factors) == 0 {
			termStr = coeffStr
		} else {
			monom := strings.Join(factors, " * ")
			if absC.Cmp(big.NewRat(1, 1)) == 0 {
				termStr = "(" + monom + ")"
			} else {
				termStr = fmt.Sprintf("(%s * (%s))", coeffStr, monom)
			}
		}

		if idx == 0 {
			if neg {
				sb.WriteString("(-" + termStr + ")")
			} else {
				sb.WriteString(termStr)
			}
		} else {
			if neg {
				sb.WriteString(" - " + termStr)
			} else {
				sb.WriteString(" + " + termStr)
			}
		}
	}
	return sb.String()
}

// rfBuildHornerNonneg builds a compact multivariate Horner expression and pure
// term-mode Lean 4 proof of `(0 : Rat) ≤ expr` for a polynomial p with all
// nonnegative integer coefficients over variables with nonneg proofs `nnProofs`.
func rfBuildHornerNonneg(p *ratPoly, varExprs []string, nnProofs []string) (expr string, proof string) {
	keys := sortedMonoKeys(p)
	if len(keys) == 0 {
		return "(0 : Rat)", "(Rat.le_refl (0 : Rat))"
	}
	nv := len(p.vars)
	type polyTerm struct {
		exps  []int
		coeff *big.Int
	}
	allTerms := make([]polyTerm, 0, len(keys))
	for _, k := range keys {
		c := p.terms[k]
		allTerms = append(allTerms, polyTerm{
			exps:  parseMonoKey(k, nv),
			coeff: new(big.Int).Set(c.Num()),
		})
	}

	var build func(ts []polyTerm, vi int) (e string, pr string, isOne bool)
	build = func(ts []polyTerm, vi int) (string, string, bool) {
		if vi == nv {
			c := ts[0].coeff
			return fmt.Sprintf("(%s : Rat)", c.String()), fmt.Sprintf("(by decide : (0 : Rat) ≤ (%s : Rat))", c.String()), c.Cmp(big.NewInt(1)) == 0
		}
		byExp := make(map[int][]polyTerm)
		var expsList []int
		for _, t := range ts {
			e := t.exps[vi]
			if _, ok := byExp[e]; !ok {
				expsList = append(expsList, e)
			}
			byExp[e] = append(byExp[e], t)
		}
		sort.Ints(expsList)
		if len(expsList) == 1 && expsList[0] == 0 {
			return build(ts, vi+1)
		}
		vExpr := varExprs[vi]
		vProof := nnProofs[vi]

		mulPow := func(e, pr string, one bool, k int) (string, string, bool) {
			if k == 0 {
				return e, pr, one
			}
			if one {
				e, pr, one = vExpr, vProof, false
				k--
			}
			for j := 0; j < k; j++ {
				e = fmt.Sprintf("(%s * %s)", vExpr, e)
				pr = fmt.Sprintf("(Rat.mul_nonneg %s %s)", vProof, pr)
			}
			return e, pr, false
		}

		last := len(expsList) - 1
		accE, accP, accOne := build(byExp[expsList[last]], vi+1)
		for idx := last - 1; idx >= 0; idx-- {
			delta := expsList[idx+1] - expsList[idx]
			accE, accP, _ = mulPow(accE, accP, accOne, delta)
			subE, subP, _ := build(byExp[expsList[idx]], vi+1)
			accE = fmt.Sprintf("(%s + %s)", subE, accE)
			accP = fmt.Sprintf("(Rat.add_nonneg %s %s)", subP, accP)
			accOne = false
		}
		if expsList[0] > 0 {
			accE, accP, accOne = mulPow(accE, accP, accOne, expsList[0])
		}
		return accE, accP, accOne
	}

	e, pr, _ := build(allTerms, 0)
	return e, pr
}

// ============================================================================
// Section 4: Hypothesis Environment & Denominator Sign/Nonzero Certifier
// ============================================================================

type rfPolyFact struct {
	poly      *ratPoly
	proofName string
	rawExpr   string
}

type rfHypEnv struct {
	vars            []string
	used            map[string]bool
	posVars         map[string]string // var -> proof of (0 : Rat) < var
	nonnegVars      map[string]string // var -> proof of (0 : Rat) ≤ var
	neZeroVars      map[string]string // var -> proof of var ≠ (0 : Rat)
	posPolys        []rfPolyFact      // proofs of (0 : Rat) < poly
	nonnegPolys     []rfPolyFact      // proofs of (0 : Rat) ≤ poly
	neZeroPolys     []rfPolyFact      // proofs of poly ≠ (0 : Rat)
	eqPolys         []rfPolyFact      // proofs of poly = (0 : Rat) (i.e. lhs = rhs)
	setupLines      []string
	needSq          bool
	needSqPos       bool
	needAddPosL     bool
	needAddPosR     bool
	needMulNe       bool
	needPowPos      bool
	needPowNe       bool
	hsqName         string
	hsqPosName      string
	haddPosL        string
	haddPosR        string
	hmulNe          string
	hpowPos         string
	hpowNe          string
	extraHelperDefs []string
}

func newRFHypEnv(parsed *rfParsedStmt) *rfHypEnv {
	env := &rfHypEnv{
		vars:       parsed.vars,
		used:       parsed.used,
		posVars:    make(map[string]string),
		nonnegVars: make(map[string]string),
		neZeroVars: make(map[string]string),
		hsqName:    freshLocalName("_hsq", parsed.used),
		hsqPosName: freshLocalName("_hsq_pos", parsed.used),
		haddPosL:   freshLocalName("_hadd_pos_l", parsed.used),
		haddPosR:   freshLocalName("_hadd_pos_r", parsed.used),
		hmulNe:     freshLocalName("_hmul_ne", parsed.used),
		hpowPos:    freshLocalName("_hpow_pos", parsed.used),
		hpowNe:     freshLocalName("_hpow_ne", parsed.used),
	}

	// Parse polynomial hypotheses (and direct constant-bound variable signs even with constant fractions).
	for _, h := range parsed.hyps {
		switch h.cmp.op {
		case rfOpLt:
			env.recordDirectVarSign(h.cmp.left, h.cmp.right, true, h.name)
		case rfOpGt:
			env.recordDirectVarSign(h.cmp.right, h.cmp.left, true, h.name)
		case rfOpLe:
			env.recordDirectVarSign(h.cmp.left, h.cmp.right, false, h.name)
		case rfOpGe:
			env.recordDirectVarSign(h.cmp.right, h.cmp.left, false, h.name)
		}
		fL, dL, okL := rfExprToSymFrac(h.cmp.left, parsed.vars)
		fR, dR, okR := rfExprToSymFrac(h.cmp.right, parsed.vars)
		if !okL || !okR || len(dL) > 0 || len(dR) > 0 {
			continue
		}
		if _, isOneL := rfPolyIsConst(fL.den); !isOneL {
			continue
		}
		if _, isOneR := rfPolyIsConst(fR.den); !isOneR {
			continue
		}
		pL, pR := fL.num, fR.num
		rL, rR := rfRenderExpr(h.cmp.left), rfRenderExpr(h.cmp.right)

		switch h.cmp.op {
		case rfOpLt:
			// pL < pR => 0 < pR - pL
			diff := pR.sub(pL)
			pn := freshLocalName("_hpf", env.used)
			diffStr := fmt.Sprintf("(%s - %s)", rR, rL)
			env.setupLines = append(env.setupLines, fmt.Sprintf("have %s : (0 : Rat) < %s := by grind", pn, diffStr))
			env.posPolys = append(env.posPolys, rfPolyFact{poly: diff, proofName: pn, rawExpr: diffStr})
			env.recordDirectVarSign(h.cmp.left, h.cmp.right, true, h.name)
		case rfOpGt:
			// pL > pR => 0 < pL - pR
			diff := pL.sub(pR)
			pn := freshLocalName("_hpf", env.used)
			diffStr := fmt.Sprintf("(%s - %s)", rL, rR)
			env.setupLines = append(env.setupLines, fmt.Sprintf("have %s : (0 : Rat) < %s := by grind", pn, diffStr))
			env.posPolys = append(env.posPolys, rfPolyFact{poly: diff, proofName: pn, rawExpr: diffStr})
			env.recordDirectVarSign(h.cmp.right, h.cmp.left, true, h.name)
		case rfOpLe:
			// pL ≤ pR => 0 ≤ pR - pL
			diff := pR.sub(pL)
			pn := freshLocalName("_hnnf", env.used)
			diffStr := fmt.Sprintf("(%s - %s)", rR, rL)
			env.setupLines = append(env.setupLines, fmt.Sprintf("have %s : (0 : Rat) ≤ %s := by grind", pn, diffStr))
			env.nonnegPolys = append(env.nonnegPolys, rfPolyFact{poly: diff, proofName: pn, rawExpr: diffStr})
			env.recordDirectVarSign(h.cmp.left, h.cmp.right, false, h.name)
		case rfOpGe:
			// pL ≥ pR => 0 ≤ pL - pR
			diff := pL.sub(pR)
			pn := freshLocalName("_hnnf", env.used)
			diffStr := fmt.Sprintf("(%s - %s)", rL, rR)
			env.setupLines = append(env.setupLines, fmt.Sprintf("have %s : (0 : Rat) ≤ %s := by grind", pn, diffStr))
			env.nonnegPolys = append(env.nonnegPolys, rfPolyFact{poly: diff, proofName: pn, rawExpr: diffStr})
			env.recordDirectVarSign(h.cmp.right, h.cmp.left, false, h.name)
		case rfOpNe:
			diff := pL.sub(pR)
			pn := freshLocalName("_hnef", env.used)
			hz := freshLocalName("_hz", env.used)
			diffStr := fmt.Sprintf("(%s - %s)", rL, rR)
			env.setupLines = append(env.setupLines, fmt.Sprintf("have %s : %s ≠ (0 : Rat) := by intro %s; apply %s; grind", pn, diffStr, hz, h.name))
			env.neZeroPolys = append(env.neZeroPolys, rfPolyFact{poly: diff, proofName: pn, rawExpr: diffStr})
			if h.cmp.left.kind == rfeVar {
				if c, ok := rfEvalConstExpr(h.cmp.right); ok && c.Sign() == 0 {
					env.neZeroVars[h.cmp.left.name] = h.name
				}
			}
			if h.cmp.right.kind == rfeVar {
				if c, ok := rfEvalConstExpr(h.cmp.left); ok && c.Sign() == 0 {
					vName := h.cmp.right.name
					vNe := freshLocalName("_hvne", env.used)
					hz2 := freshLocalName("_hz", env.used)
					env.setupLines = append(env.setupLines, fmt.Sprintf("have %s : %s ≠ (0 : Rat) := by intro %s; apply %s; grind", vNe, vName, hz2, h.name))
					env.neZeroVars[vName] = vNe
				}
			}
		case rfOpEq:
			diff := pL.sub(pR)
			env.eqPolys = append(env.eqPolys, rfPolyFact{poly: diff, proofName: h.name, rawExpr: fmt.Sprintf("(%s - %s)", rL, rR)})
		}
	}

	// Fixed-point transitive propagation of `0 < v` and `0 ≤ v` across `u < v` / `u ≤ v` hypotheses.
	changed := true
	for changed {
		changed = false
		for _, h := range parsed.hyps {
			var lo, hi *rfExpr
			var strict bool
			switch h.cmp.op {
			case rfOpLt:
				lo, hi, strict = h.cmp.left, h.cmp.right, true
			case rfOpGt:
				lo, hi, strict = h.cmp.right, h.cmp.left, true
			case rfOpLe:
				lo, hi, strict = h.cmp.left, h.cmp.right, false
			case rfOpGe:
				lo, hi, strict = h.cmp.right, h.cmp.left, false
			default:
				continue
			}
			if hi.kind != rfeVar {
				continue
			}
			v := hi.name
			if lo.kind == rfeVar {
				u := lo.name
				if _, okU := env.posVars[u]; okU {
					if _, okV := env.posVars[v]; !okV {
						pn := freshLocalName("_hpv", env.used)
						env.setupLines = append(env.setupLines, fmt.Sprintf("have %s : (0 : Rat) < %s := by grind", pn, v))
						env.setVarPos(v, pn)
						changed = true
					}
				} else if _, okU := env.nonnegVars[u]; okU {
					if strict {
						if _, okV := env.posVars[v]; !okV {
							pn := freshLocalName("_hpv", env.used)
							env.setupLines = append(env.setupLines, fmt.Sprintf("have %s : (0 : Rat) < %s := by grind", pn, v))
							env.setVarPos(v, pn)
							changed = true
						}
					} else {
						if _, okV := env.nonnegVars[v]; !okV {
							pn := freshLocalName("_hnnv", env.used)
							env.setupLines = append(env.setupLines, fmt.Sprintf("have %s : (0 : Rat) ≤ %s := by grind", pn, v))
							env.nonnegVars[v] = pn
							changed = true
						}
					}
				}
			}
		}
	}

	// Pass 2: Clear fractional inequality/equality hypotheses (e.g. `a / b < c / d`
	// with `0 < b`, `0 < d`) once Pass 1 has certified denominator signs.
	for _, h := range parsed.hyps {
		if h.cmp.op == rfOpNe {
			continue
		}
		fL, dL, okL := rfExprToSymFrac(h.cmp.left, parsed.vars)
		fR, dR, okR := rfExprToSymFrac(h.cmp.right, parsed.vars)
		if !okL || !okR {
			continue
		}
		_, isOneL := rfPolyIsConst(fL.den)
		_, isOneR := rfPolyIsConst(fR.den)
		if len(dL) == 0 && len(dR) == 0 && isOneL && isOneR {
			continue // already handled in Pass 1
		}
		var loE, hiE *rfExpr
		isEqH := false
		strictH := false
		switch h.cmp.op {
		case rfOpLt:
			loE, hiE, strictH = h.cmp.left, h.cmp.right, true
		case rfOpGt:
			loE, hiE, strictH = h.cmp.right, h.cmp.left, true
		case rfOpLe:
			loE, hiE, strictH = h.cmp.left, h.cmp.right, false
		case rfOpGe:
			loE, hiE, strictH = h.cmp.right, h.cmp.left, false
		case rfOpEq:
			loE, hiE, isEqH = h.cmp.left, h.cmp.right, true
		default:
			continue
		}
		comp := newRFFracCompiler(env, !isEqH)
		diffExpr := &rfExpr{kind: rfeSub, left: hiE, right: loE}
		cf, okC := comp.compile(diffExpr)
		if !okC || cf.isPoly {
			continue
		}
		if defs := comp.emitFractionLemmas(); defs != "" {
			env.extraHelperDefs = append(env.extraHelperDefs, defs)
		}
		for _, ln := range comp.lines {
			env.setupLines = append(env.setupLines, ln)
		}
		diffStr := fmt.Sprintf("(%s - %s)", rfRenderExpr(hiE), rfRenderExpr(loE))
		if isEqH {
			hz := freshLocalName("_hfeq", env.used)
			heq := freshLocalName("_heq", env.used)
			env.setupLines = append(env.setupLines,
				fmt.Sprintf("have %s : %s = (0 : Rat) := by grind", hz, diffStr),
				fmt.Sprintf("have %s : %s = (0 : Rat) := by\n  have _hq0 : (%s) / (%s) = (0 : Rat) := by rw [← %s]; exact %s\n  have _hm : (%s) / (%s) * (%s) = (0 : Rat) := by rw [_hq0]; grind\n  have _hc : (%s) / (%s) * (%s) = %s := by rw [Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel (%s) %s, Rat.mul_one]\n  rw [← _hc]; exact _hm",
					heq, cf.numStr, cf.numStr, cf.denStr, cf.eqProof, hz, cf.numStr, cf.denStr, cf.denStr, cf.numStr, cf.denStr, cf.denStr, cf.numStr, cf.denStr, cf.denProof))
			env.eqPolys = append(env.eqPolys, rfPolyFact{poly: cf.numPoly, proofName: heq, rawExpr: cf.numStr})
		} else {
			hd := freshLocalName("_hfdf", env.used)
			hp := freshLocalName("_hpf", env.used)
			if strictH {
				env.setupLines = append(env.setupLines,
					fmt.Sprintf("have %s : (0 : Rat) < %s := by grind", hd, diffStr),
					fmt.Sprintf("have %s : (0 : Rat) < %s := by\n  have _hqp : (0 : Rat) < (%s) / (%s) := %s.symm ▸ %s\n  have _hm := Rat.mul_pos _hqp %s\n  have _hc : (%s) / (%s) * (%s) = %s := by rw [Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel (%s) (Rat.ne_of_gt %s), Rat.mul_one]\n  exact _hc ▸ _hm",
						hp, cf.numStr, cf.numStr, cf.denStr, cf.eqProof, hd, cf.denProof, cf.numStr, cf.denStr, cf.denStr, cf.numStr, cf.denStr, cf.denProof))
				env.posPolys = append(env.posPolys, rfPolyFact{poly: cf.numPoly, proofName: hp, rawExpr: cf.numStr})
			} else {
				env.setupLines = append(env.setupLines,
					fmt.Sprintf("have %s : (0 : Rat) ≤ %s := by grind", hd, diffStr),
					fmt.Sprintf("have %s : (0 : Rat) ≤ %s := by\n  have _hqn : (0 : Rat) ≤ (%s) / (%s) := %s.symm ▸ %s\n  have _hm := Rat.mul_nonneg _hqn (Rat.le_of_lt %s)\n  have _hc : (%s) / (%s) * (%s) = %s := by rw [Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel (%s) (Rat.ne_of_gt %s), Rat.mul_one]\n  exact _hc ▸ _hm",
						hp, cf.numStr, cf.numStr, cf.denStr, cf.eqProof, hd, cf.denProof, cf.numStr, cf.denStr, cf.denStr, cf.numStr, cf.denStr, cf.denProof))
				env.nonnegPolys = append(env.nonnegPolys, rfPolyFact{poly: cf.numPoly, proofName: hp, rawExpr: cf.numStr})
			}
		}
	}

	return env
}

func (env *rfHypEnv) setVarPos(v, posProof string) {
	if _, ok := env.posVars[v]; !ok {
		env.posVars[v] = posProof
	}
	if _, ok := env.nonnegVars[v]; !ok {
		env.nonnegVars[v] = fmt.Sprintf("(Rat.le_of_lt %s)", posProof)
	}
	if _, ok := env.neZeroVars[v]; !ok {
		env.neZeroVars[v] = fmt.Sprintf("(Rat.ne_of_gt %s)", posProof)
	}
}

func (env *rfHypEnv) recordDirectVarSign(lo, hi *rfExpr, strict bool, hypName string) {
	if hi.kind != rfeVar {
		return
	}
	c, ok := rfEvalConstExpr(lo)
	if !ok {
		return
	}
	v := hi.name
	if (strict && c.Sign() >= 0) || (!strict && c.Sign() > 0) {
		if _, has := env.posVars[v]; !has {
			if strict && c.Sign() == 0 && lo.kind == rfeConst && lo.val.Sign() == 0 {
				env.setVarPos(v, hypName)
			} else {
				pn := freshLocalName("_hpv", env.used)
				env.setupLines = append(env.setupLines, fmt.Sprintf("have %s : (0 : Rat) < %s := by grind", pn, v))
				env.setVarPos(v, pn)
			}
		}
	} else if !strict && c.Sign() == 0 {
		if _, has := env.nonnegVars[v]; !has {
			if lo.kind == rfeConst && lo.val.Sign() == 0 {
				env.nonnegVars[v] = hypName
			} else {
				pn := freshLocalName("_hnnv", env.used)
				env.setupLines = append(env.setupLines, fmt.Sprintf("have %s : (0 : Rat) ≤ %s := by grind", pn, v))
				env.nonnegVars[v] = pn
			}
		}
	}
}

func (env *rfHypEnv) emitHelperLemmas() string {
	var sb strings.Builder
	if env.needSq {
		fmt.Fprintf(&sb, "have %s : ∀ _t : Rat, (0 : Rat) ≤ _t * _t := by\n", env.hsqName)
		sb.WriteString("  intro _t\n")
		sb.WriteString("  rcases @Rat.le_total 0 _t with _h | _h\n")
		sb.WriteString("  · exact Rat.mul_nonneg _h _h\n")
		sb.WriteString("  · have _h2 : (0 : Rat) ≤ -_t := by grind\n")
		sb.WriteString("    have _h3 : (-_t) * (-_t) = _t * _t := by grind\n")
		sb.WriteString("    exact _h3 ▸ Rat.mul_nonneg _h2 _h2\n")
	}
	if env.needSqPos {
		fmt.Fprintf(&sb, "have %s : ∀ _t : Rat, _t ≠ (0 : Rat) → (0 : Rat) < _t * _t := by\n", env.hsqPosName)
		sb.WriteString("  intro _t _ht\n")
		sb.WriteString("  rcases @Rat.le_total 0 _t with _h | _h\n")
		sb.WriteString("  · have _hp : (0 : Rat) < _t := by grind\n")
		sb.WriteString("    exact Rat.mul_pos _hp _hp\n")
		sb.WriteString("  · have _hp : (0 : Rat) < -_t := by grind\n")
		sb.WriteString("    have _heq : (-_t) * (-_t) = _t * _t := by grind\n")
		sb.WriteString("    exact _heq ▸ Rat.mul_pos _hp _hp\n")
	}
	if env.needAddPosL {
		fmt.Fprintf(&sb, "have %s : ∀ _u _v : Rat, (0 : Rat) < _u → (0 : Rat) ≤ _v → (0 : Rat) < _u + _v := by intro _u _v _hu _hv; grind\n", env.haddPosL)
	}
	if env.needAddPosR {
		fmt.Fprintf(&sb, "have %s : ∀ _u _v : Rat, (0 : Rat) ≤ _u → (0 : Rat) < _v → (0 : Rat) < _u + _v := by intro _u _v _hu _hv; grind\n", env.haddPosR)
	}
	if env.needMulNe {
		fmt.Fprintf(&sb, "have %s : ∀ _u _v : Rat, _u ≠ (0 : Rat) → _v ≠ (0 : Rat) → _u * _v ≠ (0 : Rat) := by intro _u _v _hu _hv _h0; grind\n", env.hmulNe)
	}
	if env.needPowPos {
		fmt.Fprintf(&sb, "have %s : ∀ (_d : Rat) (_k : Nat), (0 : Rat) < _d → (0 : Rat) < _d ^ _k := by\n", env.hpowPos)
		sb.WriteString("  intro _d _k _hd\n")
		sb.WriteString("  induction _k with\n")
		sb.WriteString("  | zero => grind\n")
		sb.WriteString("  | succ _m _ih =>\n")
		sb.WriteString("    have _h : _d ^ (_m + 1) = _d ^ _m * _d := by grind\n")
		sb.WriteString("    rw [_h]; exact Rat.mul_pos _ih _hd\n")
	}
	if env.needPowNe {
		fmt.Fprintf(&sb, "have %s : ∀ (_d : Rat) (_k : Nat), _d ≠ (0 : Rat) → _d ^ _k ≠ (0 : Rat) := by\n", env.hpowNe)
		sb.WriteString("  intro _d _k _hd\n")
		sb.WriteString("  induction _k with\n")
		sb.WriteString("  | zero => grind\n")
		sb.WriteString("  | succ _m _ih =>\n")
		sb.WriteString("    have _h : _d ^ (_m + 1) = _d ^ _m * _d := by grind\n")
		sb.WriteString("    rw [_h]; intro _h0; grind\n")
	}
	for _, def := range env.extraHelperDefs {
		sb.WriteString(def)
		if !strings.HasSuffix(def, "\n") {
			sb.WriteByte('\n')
		}
	}
	return sb.String()
}

// certifyPolyPos proves `(0 : Rat) < rawExpr` where rawExpr equals polynomial p.
// Returns (proofName, lines, true) on success.
func (env *rfHypEnv) certifyPolyPos(p *ratPoly, rawExpr string) (string, []string, bool) {
	if rfPolyIsZero(p) {
		return "", nil, false
	}
	// 1. Positive constant.
	if c, isC := rfPolyIsConst(p); isC {
		if c.Sign() <= 0 {
			return "", nil, false
		}
		pn := freshLocalName("_hpos", env.used)
		var line string
		if c.IsInt() && rawExpr == fmt.Sprintf("(%s : Rat)", c.Num().String()) {
			line = fmt.Sprintf("have %s : (0 : Rat) < %s := by decide", pn, rawExpr)
		} else {
			line = fmt.Sprintf("have %s : (0 : Rat) < %s := by grind", pn, rawExpr)
		}
		return pn, []string{line}, true
	}

	// 2. Direct positive multiple of a positive hypothesis `0 < poly`.
	for _, pf := range env.posPolys {
		if k, ok := rfPolyIsProportional(p, pf.poly); ok && k.Sign() > 0 {
			pn := freshLocalName("_hpos", env.used)
			heq := freshLocalName("_heq", env.used)
			var lines []string
			if k.Cmp(big.NewRat(1, 1)) == 0 {
				lines = append(lines, fmt.Sprintf("have %s : (0 : Rat) < %s := by\n  have %s : %s = %s := by grind only\n  exact %s.symm ▸ %s", pn, rawExpr, heq, rawExpr, pf.rawExpr, heq, pf.proofName))
			} else {
				kStr := rfFormatConstRat(k)
				lines = append(lines, fmt.Sprintf("have %s : (0 : Rat) < %s := by\n  have %s : %s = %s * %s := by grind only\n  exact %s.symm ▸ Rat.mul_pos (by grind : (0 : Rat) < %s) %s", pn, rawExpr, heq, rawExpr, kStr, pf.rawExpr, heq, kStr, pf.proofName))
			}
			return pn, lines, true
		}
	}

	// 3. Single positive variable.
	if len(p.terms) == 1 {
		for k, c := range p.terms {
			if c.Sign() > 0 {
				e := parseMonoKey(k, len(p.vars))
				sumE := 0
				vIdx := -1
				for i, ex := range e {
					sumE += ex
					if ex > 0 {
						vIdx = i
					}
				}
				if sumE == 1 && vIdx >= 0 && c.Cmp(big.NewRat(1, 1)) == 0 {
					if pr, ok := env.posVars[p.vars[vIdx]]; ok && rawExpr == p.vars[vIdx] {
						return pr, nil, true
					}
				}
			}
		}
	}

	// 4. Positive-orthant / even-power cone: every term >= 0 and at least one term > 0.
	if pn, lines, ok := env.certifyPolyTermConePos(p, rawExpr); ok {
		return pn, lines, true
	}

	// 5. Shifted positive constant via equality hypothesis (e.g. `a * d - b * c = 1`).
	for _, ef := range env.eqPolys {
		for _, sign := range []*big.Rat{big.NewRat(1, 1), big.NewRat(-1, 1)} {
			shifted := p.sub(rfPolyScale(ef.poly, sign))
			if c, isC := rfPolyIsConst(shifted); isC && c.Sign() > 0 {
				pn := freshLocalName("_hpos", env.used)
				heq := freshLocalName("_heq", env.used)
				lines := []string{
					fmt.Sprintf("have %s : (0 : Rat) < %s := by\n  have %s : %s = %s := by grind\n  exact %s.symm ▸ (by grind : (0 : Rat) < %s)",
						pn, rawExpr, heq, rawExpr, rfFormatConstRat(c), heq, rfFormatConstRat(c)),
				}
				return pn, lines, true
			}
		}
	}

	// 6. Strictly positive shifted SOS (e.g. `x^2 + x + 1 > 0`).
	if p.totalDegree() >= 2 && p.totalDegree() <= 4 && p.totalDegree()%2 == 0 && len(p.vars) <= 4 {
		c0 := p.terms[monoKey(make([]int, len(p.vars)))]
		if c0 != nil && c0.Sign() > 0 {
			res := SynthesizeSOS(p.format(), "auto", p.vars)
			if res.found && res.lowerBound != nil && res.lowerBound.Sign() > 0 && len(res.terms) > 0 {
				shifted := p.sub(newRatPolyConst(p.vars, res.lowerBound))
				scale, cleared, okC := clearSOSTermDenominators(res.terms, p.vars)
				if okC && verifyClearedSOSIdentity(shifted, scale, cleared) {
					env.needSq = true
					env.needAddPosL = true
					pn := freshLocalName("_hpos", env.used)
					hid := freshLocalName("_hid", env.used)
					hr := freshLocalName("_hr", env.used)
					hm := freshLocalName("_hm", env.used)
					hinv := freshLocalName("_hinv", env.used)
					lbScaled := new(big.Rat).Mul(res.lowerBound, new(big.Rat).SetInt(scale))
					lbStr := rfFormatConstRat(lbScaled)
					sumExpr, sumProof := env.buildSOSSumTerms(cleared, nil)
					scaleStr := fmt.Sprintf("(%s : Rat)", scale.String())
					lines := []string{
						fmt.Sprintf("have %s : (0 : Rat) < %s := by\n  have %s : %s * (%s) = %s + %s := by grind only\n  have %s : (0 : Rat) < %s + %s := %s _ _ (by grind) %s\n  have %s := Rat.mul_pos (%s.symm ▸ %s) (Rat.inv_pos.mpr (by decide : (0 : Rat) < %s))\n  have %s : %s * (%s) * (%s)⁻¹ = %s := by grind\n  exact %s ▸ %s",
							pn, rawExpr, hid, scaleStr, rawExpr, lbStr, sumExpr, hr, lbStr, sumExpr, env.haddPosL, sumProof, hm, hid, hr, scaleStr, hinv, scaleStr, rawExpr, scaleStr, rawExpr, hinv, hm),
					}
					return pn, lines, true
				}
			}
		}
	}

	return "", nil, false
}

func rfFormatConstRat(c *big.Rat) string {
	if c.IsInt() {
		if c.Sign() < 0 {
			return fmt.Sprintf("(-(%s : Rat))", new(big.Int).Abs(c.Num()).String())
		}
		return fmt.Sprintf("(%s : Rat)", c.Num().String())
	}
	if c.Sign() < 0 {
		return fmt.Sprintf("(-((%s : Rat) / (%s : Rat)))", new(big.Int).Abs(c.Num()).String(), c.Denom().String())
	}
	return fmt.Sprintf("((%s : Rat) / (%s : Rat))", c.Num().String(), c.Denom().String())
}

func (env *rfHypEnv) buildSOSSumTerms(cleared []intSOSTerm, varMap map[string]string) (expr string, proof string) {
	env.needSq = true
	for i, ct := range cleared {
		qStr := rfFormatRatPoly(ct.poly, varMap)
		sqE := fmt.Sprintf("((%s) * (%s))", qStr, qStr)
		sqP := fmt.Sprintf("(%s (%s))", env.hsqName, qStr)
		var tE, tP string
		if ct.weight.Cmp(big.NewInt(1)) == 0 {
			tE, tP = sqE, sqP
		} else {
			wStr := fmt.Sprintf("(%s : Rat)", ct.weight.String())
			tE = fmt.Sprintf("(%s * %s)", wStr, sqE)
			tP = fmt.Sprintf("(Rat.mul_nonneg (by decide : (0 : Rat) ≤ %s) %s)", wStr, sqP)
		}
		if i == 0 {
			expr, proof = tE, tP
		} else {
			expr = fmt.Sprintf("(%s + %s)", expr, tE)
			proof = fmt.Sprintf("(Rat.add_nonneg %s %s)", proof, tP)
		}
	}
	return expr, proof
}

// certifyPolyTermConePos checks whether every monomial of p is provably >= 0
// (from nonnegVars or even powers) and at least one monomial is strictly > 0
// (constant > 0, all vars in posVars, or even powers of neZeroVars).
func (env *rfHypEnv) certifyPolyTermConePos(p *ratPoly, rawExpr string) (string, []string, bool) {
	if len(p.terms) == 0 {
		return "", nil, false
	}
	pInt, scale := rfPolyContentClear(p)
	keys := sortedMonoKeys(pInt)
	nv := len(pInt.vars)

	type termBuild struct {
		expr     string
		proof    string
		isStrict bool
	}
	terms := make([]termBuild, 0, len(keys))
	hasStrict := false

	for _, k := range keys {
		c := pInt.terms[k]
		if c.Sign() <= 0 {
			return "", nil, false
		}
		exps := parseMonoKey(k, nv)
		cStr := fmt.Sprintf("(%s : Rat)", c.Num().String())
		tE := cStr
		tP := fmt.Sprintf("(by decide : (0 : Rat) < %s)", cStr)
		strict := true

		for i, ex := range exps {
			if ex == 0 {
				continue
			}
			v := pInt.vars[i]
			posPr, isPos := env.posVars[v]
			nnPr, isNN := env.nonnegVars[v]
			nePr, isNe := env.neZeroVars[v]

			if isPos {
				for j := 0; j < ex; j++ {
					tE = fmt.Sprintf("(%s * %s)", tE, v)
					if strict {
						tP = fmt.Sprintf("(Rat.mul_pos %s %s)", tP, posPr)
					} else {
						tP = fmt.Sprintf("(Rat.mul_nonneg %s (Rat.le_of_lt %s))", tP, posPr)
					}
				}
			} else if ex%2 == 0 && isNe {
				env.needSqPos = true
				sqE := fmt.Sprintf("(%s * %s)", v, v)
				sqP := fmt.Sprintf("(%s %s %s)", env.hsqPosName, v, nePr)
				for j := 0; j < ex/2; j++ {
					tE = fmt.Sprintf("(%s * %s)", tE, sqE)
					if strict {
						tP = fmt.Sprintf("(Rat.mul_pos %s %s)", tP, sqP)
					} else {
						tP = fmt.Sprintf("(Rat.mul_nonneg %s (Rat.le_of_lt %s))", tP, sqP)
					}
				}
			} else if isNN {
				if strict {
					tP = fmt.Sprintf("(Rat.le_of_lt %s)", tP)
					strict = false
				}
				for j := 0; j < ex; j++ {
					tE = fmt.Sprintf("(%s * %s)", tE, v)
					tP = fmt.Sprintf("(Rat.mul_nonneg %s %s)", tP, nnPr)
				}
			} else if ex%2 == 0 {
				env.needSq = true
				if strict {
					tP = fmt.Sprintf("(Rat.le_of_lt %s)", tP)
					strict = false
				}
				sqE := fmt.Sprintf("(%s * %s)", v, v)
				sqP := fmt.Sprintf("(%s %s)", env.hsqName, v)
				for j := 0; j < ex/2; j++ {
					tE = fmt.Sprintf("(%s * %s)", tE, sqE)
					tP = fmt.Sprintf("(Rat.mul_nonneg %s %s)", tP, sqP)
				}
			} else {
				return "", nil, false
			}
		}
		if strict {
			hasStrict = true
		}
		terms = append(terms, termBuild{expr: tE, proof: tP, isStrict: strict})
	}
	if !hasStrict {
		return "", nil, false
	}

	accE := terms[0].expr
	accP := terms[0].proof
	accStrict := terms[0].isStrict
	for i := 1; i < len(terms); i++ {
		tb := terms[i]
		accE = fmt.Sprintf("(%s + %s)", accE, tb.expr)
		switch {
		case accStrict && tb.isStrict:
			env.needAddPosL = true
			accP = fmt.Sprintf("(%s _ _ %s (Rat.le_of_lt %s))", env.haddPosL, accP, tb.proof)
		case accStrict && !tb.isStrict:
			env.needAddPosL = true
			accP = fmt.Sprintf("(%s _ _ %s %s)", env.haddPosL, accP, tb.proof)
		case !accStrict && tb.isStrict:
			env.needAddPosR = true
			accP = fmt.Sprintf("(%s _ _ %s %s)", env.haddPosR, accP, tb.proof)
			accStrict = true
		default:
			accP = fmt.Sprintf("(Rat.add_nonneg %s %s)", accP, tb.proof)
		}
	}

	pn := freshLocalName("_hpos", env.used)
	var lines []string
	if scale.Cmp(big.NewRat(1, 1)) == 0 {
		hid := freshLocalName("_hid", env.used)
		lines = append(lines, fmt.Sprintf("have %s : (0 : Rat) < %s := by\n  have %s : %s = %s := by grind only\n  exact %s.symm ▸ %s", pn, rawExpr, hid, rawExpr, accE, hid, accP))
	} else {
		hid := freshLocalName("_hid", env.used)
		hm := freshLocalName("_hm", env.used)
		hinv := freshLocalName("_hinv", env.used)
		sStr := rfFormatConstRat(scale)
		lines = append(lines, fmt.Sprintf("have %s : (0 : Rat) < %s := by\n  have %s : %s * (%s) = %s := by grind only\n  have %s := Rat.mul_pos (%s.symm ▸ %s) (Rat.inv_pos.mpr (by grind : (0 : Rat) < %s))\n  have %s : %s * (%s) * (%s)⁻¹ = %s := by grind\n  exact %s ▸ %s",
			pn, rawExpr, hid, sStr, rawExpr, accE, hm, hid, accP, sStr, hinv, sStr, rawExpr, sStr, rawExpr, hinv, hm))
	}
	return pn, lines, true
}

// certifyPolyNeZero proves `rawExpr ≠ (0 : Rat)` where rawExpr equals polynomial p.
func (env *rfHypEnv) certifyPolyNeZero(p *ratPoly, rawExpr string) (string, []string, bool) {
	if rfPolyIsZero(p) {
		return "", nil, false
	}
	// 1. Nonzero constant.
	if c, isC := rfPolyIsConst(p); isC {
		if c.Sign() == 0 {
			return "", nil, false
		}
		pn := freshLocalName("_hne", env.used)
		if c.IsInt() && rawExpr == fmt.Sprintf("(%s : Rat)", c.Num().String()) {
			return pn, []string{fmt.Sprintf("have %s : %s ≠ (0 : Rat) := by decide", pn, rawExpr)}, true
		}
		return pn, []string{fmt.Sprintf("have %s : %s ≠ (0 : Rat) := by grind", pn, rawExpr)}, true
	}

	// 2. Single nonzero variable.
	if len(p.terms) == 1 {
		for k, c := range p.terms {
			if c.Cmp(big.NewRat(1, 1)) == 0 {
				e := parseMonoKey(k, len(p.vars))
				sumE, vIdx := 0, -1
				for i, ex := range e {
					sumE += ex
					if ex > 0 {
						vIdx = i
					}
				}
				if sumE == 1 && vIdx >= 0 {
					if pr, ok := env.neZeroVars[p.vars[vIdx]]; ok && rawExpr == p.vars[vIdx] {
						return pr, nil, true
					}
				}
			}
		}
	}

	// 3. Direct match (up to any nonzero scalar) with a known `neZeroPoly` hypothesis.
	for _, nf := range env.neZeroPolys {
		if _, ok := rfPolyIsProportional(p, nf.poly); ok {
			pn := freshLocalName("_hne", env.used)
			hz := freshLocalName("_hz", env.used)
			return pn, []string{fmt.Sprintf("have %s : %s ≠ (0 : Rat) := by intro %s; apply %s; grind", pn, rawExpr, hz, nf.proofName)}, true
		}
	}

	// 4. Provably > 0 or < 0.
	if posPr, posLines, ok := env.certifyPolyPos(p, rawExpr); ok {
		pn := freshLocalName("_hne", env.used)
		posLines = append(posLines, fmt.Sprintf("have %s : %s ≠ (0 : Rat) := Rat.ne_of_gt %s", pn, rawExpr, posPr))
		return pn, posLines, true
	}
	negRaw := fmt.Sprintf("(-(%s))", rawExpr)
	if posPr, posLines, ok := env.certifyPolyPos(p.neg(), negRaw); ok {
		pn := freshLocalName("_hne", env.used)
		hz := freshLocalName("_hz", env.used)
		hgt := freshLocalName("_hgt", env.used)
		posLines = append(posLines, fmt.Sprintf("have %s : %s ≠ (0 : Rat) := by intro %s; have %s := Rat.ne_of_gt %s; apply %s; grind", pn, rawExpr, hz, hgt, posPr, hgt))
		return pn, posLines, true
	}

	// 5. Divisor of any known nonzero or positive polynomial (e.g. `a^2 - b^2 ≠ 0` implies `a - b ≠ 0`!).
	for _, nf := range env.neZeroPolys {
		if q, ok := rfPolyDivExact(nf.poly, p); ok && !rfPolyIsZero(q) {
			pn := freshLocalName("_hne", env.used)
			hz := freshLocalName("_hz", env.used)
			hm := freshLocalName("_hm", env.used)
			qStr := rfFormatRatPoly(q, nil)
			return pn, []string{
				fmt.Sprintf("have %s : %s ≠ (0 : Rat) := by\n  intro %s\n  apply %s\n  have %s : %s = (%s) * (%s) := by grind only\n  grind",
					pn, rawExpr, hz, nf.proofName, hm, nf.rawExpr, rawExpr, qStr),
			}, true
		}
	}
	for _, pf := range env.posPolys {
		if q, ok := rfPolyDivExact(pf.poly, p); ok && !rfPolyIsZero(q) {
			pn := freshLocalName("_hne", env.used)
			hz := freshLocalName("_hz", env.used)
			hgt := freshLocalName("_hgt", env.used)
			hm := freshLocalName("_hm", env.used)
			qStr := rfFormatRatPoly(q, nil)
			return pn, []string{
				fmt.Sprintf("have %s : %s ≠ (0 : Rat) := by\n  intro %s\n  have %s := Rat.ne_of_gt %s\n  apply %s\n  have %s : %s = (%s) * (%s) := by grind only\n  grind",
					pn, rawExpr, hz, hgt, pf.proofName, hgt, hm, pf.rawExpr, rawExpr, qStr),
			}, true
		}
	}

	// 6. Factorized product of known nonzero/positive factors (e.g. `a-b ≠ 0, a+b ≠ 0` => `a^2 - b^2 ≠ 0`!).
	rem := p.clone()
	var factorProofs []string
	var factorExprs []string
	var lines []string

	// Extract monomial factors first.
	eM, prim := rfPolySplitMono(rem)
	monoOK := true
	for i, ex := range eM {
		if ex == 0 {
			continue
		}
		v := p.vars[i]
		vNe, ok := env.neZeroVars[v]
		if !ok {
			monoOK = false
			break
		}
		for j := 0; j < ex; j++ {
			factorProofs = append(factorProofs, vNe)
			factorExprs = append(factorExprs, v)
		}
	}
	if monoOK {
		rem = prim
		// Repeatedly divide out known nonzero / positive polynomials.
		candidates := make([]rfPolyFact, 0, len(env.neZeroPolys)+len(env.posPolys))
		candidates = append(candidates, env.neZeroPolys...)
		for _, pf := range env.posPolys {
			candidates = append(candidates, rfPolyFact{
				poly:      pf.poly,
				proofName: fmt.Sprintf("(Rat.ne_of_gt %s)", pf.proofName),
				rawExpr:   pf.rawExpr,
			})
		}
		progressed := true
		for progressed && len(rem.terms) > 0 {
			if _, isC := rfPolyIsConst(rem); isC {
				break
			}
			progressed = false
			for _, cand := range candidates {
				if len(cand.poly.terms) == 0 {
					continue
				}
				if _, isC := rfPolyIsConst(cand.poly); isC {
					continue
				}
				if q, ok := rfPolyDivExact(rem, cand.poly); ok {
					factorProofs = append(factorProofs, cand.proofName)
					factorExprs = append(factorExprs, cand.rawExpr)
					rem = q
					progressed = true
					break
				}
			}
		}
		if c, isC := rfPolyIsConst(rem); isC && c.Sign() != 0 && len(factorProofs) > 0 {
			env.needMulNe = true
			prodE := rfFormatConstRat(c)
			prodP := fmt.Sprintf("(by grind : %s ≠ (0 : Rat))", prodE)
			if c.Cmp(big.NewRat(1, 1)) == 0 {
				prodE = factorExprs[0]
				prodP = factorProofs[0]
				for i := 1; i < len(factorProofs); i++ {
					prodE = fmt.Sprintf("(%s * %s)", prodE, factorExprs[i])
					prodP = fmt.Sprintf("(%s _ _ %s %s)", env.hmulNe, prodP, factorProofs[i])
				}
			} else {
				for i := 0; i < len(factorProofs); i++ {
					prodE = fmt.Sprintf("(%s * %s)", prodE, factorExprs[i])
					prodP = fmt.Sprintf("(%s _ _ %s %s)", env.hmulNe, prodP, factorProofs[i])
				}
			}
			pn := freshLocalName("_hne", env.used)
			hf := freshLocalName("_hf", env.used)
			lines = append(lines, fmt.Sprintf("have %s : %s ≠ (0 : Rat) := by\n  have %s : %s = %s := by grind only\n  exact %s.symm ▸ %s", pn, rawExpr, hf, rawExpr, prodE, hf, prodP))
			return pn, lines, true
		}
	}

	// 7. Nonzero via equality hypothesis (e.g. `a * d - b * c = 1`).
	for _, ef := range env.eqPolys {
		for _, sign := range []*big.Rat{big.NewRat(1, 1), big.NewRat(-1, 1)} {
			shifted := p.sub(rfPolyScale(ef.poly, sign))
			if c, isC := rfPolyIsConst(shifted); isC && c.Sign() != 0 {
				pn := freshLocalName("_hne", env.used)
				hz := freshLocalName("_hz", env.used)
				return pn, []string{fmt.Sprintf("have %s : %s ≠ (0 : Rat) := by intro %s; grind", pn, rawExpr, hz)}, true
			}
		}
	}

	return "", nil, false
}

// ============================================================================
// Section 5: Pure Term-Mode Lean 4 Fraction Compiler
// ============================================================================

type rfCompiledFrac struct {
	isPoly   bool
	rawStr   string   // rendered original expression
	numStr   string   // pure polynomial Lean expression
	denStr   string   // pure polynomial Lean expression (empty if isPoly)
	eqProof  string   // proof of rawStr = numStr / denStr (empty if isPoly or rfl)
	denProof string   // proof of denStr ≠ 0 (if !needPos) or (0 : Rat) < denStr (if needPos)
	numPoly  *ratPoly // exact polynomial of numStr
	denPoly  *ratPoly // exact polynomial of denStr (1 if isPoly)
}

type rfFracCompiler struct {
	env          *rfHypEnv
	needPos      bool
	zVar         string
	lines        []string
	usedLemmas   map[string]bool
	lemmaNames   map[string]string
	denCache     map[string]string // denStr -> proofName
	denPolyCache map[string]string
}

func newRFFracCompiler(env *rfHypEnv, needPos bool) *rfFracCompiler {
	c := &rfFracCompiler{
		env:          env,
		needPos:      needPos,
		zVar:         freshLocalName("_z", env.used),
		usedLemmas:   make(map[string]bool),
		lemmaNames:   make(map[string]string),
		denCache:     make(map[string]string),
		denPolyCache: make(map[string]string),
	}
	for _, k := range []string{
		"add", "add_l", "add_r", "add_same",
		"sub", "sub_l", "sub_r", "sub_same",
		"mul", "mul_l", "mul_r",
		"div", "div_l", "div_r",
		"inv", "inv_p", "neg", "pow",
		"eq", "eq_l", "eq_r",
		"nonneg", "pos",
	} {
		c.lemmaNames[k] = freshLocalName("_hf_"+k, env.used)
	}
	return c
}

func (c *rfFracCompiler) use(k string) string {
	c.usedLemmas[k] = true
	return c.lemmaNames[k]
}

func (c *rfFracCompiler) emitFractionLemmas() string {
	var sb strings.Builder
	ordered := []string{
		"add", "add_l", "add_r", "add_same",
		"sub", "sub_l", "sub_r", "sub_same",
		"mul", "mul_l", "mul_r",
		"div", "div_l", "div_r",
		"inv", "inv_p", "neg", "pow",
		"eq", "eq_l", "eq_r",
		"nonneg", "pos",
	}
	for _, k := range ordered {
		if !c.usedLemmas[k] {
			continue
		}
		nm := c.lemmaNames[k]
		switch k {
		case "add":
			fmt.Fprintf(&sb, "have %s : ∀ _n1 _d1 _n2 _d2 : Rat, _d1 ≠ 0 → _d2 ≠ 0 → _n1 / _d1 + _n2 / _d2 = (_n1 * _d2 + _n2 * _d1) / (_d1 * _d2) := by intro _n1 _d1 _n2 _d2 _h1 _h2; grind\n", nm)
		case "add_l":
			fmt.Fprintf(&sb, "have %s : ∀ _p _n _d : Rat, _d ≠ 0 → _p + _n / _d = (_p * _d + _n) / _d := by intro _p _n _d _h; grind\n", nm)
		case "add_r":
			fmt.Fprintf(&sb, "have %s : ∀ _n _d _p : Rat, _d ≠ 0 → _n / _d + _p = (_n + _p * _d) / _d := by intro _n _d _p _h; grind\n", nm)
		case "add_same":
			fmt.Fprintf(&sb, "have %s : ∀ _n1 _n2 _d : Rat, _n1 / _d + _n2 / _d = (_n1 + _n2) / _d := by intro _n1 _n2 _d; grind\n", nm)
		case "sub":
			fmt.Fprintf(&sb, "have %s : ∀ _n1 _d1 _n2 _d2 : Rat, _d1 ≠ 0 → _d2 ≠ 0 → _n1 / _d1 - _n2 / _d2 = (_n1 * _d2 - _n2 * _d1) / (_d1 * _d2) := by intro _n1 _d1 _n2 _d2 _h1 _h2; grind\n", nm)
		case "sub_l":
			fmt.Fprintf(&sb, "have %s : ∀ _p _n _d : Rat, _d ≠ 0 → _p - _n / _d = (_p * _d - _n) / _d := by intro _p _n _d _h; grind\n", nm)
		case "sub_r":
			fmt.Fprintf(&sb, "have %s : ∀ _n _d _p : Rat, _d ≠ 0 → _n / _d - _p = (_n - _p * _d) / _d := by intro _n _d _p _h; grind\n", nm)
		case "sub_same":
			fmt.Fprintf(&sb, "have %s : ∀ _n1 _n2 _d : Rat, _n1 / _d - _n2 / _d = (_n1 - _n2) / _d := by intro _n1 _n2 _d; grind\n", nm)
		case "mul":
			fmt.Fprintf(&sb, "have %s : ∀ _n1 _d1 _n2 _d2 : Rat, (_n1 / _d1) * (_n2 / _d2) = (_n1 * _n2) / (_d1 * _d2) := by intro _n1 _d1 _n2 _d2; grind\n", nm)
		case "mul_l":
			fmt.Fprintf(&sb, "have %s : ∀ _p _n _d : Rat, _p * (_n / _d) = (_p * _n) / _d := by intro _p _n _d; grind\n", nm)
		case "mul_r":
			fmt.Fprintf(&sb, "have %s : ∀ _n _d _p : Rat, (_n / _d) * _p = (_n * _p) / _d := by intro _n _d _p; grind\n", nm)
		case "div":
			fmt.Fprintf(&sb, "have %s : ∀ _n1 _d1 _n2 _d2 : Rat, _d1 ≠ 0 → _n2 ≠ 0 → _d2 ≠ 0 → (_n1 / _d1) / (_n2 / _d2) = (_n1 * _d2) / (_d1 * _n2) := by intro _n1 _d1 _n2 _d2 _h1 _h2 _h3; grind\n", nm)
		case "div_l":
			fmt.Fprintf(&sb, "have %s : ∀ _p _n _d : Rat, _n ≠ 0 → _d ≠ 0 → _p / (_n / _d) = (_p * _d) / _n := by intro _p _n _d _h1 _h2; grind\n", nm)
		case "div_r":
			fmt.Fprintf(&sb, "have %s : ∀ _n _d _p : Rat, _d ≠ 0 → _p ≠ 0 → (_n / _d) / _p = _n / (_d * _p) := by intro _n _d _p _h1 _h2; grind\n", nm)
		case "inv":
			fmt.Fprintf(&sb, "have %s : ∀ _n _d : Rat, _n ≠ 0 → _d ≠ 0 → (_n / _d)⁻¹ = _d / _n := by intro _n _d _h1 _h2; grind\n", nm)
		case "inv_p":
			fmt.Fprintf(&sb, "have %s : ∀ _p : Rat, _p⁻¹ = (1 : Rat) / _p := by intro _p; grind\n", nm)
		case "neg":
			fmt.Fprintf(&sb, "have %s : ∀ _n _d : Rat, -(_n / _d) = (-_n) / _d := by intro _n _d; grind\n", nm)
		case "pow":
			fmt.Fprintf(&sb, "have %s : ∀ (_n _d : Rat) (_k : Nat), _d ≠ 0 → (_n / _d) ^ _k = _n ^ _k / _d ^ _k := by\n", nm)
			sb.WriteString("  intro _n _d _k _hd\n")
			sb.WriteString("  induction _k with\n")
			sb.WriteString("  | zero => grind\n")
			sb.WriteString("  | succ _m _ih =>\n")
			sb.WriteString("    have _h1 : (_n / _d) ^ (_m + 1) = (_n / _d) ^ _m * (_n / _d) := by grind\n")
			sb.WriteString("    have _h2 : _n ^ (_m + 1) = _n ^ _m * _n := by grind\n")
			sb.WriteString("    have _h3 : _d ^ (_m + 1) = _d ^ _m * _d := by grind\n")
			sb.WriteString("    rw [_h1, _ih, _h2, _h3]; grind\n")
		case "eq":
			fmt.Fprintf(&sb, "have %s : ∀ _n1 _d1 _n2 _d2 : Rat, _d1 ≠ 0 → _d2 ≠ 0 → _n1 * _d2 = _n2 * _d1 → _n1 / _d1 = _n2 / _d2 := by intro _n1 _d1 _n2 _d2 _h1 _h2 _hm; grind\n", nm)
		case "eq_l":
			fmt.Fprintf(&sb, "have %s : ∀ _p _n _d : Rat, _d ≠ 0 → _p * _d = _n → _p = _n / _d := by intro _p _n _d _h _hm; grind\n", nm)
		case "eq_r":
			fmt.Fprintf(&sb, "have %s : ∀ _n _d _p : Rat, _d ≠ 0 → _n = _p * _d → _n / _d = _p := by intro _n _d _p _h _hm; grind\n", nm)
		case "nonneg":
			fmt.Fprintf(&sb, "have %s : ∀ _n _d : Rat, (0 : Rat) < _d → (0 : Rat) ≤ _n → (0 : Rat) ≤ _n / _d := by\n", nm)
			sb.WriteString("  intro _n _d _hd _hn\n")
			sb.WriteString("  have _h := Rat.mul_nonneg _hn (Rat.le_of_lt (Rat.inv_pos.mpr _hd))\n")
			sb.WriteString("  exact (Rat.div_def _n _d).symm ▸ _h\n")
		case "pos":
			fmt.Fprintf(&sb, "have %s : ∀ _n _d : Rat, (0 : Rat) < _d → (0 : Rat) < _n → (0 : Rat) < _n / _d := by\n", nm)
			sb.WriteString("  intro _n _d _hd _hn\n")
			sb.WriteString("  have _h := Rat.mul_pos _hn (Rat.inv_pos.mpr _hd)\n")
			sb.WriteString("  exact (Rat.div_def _n _d).symm ▸ _h\n")
		}
	}
	return sb.String()
}

func (c *rfFracCompiler) neProof(denProof string) string {
	if c.needPos {
		return fmt.Sprintf("(Rat.ne_of_gt %s)", denProof)
	}
	return denProof
}

func (c *rfFracCompiler) combineDen(d1Str, d1Pr, d2Str, d2Pr string) (denStr, denPr string) {
	denStr = fmt.Sprintf("(%s * %s)", d1Str, d2Str)
	if pr, ok := c.denCache[denStr]; ok {
		return denStr, pr
	}
	pn := freshLocalName("_hd", c.env.used)
	if c.needPos {
		c.lines = append(c.lines, fmt.Sprintf("have %s : (0 : Rat) < %s := Rat.mul_pos %s %s", pn, denStr, d1Pr, d2Pr))
	} else {
		c.env.needMulNe = true
		c.lines = append(c.lines, fmt.Sprintf("have %s : %s ≠ (0 : Rat) := %s _ _ %s %s", pn, denStr, c.env.hmulNe, d1Pr, d2Pr))
	}
	c.denCache[denStr] = pn
	return denStr, pn
}

func (c *rfFracCompiler) certifyDen(p *ratPoly, rawStr string) (string, bool) {
	if pr, ok := c.denCache[rawStr]; ok {
		return pr, true
	}
	if c.needPos {
		pr, ls, ok := c.env.certifyPolyPos(p, rawStr)
		if !ok {
			return "", false
		}
		c.lines = append(c.lines, ls...)
		c.denCache[rawStr] = pr
		return pr, true
	}
	pr, ls, ok := c.env.certifyPolyNeZero(p, rawStr)
	if !ok {
		return "", false
	}
	c.lines = append(c.lines, ls...)
	c.denCache[rawStr] = pr
	return pr, true
}

func (c *rfFracCompiler) emitEq(lhsStr, rhsStr, proofTerm string) string {
	h := freshLocalName("_he", c.env.used)
	c.lines = append(c.lines, fmt.Sprintf("have %s : %s = %s := %s", h, lhsStr, rhsStr, proofTerm))
	return h
}

func (c *rfFracCompiler) liftCongr(fn string, sub rfCompiledFrac) string {
	if sub.isPoly || sub.eqProof == "" {
		return ""
	}
	return fmt.Sprintf("(congrArg %s %s)", fn, sub.eqProof)
}

func (c *rfFracCompiler) chainEq(lhsStr, rhsStr, p1, p2 string) string {
	if p1 == "" {
		return c.emitEq(lhsStr, rhsStr, p2)
	}
	return c.emitEq(lhsStr, rhsStr, fmt.Sprintf("Eq.trans %s %s", p1, p2))
}

func (c *rfFracCompiler) compile(e *rfExpr) (rfCompiledFrac, bool) {
	vars := c.env.vars
	onePoly := newRatPolyConst(vars, big.NewRat(1, 1))
	raw := rfRenderExpr(e)

	switch e.kind {
	case rfeConst:
		return rfCompiledFrac{
			isPoly:  true,
			rawStr:  raw,
			numStr:  raw,
			numPoly: newRatPolyConst(vars, new(big.Rat).SetInt(e.val)),
			denPoly: onePoly,
		}, true
	case rfeVar:
		idx := -1
		for i, v := range vars {
			if v == e.name {
				idx = i
				break
			}
		}
		if idx < 0 {
			return rfCompiledFrac{}, false
		}
		return rfCompiledFrac{
			isPoly:  true,
			rawStr:  raw,
			numStr:  raw,
			numPoly: rfPolyVar(vars, idx),
			denPoly: onePoly,
		}, true
	case rfeNeg:
		s, ok := c.compile(e.left)
		if !ok {
			return rfCompiledFrac{}, false
		}
		if s.isPoly {
			return rfCompiledFrac{
				isPoly:  true,
				rawStr:  raw,
				numStr:  raw,
				numPoly: s.numPoly.neg(),
				denPoly: onePoly,
			}, true
		}
		numStr := fmt.Sprintf("(-(%s))", s.numStr)
		rhsStr := fmt.Sprintf("(%s / %s)", numStr, s.denStr)
		pLift := c.liftCongr(fmt.Sprintf("(fun %s => -%s)", c.zVar, c.zVar), s)
		pStep := fmt.Sprintf("(%s (%s) (%s))", c.use("neg"), s.numStr, s.denStr)
		eqH := c.chainEq(raw, rhsStr, pLift, pStep)
		return rfCompiledFrac{
			isPoly:   false,
			rawStr:   raw,
			numStr:   numStr,
			denStr:   s.denStr,
			eqProof:  eqH,
			denProof: s.denProof,
			numPoly:  s.numPoly.neg(),
			denPoly:  s.denPoly,
		}, true

	case rfeAdd, rfeSub:
		l, okL := c.compile(e.left)
		r, okR := c.compile(e.right)
		if !okL || !okR {
			return rfCompiledFrac{}, false
		}
		isAdd := e.kind == rfeAdd
		opSym := "+"
		if !isAdd {
			opSym = "-"
		}
		if l.isPoly && r.isPoly {
			var np *ratPoly
			if isAdd {
				np = l.numPoly.add(r.numPoly)
			} else {
				np = l.numPoly.sub(r.numPoly)
			}
			return rfCompiledFrac{
				isPoly:  true,
				rawStr:  raw,
				numStr:  raw,
				numPoly: np,
				denPoly: onePoly,
			}, true
		}
		// Lift left and right eqProofs into (lVal op rVal).
		var liftParts []string
		lCur := l.rawStr
		if !l.isPoly && l.eqProof != "" {
			lCur = fmt.Sprintf("(%s / %s)", l.numStr, l.denStr)
			liftParts = append(liftParts, fmt.Sprintf("(congrArg (fun %s => %s %s %s) %s)", c.zVar, c.zVar, opSym, r.rawStr, l.eqProof))
		}
		if !r.isPoly && r.eqProof != "" {
			liftParts = append(liftParts, fmt.Sprintf("(congrArg (fun %s => %s %s %s) %s)", c.zVar, lCur, opSym, c.zVar, r.eqProof))
		}
		var pLift string
		if len(liftParts) == 1 {
			pLift = liftParts[0]
		} else if len(liftParts) == 2 {
			pLift = fmt.Sprintf("(Eq.trans %s %s)", liftParts[0], liftParts[1])
		}

		if l.isPoly && !r.isPoly {
			numStr := fmt.Sprintf("(%s * %s %s %s)", l.numStr, r.denStr, opSym, r.numStr)
			rhsStr := fmt.Sprintf("(%s / %s)", numStr, r.denStr)
			lemKey := "add_l"
			var np *ratPoly
			if isAdd {
				np = l.numPoly.mul(r.denPoly).add(r.numPoly)
			} else {
				lemKey = "sub_l"
				np = l.numPoly.mul(r.denPoly).sub(r.numPoly)
			}
			pStep := fmt.Sprintf("(%s (%s) (%s) (%s) %s)", c.use(lemKey), l.numStr, r.numStr, r.denStr, c.neProof(r.denProof))
			eqH := c.chainEq(raw, rhsStr, pLift, pStep)
			return rfCompiledFrac{isPoly: false, rawStr: raw, numStr: numStr, denStr: r.denStr, eqProof: eqH, denProof: r.denProof, numPoly: np, denPoly: r.denPoly}, true
		}
		if !l.isPoly && r.isPoly {
			numStr := fmt.Sprintf("(%s %s %s * %s)", l.numStr, opSym, r.numStr, l.denStr)
			rhsStr := fmt.Sprintf("(%s / %s)", numStr, l.denStr)
			lemKey := "add_r"
			var np *ratPoly
			if isAdd {
				np = l.numPoly.add(r.numPoly.mul(l.denPoly))
			} else {
				lemKey = "sub_r"
				np = l.numPoly.sub(r.numPoly.mul(l.denPoly))
			}
			pStep := fmt.Sprintf("(%s (%s) (%s) (%s) %s)", c.use(lemKey), l.numStr, l.denStr, r.numStr, c.neProof(l.denProof))
			eqH := c.chainEq(raw, rhsStr, pLift, pStep)
			return rfCompiledFrac{isPoly: false, rawStr: raw, numStr: numStr, denStr: l.denStr, eqProof: eqH, denProof: l.denProof, numPoly: np, denPoly: l.denPoly}, true
		}
		// Both are fractions. Fast path when denominators are syntactically identical!
		if l.denStr == r.denStr {
			numStr := fmt.Sprintf("(%s %s %s)", l.numStr, opSym, r.numStr)
			rhsStr := fmt.Sprintf("(%s / %s)", numStr, l.denStr)
			lemKey := "add_same"
			var np *ratPoly
			if isAdd {
				np = l.numPoly.add(r.numPoly)
			} else {
				lemKey = "sub_same"
				np = l.numPoly.sub(r.numPoly)
			}
			pStep := fmt.Sprintf("(%s (%s) (%s) (%s))", c.use(lemKey), l.numStr, r.numStr, l.denStr)
			eqH := c.chainEq(raw, rhsStr, pLift, pStep)
			return rfCompiledFrac{isPoly: false, rawStr: raw, numStr: numStr, denStr: l.denStr, eqProof: eqH, denProof: l.denProof, numPoly: np, denPoly: l.denPoly}, true
		}
		numStr := fmt.Sprintf("(%s * %s %s %s * %s)", l.numStr, r.denStr, opSym, r.numStr, l.denStr)
		denStr, denPr := c.combineDen(l.denStr, l.denProof, r.denStr, r.denProof)
		rhsStr := fmt.Sprintf("(%s / %s)", numStr, denStr)
		lemKey := "add"
		var np *ratPoly
		if isAdd {
			np = l.numPoly.mul(r.denPoly).add(r.numPoly.mul(l.denPoly))
		} else {
			lemKey = "sub"
			np = l.numPoly.mul(r.denPoly).sub(r.numPoly.mul(l.denPoly))
		}
		pStep := fmt.Sprintf("(%s (%s) (%s) (%s) (%s) %s %s)", c.use(lemKey), l.numStr, l.denStr, r.numStr, r.denStr, c.neProof(l.denProof), c.neProof(r.denProof))
		eqH := c.chainEq(raw, rhsStr, pLift, pStep)
		return rfCompiledFrac{isPoly: false, rawStr: raw, numStr: numStr, denStr: denStr, eqProof: eqH, denProof: denPr, numPoly: np, denPoly: l.denPoly.mul(r.denPoly)}, true

	case rfeMul:
		l, okL := c.compile(e.left)
		r, okR := c.compile(e.right)
		if !okL || !okR {
			return rfCompiledFrac{}, false
		}
		if l.isPoly && r.isPoly {
			return rfCompiledFrac{isPoly: true, rawStr: raw, numStr: raw, numPoly: l.numPoly.mul(r.numPoly), denPoly: onePoly}, true
		}
		var liftParts []string
		lCur := l.rawStr
		if !l.isPoly && l.eqProof != "" {
			lCur = fmt.Sprintf("(%s / %s)", l.numStr, l.denStr)
			liftParts = append(liftParts, fmt.Sprintf("(congrArg (fun %s => %s * %s) %s)", c.zVar, c.zVar, r.rawStr, l.eqProof))
		}
		if !r.isPoly && r.eqProof != "" {
			liftParts = append(liftParts, fmt.Sprintf("(congrArg (fun %s => %s * %s) %s)", c.zVar, lCur, c.zVar, r.eqProof))
		}
		var pLift string
		if len(liftParts) == 1 {
			pLift = liftParts[0]
		} else if len(liftParts) == 2 {
			pLift = fmt.Sprintf("(Eq.trans %s %s)", liftParts[0], liftParts[1])
		}
		if l.isPoly && !r.isPoly {
			numStr := fmt.Sprintf("(%s * %s)", l.numStr, r.numStr)
			rhsStr := fmt.Sprintf("(%s / %s)", numStr, r.denStr)
			pStep := fmt.Sprintf("(%s (%s) (%s) (%s))", c.use("mul_l"), l.numStr, r.numStr, r.denStr)
			eqH := c.chainEq(raw, rhsStr, pLift, pStep)
			return rfCompiledFrac{isPoly: false, rawStr: raw, numStr: numStr, denStr: r.denStr, eqProof: eqH, denProof: r.denProof, numPoly: l.numPoly.mul(r.numPoly), denPoly: r.denPoly}, true
		}
		if !l.isPoly && r.isPoly {
			numStr := fmt.Sprintf("(%s * %s)", l.numStr, r.numStr)
			rhsStr := fmt.Sprintf("(%s / %s)", numStr, l.denStr)
			pStep := fmt.Sprintf("(%s (%s) (%s) (%s))", c.use("mul_r"), l.numStr, l.denStr, r.numStr)
			eqH := c.chainEq(raw, rhsStr, pLift, pStep)
			return rfCompiledFrac{isPoly: false, rawStr: raw, numStr: numStr, denStr: l.denStr, eqProof: eqH, denProof: l.denProof, numPoly: l.numPoly.mul(r.numPoly), denPoly: l.denPoly}, true
		}
		numStr := fmt.Sprintf("(%s * %s)", l.numStr, r.numStr)
		denStr, denPr := c.combineDen(l.denStr, l.denProof, r.denStr, r.denProof)
		rhsStr := fmt.Sprintf("(%s / %s)", numStr, denStr)
		pStep := fmt.Sprintf("(%s (%s) (%s) (%s) (%s))", c.use("mul"), l.numStr, l.denStr, r.numStr, r.denStr)
		eqH := c.chainEq(raw, rhsStr, pLift, pStep)
		return rfCompiledFrac{isPoly: false, rawStr: raw, numStr: numStr, denStr: denStr, eqProof: eqH, denProof: denPr, numPoly: l.numPoly.mul(r.numPoly), denPoly: l.denPoly.mul(r.denPoly)}, true

	case rfeDiv:
		l, okL := c.compile(e.left)
		r, okR := c.compile(e.right)
		if !okL || !okR {
			return rfCompiledFrac{}, false
		}
		// Certify r's numerator is positive (needPos) or nonzero (!needPos).
		rNumPr, okDen := c.certifyDen(r.numPoly, r.numStr)
		if !okDen {
			return rfCompiledFrac{}, false
		}
		var liftParts []string
		lCur := l.rawStr
		if !l.isPoly && l.eqProof != "" {
			lCur = fmt.Sprintf("(%s / %s)", l.numStr, l.denStr)
			liftParts = append(liftParts, fmt.Sprintf("(congrArg (fun %s => %s / %s) %s)", c.zVar, c.zVar, r.rawStr, l.eqProof))
		}
		if !r.isPoly && r.eqProof != "" {
			liftParts = append(liftParts, fmt.Sprintf("(congrArg (fun %s => %s / %s) %s)", c.zVar, lCur, c.zVar, r.eqProof))
		}
		var pLift string
		if len(liftParts) == 1 {
			pLift = liftParts[0]
		} else if len(liftParts) == 2 {
			pLift = fmt.Sprintf("(Eq.trans %s %s)", liftParts[0], liftParts[1])
		}
		if l.isPoly && r.isPoly {
			return rfCompiledFrac{
				isPoly:   false,
				rawStr:   raw,
				numStr:   l.numStr,
				denStr:   r.numStr,
				eqProof:  "", // raw IS (l.numStr / r.numStr) definitionally!
				denProof: rNumPr,
				numPoly:  l.numPoly,
				denPoly:  r.numPoly,
			}, true
		}
		if l.isPoly && !r.isPoly {
			numStr := fmt.Sprintf("(%s * %s)", l.numStr, r.denStr)
			denStr := r.numStr
			rhsStr := fmt.Sprintf("(%s / %s)", numStr, denStr)
			pStep := fmt.Sprintf("(%s (%s) (%s) (%s) %s %s)", c.use("div_l"), l.numStr, r.numStr, r.denStr, c.neProof(rNumPr), c.neProof(r.denProof))
			eqH := c.chainEq(raw, rhsStr, pLift, pStep)
			return rfCompiledFrac{isPoly: false, rawStr: raw, numStr: numStr, denStr: denStr, eqProof: eqH, denProof: rNumPr, numPoly: l.numPoly.mul(r.denPoly), denPoly: r.numPoly}, true
		}
		if !l.isPoly && r.isPoly {
			numStr := l.numStr
			denStr, denPr := c.combineDen(l.denStr, l.denProof, r.numStr, rNumPr)
			rhsStr := fmt.Sprintf("(%s / %s)", numStr, denStr)
			pStep := fmt.Sprintf("(%s (%s) (%s) (%s) %s %s)", c.use("div_r"), l.numStr, l.denStr, r.numStr, c.neProof(l.denProof), c.neProof(rNumPr))
			eqH := c.chainEq(raw, rhsStr, pLift, pStep)
			return rfCompiledFrac{isPoly: false, rawStr: raw, numStr: numStr, denStr: denStr, eqProof: eqH, denProof: denPr, numPoly: l.numPoly, denPoly: l.denPoly.mul(r.numPoly)}, true
		}
		numStr := fmt.Sprintf("(%s * %s)", l.numStr, r.denStr)
		denStr, denPr := c.combineDen(l.denStr, l.denProof, r.numStr, rNumPr)
		rhsStr := fmt.Sprintf("(%s / %s)", numStr, denStr)
		pStep := fmt.Sprintf("(%s (%s) (%s) (%s) (%s) %s %s %s)", c.use("div"), l.numStr, l.denStr, r.numStr, r.denStr, c.neProof(l.denProof), c.neProof(rNumPr), c.neProof(r.denProof))
		eqH := c.chainEq(raw, rhsStr, pLift, pStep)
		return rfCompiledFrac{isPoly: false, rawStr: raw, numStr: numStr, denStr: denStr, eqProof: eqH, denProof: denPr, numPoly: l.numPoly.mul(r.denPoly), denPoly: l.denPoly.mul(r.numPoly)}, true

	case rfeInv:
		s, ok := c.compile(e.left)
		if !ok {
			return rfCompiledFrac{}, false
		}
		sNumPr, okDen := c.certifyDen(s.numPoly, s.numStr)
		if !okDen {
			return rfCompiledFrac{}, false
		}
		if s.isPoly {
			rhsStr := fmt.Sprintf("((1 : Rat) / %s)", s.numStr)
			eqH := c.emitEq(raw, rhsStr, fmt.Sprintf("(%s (%s))", c.use("inv_p"), s.numStr))
			return rfCompiledFrac{isPoly: false, rawStr: raw, numStr: "(1 : Rat)", denStr: s.numStr, eqProof: eqH, denProof: sNumPr, numPoly: onePoly, denPoly: s.numPoly}, true
		}
		rhsStr := fmt.Sprintf("(%s / %s)", s.denStr, s.numStr)
		pLift := c.liftCongr(fmt.Sprintf("(fun %s => %s⁻¹)", c.zVar, c.zVar), s)
		pStep := fmt.Sprintf("(%s (%s) (%s) %s %s)", c.use("inv"), s.numStr, s.denStr, c.neProof(sNumPr), c.neProof(s.denProof))
		eqH := c.chainEq(raw, rhsStr, pLift, pStep)
		return rfCompiledFrac{isPoly: false, rawStr: raw, numStr: s.denStr, denStr: s.numStr, eqProof: eqH, denProof: sNumPr, numPoly: s.denPoly, denPoly: s.numPoly}, true

	case rfePow:
		s, ok := c.compile(e.left)
		if !ok {
			return rfCompiledFrac{}, false
		}
		if s.isPoly {
			return rfCompiledFrac{isPoly: true, rawStr: raw, numStr: raw, numPoly: rfPolyPow(s.numPoly, e.exp), denPoly: onePoly}, true
		}
		numStr := fmt.Sprintf("(%s ^ %d)", s.numStr, e.exp)
		denStr := fmt.Sprintf("(%s ^ %d)", s.denStr, e.exp)
		denPr := freshLocalName("_hdp", c.env.used)
		if c.needPos {
			c.env.needPowPos = true
			c.lines = append(c.lines, fmt.Sprintf("have %s : (0 : Rat) < %s := %s (%s) %d %s", denPr, denStr, c.env.hpowPos, s.denStr, e.exp, s.denProof))
		} else {
			c.env.needPowNe = true
			c.lines = append(c.lines, fmt.Sprintf("have %s : %s ≠ (0 : Rat) := %s (%s) %d %s", denPr, denStr, c.env.hpowNe, s.denStr, e.exp, s.denProof))
		}
		rhsStr := fmt.Sprintf("(%s / %s)", numStr, denStr)
		pLift := c.liftCongr(fmt.Sprintf("(fun %s => %s ^ %d)", c.zVar, c.zVar, e.exp), s)
		pStep := fmt.Sprintf("(%s (%s) (%s) %d %s)", c.use("pow"), s.numStr, s.denStr, e.exp, c.neProof(s.denProof))
		eqH := c.chainEq(raw, rhsStr, pLift, pStep)
		return rfCompiledFrac{isPoly: false, rawStr: raw, numStr: numStr, denStr: denStr, eqProof: eqH, denProof: denPr, numPoly: rfPolyPow(s.numPoly, e.exp), denPoly: rfPolyPow(s.denPoly, e.exp)}, true

	default:
		return rfCompiledFrac{}, false
	}
}

// ============================================================================
// Section 6: Engine Q1 — Rational Field Identities (`LHS = RHS`)
// ============================================================================

func synthRatFieldIdentity(parsed *rfParsedStmt) (string, bool) {
	env := newRFHypEnv(parsed)
	comp := newRFFracCompiler(env, false)

	lhs, okL := comp.compile(parsed.conc.left)
	rhs, okR := comp.compile(parsed.conc.right)
	if !okL || !okR {
		return "", false
	}

	// Verify exact polynomial identity N1*D2 - N2*D1 == 0 (directly or modulo equality hyps).
	diff := lhs.numPoly.mul(rhs.denPoly).sub(rhs.numPoly.mul(lhs.denPoly))
	needEqHyps := false
	if !rfPolyIsZero(diff) {
		if !rfPolyZeroModEqHyps(diff, env.eqPolys) {
			return "", false
		}
		needEqHyps = true
	}

	grindTac := "grind only"
	if needEqHyps {
		grindTac = "grind"
	}

	var tailLines []string
	var finalEq string
	switch {
	case lhs.isPoly && rhs.isPoly:
		finalEq = fmt.Sprintf("by %s", grindTac)
	case lhs.isPoly && !rhs.isPoly:
		hMul := freshLocalName("_hid", env.used)
		tailLines = append(tailLines, fmt.Sprintf("have %s : (%s) * (%s) = (%s) := by %s", hMul, lhs.numStr, rhs.denStr, rhs.numStr, grindTac))
		hStep := fmt.Sprintf("(%s (%s) (%s) (%s) %s %s)", comp.use("eq_l"), lhs.numStr, rhs.numStr, rhs.denStr, rhs.denProof, hMul)
		if rhs.eqProof != "" {
			finalEq = fmt.Sprintf("Eq.trans %s (Eq.symm %s)", hStep, rhs.eqProof)
		} else {
			finalEq = hStep
		}
	case !lhs.isPoly && rhs.isPoly:
		hMul := freshLocalName("_hid", env.used)
		tailLines = append(tailLines, fmt.Sprintf("have %s : (%s) = (%s) * (%s) := by %s", hMul, lhs.numStr, rhs.numStr, lhs.denStr, grindTac))
		hStep := fmt.Sprintf("(%s (%s) (%s) (%s) %s %s)", comp.use("eq_r"), lhs.numStr, lhs.denStr, rhs.numStr, lhs.denProof, hMul)
		if lhs.eqProof != "" {
			finalEq = fmt.Sprintf("Eq.trans %s %s", lhs.eqProof, hStep)
		} else {
			finalEq = hStep
		}
	default:
		hMul := freshLocalName("_hid", env.used)
		tailLines = append(tailLines, fmt.Sprintf("have %s : (%s) * (%s) = (%s) * (%s) := by %s", hMul, lhs.numStr, rhs.denStr, rhs.numStr, lhs.denStr, grindTac))
		hStep := fmt.Sprintf("(%s (%s) (%s) (%s) (%s) %s %s %s)", comp.use("eq"), lhs.numStr, lhs.denStr, rhs.numStr, rhs.denStr, lhs.denProof, rhs.denProof, hMul)
		cur := hStep
		if lhs.eqProof != "" {
			cur = fmt.Sprintf("Eq.trans %s %s", lhs.eqProof, cur)
		}
		if rhs.eqProof != "" {
			cur = fmt.Sprintf("Eq.trans (%s) (Eq.symm %s)", cur, rhs.eqProof)
		}
		finalEq = cur
	}

	var sb strings.Builder
	sb.WriteString(env.emitHelperLemmas())
	sb.WriteString(comp.emitFractionLemmas())
	if len(parsed.topHypNames) > 0 {
		fmt.Fprintf(&sb, "intro %s %s\n", strings.Join(parsed.vars, " "), strings.Join(parsed.topHypNames, " "))
	} else {
		fmt.Fprintf(&sb, "intro %s\n", strings.Join(parsed.vars, " "))
	}
	for _, rc := range parsed.rcasesLines {
		sb.WriteString(rc)
		sb.WriteByte('\n')
	}
	for _, ln := range env.setupLines {
		sb.WriteString(ln)
		sb.WriteByte('\n')
	}
	for _, ln := range comp.lines {
		sb.WriteString(ln)
		sb.WriteByte('\n')
	}
	for _, ln := range tailLines {
		sb.WriteString(ln)
		sb.WriteByte('\n')
	}
	if strings.HasPrefix(finalEq, "by ") {
		sb.WriteString(strings.TrimPrefix(finalEq, "by "))
	} else {
		fmt.Fprintf(&sb, "exact %s", finalEq)
	}
	return sb.String(), true
}

// rfPolyZeroModEqHyps checks symbolically whether p lies in the ideal generated
// by eqPolys (via exact divisibility or sequential linear variable elimination).
func rfPolyZeroModEqHyps(p *ratPoly, eqPolys []rfPolyFact) bool {
	if rfPolyIsZero(p) {
		return true
	}
	if len(eqPolys) == 0 {
		return false
	}
	// Check single-divisor membership.
	for _, ef := range eqPolys {
		if !rfPolyIsZero(ef.poly) {
			if _, ok := rfPolyDivExact(p, ef.poly); ok {
				return true
			}
		}
	}
	// Try sequential linear elimination of variables from equality hypotheses.
	cur := p.clone()
	remaining := make([]*ratPoly, 0, len(eqPolys))
	for _, ef := range eqPolys {
		remaining = append(remaining, ef.poly.clone())
	}
	for round := 0; round < len(remaining); round++ {
		if rfPolyIsZero(cur) {
			return true
		}
		eliminated := false
		for i, eq := range remaining {
			if eq == nil || rfPolyIsZero(eq) {
				continue
			}
			vIdx, subPoly, ok := rfSolveLinearVar(eq)
			if !ok {
				continue
			}
			subs := make([]*ratPoly, len(p.vars))
			for j := range p.vars {
				if j == vIdx {
					subs[j] = subPoly
				} else {
					subs[j] = rfPolyVar(p.vars, j)
				}
			}
			cur = substituteRatPoly(cur, p.vars, subs)
			remaining[i] = nil
			for k := range remaining {
				if remaining[k] != nil {
					remaining[k] = substituteRatPoly(remaining[k], p.vars, subs)
				}
			}
			eliminated = true
			break
		}
		if !eliminated {
			break
		}
	}
	if rfPolyIsZero(cur) {
		return true
	}
	for _, eq := range remaining {
		if eq != nil && !rfPolyIsZero(eq) {
			if _, ok := rfPolyDivExact(cur, eq); ok {
				return true
			}
		}
	}
	return false
}

// rfSolveLinearVar finds a variable v that occurs only linearly (deg 1, no cross
// products with other vars) in eq = 0, returning its index and the polynomial
// expr such that v = expr.
func rfSolveLinearVar(eq *ratPoly) (int, *ratPoly, bool) {
	nv := len(eq.vars)
	for vi := 0; vi < nv; vi++ {
		var coeff *big.Rat
		valid := true
		for k, c := range eq.terms {
			e := parseMonoKey(k, nv)
			if e[vi] == 0 {
				continue
			}
			if e[vi] > 1 {
				valid = false
				break
			}
			for j := 0; j < nv; j++ {
				if j != vi && e[j] > 0 {
					valid = false
					break
				}
			}
			if !valid {
				break
			}
			coeff = c
		}
		if valid && coeff != nil && coeff.Sign() != 0 {
			rest := eq.clone()
			ev := make([]int, nv)
			ev[vi] = 1
			delete(rest.terms, monoKey(ev))
			invNeg := new(big.Rat).Neg(new(big.Rat).Inv(coeff))
			return vi, rfPolyScale(rest, invNeg), true
		}
	}
	return -1, nil, false
}

// ============================================================================
// Section 7: Engine Q2 — Fractional Olympiad Inequalities over `Rat`
// ============================================================================

func synthRatFieldInequality(parsed *rfParsedStmt) (string, bool) {
	var loExpr, hiExpr *rfExpr
	var strict bool
	switch parsed.conc.op {
	case rfOpLe:
		loExpr, hiExpr, strict = parsed.conc.left, parsed.conc.right, false
	case rfOpGe:
		loExpr, hiExpr, strict = parsed.conc.right, parsed.conc.left, false
	case rfOpLt:
		loExpr, hiExpr, strict = parsed.conc.left, parsed.conc.right, true
	case rfOpGt:
		loExpr, hiExpr, strict = parsed.conc.right, parsed.conc.left, true
	default:
		return "", false
	}

	env := newRFHypEnv(parsed)
	if upSwap, ok := synthUnitProductSwapSumGeN(parsed, loExpr, hiExpr, strict, env); ok {
		return upSwap, true
	}
	if upHom, ok := synthUnitProductHomogDenom(parsed, loExpr, hiExpr, strict, env); ok {
		return upHom, true
	}
	if boxPr, ok := synthRatMultilinearBox(parsed, loExpr, hiExpr, strict, env); ok {
		return boxPr, true
	}
	if tituPr, ok := synthRatTituEngel(parsed, loExpr, hiExpr, strict, env); ok {
		return tituPr, true
	}
	if adsPr, ok := synthRatAddDenomSplit(parsed, loExpr, hiExpr, strict, env); ok {
		return adsPr, true
	}
	if tanPr, ok := synthRatSimplexTangentLine(parsed, loExpr, hiExpr, strict, env); ok {
		return tanPr, true
	}

	comp := newRFFracCompiler(env, true)

	// Compile `hi - lo` directly via pure term-mode fraction clearing!
	diffExpr := &rfExpr{kind: rfeSub, left: hiExpr, right: loExpr}
	cf, ok := comp.compile(diffExpr)
	if !ok {
		return "", false
	}

	// Now cf proves `hi - lo = cf.numStr / cf.denStr` (or `hi - lo = cf.numStr` if isPoly),
	// with `(0 : Rat) < cf.denStr` already certified!
	// We only need to prove `(0 : Rat) ≤ cf.numStr` (or `<` if strict)!
	diffPoly := cf.numPoly

	polyCert, okCert := certifyRatPolySign(diffPoly, cf.numStr, strict, env)
	if !okCert {
		if upProof, okUP := synthUnitProductRat(parsed, loExpr, hiExpr, strict, env); okUP {
			return upProof, true
		}
		return "", false
	}

	hFinName := freshLocalName("_hfin", env.used)
	var hFinDef string
	if strict {
		hFinDef = fmt.Sprintf("have %s : ∀ _u _v : Rat, (0 : Rat) < _v - _u → _u < _v := by intro _u _v _h; grind\n", hFinName)
	} else {
		hFinDef = fmt.Sprintf("have %s : ∀ _u _v : Rat, (0 : Rat) ≤ _v - _u → _u ≤ _v := by intro _u _v _h; grind\n", hFinName)
	}

	var tailLines []string
	var finalLine string
	if cf.isPoly {
		finalLine = fmt.Sprintf("exact %s _ _ %s", hFinName, polyCert.proofName)
	} else {
		hqName := freshLocalName("_hq", env.used)
		if strict {
			tailLines = append(tailLines, fmt.Sprintf("have %s := %s _ _ %s %s", hqName, comp.use("pos"), cf.denProof, polyCert.proofName))
		} else {
			tailLines = append(tailLines, fmt.Sprintf("have %s := %s _ _ %s %s", hqName, comp.use("nonneg"), cf.denProof, polyCert.proofName))
		}
		if cf.eqProof != "" {
			finalLine = fmt.Sprintf("exact %s _ _ (%s.symm ▸ %s)", hFinName, cf.eqProof, hqName)
		} else {
			finalLine = fmt.Sprintf("exact %s _ _ %s", hFinName, hqName)
		}
	}

	var sb strings.Builder
	// Top-level clean-context lemmas (before intro vars/hyps so `grind only` has minimal context).
	for _, tl := range polyCert.topLemmas {
		sb.WriteString(tl)
		if !strings.HasSuffix(tl, "\n") {
			sb.WriteByte('\n')
		}
	}
	sb.WriteString(env.emitHelperLemmas())
	sb.WriteString(comp.emitFractionLemmas())
	sb.WriteString(hFinDef)

	if len(parsed.topHypNames) > 0 {
		fmt.Fprintf(&sb, "intro %s %s\n", strings.Join(parsed.vars, " "), strings.Join(parsed.topHypNames, " "))
	} else {
		fmt.Fprintf(&sb, "intro %s\n", strings.Join(parsed.vars, " "))
	}
	for _, rc := range parsed.rcasesLines {
		sb.WriteString(rc)
		sb.WriteByte('\n')
	}
	for _, ln := range env.setupLines {
		sb.WriteString(ln)
		sb.WriteByte('\n')
	}
	for _, ln := range comp.lines {
		sb.WriteString(ln)
		sb.WriteByte('\n')
	}
	for _, ln := range polyCert.bodyLines {
		sb.WriteString(ln)
		sb.WriteByte('\n')
	}
	for _, ln := range tailLines {
		sb.WriteString(ln)
		sb.WriteByte('\n')
	}
	sb.WriteString(finalLine)
	return sb.String(), true
}

type rfPolyCert struct {
	topLemmas []string // emitted before `intro`
	bodyLines []string // emitted after fraction clearing
	proofName string   // local proof of (0 : Rat) ≤/< targetExpr
}

// certifyRatPolySign certifies `(0 : Rat) ≤ targetExpr` (or `<` when strict)
// for a polynomial `diff` over `Rat` using the 7-tier positivity ladder, plus
// common positive monomial factoring and equality homogenization/substitution.
func certifyRatPolySign(diff *ratPoly, targetExpr string, strict bool, env *rfHypEnv) (rfPolyCert, bool) {
	// Fast path: identically zero polynomial.
	if rfPolyIsZero(diff) {
		if strict {
			return rfPolyCert{}, false
		}
		pn := freshLocalName("_hp0", env.used)
		hz := freshLocalName("_hz", env.used)
		return rfPolyCert{
			bodyLines: []string{
				fmt.Sprintf("have %s : (0 : Rat) ≤ %s := by\n  have %s : %s = (0 : Rat) := by grind only\n  exact %s.symm ▸ Rat.le_refl (0 : Rat)", pn, targetExpr, hz, targetExpr, hz),
			},
			proofName: pn,
		}, true
	}

	// Direct attempt on diff.
	if cert, ok := certifyRatPolyCore(diff, targetExpr, strict, env, false); ok {
		return cert, true
	}

	// Factor out any positive-variable monomial GCD `M(posVars)` to reduce degree!
	eM, prim := rfPolySplitMono(diff)
	hasPosMono := false
	allPosMono := true
	for i, ex := range eM {
		if ex > 0 {
			if _, isPos := env.posVars[diff.vars[i]]; isPos {
				hasPosMono = true
			} else {
				allPosMono = false
				break
			}
		}
	}
	if hasPosMono && allPosMono && !rfPolyEqual(prim, diff) {
		primStr := rfFormatRatPoly(prim, nil)
		if subCert, ok := certifyRatPolyCore(prim, primStr, strict, env, false); ok {
			var monoFactors []string
			var monoProofs []string
			for i, ex := range eM {
				v := diff.vars[i]
				for j := 0; j < ex; j++ {
					monoFactors = append(monoFactors, v)
					monoProofs = append(monoProofs, env.posVars[v])
				}
			}
			mE := monoFactors[0]
			mP := monoProofs[0]
			for i := 1; i < len(monoFactors); i++ {
				mE = fmt.Sprintf("(%s * %s)", mE, monoFactors[i])
				mP = fmt.Sprintf("(Rat.mul_pos %s %s)", mP, monoProofs[i])
			}
			pn := freshLocalName("_hpm", env.used)
			hfac := freshLocalName("_hfac", env.used)
			var line string
			if strict {
				line = fmt.Sprintf("have %s : (0 : Rat) < %s := by\n  have %s : %s = %s * (%s) := by grind only\n  exact %s.symm ▸ Rat.mul_pos %s %s", pn, targetExpr, hfac, targetExpr, mE, primStr, hfac, mP, subCert.proofName)
			} else {
				line = fmt.Sprintf("have %s : (0 : Rat) ≤ %s := by\n  have %s : %s = %s * (%s) := by grind only\n  exact %s.symm ▸ Rat.mul_nonneg (Rat.le_of_lt %s) %s", pn, targetExpr, hfac, targetExpr, mE, primStr, hfac, mP, subCert.proofName)
			}
			subCert.bodyLines = append(subCert.bodyLines, line)
			subCert.proofName = pn
			return subCert, true
		}
	}

	// Equality-hypothesis homogenization (e.g. `a + b + c = 1` -> homogenize diff)
	// and linear equality substitution (e.g. `a + b = 1` -> `b = 1 - a`).
	if len(env.eqPolys) > 0 {
		if cert, ok := certifyWithEqHyps(diff, targetExpr, strict, env); ok {
			return cert, true
		}
	}

	return rfPolyCert{}, false
}

func certifyWithEqHyps(diff *ratPoly, targetExpr string, strict bool, env *rfHypEnv) (rfPolyCert, bool) {
	// Path A: Homogenization using an equality `S(vars) = C` (`C > 0` constant, S homogeneous deg >= 1).
	for _, ef := range env.eqPolys {
		homog, okH := tryHomogenizeByEq(diff, ef.poly)
		if !okH {
			continue
		}
		homStr := rfFormatRatPoly(homog, nil)
		if subCert, ok := certifyRatPolyCore(homog, homStr, strict, env, false); ok {
			pn := freshLocalName("_hhom", env.used)
			heq := freshLocalName("_heq", env.used)
			op := "≤"
			if strict {
				op = "<"
			}
			subCert.bodyLines = append(subCert.bodyLines,
				fmt.Sprintf("have %s : (0 : Rat) %s %s := by\n  have %s : %s = %s := by grind\n  exact %s.symm ▸ %s", pn, op, targetExpr, heq, targetExpr, homStr, heq, subCert.proofName))
			subCert.proofName = pn
			return subCert, true
		}
	}

	// Path B: Linear equality substitution (`v = expr`).
	for _, ef := range env.eqPolys {
		vIdx, subPoly, ok := rfSolveLinearVar(ef.poly)
		if !ok {
			continue
		}
		subs := make([]*ratPoly, len(diff.vars))
		for j := range diff.vars {
			if j == vIdx {
				subs[j] = subPoly
			} else {
				subs[j] = rfPolyVar(diff.vars, j)
			}
		}
		red := substituteRatPoly(diff, diff.vars, subs)
		if rfPolyEqual(red, diff) {
			continue
		}
		redStr := rfFormatRatPoly(red, nil)
		if subCert, ok := certifyRatPolyCore(red, redStr, strict, env, true); ok {
			pn := freshLocalName("_hsube", env.used)
			heq := freshLocalName("_heq", env.used)
			op := "≤"
			if strict {
				op = "<"
			}
			subCert.bodyLines = append(subCert.bodyLines,
				fmt.Sprintf("have %s : (0 : Rat) %s %s := by\n  have %s : %s = %s := by grind\n  exact %s.symm ▸ %s", pn, op, targetExpr, heq, targetExpr, redStr, heq, subCert.proofName))
			subCert.proofName = pn
			return subCert, true
		}
	}
	return rfPolyCert{}, false
}

func tryHomogenizeByEq(diff, eqPoly *ratPoly) (*ratPoly, bool) {
	// Check if eqPoly = S - C (or C - S) where C != 0 is constant and S is homogeneous of degree dS >= 1.
	nv := len(eqPoly.vars)
	constKey := monoKey(make([]int, nv))
	cVal, hasC := eqPoly.terms[constKey]
	if !hasC || cVal.Sign() == 0 || len(eqPoly.terms) < 2 {
		return nil, false
	}
	sPoly := eqPoly.clone()
	delete(sPoly.terms, constKey)
	// eqPoly = 0 <=> S = -cVal, so S / (-cVal) = 1.
	negC := new(big.Rat).Neg(cVal)
	dS := -1
	for k := range sPoly.terms {
		e := parseMonoKey(k, nv)
		d := 0
		for _, ex := range e {
			d += ex
		}
		if dS == -1 {
			dS = d
		} else if d != dS {
			return nil, false
		}
	}
	if dS <= 0 {
		return nil, false
	}
	unitPoly := rfPolyScale(sPoly, new(big.Rat).Inv(negC))
	// Compute min and max degree of diff.
	minD, maxD := -1, -1
	for k := range diff.terms {
		e := parseMonoKey(k, nv)
		d := 0
		for _, ex := range e {
			d += ex
		}
		if minD == -1 || d < minD {
			minD = d
		}
		if d > maxD {
			maxD = d
		}
	}
	if minD == maxD || maxD > 6 {
		return nil, false
	}
	out := newRatPoly(diff.vars)
	for k, c := range diff.terms {
		e := parseMonoKey(k, nv)
		d := 0
		for _, ex := range e {
			d += ex
		}
		gap := maxD - d
		if gap%dS != 0 {
			return nil, false
		}
		term := newRatPoly(diff.vars)
		term.setExp(e, c)
		if gap > 0 {
			term = term.mul(rfPolyPow(unitPoly, gap/dS))
		}
		out = out.add(term)
	}
	return out, true
}

func certifyRatPolyCore(diff *ratPoly, targetExpr string, strict bool, env *rfHypEnv, allowAnySign bool) (rfPolyCert, bool) {
	// Clear scalar denominators so pInt has integer coefficients with content GCD 1.
	pInt, scale := rfPolyContentClear(diff)
	activeVars := rfPolyUsedVars(pInt)
	if len(activeVars) == 0 {
		c, _ := rfPolyIsConst(diff)
		if (strict && c.Sign() > 0) || (!strict && c.Sign() >= 0) {
			pn := freshLocalName("_hc", env.used)
			op := "≤"
			if strict {
				op = "<"
			}
			return rfPolyCert{
				bodyLines: []string{fmt.Sprintf("have %s : (0 : Rat) %s %s := by grind", pn, op, targetExpr)},
				proofName: pn,
			}, true
		}
		return rfPolyCert{}, false
	}

	redP, okRest := rfPolyRestrict(pInt, activeVars)
	if !okRest {
		return rfPolyCert{}, false
	}

	// Partition activeVars into nonneg/pos vs signed.
	var posVars, nonnegVars, signedVars []string
	allNonneg := true
	allPos := true
	for _, v := range activeVars {
		if _, ok := env.posVars[v]; ok {
			posVars = append(posVars, v)
			nonnegVars = append(nonnegVars, v)
		} else if _, ok := env.nonnegVars[v]; ok {
			nonnegVars = append(nonnegVars, v)
			allPos = false
		} else {
			signedVars = append(signedVars, v)
			allNonneg = false
			allPos = false
		}
	}
	_ = posVars
	_ = allowAnySign

	// Tier 1: Direct positive/nonnegative orthant polynomial cone & hypothesis matching.
	if strict {
		if pn, lines, ok := env.certifyPolyPos(diff, targetExpr); ok {
			return rfPolyCert{bodyLines: lines, proofName: pn}, true
		}
	} else {
		// Direct nonnegative multiple of a nonneg or strict-pos hypothesis polynomial.
		for _, hf := range append(append([]rfPolyFact(nil), env.nonnegPolys...), env.posPolys...) {
			if k, ok := rfPolyIsProportional(diff, hf.poly); ok && k.Sign() > 0 {
				pn := freshLocalName("_hnn", env.used)
				heq := freshLocalName("_heq", env.used)
				hp := hf.proofName
				for _, pf := range env.posPolys {
					if pf.proofName == hf.proofName {
						hp = fmt.Sprintf("(Rat.le_of_lt %s)", hf.proofName)
						break
					}
				}
				var line string
				if k.Cmp(big.NewRat(1, 1)) == 0 {
					line = fmt.Sprintf("have %s : (0 : Rat) ≤ %s := by\n  have %s : %s = %s := by grind only\n  exact %s.symm ▸ %s", pn, targetExpr, heq, targetExpr, hf.rawExpr, heq, hp)
				} else {
					kStr := rfFormatConstRat(k)
					line = fmt.Sprintf("have %s : (0 : Rat) ≤ %s := by\n  have %s : %s = %s * %s := by grind only\n  exact %s.symm ▸ Rat.mul_nonneg (by grind : (0 : Rat) ≤ %s) %s", pn, targetExpr, heq, targetExpr, kStr, hf.rawExpr, heq, kStr, hp)
				}
				return rfPolyCert{bodyLines: []string{line}, proofName: pn}, true
			}
		}
		if allNonneg && rfPolyAllCoeffsNonneg(redP) {
			nnProofs := make([]string, len(activeVars))
			for i, v := range activeVars {
				nnProofs[i] = env.nonnegVars[v]
			}
			hExpr, hProof := rfBuildHornerNonneg(redP, activeVars, nnProofs)
			return wrapScaledNonnegCert(targetExpr, scale, hExpr, hProof, false, env), true
		}
	}

	deg := redP.totalDegree()

	// Tier 2: Direct Exact Rational Gram-SOS (`diff = ∑ c_i * q_i^2`, or `c0 + ∑ c_i * q_i^2` for strict).
	if deg >= 2 && deg <= 6 && deg%2 == 0 && len(activeVars) <= 8 {
		if cert, ok := synthRatDirectSOS(redP, targetExpr, scale, strict, env); ok {
			return cert, true
		}
		if cert, ok := synthRatSignedFourTermAMGM(redP, targetExpr, scale, strict, env); ok {
			return cert, true
		}
	}

	// Tier 3: Exact Rational-Function LDL^T Weighted-SOS over `Q(P)`!
	// Handles 2/3/4-var Titu, weighted Titu, inhomogeneous mixed quadratic-in-S rational inequalities!
	if len(signedVars) >= 1 && len(nonnegVars) >= 1 && !strict {
		if cert, ok := synthRatWeightedLDLT(redP, signedVars, nonnegVars, targetExpr, scale, env); ok {
			return cert, true
		}
	}

	// Tier 4: Monomial-grouped positive-weighted SOS over `P` (handles higher deg in S weighted by P).
	if len(signedVars) >= 1 && len(nonnegVars) >= 1 && !strict {
		if cert, ok := synthRatMonomialGroupedSOS(redP, signedVars, nonnegVars, targetExpr, scale, env); ok {
			return cert, true
		}
	}

	// Tiers 5, 6, 7 require all active variables to be nonnegative (or strictly positive for strict).
	if allNonneg && (!strict || allPos) && deg <= 6 {
		// Tier 5: Symmetric Gap-Cone (`S_2..S_5`) over `Rat`.
		if len(activeVars) >= 2 && len(activeVars) <= 5 && isPolySymmetric(redP) {
			if cert, ok := synthRatSymmetricGapCone(redP, activeVars, targetExpr, scale, strict, env); ok {
				return cert, true
			}
		}

		// Tier 6A: Cyclic 3-var Gap-Cone (`C_3`) over `Rat`.
		if len(activeVars) == 3 && isPolyCyclic3(redP) {
			if cert, ok := synthRatCyclic3GapCone(redP, activeVars, targetExpr, scale, strict, env); ok {
				return cert, true
			}
		}

		// Tier 6B: Cyclic 4-var Gap-Cone (`C_4`, binder-order invariant!) over `Rat`.
		if len(activeVars) == 4 {
			if cycP, cycVars, okC4 := rfFindCyclic4Order(redP); okC4 {
				if cert, ok := synthRatCyclic4GapCone(cycP, cycVars, targetExpr, scale, strict, env); ok {
					return cert, true
				}
			}
		}

		// Tier 7A: Asymmetric 2-var Gap-Cone over `Rat`.
		if len(activeVars) == 2 {
			if cert, ok := synthRatAsymmetric2GapCone(redP, activeVars, targetExpr, scale, strict, env); ok {
				return cert, true
			}
		}

		// Tier 7B: General Asymmetric 3-var 6-branch Gap-Cone over `Rat`.
		if len(activeVars) == 3 {
			if cert, ok := synthRatAsymmetric3GapCone(redP, activeVars, targetExpr, scale, strict, env); ok {
				return cert, true
			}
		}
	}

	return rfPolyCert{}, false
}

func wrapScaledNonnegCert(targetExpr string, scale *big.Rat, rhsExpr, rhsProof string, strict bool, env *rfHypEnv) rfPolyCert {
	pn := freshLocalName("_hp", env.used)
	var lines []string
	if scale.Cmp(big.NewRat(1, 1)) == 0 {
		hid := freshLocalName("_hid", env.used)
		op := "≤"
		if strict {
			op = "<"
		}
		lines = append(lines, fmt.Sprintf("have %s : (0 : Rat) %s %s := by\n  have %s : %s = %s := by grind only\n  exact %s.symm ▸ %s",
			pn, op, targetExpr, hid, targetExpr, rhsExpr, hid, rhsProof))
	} else {
		hid := freshLocalName("_hid", env.used)
		hm := freshLocalName("_hm", env.used)
		hinv := freshLocalName("_hinv", env.used)
		sStr := rfFormatConstRat(scale)
		if strict {
			lines = append(lines, fmt.Sprintf("have %s : (0 : Rat) < %s := by\n  have %s : %s * (%s) = %s := by grind only\n  have %s := Rat.mul_pos (%s.symm ▸ %s) (Rat.inv_pos.mpr (by grind : (0 : Rat) < %s))\n  have %s : %s * (%s) * (%s)⁻¹ = %s := by grind\n  exact %s ▸ %s",
				pn, targetExpr, hid, sStr, targetExpr, rhsExpr, hm, hid, rhsProof, sStr, hinv, sStr, targetExpr, sStr, targetExpr, hinv, hm))
		} else {
			lines = append(lines, fmt.Sprintf("have %s : (0 : Rat) ≤ %s := by\n  have %s : %s * (%s) = %s := by grind only\n  have %s := Rat.mul_nonneg (%s.symm ▸ %s) (Rat.le_of_lt (Rat.inv_pos.mpr (by grind : (0 : Rat) < %s)))\n  have %s : %s * (%s) * (%s)⁻¹ = %s := by grind\n  exact %s ▸ %s",
				pn, targetExpr, hid, sStr, targetExpr, rhsExpr, hm, hid, rhsProof, sStr, hinv, sStr, targetExpr, sStr, targetExpr, hinv, hm))
		}
	}
	return rfPolyCert{bodyLines: lines, proofName: pn}
}

// ============================================================================
// Tier 2: Direct Exact Rational Gram-SOS over `Rat`
// ============================================================================

func findRatSOSTerms(p *ratPoly) ([]kernel.SOSTerm, bool) {
	vars := p.vars
	maxSparse := 10
	if len(vars) <= 4 {
		maxSparse = 12
	}
	sparseBasis := newtonDiagonalBasis(p)
	if terms, ok := synthSparseComponentSOS(p, sparseBasis); ok && len(terms) > 0 {
		return terms, true
	}
	if len(sparseBasis) > 0 && len(sparseBasis) <= maxSparse {
		constraints := buildGramConstraints(sparseBasis)
		freePairs := collectFreePairs(constraints)
		if terms, ok := trySynthesizeForBound(p, big.NewRat(0, 1), sparseBasis, constraints, freePairs); ok && len(terms) > 0 {
			return terms, true
		}
	}
	if npBasis, okNP := buildNewtonPolytopeBasis(p, 18); okNP && len(npBasis) > 0 {
		if terms, ok := synthSparseComponentSOS(p, npBasis); ok && len(terms) > 0 {
			return terms, true
		}
		constraints := buildGramConstraints(npBasis)
		freePairs := collectFreePairs(constraints)
		if terms, ok := trySynthesizeForBound(p, big.NewRat(0, 1), npBasis, constraints, freePairs); ok && len(terms) > 0 {
			return terms, true
		}
	}
	if len(vars) <= 4 {
		res := SynthesizeSOS(p.format(), "0", vars)
		if res.found && len(res.terms) > 0 {
			return res.terms, true
		}
	}
	return nil, false
}

func synthRatDirectSOS(redP *ratPoly, targetExpr string, outerScale *big.Rat, strict bool, env *rfHypEnv) (rfPolyCert, bool) {
	if strict {
		// Look for strict positive lower bound c0 > 0 with redP - c0 = SOS.
		c0 := redP.terms[monoKey(make([]int, len(redP.vars)))]
		if c0 == nil || c0.Sign() <= 0 {
			return rfPolyCert{}, false
		}
		res := SynthesizeSOS(redP.format(), "auto", redP.vars)
		if !res.found || res.lowerBound == nil || res.lowerBound.Sign() <= 0 || len(res.terms) == 0 {
			return rfPolyCert{}, false
		}
		shifted := redP.sub(newRatPolyConst(redP.vars, res.lowerBound))
		sosScale, cleared, okC := clearSOSTermDenominators(res.terms, redP.vars)
		if !okC || !verifyClearedSOSIdentity(shifted, sosScale, cleared) {
			return rfPolyCert{}, false
		}
		env.needAddPosL = true
		lbScaled := new(big.Rat).Mul(res.lowerBound, new(big.Rat).SetInt(sosScale))
		lbStr := rfFormatConstRat(lbScaled)
		sumE, sumP := env.buildSOSSumTerms(cleared, nil)
		rhsE := fmt.Sprintf("(%s + %s)", lbStr, sumE)
		rhsP := fmt.Sprintf("(%s _ _ (by grind : (0 : Rat) < %s) %s)", env.haddPosL, lbStr, sumP)
		totScale := new(big.Rat).Mul(outerScale, new(big.Rat).SetInt(sosScale))
		return wrapScaledNonnegCert(targetExpr, totScale, rhsE, rhsP, true, env), true
	}

	terms, ok := findRatSOSTerms(redP)
	if !ok {
		return rfPolyCert{}, false
	}
	sosScale, cleared, okC := clearSOSTermDenominators(terms, redP.vars)
	if !okC || !verifyClearedSOSIdentity(redP, sosScale, cleared) {
		return rfPolyCert{}, false
	}
	sumE, sumP := env.buildSOSSumTerms(cleared, nil)
	totScale := new(big.Rat).Mul(outerScale, new(big.Rat).SetInt(sosScale))
	return wrapScaledNonnegCert(targetExpr, totScale, sumE, sumP, false, env), true
}

// ============================================================================
// Tier 3: Exact Rational-Function LDL^T Weighted-SOS over Q(P)
// ============================================================================

type rfWeightedSqTerm struct {
	weight *ratPoly // polynomial in P with all coeffs >= 0
	poly   *ratPoly // polynomial in (S ∪ P)
}

func synthRatWeightedLDLT(redP *ratPoly, signedVars, nonnegVars []string, targetExpr string, outerScale *big.Rat, env *rfHypEnv) (rfPolyCert, bool) {
	// Check total degree in signedVars <= 2 (and at least one deg-2 term).
	nv := len(redP.vars)
	sIdx := make(map[int]int, len(signedVars))
	pIdx := make(map[int]int, len(nonnegVars))
	for i, v := range redP.vars {
		for j, sv := range signedVars {
			if v == sv {
				sIdx[i] = j
			}
		}
		for j, pv := range nonnegVars {
			if v == pv {
				pIdx[i] = j
			}
		}
	}

	hasDeg2 := false
	hasLower := false
	for k := range redP.terms {
		e := parseMonoKey(k, nv)
		ds := 0
		for i, ex := range e {
			if _, isS := sIdx[i]; isS {
				ds += ex
			}
		}
		if ds > 2 {
			return rfPolyCert{}, false
		}
		if ds == 2 {
			hasDeg2 = true
		} else {
			hasLower = true
		}
	}
	if !hasDeg2 {
		return rfPolyCert{}, false
	}

	// Basis of quadratic form: signedVars (plus constant 1 at the end if inhomogeneous).
	m := len(signedVars)
	hasConstRow := hasLower
	if hasConstRow {
		m++
	}
	if m > 9 {
		return rfPolyCert{}, false
	}

	nP := len(nonnegVars)
	oneP := newRatPolyConst(nonnegVars, big.NewRat(1, 1))
	zeroF := rfSymFrac{num: newRatPoly(nonnegVars), den: oneP}
	oneF := rfSymFrac{num: oneP, den: oneP}

	A := make([][]rfSymFrac, m)
	L := make([][]rfSymFrac, m)
	D := make([]rfSymFrac, m)
	basisPerm := make([]int, m) // maps pivoted index -> original basis index
	for i := 0; i < m; i++ {
		A[i] = make([]rfSymFrac, m)
		L[i] = make([]rfSymFrac, m)
		D[i] = rfSymFrac{num: newRatPoly(nonnegVars), den: oneP}
		basisPerm[i] = i
		for j := 0; j < m; j++ {
			A[i][j] = rfSymFrac{num: newRatPoly(nonnegVars), den: oneP}
			if i == j {
				L[i][j] = oneF
			} else {
				L[i][j] = zeroF
			}
		}
	}

	// Populate symmetric matrix A over Q[P].
	half := big.NewRat(1, 2)
	for k, c := range redP.terms {
		e := parseMonoKey(k, nv)
		pExps := make([]int, nP)
		var sSlots []int
		for i, ex := range e {
			if ex == 0 {
				continue
			}
			if pi, isP := pIdx[i]; isP {
				pExps[pi] = ex
			} else if si, isS := sIdx[i]; isS {
				for t := 0; t < ex; t++ {
					sSlots = append(sSlots, si)
				}
			}
		}
		var r, col int
		val := new(big.Rat).Set(c)
		switch len(sSlots) {
		case 2:
			r, col = sSlots[0], sSlots[1]
			if r != col {
				val.Mul(val, half)
			}
		case 1:
			r, col = sSlots[0], m-1
			val.Mul(val, half)
		case 0:
			r, col = m-1, m-1
		default:
			return rfPolyCert{}, false
		}
		A[r][col].num.addExp(pExps, val)
		if r != col {
			A[col][r].num.addExp(pExps, val)
		}
	}

	// Exact rational-function LDL^T with symmetric pivoting.
	var pool []*ratPoly
	addPool := func(poly *ratPoly) {
		_, pr := rfPolySplitMono(poly)
		if len(pr.terms) <= 1 || len(pool) >= 24 {
			return
		}
		for _, ex := range pool {
			if _, ok := rfPolyIsProportional(ex, pr); ok {
				return
			}
		}
		pool = append(pool, pr)
	}

	for k := 0; k < m; k++ {
		// Pick simplest nonzero diagonal pivot among k..m-1 (preferring fewest terms, keeping const row last).
		bestP := -1
		bestScore := 1 << 30
		for p := k; p < m; p++ {
			if rfPolyIsZero(A[p][p].num) {
				continue
			}
			if !rfPolyAllCoeffsNonneg(A[p][p].num) || !rfPolyAllCoeffsNonneg(A[p][p].den) {
				continue
			}
			score := len(A[p][p].num.terms)*10 + len(A[p][p].den.terms)*10 + A[p][p].num.totalDegree()
			if hasConstRow && basisPerm[p] == m-1 {
				score += 1000
			}
			if score < bestScore {
				bestScore = score
				bestP = p
			}
		}
		if bestP < 0 {
			// Check if remaining submatrix is identically zero.
			for i := k; i < m; i++ {
				for j := k; j < m; j++ {
					if !rfPolyIsZero(A[i][j].num) {
						return rfPolyCert{}, false
					}
				}
			}
			break
		}
		if bestP != k {
			// Swap rows/cols k <-> bestP in A and prior L columns, plus basisPerm.
			basisPerm[k], basisPerm[bestP] = basisPerm[bestP], basisPerm[k]
			A[k], A[bestP] = A[bestP], A[k]
			for i := 0; i < m; i++ {
				A[i][k], A[i][bestP] = A[i][bestP], A[i][k]
			}
			for j := 0; j < k; j++ {
				L[k][j], L[bestP][j] = L[bestP][j], L[k][j]
			}
		}

		piv := A[k][k]
		if piv.num.totalDegree() > 10 || piv.den.totalDegree() > 8 {
			return rfPolyCert{}, false
		}
		addPool(piv.num)
		addPool(piv.den)
		D[k] = piv
		for i := k + 1; i < m; i++ {
			if rfPolyIsZero(A[i][k].num) {
				L[i][k] = zeroF
				continue
			}
			lik, ok := rfFracDiv(A[i][k], piv, pool)
			if !ok {
				return rfPolyCert{}, false
			}
			L[i][k] = lik
		}
		for i := k + 1; i < m; i++ {
			if rfPolyIsZero(L[i][k].num) {
				continue
			}
			for j := i; j < m; j++ {
				if rfPolyIsZero(L[j][k].num) {
					continue
				}
				dec := rfFracMul(rfFracMul(L[i][k], D[k], pool), L[j][k], pool)
				A[i][j] = rfFracSub(A[i][j], dec, pool)
				if A[i][j].num.totalDegree() > 12 || A[i][j].den.totalDegree() > 10 {
					return rfPolyCert{}, false
				}
				A[j][i] = A[i][j]
			}
		}
	}

	// Lift each pivot term D[k] * (∑_{i=k}^{m-1} L[i][k] * b_i)^2 into exact cleared polynomials.
	type rawTerm struct {
		wFrac rfSymFrac // weight in Q(P)
		qPoly *ratPoly  // primitive integer polynomial in redP.vars
	}
	var rawTerms []rawTerm

	// Embed poly in nonnegVars into redP.vars.
	embedP := func(pp *ratPoly) *ratPoly {
		out := newRatPoly(redP.vars)
		for k, c := range pp.terms {
			pe := parseMonoKey(k, nP)
			fe := make([]int, nv)
			for i := 0; i < nv; i++ {
				if pi, isP := pIdx[i]; isP {
					fe[i] = pe[pi]
				}
			}
			out.terms[monoKey(fe)] = new(big.Rat).Set(c)
		}
		return out
	}

	for k := 0; k < m; k++ {
		if rfPolyIsZero(D[k].num) {
			continue
		}
		gk := oneP
		for i := k; i < m; i++ {
			if !rfPolyIsZero(L[i][k].num) {
				gk = rfPolyLCM(gk, L[i][k].den, pool)
			}
		}
		// Build Q_k(S, P) = ∑ (L[i][k] * gk) * b_i.
		qk := newRatPoly(redP.vars)
		for i := k; i < m; i++ {
			if rfPolyIsZero(L[i][k].num) {
				continue
			}
			qMul, okD := rfPolyDivExact(gk, L[i][k].den)
			if !okD {
				return rfPolyCert{}, false
			}
			coeffP := L[i][k].num.mul(qMul)
			coeffFull := embedP(coeffP)
			origB := basisPerm[i]
			if hasConstRow && origB == m-1 {
				qk = qk.add(coeffFull)
			} else {
				// Multiply by signedVars[origB].
				svName := signedVars[origB]
				svFullIdx := -1
				for vi, vn := range redP.vars {
					if vn == svName {
						svFullIdx = vi
						break
					}
				}
				qk = qk.add(coeffFull.mul(rfPolyVar(redP.vars, svFullIdx)))
			}
		}
		if rfPolyIsZero(qk) {
			continue
		}
		// Clear scalar denominators from qk (if qkClean = s * qk, weight divides by s^2).
		qkClean, qScale := rfPolyContentClear(qk)
		gk2 := gk.mul(gk)
		wFrac := rfReduceFrac(D[k].num, D[k].den.mul(gk2), pool)
		invS2 := new(big.Rat).Inv(new(big.Rat).Mul(qScale, qScale))
		wFrac = rfReduceFrac(rfPolyScale(wFrac.num, invS2), wFrac.den, pool)
		rawTerms = append(rawTerms, rawTerm{wFrac: wFrac, qPoly: qkClean})
	}
	if len(rawTerms) == 0 {
		return rfPolyCert{}, false
	}

	// Compute global positive polynomial multiplier W(P) = LCM of all wFrac.den.
	W := oneP
	for _, rt := range rawTerms {
		W = rfPolyLCM(W, rt.wFrac.den, pool)
	}
	// Clear rational scalar denominators across W and all A_k = wFrac * W.
	wTerms := make([]rfWeightedSqTerm, 0, len(rawTerms))
	lcmDen := big.NewInt(1)
	for _, c := range W.terms {
		lcmDen = bigLCM(lcmDen, c.Denom())
	}
	aPolys := make([]*ratPoly, len(rawTerms))
	for i, rt := range rawTerms {
		qW, okD := rfPolyDivExact(W, rt.wFrac.den)
		if !okD {
			return rfPolyCert{}, false
		}
		ak := rt.wFrac.num.mul(qW)
		if !rfPolyAllCoeffsNonneg(ak) {
			return rfPolyCert{}, false
		}
		for _, c := range ak.terms {
			lcmDen = bigLCM(lcmDen, c.Denom())
		}
		aPolys[i] = ak
	}
	if !rfPolyAllCoeffsNonneg(W) || lcmDen.BitLen() > 40 {
		return rfPolyCert{}, false
	}
	sRat := new(big.Rat).SetInt(lcmDen)
	WInt := rfPolyScale(W, sRat)
	for i, rt := range rawTerms {
		wTerms = append(wTerms, rfWeightedSqTerm{
			weight: rfPolyScale(aPolys[i], sRat),
			poly:   rt.qPoly,
		})
	}

	// Exact polynomial verification in Go: WInt * redP == ∑ wTerms[i].weight * wTerms[i].poly^2.
	wFull := embedP(WInt)
	lhsCheck := wFull.mul(redP)
	rhsCheck := newRatPoly(redP.vars)
	for _, wt := range wTerms {
		aFull := embedP(wt.weight)
		rhsCheck = rhsCheck.add(aFull.mul(wt.poly.mul(wt.poly)))
	}
	if !rfPolyEqual(lhsCheck, rhsCheck) {
		return rfPolyCert{}, false
	}

	// Verify WInt is strictly positive on nonnegVars using env.certifyPolyPos!
	wFullInEnv := newRatPoly(env.vars)
	for k, c := range WInt.terms {
		pe := parseMonoKey(k, nP)
		ee := make([]int, len(env.vars))
		for ei, ev := range env.vars {
			for pi, pv := range nonnegVars {
				if ev == pv {
					ee[ei] = pe[pi]
				}
			}
		}
		wFullInEnv.terms[monoKey(ee)] = new(big.Rat).Set(c)
	}
	wExpr := rfFormatRatPoly(WInt, nil)
	wPosPr, wPosLines, okWPos := env.certifyPolyPos(wFullInEnv, wExpr)
	if !okWPos {
		return rfPolyCert{}, false
	}

	// Build Horner nonneg proofs for each weight A_k(P) and combine with _hsq(Q_k).
	nnProofsP := make([]string, nP)
	for i, pv := range nonnegVars {
		nnProofsP[i] = env.nonnegVars[pv]
	}
	env.needSq = true
	var sumExpr, sumProof string
	for i, wt := range wTerms {
		aE, aP := rfBuildHornerNonneg(wt.weight, nonnegVars, nnProofsP)
		qStr := rfFormatRatPoly(wt.poly, nil)
		sqE := fmt.Sprintf("((%s) * (%s))", qStr, qStr)
		sqP := fmt.Sprintf("(%s (%s))", env.hsqName, qStr)
		tE := fmt.Sprintf("(%s * %s)", aE, sqE)
		tP := fmt.Sprintf("(Rat.mul_nonneg %s %s)", aP, sqP)
		if i == 0 {
			sumExpr, sumProof = tE, tP
		} else {
			sumExpr = fmt.Sprintf("(%s + %s)", sumExpr, tE)
			sumProof = fmt.Sprintf("(Rat.add_nonneg %s %s)", sumProof, tP)
		}
	}

	// Emit generic `_hdiv_w` lemma + clean identity + division by W(P) > 0!
	hDivW := freshLocalName("_hdiv_w", env.used)
	topLemmas := []string{
		fmt.Sprintf("have %s : ∀ _w _p : Rat, (0 : Rat) < _w → (0 : Rat) ≤ _w * _p → (0 : Rat) ≤ _p := by\n  intro _w _p _hw _hwp\n  have _hm := Rat.mul_nonneg _hwp (Rat.le_of_lt (Rat.inv_pos.mpr _hw))\n  have _heq : _w * _p * _w⁻¹ = _p := by grind\n  exact _heq ▸ _hm\n", hDivW),
	}

	var bodyLines []string
	bodyLines = append(bodyLines, wPosLines...)
	pn := freshLocalName("_hldlt", env.used)

	if outerScale.Cmp(big.NewRat(1, 1)) == 0 {
		hId := freshLocalName("_hid", env.used)
		bodyLines = append(bodyLines,
			fmt.Sprintf("have %s : (%s) * (%s) = %s := by grind only", hId, wExpr, targetExpr, sumExpr),
			fmt.Sprintf("have %s := %s (%s) (%s) %s (%s.symm ▸ %s)", pn, hDivW, wExpr, targetExpr, wPosPr, hId, sumProof),
		)
	} else {
		sStr := rfFormatConstRat(outerScale)
		wScaled := fmt.Sprintf("(%s * (%s))", sStr, wExpr)
		wScaledPr := freshLocalName("_hws", env.used)
		hId := freshLocalName("_hid", env.used)
		bodyLines = append(bodyLines,
			fmt.Sprintf("have %s : (0 : Rat) < %s := Rat.mul_pos (by grind : (0 : Rat) < %s) %s", wScaledPr, wScaled, sStr, wPosPr),
			fmt.Sprintf("have %s : %s * (%s) = %s := by grind only", hId, wScaled, targetExpr, sumExpr),
			fmt.Sprintf("have %s := %s %s (%s) %s (%s.symm ▸ %s)", pn, hDivW, wScaled, targetExpr, wScaledPr, hId, sumProof),
		)
	}
	return rfPolyCert{topLemmas: topLemmas, bodyLines: bodyLines, proofName: pn}, true
}

// ============================================================================
// Tier 4: Monomial-Grouped Positive-Weighted SOS over `P`
// ============================================================================

func synthRatMonomialGroupedSOS(redP *ratPoly, signedVars, nonnegVars []string, targetExpr string, outerScale *big.Rat, env *rfHypEnv) (rfPolyCert, bool) {
	nv := len(redP.vars)
	sMap := make(map[int]int, len(signedVars))
	pMap := make(map[int]int, len(nonnegVars))
	for i, v := range redP.vars {
		for j, sv := range signedVars {
			if v == sv {
				sMap[i] = j
			}
		}
		for j, pv := range nonnegVars {
			if v == pv {
				pMap[i] = j
			}
		}
	}
	groups := make(map[string]*ratPoly)
	var groupKeys []string
	for k, c := range redP.terms {
		e := parseMonoKey(k, nv)
		pExps := make([]int, len(nonnegVars))
		sExps := make([]int, len(signedVars))
		for i, ex := range e {
			if pi, ok := pMap[i]; ok {
				pExps[pi] = ex
			} else if si, ok := sMap[i]; ok {
				sExps[si] = ex
			}
		}
		pk := monoKey(pExps)
		if _, exists := groups[pk]; !exists {
			groups[pk] = newRatPoly(signedVars)
			groupKeys = append(groupKeys, pk)
		}
		groups[pk].addExp(sExps, c)
	}
	sort.Strings(groupKeys)
	if len(groupKeys) == 0 || len(groupKeys) > 12 {
		return rfPolyCert{}, false
	}

	type groupCert struct {
		pExps   []int
		scale   *big.Int
		cleared []intSOSTerm
	}
	certs := make([]groupCert, 0, len(groupKeys))
	globalScale := big.NewInt(1)
	for _, pk := range groupKeys {
		gp := groups[pk]
		if gp.totalDegree() == 0 {
			c, _ := rfPolyIsConst(gp)
			if c.Sign() < 0 {
				return rfPolyCert{}, false
			}
			// Positive constant * P-monomial.
			certs = append(certs, groupCert{
				pExps:   parseMonoKey(pk, len(nonnegVars)),
				scale:   new(big.Int).Set(c.Denom()),
				cleared: []intSOSTerm{{weight: new(big.Int).Set(c.Num()), poly: newRatPolyConst(signedVars, big.NewRat(1, 1))}},
			})
			globalScale = bigLCM(globalScale, c.Denom())
			continue
		}
		if gp.totalDegree()%2 != 0 || gp.totalDegree() > 6 {
			return rfPolyCert{}, false
		}
		terms, ok := findRatSOSTerms(gp)
		if !ok {
			return rfPolyCert{}, false
		}
		sc, cleared, okC := clearSOSTermDenominators(terms, signedVars)
		if !okC || !verifyClearedSOSIdentity(gp, sc, cleared) {
			return rfPolyCert{}, false
		}
		certs = append(certs, groupCert{
			pExps:   parseMonoKey(pk, len(nonnegVars)),
			scale:   sc,
			cleared: cleared,
		})
		globalScale = bigLCM(globalScale, sc)
	}
	if globalScale.BitLen() > 40 {
		return rfPolyCert{}, false
	}

	var sumE, sumP string
	for gi, gc := range certs {
		mult := new(big.Int).Quo(globalScale, gc.scale)
		scaledCleared := make([]intSOSTerm, len(gc.cleared))
		for j, ct := range gc.cleared {
			scaledCleared[j] = intSOSTerm{weight: new(big.Int).Mul(ct.weight, mult), poly: ct.poly}
		}
		sosE, sosP := env.buildSOSSumTerms(scaledCleared, nil)
		// Multiply by P-monomial.
		mE, mP := "", ""
		for pi, ex := range gc.pExps {
			v := nonnegVars[pi]
			vPr := env.nonnegVars[v]
			for j := 0; j < ex; j++ {
				if mE == "" {
					mE, mP = v, vPr
				} else {
					mE = fmt.Sprintf("(%s * %s)", mE, v)
					mP = fmt.Sprintf("(Rat.mul_nonneg %s %s)", mP, vPr)
				}
			}
		}
		tE, tP := sosE, sosP
		if mE != "" {
			tE = fmt.Sprintf("(%s * %s)", mE, sosE)
			tP = fmt.Sprintf("(Rat.mul_nonneg %s %s)", mP, sosP)
		}
		if gi == 0 {
			sumE, sumP = tE, tP
		} else {
			sumE = fmt.Sprintf("(%s + %s)", sumE, tE)
			sumP = fmt.Sprintf("(Rat.add_nonneg %s %s)", sumP, tP)
		}
	}
	totScale := new(big.Rat).Mul(outerScale, new(big.Rat).SetInt(globalScale))
	return wrapScaledNonnegCert(targetExpr, totScale, sumE, sumP, false, env), true
}

// ============================================================================
// Tiers 5, 6, 7: Symmetric (`S_2..S_5`), Cyclic (`C_3`, `C_4`), and Asymmetric
// Gap-Cones directly over `Rat`
// ============================================================================

// rfEmitGapBranchBody emits the tactic body proving `(0 : Rat) ≤ diff(gapMap)`
// (or `<` when strict) inside a clean `∀ _g0 _u0 ... : Rat, (0 : Rat) ≤/< _g0 → ...` lemma.
func rfEmitGapBranchBody(gapPoly *ratPoly, diffAtGapExpr string, gapVars []string, strict bool) (string, bool) {
	if !rfPolyAllCoeffsNonneg(gapPoly) {
		if !strict {
			return rfTryPolyaLinearMultBranch(gapPoly, diffAtGapExpr, gapVars)
		}
		return "", false
	}
	// Clear scalar denominators (gapPoly already has integer coeffs because redP does).
	gpInt, _ := rfPolyContentClear(gapPoly)
	nnNames := make([]string, len(gapVars))
	for i := range gapVars {
		nnNames[i] = fmt.Sprintf("_hn%d", i)
	}
	var sb strings.Builder
	if !strict {
		hExpr, hProof := rfBuildHornerNonneg(gpInt, gapVars, nnNames)
		fmt.Fprintf(&sb, "  intro %s\n", strings.Join(gapVars, " "))
		fmt.Fprintf(&sb, "  have _hid : %s = %s := by grind only\n", diffAtGapExpr, hExpr)
		fmt.Fprintf(&sb, "  intro %s\n", strings.Join(nnNames, " "))
		sb.WriteString("  dsimp only [_P]\n")
		sb.WriteString("  exact _hid.symm ▸ " + hProof)
		return sb.String(), true
	}

	// Strict case: gapVars[0] has `0 < _g0`, all other gapVars have `0 ≤ _ui`.
	// Require at least one monomial depending ONLY on gapVars[0] (including constant > 0).
	nv := len(gapVars)
	var strictKey string
	for _, k := range sortedMonoKeys(gpInt) {
		e := parseMonoKey(k, nv)
		onlyFirst := true
		for i := 1; i < nv; i++ {
			if e[i] > 0 {
				onlyFirst = false
				break
			}
		}
		if onlyFirst && gpInt.terms[k].Sign() > 0 {
			strictKey = k
			break
		}
	}
	if strictKey == "" {
		return "", false
	}
	strictC := gpInt.terms[strictKey]
	strictE := parseMonoKey(strictKey, nv)
	remPoly := gpInt.clone()
	delete(remPoly.terms, strictKey)

	// Build strict term proof: c * _g0^k > 0.
	cStr := fmt.Sprintf("(%s : Rat)", strictC.Num().String())
	stE := cStr
	stP := fmt.Sprintf("(by decide : (0 : Rat) < %s)", cStr)
	for j := 0; j < strictE[0]; j++ {
		stE = fmt.Sprintf("(%s * %s)", stE, gapVars[0])
		stP = fmt.Sprintf("(Rat.mul_pos %s %s)", stP, nnNames[0])
	}

	fmt.Fprintf(&sb, "  intro %s\n", strings.Join(gapVars, " "))
	if rfPolyIsZero(remPoly) {
		fmt.Fprintf(&sb, "  have _hid : %s = %s := by grind only\n", diffAtGapExpr, stE)
		fmt.Fprintf(&sb, "  intro %s\n", strings.Join(nnNames, " "))
		sb.WriteString("  dsimp only [_P]\n")
		sb.WriteString("  exact _hid.symm ▸ " + stP)
		return sb.String(), true
	}
	nnForRem := make([]string, len(gapVars))
	nnForRem[0] = fmt.Sprintf("(Rat.le_of_lt %s)", nnNames[0])
	for i := 1; i < len(gapVars); i++ {
		nnForRem[i] = nnNames[i]
	}
	remE, remP := rfBuildHornerNonneg(remPoly, gapVars, nnForRem)
	fullE := fmt.Sprintf("(%s + %s)", stE, remE)
	fmt.Fprintf(&sb, "  have _hid : %s = %s := by grind only\n", diffAtGapExpr, fullE)
	fmt.Fprintf(&sb, "  intro %s\n", strings.Join(nnNames, " "))
	sb.WriteString("  dsimp only [_P]\n")
	sb.WriteString("  have _haddp : ∀ _a _b : Rat, (0 : Rat) < _a → (0 : Rat) ≤ _b → (0 : Rat) < _a + _b := by intro _a _b _ha _hb; grind\n")
	fmt.Fprintf(&sb, "  exact _hid.symm ▸ _haddp _ _ %s %s", stP, remP)
	return sb.String(), true
}

// rfTryPolyaLinearMultBranch tries multiplying a gap-cone polynomial that has
// negative coefficients by a simple nonnegative linear sum M = ∑_{i ∈ S} g_i
// such that (1) M * gapPoly has all nonnegative coefficients, and (2) setting
// all g_i = 0 (i ∈ S) leaves gapPoly identically zero or all-nonnegative.
// This is a general Pólya Positivstellensatz certificate on the orthant.
func rfTryPolyaLinearMultBranch(gapPoly *ratPoly, diffAtGapExpr string, gapVars []string) (string, bool) {
	nv := len(gapVars)
	if nv < 2 || nv > 5 {
		return "", false
	}
	// Build candidate variable-index subsets S ordered by size 1, 2, 3, nv
	// (preferring subsets that exclude index 0 = anchor variable first).
	var subsets [][]int
	genSubsets := func(pool []int, sz int) {
		cur := make([]int, sz)
		var rec func(start, depth int)
		rec = func(start, depth int) {
			if depth == sz {
				cp := make([]int, sz)
				copy(cp, cur)
				subsets = append(subsets, cp)
				return
			}
			for i := start; i <= len(pool)-(sz-depth); i++ {
				cur[depth] = pool[i]
				rec(i+1, depth+1)
			}
		}
		rec(0, 0)
	}
	tail := make([]int, 0, nv-1)
	allIdx := make([]int, 0, nv)
	for i := 0; i < nv; i++ {
		allIdx = append(allIdx, i)
		if i > 0 {
			tail = append(tail, i)
		}
	}
	for sz := 1; sz <= 3 && sz <= len(tail); sz++ {
		genSubsets(tail, sz)
	}
	if len(allIdx) <= 4 {
		genSubsets(allIdx, len(allIdx))
	}

	gpInt, _ := rfPolyContentClear(gapPoly)
	for _, S := range subsets {
		mPoly := newRatPoly(gpInt.vars)
		for _, idx := range S {
			mPoly = mPoly.add(rfPolyVar(gpInt.vars, idx))
		}
		lifted := mPoly.mul(gpInt)
		if !rfPolyAllCoeffsNonneg(lifted) {
			continue
		}
		// Compute face restriction gapPoly|_{g_i = 0 for i in S}.
		inS := make(map[int]bool, len(S))
		for _, idx := range S {
			inS[idx] = true
		}
		subs := make([]*ratPoly, nv)
		for i := 0; i < nv; i++ {
			if inS[i] {
				subs[i] = newRatPoly(gpInt.vars)
			} else {
				subs[i] = rfPolyVar(gpInt.vars, i)
			}
		}
		face := substituteRatPoly(gpInt, gpInt.vars, subs)
		faceZero := rfPolyIsZero(face)
		if !faceZero && !rfPolyAllCoeffsNonneg(face) {
			continue
		}

		// Build Lean proof body for this Pólya certificate.
		nnNames := make([]string, nv)
		for i := 0; i < nv; i++ {
			nnNames[i] = fmt.Sprintf("_hn%d", i)
		}
		mExpr := gapVars[S[0]]
		for _, idx := range S[1:] {
			mExpr = fmt.Sprintf("(%s + %s)", mExpr, gapVars[idx])
		}
		liftE, liftP := rfBuildHornerNonneg(lifted, gapVars, nnNames)

		var sb strings.Builder
		fmt.Fprintf(&sb, "  intro %s\n", strings.Join(gapVars, " "))
		fmt.Fprintf(&sb, "  intro %s\n", strings.Join(nnNames, " "))
		sb.WriteString("  dsimp only [_P]\n")
		fmt.Fprintf(&sb, "  by_cases _hm0 : %s = (0 : Rat)\n", mExpr)
		sb.WriteString("  · ")
		var rwNames []string
		for k, idx := range S {
			hzName := fmt.Sprintf("_hz%d", k)
			rwNames = append(rwNames, hzName)
			if k > 0 {
				sb.WriteString("    ")
			}
			fmt.Fprintf(&sb, "have %s : %s = (0 : Rat) := by grind\n", hzName, gapVars[idx])
		}
		if faceZero {
			fmt.Fprintf(&sb, "    have _hface : %s = (0 : Rat) := by rw [%s]; grind only\n", diffAtGapExpr, strings.Join(rwNames, ", "))
			sb.WriteString("    exact _hface.symm ▸ Rat.le_refl\n")
		} else {
			faceE, faceP := rfBuildHornerNonneg(face, gapVars, nnNames)
			fmt.Fprintf(&sb, "    have _hface : %s = %s := by rw [%s]; grind only\n", diffAtGapExpr, faceE, strings.Join(rwNames, ", "))
			fmt.Fprintf(&sb, "    exact _hface.symm ▸ %s\n", faceP)
		}
		fmt.Fprintf(&sb, "  · have _hm_pos : (0 : Rat) < %s := by grind\n", mExpr)
		fmt.Fprintf(&sb, "    have _hlift : %s * (%s) = %s := by grind only\n", mExpr, diffAtGapExpr, liftE)
		fmt.Fprintf(&sb, "    have _hlift_nn : (0 : Rat) ≤ %s * (%s) := _hlift.symm ▸ %s\n", mExpr, diffAtGapExpr, liftP)
		sb.WriteString("    have _hpm : ∀ _a _b : Rat, (0 : Rat) < _a → (0 : Rat) ≤ _a * _b → (0 : Rat) ≤ _b := by\n")
		sb.WriteString("      intro _a _b _ha _hab\n")
		sb.WriteString("      have _hinv : (0 : Rat) ≤ _a⁻¹ := Rat.le_of_lt (Rat.inv_pos.mpr _ha)\n")
		sb.WriteString("      have _hm := Rat.mul_nonneg _hinv _hab\n")
		sb.WriteString("      have _hc : _a⁻¹ * (_a * _b) = _b := by\n")
		sb.WriteString("        rw [← Rat.mul_assoc, Rat.inv_mul_cancel _a (Rat.ne_of_gt _ha), Rat.one_mul]\n")
		sb.WriteString("      exact _hc ▸ _hm\n")
		fmt.Fprintf(&sb, "    exact _hpm _ _ _hm_pos _hlift_nn")
		return sb.String(), true
	}
	return "", false
}

func rfEmitRatPermLemma(lemmaName, predName string, redP *ratPoly, activeVars, pVars, permVars []string) string {
	varMap := make(map[string]string, len(activeVars))
	permMap := make(map[string]string, len(activeVars))
	for i, v := range activeVars {
		varMap[v] = pVars[i]
		permMap[v] = permVars[i]
	}
	diffV := rfFormatRatPoly(redP, varMap)
	diffP := rfFormatRatPoly(redP, permMap)
	var sb strings.Builder
	fmt.Fprintf(&sb, "  have %s : ∀ %s : Rat, %s %s → %s %s := by\n",
		lemmaName, strings.Join(pVars, " "), predName, strings.Join(permVars, " "), predName, strings.Join(pVars, " "))
	fmt.Fprintf(&sb, "    intro %s\n", strings.Join(pVars, " "))
	fmt.Fprintf(&sb, "    have _heq : %s = %s := by grind only\n", diffV, diffP)
	fmt.Fprintf(&sb, "    intro _hs\n")
	fmt.Fprintf(&sb, "    dsimp only [%s] at _hs ⊢\n", predName)
	sb.WriteString("    exact _heq.symm ▸ _hs\n")
	return sb.String()
}

func rfWrapGapTopLemma(redP *ratPoly, activeVars []string, targetExpr string, outerScale *big.Rat, strict bool, lemmaBody string, env *rfHypEnv) rfPolyCert {
	hPoly := freshLocalName("_hpoly", env.used)
	pVars := make([]string, len(activeVars))
	varMap := make(map[string]string, len(activeVars))
	for i, v := range activeVars {
		pVars[i] = fmt.Sprintf("_x%d", i)
		varMap[v] = pVars[i]
	}
	diffP := rfFormatRatPoly(redP, varMap)
	op := "≤"
	if strict {
		op = "<"
	}
	var hypBinds []string
	for _, pv := range pVars {
		hypBinds = append(hypBinds, fmt.Sprintf("(0 : Rat) %s %s", op, pv))
	}
	top := fmt.Sprintf("have %s : ∀ %s : Rat, %s → (0 : Rat) %s %s := by\n%s\n",
		hPoly, strings.Join(pVars, " "), strings.Join(hypBinds, " → "), op, diffP, lemmaBody)

	// Apply _hpoly to activeVars with their sign proofs!
	signArgs := make([]string, len(activeVars))
	for i, v := range activeVars {
		if strict {
			signArgs[i] = env.posVars[v]
		} else {
			signArgs[i] = env.nonnegVars[v]
		}
	}
	rhsExpr := rfFormatRatPoly(redP, nil)
	rhsProof := fmt.Sprintf("(%s %s %s)", hPoly, strings.Join(activeVars, " "), strings.Join(signArgs, " "))
	cert := wrapScaledNonnegCert(targetExpr, outerScale, rhsExpr, rhsProof, strict, env)
	cert.topLemmas = append([]string{top}, cert.topLemmas...)
	return cert
}

func synthRatSymmetricGapCone(redP *ratPoly, activeVars []string, targetExpr string, outerScale *big.Rat, strict bool, env *rfHypEnv) (rfPolyCert, bool) {
	k := len(activeVars)
	op := "≤"
	if strict {
		op = "<"
	}
	pVars := make([]string, k)
	pMap := make(map[string]string, k)
	for i, v := range activeVars {
		pVars[i] = fmt.Sprintf("_x%d", i)
		pMap[v] = pVars[i]
	}
	diffP := rfFormatRatPoly(redP, pMap)

	gapNamesAll := []string{"_g0", "_u0", "_v0", "_w0", "_z0"}
	gapVars := gapNamesAll[:k]
	gapPolys := make([]*ratPoly, k)
	for i := 0; i < k; i++ {
		gapPolys[i] = rfPolyVar(gapVars, i)
	}
	// Substitute activeVars[0] = g + u + ..., ..., activeVars[k-1] = g.
	subs := make([]*ratPoly, k)
	gapExprs := make([]string, k)
	accP := gapPolys[0]
	accS := gapVars[0]
	subs[k-1] = accP
	gapExprs[k-1] = accS
	for i := 1; i < k; i++ {
		accP = accP.add(gapPolys[i])
		accS = fmt.Sprintf("(%s + %s)", accS, gapVars[i])
		subs[k-1-i] = accP
		gapExprs[k-1-i] = accS
	}
	gapDiff := substituteRatPoly(redP, gapVars, subs)
	gapMap := make(map[string]string, k)
	for i, v := range activeVars {
		gapMap[v] = gapExprs[i]
	}
	branchBody, okB := rfEmitGapBranchBody(gapDiff, rfFormatRatPoly(redP, gapMap), gapVars, strict)
	if !okB {
		return rfPolyCert{}, false
	}

	var sb strings.Builder
	arrowTys := strings.Repeat("Rat → ", k) + "Prop"
	fmt.Fprintf(&sb, "  let _P : %s := fun %s => (0 : Rat) %s %s\n", arrowTys, strings.Join(pVars, " "), op, diffP)
	var ordHyps []string
	ordHyps = append(ordHyps, fmt.Sprintf("(0 : Rat) %s %s", op, gapVars[0]))
	for i := 1; i < k; i++ {
		ordHyps = append(ordHyps, fmt.Sprintf("(0 : Rat) ≤ %s", gapVars[i]))
	}
	fmt.Fprintf(&sb, "  have _hord : ∀ %s : Rat, %s → _P %s := by\n",
		strings.Join(gapVars, " "), strings.Join(ordHyps, " → "), strings.Join(gapExprs, " "))
	sb.WriteString(indentBlock(branchBody, "  "))
	sb.WriteByte('\n')

	switch k {
	case 2:
		sb.WriteString(rfEmitRatPermLemma("_hsw01", "_P", redP, activeVars, pVars, []string{"_x1", "_x0"}))
		fmt.Fprintf(&sb, "  have _hsort : ∀ _a _b : Rat, (0 : Rat) %s _b → _b ≤ _a → _P _a _b := by\n", op)
		sb.WriteString("    intro _a _b _hb0 _hba\n")
		sb.WriteString("    have _h1 : _a = (_b + (_a - _b)) := by grind only\n")
		sb.WriteString("    have _hu : (0 : Rat) ≤ _a - _b := by grind\n")
		sb.WriteString("    have _hm := _hord _b (_a - _b) _hb0 _hu\n")
		sb.WriteString("    rw [← _h1] at _hm; exact _hm\n")
		sb.WriteString("  intro _a _b _ha0 _hb0\n")
		sb.WriteString("  rcases @Rat.le_total _b _a with _hba | _hab\n")
		sb.WriteString("  · exact _hsort _a _b _hb0 _hba\n")
		sb.WriteString("  · exact _hsw01 _a _b (_hsort _b _a _ha0 _hab)")

	case 3:
		sb.WriteString(rfEmitRatPermLemma("_hsw01", "_P", redP, activeVars, pVars, []string{"_x1", "_x0", "_x2"}))
		sb.WriteString(rfEmitRatPermLemma("_hrot3", "_P", redP, activeVars, pVars, []string{"_x1", "_x2", "_x0"}))
		sb.WriteString("  have _hsw12 : ∀ _x0 _x1 _x2 : Rat, _P _x0 _x2 _x1 → _P _x0 _x1 _x2 :=\n")
		sb.WriteString("    fun _x0 _x1 _x2 _hs => _hsw01 _x0 _x1 _x2 (_hrot3 _x1 _x0 _x2 _hs)\n")
		fmt.Fprintf(&sb, "  have _hsort : ∀ _a _b _c : Rat, (0 : Rat) %s _c → _c ≤ _b → _b ≤ _a → _P _a _b _c := by\n", op)
		sb.WriteString("    intro _a _b _c _hc0 _hcb _hba\n")
		sb.WriteString("    have _h1 : _a = ((_c + (_b - _c)) + (_a - _b)) := by grind only\n")
		sb.WriteString("    have _h2 : _b = (_c + (_b - _c)) := by grind only\n")
		sb.WriteString("    have _hu : (0 : Rat) ≤ _b - _c := by grind\n")
		sb.WriteString("    have _hv : (0 : Rat) ≤ _a - _b := by grind\n")
		sb.WriteString("    have _hm := _hord _c (_b - _c) (_a - _b) _hc0 _hu _hv\n")
		sb.WriteString("    rw [← _h1, ← _h2] at _hm; exact _hm\n")
		fmt.Fprintf(&sb, "  have _hins3 : ∀ _a _b _c : Rat, (0 : Rat) %s _a → (0 : Rat) %s _b → (0 : Rat) %s _c → _b ≤ _a → _P _a _b _c := by\n", op, op, op)
		sb.WriteString("    intro _a _b _c _ha0 _hb0 _hc0 _hba\n")
		sb.WriteString("    rcases @Rat.le_total _c _b with _hcb | _hbc\n")
		sb.WriteString("    · exact _hsort _a _b _c _hc0 _hcb _hba\n")
		sb.WriteString("    · rcases @Rat.le_total _c _a with _hca | _hac\n")
		sb.WriteString("      · exact _hsw12 _a _b _c (_hsort _a _c _b _hb0 _hbc _hca)\n")
		sb.WriteString("      · exact _hsw12 _a _b _c (_hsw01 _a _c _b (_hsort _c _a _b _hb0 _hba _hac))\n")
		sb.WriteString("  intro _a _b _c _ha0 _hb0 _hc0\n")
		sb.WriteString("  rcases @Rat.le_total _b _a with _hba | _hab\n")
		sb.WriteString("  · exact _hins3 _a _b _c _ha0 _hb0 _hc0 _hba\n")
		sb.WriteString("  · exact _hsw01 _a _b _c (_hins3 _b _a _c _hb0 _ha0 _hc0 _hab)")

	case 4:
		sb.WriteString(rfEmitRatPermLemma("_hsw01", "_P", redP, activeVars, pVars, []string{"_x1", "_x0", "_x2", "_x3"}))
		sb.WriteString(rfEmitRatPermLemma("_hrot4", "_P", redP, activeVars, pVars, []string{"_x1", "_x2", "_x3", "_x0"}))
		sb.WriteString("  have _hsw12 : ∀ _x0 _x1 _x2 _x3 : Rat, _P _x0 _x2 _x1 _x3 → _P _x0 _x1 _x2 _x3 :=\n")
		sb.WriteString("    fun _x0 _x1 _x2 _x3 _hs => _hrot4 _x0 _x1 _x2 _x3 (_hsw01 _x1 _x2 _x3 _x0 (_hrot4 _x2 _x1 _x3 _x0 (_hrot4 _x1 _x3 _x0 _x2 (_hrot4 _x3 _x0 _x2 _x1 _hs))))\n")
		sb.WriteString("  have _hsw23 : ∀ _x0 _x1 _x2 _x3 : Rat, _P _x0 _x1 _x3 _x2 → _P _x0 _x1 _x2 _x3 :=\n")
		sb.WriteString("    fun _x0 _x1 _x2 _x3 _hs => _hrot4 _x0 _x1 _x2 _x3 (_hrot4 _x1 _x2 _x3 _x0 (_hsw01 _x2 _x3 _x0 _x1 (_hrot4 _x3 _x2 _x0 _x1 (_hrot4 _x2 _x0 _x1 _x3 _hs))))\n")
		fmt.Fprintf(&sb, "  have _hsort : ∀ _a _b _c _d : Rat, (0 : Rat) %s _d → _d ≤ _c → _c ≤ _b → _b ≤ _a → _P _a _b _c _d := by\n", op)
		sb.WriteString("    intro _a _b _c _d _hd0 _hdc _hcb _hba\n")
		sb.WriteString("    have _h1 : _a = (((_d + (_c - _d)) + (_b - _c)) + (_a - _b)) := by grind only\n")
		sb.WriteString("    have _h2 : _b = ((_d + (_c - _d)) + (_b - _c)) := by grind only\n")
		sb.WriteString("    have _h3 : _c = (_d + (_c - _d)) := by grind only\n")
		sb.WriteString("    have _hu : (0 : Rat) ≤ _c - _d := by grind\n")
		sb.WriteString("    have _hv : (0 : Rat) ≤ _b - _c := by grind\n")
		sb.WriteString("    have _hw : (0 : Rat) ≤ _a - _b := by grind\n")
		sb.WriteString("    have _hm := _hord _d (_c - _d) (_b - _c) (_a - _b) _hd0 _hu _hv _hw\n")
		sb.WriteString("    rw [← _h1, ← _h2, ← _h3] at _hm; exact _hm\n")
		fmt.Fprintf(&sb, "  have _hins4 : ∀ _a _b _c _d : Rat, (0 : Rat) %s _a → (0 : Rat) %s _b → (0 : Rat) %s _c → (0 : Rat) %s _d → _c ≤ _b → _b ≤ _a → _P _a _b _c _d := by\n", op, op, op, op)
		sb.WriteString("    intro _a _b _c _d _ha0 _hb0 _hc0 _hd0 _hcb _hba\n")
		sb.WriteString("    rcases @Rat.le_total _d _c with _hdc | _hcd\n")
		sb.WriteString("    · exact _hsort _a _b _c _d _hd0 _hdc _hcb _hba\n")
		sb.WriteString("    · rcases @Rat.le_total _d _b with _hdb | _hbd\n")
		sb.WriteString("      · exact _hsw23 _a _b _c _d (_hsort _a _b _d _c _hc0 _hcd _hdb _hba)\n")
		sb.WriteString("      · rcases @Rat.le_total _d _a with _hda | _had\n")
		sb.WriteString("        · exact _hsw23 _a _b _c _d (_hsw12 _a _b _d _c (_hsort _a _d _b _c _hc0 _hcb _hbd _hda))\n")
		sb.WriteString("        · exact _hsw23 _a _b _c _d (_hsw12 _a _b _d _c (_hsw01 _a _d _b _c (_hsort _d _a _b _c _hc0 _hcb _hba _had)))\n")
		fmt.Fprintf(&sb, "  have _hins3 : ∀ _a _b _c _d : Rat, (0 : Rat) %s _a → (0 : Rat) %s _b → (0 : Rat) %s _c → (0 : Rat) %s _d → _b ≤ _a → _P _a _b _c _d := by\n", op, op, op, op)
		sb.WriteString("    intro _a _b _c _d _ha0 _hb0 _hc0 _hd0 _hba\n")
		sb.WriteString("    rcases @Rat.le_total _c _b with _hcb | _hbc\n")
		sb.WriteString("    · exact _hins4 _a _b _c _d _ha0 _hb0 _hc0 _hd0 _hcb _hba\n")
		sb.WriteString("    · rcases @Rat.le_total _c _a with _hca | _hac\n")
		sb.WriteString("      · exact _hsw12 _a _b _c _d (_hins4 _a _c _b _d _ha0 _hc0 _hb0 _hd0 _hbc _hca)\n")
		sb.WriteString("      · exact _hsw12 _a _b _c _d (_hsw01 _a _c _b _d (_hins4 _c _a _b _d _hc0 _ha0 _hb0 _hd0 _hba _hac))\n")
		sb.WriteString("  intro _a _b _c _d _ha0 _hb0 _hc0 _hd0\n")
		sb.WriteString("  rcases @Rat.le_total _b _a with _hba | _hab\n")
		sb.WriteString("  · exact _hins3 _a _b _c _d _ha0 _hb0 _hc0 _hd0 _hba\n")
		sb.WriteString("  · exact _hsw01 _a _b _c _d (_hins3 _b _a _c _d _hb0 _ha0 _hc0 _hd0 _hab)")

	case 5:
		sb.WriteString(rfEmitRatPermLemma("_hsw01", "_P", redP, activeVars, pVars, []string{"_x1", "_x0", "_x2", "_x3", "_x4"}))
		sb.WriteString(rfEmitRatPermLemma("_hrot5", "_P", redP, activeVars, pVars, []string{"_x1", "_x2", "_x3", "_x4", "_x0"}))
		sb.WriteString("  have _hsw12 : ∀ _x0 _x1 _x2 _x3 _x4 : Rat, _P _x0 _x2 _x1 _x3 _x4 → _P _x0 _x1 _x2 _x3 _x4 :=\n")
		sb.WriteString("    fun _x0 _x1 _x2 _x3 _x4 _hs => _hrot5 _x0 _x1 _x2 _x3 _x4 (_hsw01 _x1 _x2 _x3 _x4 _x0 (_hrot5 _x2 _x1 _x3 _x4 _x0 (_hrot5 _x1 _x3 _x4 _x0 _x2 (_hrot5 _x3 _x4 _x0 _x2 _x1 (_hrot5 _x4 _x0 _x2 _x1 _x3 _hs)))))\n")
		sb.WriteString("  have _hsw23 : ∀ _x0 _x1 _x2 _x3 _x4 : Rat, _P _x0 _x1 _x3 _x2 _x4 → _P _x0 _x1 _x2 _x3 _x4 :=\n")
		sb.WriteString("    fun _x0 _x1 _x2 _x3 _x4 _hs => _hrot5 _x0 _x1 _x2 _x3 _x4 (_hrot5 _x1 _x2 _x3 _x4 _x0 (_hsw01 _x2 _x3 _x4 _x0 _x1 (_hrot5 _x3 _x2 _x4 _x0 _x1 (_hrot5 _x2 _x4 _x0 _x1 _x3 (_hrot5 _x4 _x0 _x1 _x3 _x2 _hs)))))\n")
		sb.WriteString("  have _hsw34 : ∀ _x0 _x1 _x2 _x3 _x4 : Rat, _P _x0 _x1 _x2 _x4 _x3 → _P _x0 _x1 _x2 _x3 _x4 :=\n")
		sb.WriteString("    fun _x0 _x1 _x2 _x3 _x4 _hs => _hrot5 _x0 _x1 _x2 _x3 _x4 (_hrot5 _x1 _x2 _x3 _x4 _x0 (_hrot5 _x2 _x3 _x4 _x0 _x1 (_hsw01 _x3 _x4 _x0 _x1 _x2 (_hrot5 _x4 _x3 _x0 _x1 _x2 (_hrot5 _x3 _x0 _x1 _x2 _x4 _hs)))))\n")
		fmt.Fprintf(&sb, "  have _hsort : ∀ _a _b _c _d _e : Rat, (0 : Rat) %s _e → _e ≤ _d → _d ≤ _c → _c ≤ _b → _b ≤ _a → _P _a _b _c _d _e := by\n", op)
		sb.WriteString("    intro _a _b _c _d _e _he0 _hed _hdc _hcb _hba\n")
		sb.WriteString("    have _h1 : _a = ((((_e + (_d - _e)) + (_c - _d)) + (_b - _c)) + (_a - _b)) := by grind only\n")
		sb.WriteString("    have _h2 : _b = (((_e + (_d - _e)) + (_c - _d)) + (_b - _c)) := by grind only\n")
		sb.WriteString("    have _h3 : _c = ((_e + (_d - _e)) + (_c - _d)) := by grind only\n")
		sb.WriteString("    have _h4 : _d = (_e + (_d - _e)) := by grind only\n")
		sb.WriteString("    have _hu : (0 : Rat) ≤ _d - _e := by grind\n")
		sb.WriteString("    have _hv : (0 : Rat) ≤ _c - _d := by grind\n")
		sb.WriteString("    have _hw : (0 : Rat) ≤ _b - _c := by grind\n")
		sb.WriteString("    have _hz : (0 : Rat) ≤ _a - _b := by grind\n")
		sb.WriteString("    have _hm := _hord _e (_d - _e) (_c - _d) (_b - _c) (_a - _b) _he0 _hu _hv _hw _hz\n")
		sb.WriteString("    rw [← _h1, ← _h2, ← _h3, ← _h4] at _hm; exact _hm\n")
		fmt.Fprintf(&sb, "  have _hins5 : ∀ _a _b _c _d _e : Rat, (0 : Rat) %s _a → (0 : Rat) %s _b → (0 : Rat) %s _c → (0 : Rat) %s _d → (0 : Rat) %s _e → _d ≤ _c → _c ≤ _b → _b ≤ _a → _P _a _b _c _d _e := by\n", op, op, op, op, op)
		sb.WriteString("    intro _a _b _c _d _e _ha0 _hb0 _hc0 _hd0 _he0 _hdc _hcb _hba\n")
		sb.WriteString("    rcases @Rat.le_total _e _d with _hed | _hde\n")
		sb.WriteString("    · exact _hsort _a _b _c _d _e _he0 _hed _hdc _hcb _hba\n")
		sb.WriteString("    · rcases @Rat.le_total _e _c with _hec | _hce\n")
		sb.WriteString("      · exact _hsw34 _a _b _c _d _e (_hsort _a _b _c _e _d _hd0 _hde _hec _hcb _hba)\n")
		sb.WriteString("      · rcases @Rat.le_total _e _b with _heb | _hbe\n")
		sb.WriteString("        · exact _hsw34 _a _b _c _d _e (_hsw23 _a _b _c _e _d (_hsort _a _b _e _c _d _hd0 _hdc _hce _heb _hba))\n")
		sb.WriteString("        · rcases @Rat.le_total _e _a with _hea | _hae\n")
		sb.WriteString("          · exact _hsw34 _a _b _c _d _e (_hsw23 _a _b _c _e _d (_hsw12 _a _b _e _c _d (_hsort _a _e _b _c _d _hd0 _hdc _hcb _hbe _hea)))\n")
		sb.WriteString("          · exact _hsw34 _a _b _c _d _e (_hsw23 _a _b _c _e _d (_hsw12 _a _b _e _c _d (_hsw01 _a _e _b _c _d (_hsort _e _a _b _c _d _hd0 _hdc _hcb _hba _hae))))\n")
		fmt.Fprintf(&sb, "  have _hins4 : ∀ _a _b _c _d _e : Rat, (0 : Rat) %s _a → (0 : Rat) %s _b → (0 : Rat) %s _c → (0 : Rat) %s _d → (0 : Rat) %s _e → _c ≤ _b → _b ≤ _a → _P _a _b _c _d _e := by\n", op, op, op, op, op)
		sb.WriteString("    intro _a _b _c _d _e _ha0 _hb0 _hc0 _hd0 _he0 _hcb _hba\n")
		sb.WriteString("    rcases @Rat.le_total _d _c with _hdc | _hcd\n")
		sb.WriteString("    · exact _hins5 _a _b _c _d _e _ha0 _hb0 _hc0 _hd0 _he0 _hdc _hcb _hba\n")
		sb.WriteString("    · rcases @Rat.le_total _d _b with _hdb | _hbd\n")
		sb.WriteString("      · exact _hsw23 _a _b _c _d _e (_hins5 _a _b _d _c _e _ha0 _hb0 _hd0 _hc0 _he0 _hcd _hdb _hba)\n")
		sb.WriteString("      · rcases @Rat.le_total _d _a with _hda | _had\n")
		sb.WriteString("        · exact _hsw23 _a _b _c _d _e (_hsw12 _a _b _d _c _e (_hins5 _a _d _b _c _e _ha0 _hd0 _hb0 _hc0 _he0 _hcb _hbd _hda))\n")
		sb.WriteString("        · exact _hsw23 _a _b _c _d _e (_hsw12 _a _b _d _c _e (_hsw01 _a _d _b _c _e (_hins5 _d _a _b _c _e _hd0 _ha0 _hb0 _hc0 _he0 _hcb _hba _had)))\n")
		fmt.Fprintf(&sb, "  have _hins3 : ∀ _a _b _c _d _e : Rat, (0 : Rat) %s _a → (0 : Rat) %s _b → (0 : Rat) %s _c → (0 : Rat) %s _d → (0 : Rat) %s _e → _b ≤ _a → _P _a _b _c _d _e := by\n", op, op, op, op, op)
		sb.WriteString("    intro _a _b _c _d _e _ha0 _hb0 _hc0 _hd0 _he0 _hba\n")
		sb.WriteString("    rcases @Rat.le_total _c _b with _hcb | _hbc\n")
		sb.WriteString("    · exact _hins4 _a _b _c _d _e _ha0 _hb0 _hc0 _hd0 _he0 _hcb _hba\n")
		sb.WriteString("    · rcases @Rat.le_total _c _a with _hca | _hac\n")
		sb.WriteString("      · exact _hsw12 _a _b _c _d _e (_hins4 _a _c _b _d _e _ha0 _hc0 _hb0 _hd0 _he0 _hbc _hca)\n")
		sb.WriteString("      · exact _hsw12 _a _b _c _d _e (_hsw01 _a _c _b _d _e (_hins4 _c _a _b _d _e _hc0 _ha0 _hb0 _hd0 _he0 _hba _hac))\n")
		sb.WriteString("  intro _a _b _c _d _e _ha0 _hb0 _hc0 _hd0 _he0\n")
		sb.WriteString("  rcases @Rat.le_total _b _a with _hba | _hab\n")
		sb.WriteString("  · exact _hins3 _a _b _c _d _e _ha0 _hb0 _hc0 _hd0 _he0 _hba\n")
		sb.WriteString("  · exact _hsw01 _a _b _c _d _e (_hins3 _b _a _c _d _e _hb0 _ha0 _hc0 _hd0 _he0 _hab)")
	default:
		return rfPolyCert{}, false
	}

	return rfWrapGapTopLemma(redP, activeVars, targetExpr, outerScale, strict, sb.String(), env), true
}

func synthRatCyclic3GapCone(redP *ratPoly, activeVars []string, targetExpr string, outerScale *big.Rat, strict bool, env *rfHypEnv) (rfPolyCert, bool) {
	op := "≤"
	if strict {
		op = "<"
	}
	pVars := []string{"_x0", "_x1", "_x2"}
	pMap := map[string]string{activeVars[0]: "_x0", activeVars[1]: "_x1", activeVars[2]: "_x2"}
	diffP := rfFormatRatPoly(redP, pMap)

	minVars := []string{"_m0", "_u0", "_v0"}
	m0, u0, v0 := rfPolyVar(minVars, 0), rfPolyVar(minVars, 1), rfPolyVar(minVars, 2)
	minDiff := substituteRatPoly(redP, minVars, []*ratPoly{m0.add(u0), m0.add(v0), m0})

	var sb strings.Builder
	fmt.Fprintf(&sb, "  let _P : Rat → Rat → Rat → Prop := fun _x0 _x1 _x2 => (0 : Rat) %s %s\n", op, diffP)

	directBody, directOK := rfEmitGapBranchBody(minDiff, rfFormatRatPoly(redP, map[string]string{
		activeVars[0]: "(_m0 + _u0)", activeVars[1]: "(_m0 + _v0)", activeVars[2]: "_m0",
	}), minVars, strict)

	if directOK {
		fmt.Fprintf(&sb, "  have _hmin : ∀ _m0 _u0 _v0 : Rat, (0 : Rat) %s _m0 → (0 : Rat) ≤ _u0 → (0 : Rat) ≤ _v0 → _P (_m0 + _u0) (_m0 + _v0) _m0 := by\n", op)
		sb.WriteString(indentBlock(directBody, "  "))
		sb.WriteByte('\n')
	} else {
		uvVars := []string{"_m0", "_v0", "_w0"}
		mUV, vUV, wUV := rfPolyVar(uvVars, 0), rfPolyVar(uvVars, 1), rfPolyVar(uvVars, 2)
		gapUV := substituteRatPoly(redP, uvVars, []*ratPoly{mUV.add(vUV).add(wUV), mUV.add(vUV), mUV})
		uvBody, okUV := rfEmitGapBranchBody(gapUV, rfFormatRatPoly(redP, map[string]string{
			activeVars[0]: "(_m0 + (_v0 + _w0))", activeVars[1]: "(_m0 + _v0)", activeVars[2]: "_m0",
		}), uvVars, strict)
		if !okUV {
			return rfPolyCert{}, false
		}

		vuVars := []string{"_m0", "_u0", "_w0"}
		mVU, uVU, wVU := rfPolyVar(vuVars, 0), rfPolyVar(vuVars, 1), rfPolyVar(vuVars, 2)
		gapVU := substituteRatPoly(redP, vuVars, []*ratPoly{mVU.add(uVU), mVU.add(uVU).add(wVU), mVU})
		vuBody, okVU := rfEmitGapBranchBody(gapVU, rfFormatRatPoly(redP, map[string]string{
			activeVars[0]: "(_m0 + _u0)", activeVars[1]: "(_m0 + (_u0 + _w0))", activeVars[2]: "_m0",
		}), vuVars, strict)
		if !okVU {
			return rfPolyCert{}, false
		}

		fmt.Fprintf(&sb, "  have _huv : ∀ _m0 _v0 _w0 : Rat, (0 : Rat) %s _m0 → (0 : Rat) ≤ _v0 → (0 : Rat) ≤ _w0 → _P (_m0 + (_v0 + _w0)) (_m0 + _v0) _m0 := by\n", op)
		sb.WriteString(indentBlock(uvBody, "  "))
		sb.WriteByte('\n')
		fmt.Fprintf(&sb, "  have _hvu : ∀ _m0 _u0 _w0 : Rat, (0 : Rat) %s _m0 → (0 : Rat) ≤ _u0 → (0 : Rat) ≤ _w0 → _P (_m0 + _u0) (_m0 + (_u0 + _w0)) _m0 := by\n", op)
		sb.WriteString(indentBlock(vuBody, "  "))
		sb.WriteByte('\n')
		fmt.Fprintf(&sb, "  have _hmin : ∀ _m0 _u0 _v0 : Rat, (0 : Rat) %s _m0 → (0 : Rat) ≤ _u0 → (0 : Rat) ≤ _v0 → _P (_m0 + _u0) (_m0 + _v0) _m0 := by\n", op)
		sb.WriteString("    intro _m0 _u0 _v0 _hm0 _hu0 _hv0\n")
		sb.WriteString("    rcases @Rat.le_total _v0 _u0 with _h | _h\n")
		sb.WriteString("    · have _heq : _u0 = _v0 + (_u0 - _v0) := by grind only\n")
		sb.WriteString("      have _hw : (0 : Rat) ≤ _u0 - _v0 := by grind\n")
		sb.WriteString("      have _hr := _huv _m0 _v0 (_u0 - _v0) _hm0 _hv0 _hw\n")
		sb.WriteString("      rw [← _heq] at _hr; exact _hr\n")
		sb.WriteString("    · have _heq : _v0 = _u0 + (_v0 - _u0) := by grind only\n")
		sb.WriteString("      have _hw : (0 : Rat) ≤ _v0 - _u0 := by grind\n")
		sb.WriteString("      have _hr := _hvu _m0 _u0 (_v0 - _u0) _hm0 _hu0 _hw\n")
		sb.WriteString("      rw [← _heq] at _hr; exact _hr\n")
	}

	sb.WriteString(rfEmitRatPermLemma("_hrot", "_P", redP, activeVars, pVars, []string{"_x1", "_x2", "_x0"}))
	fmt.Fprintf(&sb, "  have _hanc : ∀ _a _b _c : Rat, (0 : Rat) %s _c → _c ≤ _a → _c ≤ _b → _P _a _b _c := by\n", op)
	sb.WriteString("    intro _a _b _c _hc0 _hca _hcb\n")
	sb.WriteString("    have _h1 : _a = _c + (_a - _c) := by grind only\n")
	sb.WriteString("    have _h2 : _b = _c + (_b - _c) := by grind only\n")
	sb.WriteString("    have _hu : (0 : Rat) ≤ _a - _c := by grind\n")
	sb.WriteString("    have _hv : (0 : Rat) ≤ _b - _c := by grind\n")
	sb.WriteString("    have _hm := _hmin _c (_a - _c) (_b - _c) _hc0 _hu _hv\n")
	sb.WriteString("    rw [← _h1, ← _h2] at _hm; exact _hm\n")
	sb.WriteString("  intro _a _b _c _ha0 _hb0 _hc0\n")
	sb.WriteString("  rcases @Rat.le_total _c _a with _hca | _hac\n")
	sb.WriteString("  · rcases @Rat.le_total _c _b with _hcb | _hbc\n")
	sb.WriteString("    · exact _hanc _a _b _c _hc0 _hca _hcb\n")
	sb.WriteString("    · exact _hrot _a _b _c (_hrot _b _c _a (_hanc _c _a _b _hb0 _hbc (Rat.le_trans _hbc _hca)))\n")
	sb.WriteString("  · rcases @Rat.le_total _a _b with _hab | _hba\n")
	sb.WriteString("    · exact _hrot _a _b _c (_hanc _b _c _a _ha0 _hab _hac)\n")
	sb.WriteString("    · exact _hrot _a _b _c (_hrot _b _c _a (_hanc _c _a _b _hb0 (Rat.le_trans _hba _hac) _hba))")

	return rfWrapGapTopLemma(redP, activeVars, targetExpr, outerScale, strict, sb.String(), env), true
}

func synthRatCyclic4GapCone(cycP *ratPoly, cycVars []string, targetExpr string, outerScale *big.Rat, strict bool, env *rfHypEnv) (rfPolyCert, bool) {
	op := "≤"
	if strict {
		op = "<"
	}
	pVars := []string{"_x0", "_x1", "_x2", "_x3"}
	pMap := map[string]string{cycVars[0]: "_x0", cycVars[1]: "_x1", cycVars[2]: "_x2", cycVars[3]: "_x3"}
	diffP := rfFormatRatPoly(cycP, pMap)

	minVars := []string{"_m0", "_u0", "_v0", "_w0"}
	m0, u0, v0, w0 := rfPolyVar(minVars, 0), rfPolyVar(minVars, 1), rfPolyVar(minVars, 2), rfPolyVar(minVars, 3)
	minDiff := substituteRatPoly(cycP, minVars, []*ratPoly{m0.add(u0), m0.add(v0), m0.add(w0), m0})

	var sb strings.Builder
	fmt.Fprintf(&sb, "  let _P : Rat → Rat → Rat → Rat → Prop := fun _x0 _x1 _x2 _x3 => (0 : Rat) %s %s\n", op, diffP)

	directBody, directOK := rfEmitGapBranchBody(minDiff, rfFormatRatPoly(cycP, map[string]string{
		cycVars[0]: "(_m0 + _u0)", cycVars[1]: "(_m0 + _v0)", cycVars[2]: "(_m0 + _w0)", cycVars[3]: "_m0",
	}), minVars, strict)

	if directOK {
		fmt.Fprintf(&sb, "  have _hmin : ∀ _m0 _u0 _v0 _w0 : Rat, (0 : Rat) %s _m0 → (0 : Rat) ≤ _u0 → (0 : Rat) ≤ _v0 → (0 : Rat) ≤ _w0 → _P (_m0 + _u0) (_m0 + _v0) (_m0 + _w0) _m0 := by\n", op)
		sb.WriteString(indentBlock(directBody, "  "))
		sb.WriteByte('\n')
	} else {
		// 6 total orderings of (u, v, w): each mapped to (p, p+q, p+q+r) with p, q, r >= 0.
		bVars := []string{"_m0", "_p0", "_q0", "_r0"}
		mB, pB, qB, rB := rfPolyVar(bVars, 0), rfPolyVar(bVars, 1), rfPolyVar(bVars, 2), rfPolyVar(bVars, 3)
		s0 := mB.add(pB)
		s1 := s0.add(qB)
		s2 := s1.add(rB)
		slotPolys := []*ratPoly{s0, s1, s2}
		slotExprs := []string{"(_m0 + _p0)", "(_m0 + (_p0 + _q0))", "(_m0 + ((_p0 + _q0) + _r0))"}
		// 6 permutations: perms[idx] = [slot_for_u, slot_for_v, slot_for_w]
		perms := [6][3]int{
			{0, 1, 2}, // u <= v <= w
			{0, 2, 1}, // u <= w <= v
			{1, 0, 2}, // v <= u <= w
			{2, 0, 1}, // v <= w <= u
			{1, 2, 0}, // w <= u <= v
			{2, 1, 0}, // w <= v <= u
		}
		bNames := [6]string{"_hb0", "_hb1", "_hb2", "_hb3", "_hb4", "_hb5"}
		for bi, perm := range perms {
			subs := []*ratPoly{slotPolys[perm[0]], slotPolys[perm[1]], slotPolys[perm[2]], mB}
			gapP := substituteRatPoly(cycP, bVars, subs)
			gMap := map[string]string{
				cycVars[0]: slotExprs[perm[0]],
				cycVars[1]: slotExprs[perm[1]],
				cycVars[2]: slotExprs[perm[2]],
				cycVars[3]: "_m0",
			}
			body, okB := rfEmitGapBranchBody(gapP, rfFormatRatPoly(cycP, gMap), bVars, strict)
			if !okB {
				return rfPolyCert{}, false
			}
			fmt.Fprintf(&sb, "  have %s : ∀ _m0 _p0 _q0 _r0 : Rat, (0 : Rat) %s _m0 → (0 : Rat) ≤ _p0 → (0 : Rat) ≤ _q0 → (0 : Rat) ≤ _r0 → _P %s %s %s _m0 := by\n",
				bNames[bi], op, slotExprs[perm[0]], slotExprs[perm[1]], slotExprs[perm[2]])
			sb.WriteString(indentBlock(body, "  "))
			sb.WriteByte('\n')
		}

		// Helper applying a branch lemma given sorted (x, y, z) with 0 ≤ x ≤ y ≤ z.
		emitBranchCall := func(bName, lo, mid, hi, hLoNN, hLM, hMH string) string {
			var b strings.Builder
			fmt.Fprintf(&b, "have _e1 : %s = (%s + (%s - %s)) := by grind only\n", mid, lo, mid, lo)
			fmt.Fprintf(&b, "have _e2 : %s = ((%s + (%s - %s)) + (%s - %s)) := by grind only\n", hi, lo, mid, lo, hi, mid)
			fmt.Fprintf(&b, "have _hq : (0 : Rat) ≤ %s - %s := by grind\n", mid, lo)
			fmt.Fprintf(&b, "have _hr : (0 : Rat) ≤ %s - %s := by grind\n", hi, mid)
			fmt.Fprintf(&b, "have _res := %s _m0 %s (%s - %s) (%s - %s) _hm0 %s _hq _hr\n", bName, lo, mid, lo, hi, mid, hLoNN)
			fmt.Fprintf(&b, "rw [← _e2, ← _e1] at _res; exact _res")
			_ = hLM
			_ = hMH
			return b.String()
		}

		fmt.Fprintf(&sb, "  have _hmin : ∀ _m0 _u0 _v0 _w0 : Rat, (0 : Rat) %s _m0 → (0 : Rat) ≤ _u0 → (0 : Rat) ≤ _v0 → (0 : Rat) ≤ _w0 → _P (_m0 + _u0) (_m0 + _v0) (_m0 + _w0) _m0 := by\n", op)
		sb.WriteString("    intro _m0 _u0 _v0 _w0 _hm0 _hu0 _hv0 _hw0\n")
		sb.WriteString("    rcases @Rat.le_total _u0 _v0 with _huv | _hvu\n")
		sb.WriteString("    · rcases @Rat.le_total _v0 _w0 with _hvw | _hwv\n")
		sb.WriteString("      · " + strings.ReplaceAll(emitBranchCall("_hb0", "_u0", "_v0", "_w0", "_hu0", "_huv", "_hvw"), "\n", "\n        ") + "\n")
		sb.WriteString("      · rcases @Rat.le_total _u0 _w0 with _huw | _hwu\n")
		sb.WriteString("        · " + strings.ReplaceAll(emitBranchCall("_hb1", "_u0", "_w0", "_v0", "_hu0", "_huw", "_hwv"), "\n", "\n          ") + "\n")
		sb.WriteString("        · " + strings.ReplaceAll(emitBranchCall("_hb4", "_w0", "_u0", "_v0", "_hw0", "_hwu", "_huv"), "\n", "\n          ") + "\n")
		sb.WriteString("    · rcases @Rat.le_total _u0 _w0 with _huw | _hwu\n")
		sb.WriteString("      · " + strings.ReplaceAll(emitBranchCall("_hb2", "_v0", "_u0", "_w0", "_hv0", "_hvu", "_huw"), "\n", "\n        ") + "\n")
		sb.WriteString("      · rcases @Rat.le_total _v0 _w0 with _hvw | _hwv\n")
		sb.WriteString("        · " + strings.ReplaceAll(emitBranchCall("_hb3", "_v0", "_w0", "_u0", "_hv0", "_hvw", "_hwu"), "\n", "\n          ") + "\n")
		sb.WriteString("        · " + strings.ReplaceAll(emitBranchCall("_hb5", "_w0", "_v0", "_u0", "_hw0", "_hwv", "_hvu"), "\n", "\n          ") + "\n")
	}

	sb.WriteString(rfEmitRatPermLemma("_hrot", "_P", cycP, cycVars, pVars, []string{"_x1", "_x2", "_x3", "_x0"}))
	fmt.Fprintf(&sb, "  have _hanc : ∀ _a _b _c _d : Rat, (0 : Rat) %s _d → _d ≤ _a → _d ≤ _b → _d ≤ _c → _P _a _b _c _d := by\n", op)
	sb.WriteString("    intro _a _b _c _d _hd0 _hda _hdb _hdc\n")
	sb.WriteString("    have _h1 : _a = _d + (_a - _d) := by grind only\n")
	sb.WriteString("    have _h2 : _b = _d + (_b - _d) := by grind only\n")
	sb.WriteString("    have _h3 : _c = _d + (_c - _d) := by grind only\n")
	sb.WriteString("    have _hu : (0 : Rat) ≤ _a - _d := by grind\n")
	sb.WriteString("    have _hv : (0 : Rat) ≤ _b - _d := by grind\n")
	sb.WriteString("    have _hw : (0 : Rat) ≤ _c - _d := by grind\n")
	sb.WriteString("    have _hm := _hmin _d (_a - _d) (_b - _d) (_c - _d) _hd0 _hu _hv _hw\n")
	sb.WriteString("    rw [← _h1, ← _h2, ← _h3] at _hm; exact _hm\n")
	sb.WriteString("  intro _a _b _c _d _ha0 _hb0 _hc0 _hd0\n")
	sb.WriteString("  rcases @Rat.le_total _a _b with _hab | _hba\n")
	sb.WriteString("  · rcases @Rat.le_total _c _d with _hcd | _hdc\n")
	sb.WriteString("    · rcases @Rat.le_total _a _c with _hac | _hca\n")
	sb.WriteString("      · exact _hrot _a _b _c _d (_hanc _b _c _d _a _ha0 _hab _hac (Rat.le_trans _hac _hcd))\n")
	sb.WriteString("      · exact _hrot _a _b _c _d (_hrot _b _c _d _a (_hrot _c _d _a _b (_hanc _d _a _b _c _hc0 _hcd _hca (Rat.le_trans _hca _hab))))\n")
	sb.WriteString("    · rcases @Rat.le_total _a _d with _had | _hda\n")
	sb.WriteString("      · exact _hrot _a _b _c _d (_hanc _b _c _d _a _ha0 _hab (Rat.le_trans _had _hdc) _had)\n")
	sb.WriteString("      · exact _hanc _a _b _c _d _hd0 _hda (Rat.le_trans _hda _hab) _hdc\n")
	sb.WriteString("  · rcases @Rat.le_total _c _d with _hcd | _hdc\n")
	sb.WriteString("    · rcases @Rat.le_total _b _c with _hbc | _hcb\n")
	sb.WriteString("      · exact _hrot _a _b _c _d (_hrot _b _c _d _a (_hanc _c _d _a _b _hb0 _hbc (Rat.le_trans _hbc _hcd) _hba))\n")
	sb.WriteString("      · exact _hrot _a _b _c _d (_hrot _b _c _d _a (_hrot _c _d _a _b (_hanc _d _a _b _c _hc0 _hcd (Rat.le_trans _hcb _hba) _hcb)))\n")
	sb.WriteString("    · rcases @Rat.le_total _b _d with _hbd | _hdb\n")
	sb.WriteString("      · exact _hrot _a _b _c _d (_hrot _b _c _d _a (_hanc _c _d _a _b _hb0 (Rat.le_trans _hbd _hdc) _hbd _hba))\n")
	sb.WriteString("      · exact _hanc _a _b _c _d _hd0 (Rat.le_trans _hdb _hba) _hdb _hdc")

	return rfWrapGapTopLemma(cycP, cycVars, targetExpr, outerScale, strict, sb.String(), env), true
}

func synthRatAsymmetric2GapCone(redP *ratPoly, activeVars []string, targetExpr string, outerScale *big.Rat, strict bool, env *rfHypEnv) (rfPolyCert, bool) {
	op := "≤"
	if strict {
		op = "<"
	}
	gapVars := []string{"_g0", "_u0"}
	g0, u0 := rfPolyVar(gapVars, 0), rfPolyVar(gapVars, 1)
	gapAB := substituteRatPoly(redP, gapVars, []*ratPoly{g0.add(u0), g0})
	gapBA := substituteRatPoly(redP, gapVars, []*ratPoly{g0, g0.add(u0)})

	abBody, okAB := rfEmitGapBranchBody(gapAB, rfFormatRatPoly(redP, map[string]string{
		activeVars[0]: "(_g0 + _u0)", activeVars[1]: "_g0",
	}), gapVars, strict)
	if !okAB {
		return rfPolyCert{}, false
	}
	baBody, okBA := rfEmitGapBranchBody(gapBA, rfFormatRatPoly(redP, map[string]string{
		activeVars[0]: "_g0", activeVars[1]: "(_g0 + _u0)",
	}), gapVars, strict)
	if !okBA {
		return rfPolyCert{}, false
	}

	diffP := rfFormatRatPoly(redP, map[string]string{activeVars[0]: "_x0", activeVars[1]: "_x1"})
	var sb strings.Builder
	fmt.Fprintf(&sb, "  let _P : Rat → Rat → Prop := fun _x0 _x1 => (0 : Rat) %s %s\n", op, diffP)
	fmt.Fprintf(&sb, "  have _hab : ∀ _g0 _u0 : Rat, (0 : Rat) %s _g0 → (0 : Rat) ≤ _u0 → _P (_g0 + _u0) _g0 := by\n", op)
	sb.WriteString(indentBlock(abBody, "  "))
	sb.WriteByte('\n')
	fmt.Fprintf(&sb, "  have _hba : ∀ _g0 _u0 : Rat, (0 : Rat) %s _g0 → (0 : Rat) ≤ _u0 → _P _g0 (_g0 + _u0) := by\n", op)
	sb.WriteString(indentBlock(baBody, "  "))
	sb.WriteByte('\n')
	sb.WriteString("  intro _a _b _ha0 _hb0\n")
	sb.WriteString("  rcases @Rat.le_total _b _a with _h | _h\n")
	sb.WriteString("  · have _heq : _a = _b + (_a - _b) := by grind only\n")
	sb.WriteString("    have _hu : (0 : Rat) ≤ _a - _b := by grind\n")
	sb.WriteString("    have _hm := _hab _b (_a - _b) _hb0 _hu\n")
	sb.WriteString("    rw [← _heq] at _hm; exact _hm\n")
	sb.WriteString("  · have _heq : _b = _a + (_b - _a) := by grind only\n")
	sb.WriteString("    have _hu : (0 : Rat) ≤ _b - _a := by grind\n")
	sb.WriteString("    have _hm := _hba _a (_b - _a) _ha0 _hu\n")
	sb.WriteString("    rw [← _heq] at _hm; exact _hm")

	return rfWrapGapTopLemma(redP, activeVars, targetExpr, outerScale, strict, sb.String(), env), true
}

func synthRatAsymmetric3GapCone(redP *ratPoly, activeVars []string, targetExpr string, outerScale *big.Rat, strict bool, env *rfHypEnv) (rfPolyCert, bool) {
	op := "≤"
	if strict {
		op = "<"
	}
	bVars := []string{"_g0", "_u0", "_v0"}
	g0, u0, v0 := rfPolyVar(bVars, 0), rfPolyVar(bVars, 1), rfPolyVar(bVars, 2)
	s0 := g0
	s1 := g0.add(u0)
	s2 := s1.add(v0)
	slotPolys := []*ratPoly{s0, s1, s2}
	slotExprs := []string{"_g0", "(_g0 + _u0)", "((_g0 + _u0) + _v0)"}
	perms := [6][3]int{
		{0, 1, 2}, // a <= b <= c
		{0, 2, 1}, // a <= c <= b
		{1, 0, 2}, // b <= a <= c
		{2, 0, 1}, // b <= c <= a
		{1, 2, 0}, // c <= a <= b
		{2, 1, 0}, // c <= b <= a
	}
	bNames := [6]string{"_hb0", "_hb1", "_hb2", "_hb3", "_hb4", "_hb5"}
	diffP := rfFormatRatPoly(redP, map[string]string{activeVars[0]: "_x0", activeVars[1]: "_x1", activeVars[2]: "_x2"})

	var sb strings.Builder
	fmt.Fprintf(&sb, "  let _P : Rat → Rat → Rat → Prop := fun _x0 _x1 _x2 => (0 : Rat) %s %s\n", op, diffP)
	for bi, perm := range perms {
		subs := []*ratPoly{slotPolys[perm[0]], slotPolys[perm[1]], slotPolys[perm[2]]}
		gapP := substituteRatPoly(redP, bVars, subs)
		gMap := map[string]string{
			activeVars[0]: slotExprs[perm[0]],
			activeVars[1]: slotExprs[perm[1]],
			activeVars[2]: slotExprs[perm[2]],
		}
		body, okB := rfEmitGapBranchBody(gapP, rfFormatRatPoly(redP, gMap), bVars, strict)
		if !okB {
			return rfPolyCert{}, false
		}
		fmt.Fprintf(&sb, "  have %s : ∀ _g0 _u0 _v0 : Rat, (0 : Rat) %s _g0 → (0 : Rat) ≤ _u0 → (0 : Rat) ≤ _v0 → _P %s %s %s := by\n",
			bNames[bi], op, slotExprs[perm[0]], slotExprs[perm[1]], slotExprs[perm[2]])
		sb.WriteString(indentBlock(body, "  "))
		sb.WriteByte('\n')
	}

	emitCall := func(bName, lo, mid, hi, hLo string) string {
		var b strings.Builder
		fmt.Fprintf(&b, "have _e1 : %s = (%s + (%s - %s)) := by grind only\n", mid, lo, mid, lo)
		fmt.Fprintf(&b, "have _e2 : %s = ((%s + (%s - %s)) + (%s - %s)) := by grind only\n", hi, lo, mid, lo, hi, mid)
		fmt.Fprintf(&b, "have _hu : (0 : Rat) ≤ %s - %s := by grind\n", mid, lo)
		fmt.Fprintf(&b, "have _hv : (0 : Rat) ≤ %s - %s := by grind\n", hi, mid)
		fmt.Fprintf(&b, "have _res := %s %s (%s - %s) (%s - %s) %s _hu _hv\n", bName, lo, mid, lo, hi, mid, hLo)
		fmt.Fprintf(&b, "rw [← _e2, ← _e1] at _res; exact _res")
		return b.String()
	}

	sb.WriteString("  intro _a _b _c _ha0 _hb0_s _hc0\n")
	sb.WriteString("  rcases @Rat.le_total _a _b with _hab | _hba\n")
	sb.WriteString("  · rcases @Rat.le_total _b _c with _hbc | _hcb\n")
	sb.WriteString("    · " + strings.ReplaceAll(emitCall("_hb0", "_a", "_b", "_c", "_ha0"), "\n", "\n      ") + "\n")
	sb.WriteString("    · rcases @Rat.le_total _a _c with _hac | _hca\n")
	sb.WriteString("      · " + strings.ReplaceAll(emitCall("_hb1", "_a", "_c", "_b", "_ha0"), "\n", "\n        ") + "\n")
	sb.WriteString("      · " + strings.ReplaceAll(emitCall("_hb4", "_c", "_a", "_b", "_hc0"), "\n", "\n        ") + "\n")
	sb.WriteString("  · rcases @Rat.le_total _a _c with _hac | _hca\n")
	sb.WriteString("    · " + strings.ReplaceAll(emitCall("_hb2", "_b", "_a", "_c", "_hb0_s"), "\n", "\n      ") + "\n")
	sb.WriteString("    · rcases @Rat.le_total _b _c with _hbc | _hcb\n")
	sb.WriteString("      · " + strings.ReplaceAll(emitCall("_hb3", "_b", "_c", "_a", "_hb0_s"), "\n", "\n        ") + "\n")
	sb.WriteString("      · " + strings.ReplaceAll(emitCall("_hb5", "_c", "_b", "_a", "_hc0"), "\n", "\n        "))

	return rfWrapGapTopLemma(redP, activeVars, targetExpr, outerScale, strict, sb.String(), env), true
}

// ============================================================================
// Section 8: Top-Level Conjunction Splitting (`∧`) over `Rat`
// ============================================================================

func parseRatFieldMultiStmt(stmt string) (vars []string, topHypNames []string, rcasesLines []string, hyps []rfNamedHyp, rawHypProps []*rfProp, concs []rfCmp, used map[string]bool, ok bool) {
	if !strings.Contains(stmt, "Rat") {
		return nil, nil, nil, nil, nil, nil, nil, false
	}
	for _, bad := range []string{"∃", "exists", "NoetherPrime", "∣", "%", "List", "Nat.gcd", "↔", "<->", "∨", "\\/", "fun ", "let ", "match ", " if ", "(if "} {
		if strings.Contains(stmt, bad) {
			return nil, nil, nil, nil, nil, nil, nil, false
		}
	}
	toks, err := rfLex(stmt)
	if err != nil {
		return nil, nil, nil, nil, nil, nil, nil, false
	}
	p := &rfParser{toks: toks, vars: make(map[string]bool)}
	order, err := p.parseForallRatVars()
	if err != nil {
		return nil, nil, nil, nil, nil, nil, nil, false
	}
	for _, v := range order {
		p.vars[v] = true
	}
	prop, err := p.parseImp()
	if err != nil || p.peek().kind != rftEOF {
		return nil, nil, nil, nil, nil, nil, nil, false
	}

	used = make(map[string]bool, len(order)+64)
	for _, v := range order {
		used[v] = true
	}

	var flattenAnd func(hName string, pr *rfProp) bool
	flattenAnd = func(hName string, pr *rfProp) bool {
		switch pr.kind {
		case rfPropCmp:
			hyps = append(hyps, rfNamedHyp{name: hName, cmp: pr.cmp})
			return true
		case rfPropAnd:
			hL := freshLocalName("_hl", used)
			hR := freshLocalName("_hr", used)
			rcasesLines = append(rcasesLines, fmt.Sprintf("rcases %s with ⟨%s, %s⟩", hName, hL, hR))
			return flattenAnd(hL, pr.left) && flattenAnd(hR, pr.right)
		default:
			return false
		}
	}

	cur := prop
	for cur.kind == rfPropImp {
		hName := freshLocalName(fmt.Sprintf("_hh%d", len(topHypNames)), used)
		topHypNames = append(topHypNames, hName)
		rawHypProps = append(rawHypProps, cur.left)
		if !flattenAnd(hName, cur.left) {
			return nil, nil, nil, nil, nil, nil, nil, false
		}
		cur = cur.right
	}
	if cur.kind != rfPropAnd {
		return nil, nil, nil, nil, nil, nil, nil, false
	}
	var collectConcs func(pr *rfProp) bool
	collectConcs = func(pr *rfProp) bool {
		switch pr.kind {
		case rfPropCmp:
			if pr.cmp.op == rfOpNe {
				return false
			}
			concs = append(concs, pr.cmp)
			return true
		case rfPropAnd:
			return collectConcs(pr.left) && collectConcs(pr.right)
		default:
			return false
		}
	}
	if !collectConcs(cur) || len(concs) < 2 || len(concs) > 8 {
		return nil, nil, nil, nil, nil, nil, nil, false
	}
	return order, topHypNames, rcasesLines, hyps, rawHypProps, concs, used, true
}

func rfRenderCmp(c rfCmp) string {
	op := "="
	switch c.op {
	case rfOpEq:
		op = "="
	case rfOpNe:
		op = "≠"
	case rfOpLe:
		op = "≤"
	case rfOpGe:
		op = "≥"
	case rfOpLt:
		op = "<"
	case rfOpGt:
		op = ">"
	}
	return fmt.Sprintf("(%s) %s (%s)", rfRenderExpr(c.left), op, rfRenderExpr(c.right))
}

func rfRenderProp(pr *rfProp) string {
	switch pr.kind {
	case rfPropCmp:
		return rfRenderCmp(pr.cmp)
	case rfPropAnd:
		return fmt.Sprintf("(%s ∧ %s)", rfRenderProp(pr.left), rfRenderProp(pr.right))
	case rfPropImp:
		return fmt.Sprintf("(%s → %s)", rfRenderProp(pr.left), rfRenderProp(pr.right))
	default:
		return "False"
	}
}

func synthRatFieldConjunction(stmt string) (string, bool) {
	vars, topHypNames, _, hyps, rawHypProps, concs, used, ok := parseRatFieldMultiStmt(stmt)
	if !ok {
		return "", false
	}

	subProofs := make([]string, len(concs))
	subTypes := make([]string, len(concs))
	var hypPrefix strings.Builder
	for _, hp := range rawHypProps {
		fmt.Fprintf(&hypPrefix, "%s → ", rfRenderProp(hp))
	}

	for i, conc := range concs {
		usedCopy := make(map[string]bool, len(used))
		for k, v := range used {
			usedCopy[k] = v
		}
		sub := &rfParsedStmt{
			vars:        vars,
			topHypNames: topHypNames,
			hyps:        hyps,
			conc:        conc,
			used:        usedCopy,
		}
		isEq := conc.op == rfOpEq
		if !rfSoundnessCheck(sub, isEq) {
			return "", false
		}
		subStmt := fmt.Sprintf("∀ (%s : Rat), %s%s", strings.Join(vars, " "), hypPrefix.String(), rfRenderCmp(conc))
		subParsed, okSP := parseRatFieldStmt(subStmt)
		if !okSP {
			return "", false
		}
		var pr string
		var okP bool
		if isEq {
			pr, okP = synthRatFieldIdentity(subParsed)
		} else {
			pr, okP = synthRatFieldInequality(subParsed)
		}
		if !okP {
			return "", false
		}
		subProofs[i] = pr
		subTypes[i] = subStmt
	}

	var sb strings.Builder
	subNames := make([]string, len(concs))
	for i := range concs {
		sn := freshLocalName(fmt.Sprintf("_hconj%d", i), used)
		subNames[i] = sn
		fmt.Fprintf(&sb, "have %s : %s := by\n", sn, subTypes[i])
		sb.WriteString(indentBlock(subProofs[i], "  "))
		sb.WriteByte('\n')
	}
	if len(topHypNames) > 0 {
		fmt.Fprintf(&sb, "intro %s %s\n", strings.Join(vars, " "), strings.Join(topHypNames, " "))
	} else {
		fmt.Fprintf(&sb, "intro %s\n", strings.Join(vars, " "))
	}
	args := strings.Join(vars, " ")
	if len(topHypNames) > 0 {
		args += " " + strings.Join(topHypNames, " ")
	}
	apps := make([]string, len(subNames))
	for i, sn := range subNames {
		apps[i] = fmt.Sprintf("(%s %s)", sn, args)
	}
	fmt.Fprintf(&sb, "exact ⟨%s⟩", strings.Join(apps, ", "))
	return sb.String(), true
}

// ============================================================================
// Section 9: Unit-Product (`∏ x_i = 1`) Dual Substitution & AM-GM Bridge
// ============================================================================

func rfPolyHomogDeg(p *ratPoly) (int, bool) {
	if len(p.terms) == 0 {
		return 0, false
	}
	nv := len(p.vars)
	deg := -1
	for k, c := range p.terms {
		if c == nil || c.Sign() == 0 {
			continue
		}
		exps := parseMonoKey(k, nv)
		d := 0
		for _, e := range exps {
			d += e
		}
		if deg == -1 {
			deg = d
		} else if d != deg {
			return 0, false
		}
	}
	return deg, deg >= 0
}

func rfFlattenAddExpr(e *rfExpr) []*rfExpr {
	if e.kind == rfeAdd {
		return append(rfFlattenAddExpr(e.left), rfFlattenAddExpr(e.right)...)
	}
	return []*rfExpr{e}
}

func rfSubstituteExpr(e *rfExpr, rep map[string]*rfExpr) *rfExpr {
	switch e.kind {
	case rfeConst:
		return e
	case rfeVar:
		if r, ok := rep[e.name]; ok {
			return r
		}
		return e
	case rfeNeg:
		return &rfExpr{kind: rfeNeg, left: rfSubstituteExpr(e.left, rep)}
	case rfeAdd:
		return &rfExpr{kind: rfeAdd, left: rfSubstituteExpr(e.left, rep), right: rfSubstituteExpr(e.right, rep)}
	case rfeSub:
		return &rfExpr{kind: rfeSub, left: rfSubstituteExpr(e.left, rep), right: rfSubstituteExpr(e.right, rep)}
	case rfeMul:
		return &rfExpr{kind: rfeMul, left: rfSubstituteExpr(e.left, rep), right: rfSubstituteExpr(e.right, rep)}
	case rfeDiv:
		return &rfExpr{kind: rfeDiv, left: rfSubstituteExpr(e.left, rep), right: rfSubstituteExpr(e.right, rep)}
	case rfeInv:
		return &rfExpr{kind: rfeInv, left: rfSubstituteExpr(e.left, rep)}
	case rfePow:
		return &rfExpr{kind: rfePow, left: rfSubstituteExpr(e.left, rep), exp: e.exp}
	default:
		return e
	}
}

func rfRatConstExpr(r *big.Rat) *rfExpr {
	if r == nil || r.Sign() == 0 {
		return &rfExpr{kind: rfeConst, val: big.NewInt(0)}
	}
	if r.IsInt() {
		if r.Sign() < 0 {
			return &rfExpr{kind: rfeNeg, left: &rfExpr{kind: rfeConst, val: new(big.Int).Abs(r.Num())}}
		}
		return &rfExpr{kind: rfeConst, val: new(big.Int).Set(r.Num())}
	}
	num := &rfExpr{kind: rfeConst, val: new(big.Int).Abs(r.Num())}
	den := &rfExpr{kind: rfeConst, val: new(big.Int).Set(r.Denom())}
	q := &rfExpr{kind: rfeDiv, left: num, right: den}
	if r.Sign() < 0 {
		return &rfExpr{kind: rfeNeg, left: q}
	}
	return q
}

func rfPolyToExpr(p *ratPoly) *rfExpr {
	keys := sortedMonoKeys(p)
	if len(keys) == 0 {
		return &rfExpr{kind: rfeConst, val: big.NewInt(0)}
	}
	nv := len(p.vars)
	var acc *rfExpr
	for idx, k := range keys {
		c := p.terms[k]
		absC := new(big.Rat).Abs(c)
		neg := c.Sign() < 0
		exps := parseMonoKey(k, nv)
		var term *rfExpr
		if absC.Cmp(big.NewRat(1, 1)) != 0 {
			term = rfRatConstExpr(absC)
		}
		for i, ex := range exps {
			if ex == 0 {
				continue
			}
			var vf *rfExpr = &rfExpr{kind: rfeVar, name: p.vars[i]}
			if ex > 1 {
				vf = &rfExpr{kind: rfePow, left: vf, exp: ex}
			}
			if term == nil {
				term = vf
			} else {
				term = &rfExpr{kind: rfeMul, left: term, right: vf}
			}
		}
		if term == nil {
			term = rfRatConstExpr(absC)
		}
		if idx == 0 {
			if neg {
				acc = &rfExpr{kind: rfeNeg, left: term}
			} else {
				acc = term
			}
		} else {
			if neg {
				acc = &rfExpr{kind: rfeSub, left: acc, right: term}
			} else {
				acc = &rfExpr{kind: rfeAdd, left: acc, right: term}
			}
		}
	}
	return acc
}

func rfMatchUnitProdEq(eqPoly *ratPoly) bool {
	nv := len(eqPoly.vars)
	if nv < 2 || nv > 5 || len(eqPoly.terms) != 2 {
		return false
	}
	allOne := make([]int, nv)
	for i := range allOne {
		allOne[i] = 1
	}
	kProd := monoKey(allOne)
	kConst := monoKey(make([]int, nv))
	cProd, okP := eqPoly.terms[kProd]
	cConst, okC := eqPoly.terms[kConst]
	if !okP || !okC || cProd.Sign() == 0 {
		return false
	}
	return new(big.Rat).Add(cProd, cConst).Sign() == 0
}

func synthUnitProductRat(parsed *rfParsedStmt, loExpr, hiExpr *rfExpr, strict bool, env *rfHypEnv) (string, bool) {
	if strict {
		return "", false
	}
	n := len(parsed.vars)
	if n < 2 || n > 5 {
		return "", false
	}
	for _, v := range parsed.vars {
		if _, ok := env.posVars[v]; !ok {
			return "", false
		}
	}
	hasUnitProd := false
	for _, ef := range env.eqPolys {
		if rfMatchUnitProdEq(ef.poly) {
			hasUnitProd = true
			break
		}
	}
	if !hasUnitProd {
		return "", false
	}

	cVal, isC := rfEvalConstExpr(loExpr)
	if !isC || cVal.Sign() <= 0 {
		return "", false
	}

	fSym, _, okF := rfExprToSymFrac(hiExpr, parsed.vars)
	if !okF {
		return "", false
	}
	dN, okDN := rfPolyHomogDeg(fSym.num)
	dD, okDD := rfPolyHomogDeg(fSym.den)
	if !okDN || !okDD {
		return "", false
	}
	homogDeg := dN - dD
	if homogDeg == 0 {
		return "", false
	}

	useDual := homogDeg < 0
	var targetVars []string
	var dualExprs []*rfExpr
	var dualTermsOrig []*rfExpr
	var dualTermsNew []*rfExpr
	var dualSumExpr *rfExpr
	var workDeg int

	if !useDual {
		targetVars = append([]string(nil), parsed.vars...)
		dualSumExpr = hiExpr
		workDeg = homogDeg
	} else {
		targetVars = make([]string, n)
		for i := 0; i < n; i++ {
			targetVars[i] = freshLocalName(fmt.Sprintf("_y%d", i), env.used)
		}
		rep := make(map[string]*rfExpr, n)
		for i, v := range parsed.vars {
			rep[v] = &rfExpr{kind: rfeDiv, left: &rfExpr{kind: rfeConst, val: big.NewInt(1)}, right: &rfExpr{kind: rfeVar, name: targetVars[i]}}
			var prod *rfExpr
			for j, u := range parsed.vars {
				if j == i {
					continue
				}
				vu := &rfExpr{kind: rfeVar, name: u}
				if prod == nil {
					prod = vu
				} else {
					prod = &rfExpr{kind: rfeMul, left: prod, right: vu}
				}
			}
			dualExprs = append(dualExprs, prod)
		}
		for _, t := range rfFlattenAddExpr(hiExpr) {
			subT := rfSubstituteExpr(t, rep)
			fs, _, okS := rfExprToSymFrac(subT, targetVars)
			if !okS {
				return "", false
			}
			minAll := -1
			for k := range fs.num.terms {
				exps := parseMonoKey(k, n)
				m := exps[0]
				for i := 1; i < n; i++ {
					if exps[i] < m {
						m = exps[i]
					}
				}
				if minAll == -1 || m < minAll {
					minAll = m
				}
			}
			numP := fs.num
			if minAll > 0 {
				reduced := newRatPoly(targetVars)
				for k, c := range fs.num.terms {
					exps := parseMonoKey(k, n)
					for i := 0; i < n; i++ {
						exps[i] -= minAll
					}
					reduced.setExp(exps, c)
				}
				numP = reduced
			}
			var termNew *rfExpr
			if c1, isOne := rfPolyIsConst(fs.den); isOne && c1.Cmp(big.NewRat(1, 1)) == 0 {
				termNew = rfPolyToExpr(numP)
			} else {
				termNew = &rfExpr{kind: rfeDiv, left: rfPolyToExpr(numP), right: rfPolyToExpr(fs.den)}
			}
			dualTermsOrig = append(dualTermsOrig, t)
			dualTermsNew = append(dualTermsNew, termNew)
			if dualSumExpr == nil {
				dualSumExpr = termNew
			} else {
				dualSumExpr = &rfExpr{kind: rfeAdd, left: dualSumExpr, right: termNew}
			}
		}
		fd, _, okFD := rfExprToSymFrac(dualSumExpr, targetVars)
		if !okFD {
			return "", false
		}
		dn2, ok1 := rfPolyHomogDeg(fd.num)
		dd2, ok2 := rfPolyHomogDeg(fd.den)
		if !ok1 || !ok2 || dn2-dd2 <= 0 {
			return "", false
		}
		workDeg = dn2 - dd2
	}

	if workDeg <= 0 || workDeg > 4 {
		return "", false
	}

	sStr := "(" + strings.Join(targetVars, " + ") + ")"
	pStr := "(" + strings.Join(targetVars, " * ") + ")"
	nStr := fmt.Sprintf("(%d : Rat)", n)
	cStr := rfFormatConstRat(cVal)
	meanStr := fmt.Sprintf("(%s / %s)", sStr, nStr)
	mStr := fmt.Sprintf("(%s * (%s) ^ %d)", cStr, meanStr, workDeg)
	if workDeg == 1 {
		mStr = fmt.Sprintf("(%s * %s)", cStr, meanStr)
	}

	posHyps := make([]string, n)
	for i, v := range targetVars {
		posHyps[i] = fmt.Sprintf("(0 : Rat) < %s", v)
	}
	mainStmt := fmt.Sprintf("∀ (%s : Rat), %s → %s ≤ %s",
		strings.Join(targetVars, " "), strings.Join(posHyps, " → "), mStr, rfRenderExpr(dualSumExpr))
	mainParsed, okMP := parseRatFieldStmt(mainStmt)
	if !okMP || !rfSoundnessCheck(mainParsed, false) {
		return "", false
	}
	mainProof, okMain := synthRatFieldInequality(mainParsed)
	if !okMain {
		return "", false
	}

	nPow := new(big.Int).Exp(big.NewInt(int64(n)), big.NewInt(int64(n)), nil)
	amgmStmt := fmt.Sprintf("∀ (%s : Rat), %s → (%s : Rat) * %s ≤ (%s) ^ %d",
		strings.Join(targetVars, " "), strings.Join(posHyps, " → "), nPow.String(), pStr, sStr, n)
	amgmParsed, okAP := parseRatFieldStmt(amgmStmt)
	if !okAP || !rfSoundnessCheck(amgmParsed, false) {
		return "", false
	}
	amgmProof, okAMGM := synthRatFieldInequality(amgmParsed)
	if !okAMGM {
		return "", false
	}

	hMain := freshLocalName("_hmain", env.used)
	hAMGM := freshLocalName("_hamgm", env.used)
	hPowMono := freshLocalName("_hpow_lt", env.used)
	hPowGe := freshLocalName("_hpow_ge", env.used)

	var sb strings.Builder
	fmt.Fprintf(&sb, "have %s : %s := by\n", hMain, mainStmt)
	sb.WriteString(indentBlock(mainProof, "  "))
	sb.WriteByte('\n')
	fmt.Fprintf(&sb, "have %s : %s := by\n", hAMGM, amgmStmt)
	sb.WriteString(indentBlock(amgmProof, "  "))
	sb.WriteByte('\n')
	fmt.Fprintf(&sb, "have %s : ∀ (_u _v : Rat) (_k : Nat), (0 : Rat) < _u → _u < _v → 1 ≤ _k → _u ^ _k < _v ^ _k := by\n", hPowMono)
	sb.WriteString("  have _hppos : ∀ (_w : Rat) (_n : Nat), (0 : Rat) < _w → (0 : Rat) < _w ^ _n := by\n")
	sb.WriteString("    intro _w _n _hw\n")
	sb.WriteString("    induction _n with\n")
	sb.WriteString("    | zero => grind\n")
	sb.WriteString("    | succ _j _ihj =>\n")
	sb.WriteString("      have _he : _w ^ (_j + 1) = _w ^ _j * _w := by grind\n")
	sb.WriteString("      rw [_he]; exact Rat.mul_pos _ihj _hw\n")
	sb.WriteString("  intro _u _v _k _hu _huv _hk\n")
	sb.WriteString("  induction _k with\n")
	sb.WriteString("  | zero => omega\n")
	sb.WriteString("  | succ _m _ih =>\n")
	sb.WriteString("    cases _m with\n")
	sb.WriteString("    | zero => simpa using _huv\n")
	sb.WriteString("    | succ _m2 =>\n")
	sb.WriteString("      have _hprev := _ih (by omega)\n")
	sb.WriteString("      have _hv : (0 : Rat) < _v := by grind\n")
	sb.WriteString("      have _hm1 : _u ^ (_m2 + 1) * _u < _v ^ (_m2 + 1) * _u := Rat.mul_lt_mul_of_pos_right _hprev _hu\n")
	sb.WriteString("      have _hvp : (0 : Rat) < _v ^ (_m2 + 1) := _hppos _v (_m2 + 1) _hv\n")
	sb.WriteString("      have _hm2 : _v ^ (_m2 + 1) * _u < _v ^ (_m2 + 1) * _v := Rat.mul_lt_mul_of_pos_left _huv _hvp\n")
	sb.WriteString("      have _he1 : _u ^ (_m2 + 2) = _u ^ (_m2 + 1) * _u := by grind\n")
	sb.WriteString("      have _he2 : _v ^ (_m2 + 2) = _v ^ (_m2 + 1) * _v := by grind\n")
	sb.WriteString("      rw [_he1, _he2]; grind\n")
	fmt.Fprintf(&sb, "have %s : ∀ (_t : Rat) (_k : Nat), (1 : Rat) ≤ _t → (1 : Rat) ≤ _t ^ _k := by\n", hPowGe)
	sb.WriteString("  intro _t _k _ht\n")
	sb.WriteString("  induction _k with\n")
	sb.WriteString("  | zero => grind\n")
	sb.WriteString("  | succ _m _ih =>\n")
	sb.WriteString("    have _he : _t ^ (_m + 1) = _t ^ _m * _t := by grind\n")
	sb.WriteString("    rw [_he]\n")
	sb.WriteString("    have _h1 : (1 : Rat) * (1 : Rat) ≤ _t ^ _m * _t := Rat.le_trans (by have := Rat.mul_le_mul_of_nonneg_left _ht (by decide : (0 : Rat) ≤ 1); grind) (Rat.mul_le_mul_of_nonneg_right _ih (by grind))\n")
	sb.WriteString("    grind\n")

	var bodySB strings.Builder
	if len(parsed.topHypNames) > 0 {
		fmt.Fprintf(&bodySB, "intro %s %s\n", strings.Join(parsed.vars, " "), strings.Join(parsed.topHypNames, " "))
	} else {
		fmt.Fprintf(&bodySB, "intro %s\n", strings.Join(parsed.vars, " "))
	}
	for _, rc := range parsed.rcasesLines {
		bodySB.WriteString(rc)
		bodySB.WriteByte('\n')
	}
	for _, ln := range env.setupLines {
		bodySB.WriteString(ln)
		bodySB.WriteByte('\n')
	}

	var prodEqName string
	for _, ef := range env.eqPolys {
		if rfMatchUnitProdEq(ef.poly) {
			prodEqName = ef.proofName
			break
		}
	}
	origProdStr := "(" + strings.Join(parsed.vars, " * ") + ")"

	yPosNames := make([]string, 0, n)
	if !useDual {
		for _, v := range parsed.vars {
			yPosNames = append(yPosNames, env.posVars[v])
		}
		fmt.Fprintf(&bodySB, "have _hprod1 : %s = (1 : Rat) := by grind\n", pStr)
	} else {
		for i, yv := range targetVars {
			fmt.Fprintf(&bodySB, "let %s : Rat := %s\n", yv, rfRenderExpr(dualExprs[i]))
			ypn := freshLocalName(fmt.Sprintf("_hyp%d", i), env.used)
			yPosNames = append(yPosNames, ypn)
			var factors []string
			for j, u := range parsed.vars {
				if j != i {
					factors = append(factors, env.posVars[u])
				}
			}
			pf := factors[0]
			for _, f := range factors[1:] {
				pf = fmt.Sprintf("(Rat.mul_pos %s %s)", pf, f)
			}
			fmt.Fprintf(&bodySB, "have %s : (0 : Rat) < %s := by dsimp [%s]; exact %s\n", ypn, yv, yv, pf)
		}
		var powCopies []string
		for i := 0; i < n-1; i++ {
			powCopies = append(powCopies, origProdStr)
		}
		fmt.Fprintf(&bodySB, "have _hprod1 : %s = (1 : Rat) := by\n", pStr)
		fmt.Fprintf(&bodySB, "  have _hpr : %s = %s := by dsimp [%s]; grind only\n", pStr, strings.Join(powCopies, " * "), strings.Join(targetVars, ", "))
		fmt.Fprintf(&bodySB, "  rw [_hpr, %s]; grind\n", prodEqName)
		eqNames := make([]string, 0, len(dualTermsOrig))
		for i := range dualTermsOrig {
			tO := dualTermsOrig[i]
			tN := dualTermsNew[i]
			teq := freshLocalName(fmt.Sprintf("_hteq%d", i), env.used)
			eqNames = append(eqNames, teq)
			if tO.kind == rfeDiv && tN.kind == rfeDiv {
				d1Str := rfRenderExpr(tO.right)
				d2Str := rfRenderExpr(tN.right)
				n1Str := rfRenderExpr(tO.left)
				n2Str := rfRenderExpr(tN.left)
				subMap := make(map[string]*rfExpr, n)
				for j, yv := range targetVars {
					subMap[yv] = dualExprs[j]
				}
				fL, _, _ := rfExprToSymFrac(&rfExpr{kind: rfeMul, left: tO.left, right: rfSubstituteExpr(tN.right, subMap)}, parsed.vars)
				fR, _, _ := rfExprToSymFrac(&rfExpr{kind: rfeMul, left: rfSubstituteExpr(tN.left, subMap), right: tO.right}, parsed.vars)
				d1F, _ := rfPolyHomogDeg(fL.num)
				d2F, _ := rfPolyHomogDeg(fR.num)
				kPow := 0
				if d2F >= d1F && (d2F-d1F)%n == 0 {
					kPow = (d2F - d1F) / n
				}
				var pFactor string
				if kPow > 0 {
					pcs := make([]string, kPow)
					for r := 0; r < kPow; r++ {
						pcs[r] = origProdStr
					}
					pFactor = "(" + strings.Join(pcs, " * ") + ")"
				}
				fmt.Fprintf(&bodySB, "have %s : %s = %s := by\n", teq, rfRenderExpr(tO), rfRenderExpr(tN))
				fmt.Fprintf(&bodySB, "  have _hd1 : (0 : Rat) < %s := by\n", d1Str)
				d1P, d1Ls, okD1 := env.certifyPolyPos(func() *ratPoly { fs, _, _ := rfExprToSymFrac(tO.right, parsed.vars); return fs.num }(), d1Str)
				if okD1 {
					for _, ln := range d1Ls {
						bodySB.WriteString(indentBlock(ln, "    ") + "\n")
					}
					fmt.Fprintf(&bodySB, "    exact %s\n", d1P)
				} else {
					fmt.Fprintf(&bodySB, "    dsimp [%s]; grind\n", strings.Join(targetVars, ", "))
				}
				fmt.Fprintf(&bodySB, "  have _hd2 : (0 : Rat) < %s := by\n", d2Str)
				envY := &rfHypEnv{
					vars: targetVars, used: env.used,
					posVars: make(map[string]string), nonnegVars: make(map[string]string), neZeroVars: make(map[string]string),
					hsqName: env.hsqName, hsqPosName: env.hsqPosName, haddPosL: env.haddPosL, haddPosR: env.haddPosR,
					hmulNe: env.hmulNe, hpowPos: env.hpowPos, hpowNe: env.hpowNe,
				}
				for j, yv := range targetVars {
					envY.setVarPos(yv, yPosNames[j])
				}
				d2P, d2Ls, okD2 := envY.certifyPolyPos(func() *ratPoly { fs, _, _ := rfExprToSymFrac(tN.right, targetVars); return fs.num }(), d2Str)
				env.needSq = env.needSq || envY.needSq
				env.needSqPos = env.needSqPos || envY.needSqPos
				env.needAddPosL = env.needAddPosL || envY.needAddPosL
				env.needAddPosR = env.needAddPosR || envY.needAddPosR
				env.needMulNe = env.needMulNe || envY.needMulNe
				env.needPowPos = env.needPowPos || envY.needPowPos
				env.needPowNe = env.needPowNe || envY.needPowNe
				if okD2 {
					for _, ln := range d2Ls {
						bodySB.WriteString(indentBlock(ln, "    ") + "\n")
					}
					fmt.Fprintf(&bodySB, "    exact %s\n", d2P)
				} else {
					fmt.Fprintf(&bodySB, "    dsimp [%s]; grind\n", strings.Join(targetVars, ", "))
				}
				if pFactor != "" {
					fmt.Fprintf(&bodySB, "  have _hcr : %s * (%s) = %s * (%s) := by\n", n1Str, d2Str, n2Str, d1Str)
					fmt.Fprintf(&bodySB, "    have _hf : %s * (%s) = %s * (%s * (%s)) := by dsimp [%s]; grind only\n", n2Str, d1Str, pFactor, n1Str, d2Str, strings.Join(targetVars, ", "))
					fmt.Fprintf(&bodySB, "    rw [_hf, %s]; grind only\n", prodEqName)
				} else {
					fmt.Fprintf(&bodySB, "  have _hcr : %s * (%s) = %s * (%s) := by dsimp [%s]; grind only\n", n1Str, d2Str, n2Str, d1Str, strings.Join(targetVars, ", "))
				}
				fmt.Fprintf(&bodySB, "  have _hd1n : %s ≠ 0 := Rat.ne_of_gt _hd1\n", d1Str)
				fmt.Fprintf(&bodySB, "  have _hd2n : %s ≠ 0 := Rat.ne_of_gt _hd2\n", d2Str)
				fmt.Fprintf(&bodySB, "  have _hdiv_eq : ∀ _a _b _c _d : Rat, _b ≠ 0 → _d ≠ 0 → _a * _d = _c * _b → _a / _b = _c / _d := by intro _a _b _c _d _hb _hd _hm; grind\n")
				fmt.Fprintf(&bodySB, "  exact _hdiv_eq _ _ _ _ _hd1n _hd2n _hcr\n")
			} else {
				fmt.Fprintf(&bodySB, "have %s : %s = %s := by dsimp [%s]; grind\n", teq, rfRenderExpr(tO), rfRenderExpr(tN), strings.Join(targetVars, ", "))
			}
		}
		fmt.Fprintf(&bodySB, "have _hsum_eq : %s = %s := by rw [%s]\n", rfRenderExpr(hiExpr), rfRenderExpr(dualSumExpr), strings.Join(eqNames, ", "))
	}
	// Emit helper lemmas AFTER certifyPolyPos has recorded all need* flags!
	sb.WriteString(env.emitHelperLemmas())
	sb.WriteString(bodySB.String())

	fmt.Fprintf(&sb, "have _hSpos : (0 : Rat) < %s := by grind\n", sStr)
	fmt.Fprintf(&sb, "have _hS_pow : (%s : Rat) ≤ (%s) ^ %d := by\n", nPow.String(), sStr, n)
	fmt.Fprintf(&sb, "  have _h := %s %s %s\n", hAMGM, strings.Join(targetVars, " "), strings.Join(yPosNames, " "))
	sb.WriteString("  rw [_hprod1] at _h; grind\n")
	fmt.Fprintf(&sb, "have _hS_ge : %s ≤ %s := by\n", nStr, sStr)
	sb.WriteString("  by_cases _h : " + nStr + " ≤ " + sStr + "\n")
	sb.WriteString("  · exact _h\n")
	fmt.Fprintf(&sb, "  · have _hlt : %s < %s := by grind\n", sStr, nStr)
	fmt.Fprintf(&sb, "    have _hpl := %s %s %s %d _hSpos _hlt (by decide)\n", hPowMono, sStr, nStr, n)
	fmt.Fprintf(&sb, "    have _hnp : (%s) ^ %d = (%s : Rat) := by grind only\n", nStr, n, nPow.String())
	sb.WriteString("    grind\n")
	fmt.Fprintf(&sb, "have _hmean_ge : (1 : Rat) ≤ %s := by\n", meanStr)
	fmt.Fprintf(&sb, "  have _hm := Rat.mul_le_mul_of_nonneg_right _hS_ge (Rat.le_of_lt (Rat.inv_pos.mpr (by decide : (0 : Rat) < %s)))\n", nStr)
	fmt.Fprintf(&sb, "  have _hc1 : %s * %s⁻¹ = (1 : Rat) := Rat.mul_inv_cancel %s (by decide)\n", nStr, nStr, nStr)
	fmt.Fprintf(&sb, "  rw [_hc1, ← Rat.div_def] at _hm; exact _hm\n")
	if workDeg == 1 {
		fmt.Fprintf(&sb, "have _hM_ge : %s ≤ %s := by\n", cStr, mStr)
		fmt.Fprintf(&sb, "  have _hm := Rat.mul_le_mul_of_nonneg_left _hmean_ge (by grind : (0 : Rat) ≤ %s)\n", cStr)
		sb.WriteString("  grind\n")
	} else {
		fmt.Fprintf(&sb, "have _hpge := %s %s %d _hmean_ge\n", hPowGe, meanStr, workDeg)
		fmt.Fprintf(&sb, "have _hM_ge : %s ≤ %s := by\n", cStr, mStr)
		fmt.Fprintf(&sb, "  have _hm := Rat.mul_le_mul_of_nonneg_left _hpge (by grind : (0 : Rat) ≤ %s)\n", cStr)
		sb.WriteString("  grind\n")
	}
	fmt.Fprintf(&sb, "have _hM_le := %s %s %s\n", hMain, strings.Join(targetVars, " "), strings.Join(yPosNames, " "))
	if useDual {
		sb.WriteString("rw [_hsum_eq]; exact Rat.le_trans _hM_ge _hM_le")
	} else {
		sb.WriteString("exact Rat.le_trans _hM_ge _hM_le")
	}
	return sb.String(), true
}

// ============================================================================
// Section 10: `let rec` Rational Telescoping Sum & Product Induction
// ============================================================================

type lrRatExprKind int

const (
	lrRatConst lrRatExprKind = iota
	lrRatOfNat
	lrRatAdd
	lrRatSub
	lrRatMul
	lrRatDiv
	lrRatNeg
)

type lrRatExpr struct {
	kind  lrRatExprKind
	val   *big.Rat
	aCoef int64
	bCoef int64
	left  *lrRatExpr
	right *lrRatExpr
}

func (e *lrRatExpr) eval(n int64) *big.Rat {
	switch e.kind {
	case lrRatConst:
		return new(big.Rat).Set(e.val)
	case lrRatOfNat:
		return big.NewRat(e.aCoef*n+e.bCoef, 1)
	case lrRatNeg:
		return new(big.Rat).Neg(e.left.eval(n))
	case lrRatAdd:
		return new(big.Rat).Add(e.left.eval(n), e.right.eval(n))
	case lrRatSub:
		return new(big.Rat).Sub(e.left.eval(n), e.right.eval(n))
	case lrRatMul:
		return new(big.Rat).Mul(e.left.eval(n), e.right.eval(n))
	case lrRatDiv:
		r := e.right.eval(n)
		if r.Sign() == 0 {
			return big.NewRat(0, 1)
		}
		return new(big.Rat).Quo(e.left.eval(n), r)
	default:
		return big.NewRat(0, 1)
	}
}

func (e *lrRatExpr) toSymFrac(vName string) (rfSymFrac, []*ratPoly, bool) {
	vars := []string{vName}
	switch e.kind {
	case lrRatConst:
		return rfSymFrac{num: newRatPolyConst(vars, e.val), den: newRatPolyConst(vars, big.NewRat(1, 1))}, nil, true
	case lrRatOfNat:
		p := newRatPoly(vars)
		if e.aCoef != 0 {
			p.setExp([]int{1}, big.NewRat(e.aCoef, 1))
		}
		if e.bCoef != 0 {
			p.setExp([]int{0}, big.NewRat(e.bCoef, 1))
		}
		return rfSymFrac{num: p, den: newRatPolyConst(vars, big.NewRat(1, 1))}, nil, true
	case lrRatNeg:
		f, ds, ok := e.left.toSymFrac(vName)
		if !ok {
			return rfSymFrac{}, nil, false
		}
		return rfSymFrac{num: f.num.neg(), den: f.den}, ds, true
	case lrRatAdd, lrRatSub, lrRatMul, lrRatDiv:
		fl, dl, okL := e.left.toSymFrac(vName)
		fr, dr, okR := e.right.toSymFrac(vName)
		if !okL || !okR {
			return rfSymFrac{}, nil, false
		}
		ds := append(append([]*ratPoly(nil), dl...), dr...)
		switch e.kind {
		case lrRatAdd:
			return rfFracAdd(fl, fr, nil), ds, true
		case lrRatSub:
			return rfFracSub(fl, fr, nil), ds, true
		case lrRatMul:
			return rfFracMul(fl, fr, nil), ds, true
		case lrRatDiv:
			if rfPolyIsZero(fr.num) {
				return rfSymFrac{}, nil, false
			}
			ds = append(ds, fr.num)
			q, okD := rfFracDiv(fl, fr, nil)
			return q, ds, okD
		}
	}
	return rfSymFrac{}, nil, false
}

func (e *lrRatExpr) shift(delta int64) *lrRatExpr {
	switch e.kind {
	case lrRatConst:
		return e
	case lrRatOfNat:
		return &lrRatExpr{kind: lrRatOfNat, aCoef: e.aCoef, bCoef: e.bCoef + e.aCoef*delta}
	case lrRatNeg:
		return &lrRatExpr{kind: lrRatNeg, left: e.left.shift(delta)}
	default:
		return &lrRatExpr{kind: e.kind, left: e.left.shift(delta), right: e.right.shift(delta)}
	}
}

func (e *lrRatExpr) toRFExpr(vName string) *rfExpr {
	switch e.kind {
	case lrRatConst:
		return rfRatConstExpr(e.val)
	case lrRatOfNat:
		if e.aCoef == 0 {
			return rfRatConstExpr(big.NewRat(e.bCoef, 1))
		}
		v := &rfExpr{kind: rfeVar, name: vName}
		lin := v
		if e.aCoef != 1 {
			lin = &rfExpr{kind: rfeMul, left: rfRatConstExpr(big.NewRat(e.aCoef, 1)), right: v}
		}
		if e.bCoef == 0 {
			return lin
		}
		return &rfExpr{kind: rfeAdd, left: lin, right: rfRatConstExpr(big.NewRat(e.bCoef, 1))}
	case lrRatNeg:
		return &rfExpr{kind: rfeNeg, left: e.left.toRFExpr(vName)}
	case lrRatAdd:
		return &rfExpr{kind: rfeAdd, left: e.left.toRFExpr(vName), right: e.right.toRFExpr(vName)}
	case lrRatSub:
		return &rfExpr{kind: rfeSub, left: e.left.toRFExpr(vName), right: e.right.toRFExpr(vName)}
	case lrRatMul:
		return &rfExpr{kind: rfeMul, left: e.left.toRFExpr(vName), right: e.right.toRFExpr(vName)}
	case lrRatDiv:
		return &rfExpr{kind: rfeDiv, left: e.left.toRFExpr(vName), right: e.right.toRFExpr(vName)}
	default:
		return &rfExpr{kind: rfeConst, val: big.NewInt(0)}
	}
}

type lrRatParser struct {
	s    string
	pos  int
	nVar string
}

func (p *lrRatParser) skipWS() {
	for p.pos < len(p.s) && (p.s[p.pos] == ' ' || p.s[p.pos] == '\t' || p.s[p.pos] == '\n' || p.s[p.pos] == '\r') {
		p.pos++
	}
}

func (p *lrRatParser) peekByte() byte {
	p.skipWS()
	if p.pos >= len(p.s) {
		return 0
	}
	return p.s[p.pos]
}

func (p *lrRatParser) eatStr(lit string) bool {
	p.skipWS()
	if strings.HasPrefix(p.s[p.pos:], lit) {
		p.pos += len(lit)
		return true
	}
	return false
}

func (p *lrRatParser) parseInt64() (int64, bool) {
	p.skipWS()
	start := p.pos
	for p.pos < len(p.s) && p.s[p.pos] >= '0' && p.s[p.pos] <= '9' {
		p.pos++
	}
	if p.pos == start {
		return 0, false
	}
	v, err := strconv.ParseInt(p.s[start:p.pos], 10, 64)
	if err != nil {
		return 0, false
	}
	return v, true
}

func (p *lrRatParser) parseLinNat() (int64, int64, bool) {
	p.skipWS()
	if p.peekByte() == '(' {
		p.pos++
		a, b, ok := p.parseLinNat()
		if !ok || p.peekByte() != ')' {
			return 0, 0, false
		}
		p.pos++
		save := p.pos
		if p.eatStr("+") {
			a2, b2, ok2 := p.parseLinNat()
			if ok2 {
				return a + a2, b + b2, true
			}
			p.pos = save
		}
		return a, b, true
	}
	var a, b int64
	if v, ok := p.parseInt64(); ok {
		if p.eatStr("*") {
			p.skipWS()
			if strings.HasPrefix(p.s[p.pos:], p.nVar) && (p.pos+len(p.nVar) == len(p.s) || !unicode.IsLetter(rune(p.s[p.pos+len(p.nVar)]))) {
				p.pos += len(p.nVar)
				a = v
			} else {
				return 0, 0, false
			}
		} else {
			b = v
		}
	} else {
		p.skipWS()
		if strings.HasPrefix(p.s[p.pos:], p.nVar) {
			next := p.pos + len(p.nVar)
			if next == len(p.s) || (!unicode.IsLetter(rune(p.s[next])) && !unicode.IsDigit(rune(p.s[next])) && p.s[next] != '_') {
				p.pos = next
				a = 1
			} else {
				return 0, 0, false
			}
		} else {
			return 0, 0, false
		}
	}
	if p.eatStr("+") {
		a2, b2, ok2 := p.parseLinNat()
		if !ok2 {
			return 0, 0, false
		}
		return a + a2, b + b2, true
	}
	return a, b, true
}

func (p *lrRatParser) parseAdd() (*lrRatExpr, bool) {
	l, ok := p.parseMul()
	if !ok {
		return nil, false
	}
	for {
		if p.eatStr("+") {
			r, okR := p.parseMul()
			if !okR {
				return nil, false
			}
			l = &lrRatExpr{kind: lrRatAdd, left: l, right: r}
		} else if p.eatStr("-") {
			r, okR := p.parseMul()
			if !okR {
				return nil, false
			}
			l = &lrRatExpr{kind: lrRatSub, left: l, right: r}
		} else {
			break
		}
	}
	return l, true
}

func (p *lrRatParser) parseMul() (*lrRatExpr, bool) {
	l, ok := p.parseAtom()
	if !ok {
		return nil, false
	}
	for {
		if p.eatStr("*") {
			r, okR := p.parseAtom()
			if !okR {
				return nil, false
			}
			l = &lrRatExpr{kind: lrRatMul, left: l, right: r}
		} else if p.eatStr("/") {
			r, okR := p.parseAtom()
			if !okR {
				return nil, false
			}
			l = &lrRatExpr{kind: lrRatDiv, left: l, right: r}
		} else {
			break
		}
	}
	return l, true
}

func (p *lrRatParser) parseAtom() (*lrRatExpr, bool) {
	p.skipWS()
	if p.eatStr("-") {
		in, ok := p.parseAtom()
		if !ok {
			return nil, false
		}
		return &lrRatExpr{kind: lrRatNeg, left: in}, true
	}
	if p.eatStr("(") {
		save := p.pos
		if p.eatStr("Rat.ofInt") && p.eatStr("(") && p.eatStr("Int.ofNat") {
			a, b, okL := p.parseLinNat()
			if okL && p.eatStr(")") && p.eatStr(")") {
				return &lrRatExpr{kind: lrRatOfNat, aCoef: a, bCoef: b}, true
			}
			p.pos = save
		}
		if v, okI := p.parseInt64(); okI && p.eatStr(":") && p.eatStr("Rat") && p.eatStr(")") {
			return &lrRatExpr{kind: lrRatConst, val: big.NewRat(v, 1)}, true
		}
		p.pos = save
		inner, ok := p.parseAdd()
		if !ok || !p.eatStr(")") {
			return nil, false
		}
		return inner, true
	}
	if p.eatStr("Rat.ofInt") && p.eatStr("(") && p.eatStr("Int.ofNat") {
		a, b, okL := p.parseLinNat()
		if !okL || !p.eatStr(")") {
			return nil, false
		}
		return &lrRatExpr{kind: lrRatOfNat, aCoef: a, bCoef: b}, true
	}
	if v, ok := p.parseInt64(); ok {
		return &lrRatExpr{kind: lrRatConst, val: big.NewRat(v, 1)}, true
	}
	return nil, false
}

func parseLRRatExpr(src, nVar string) (*lrRatExpr, bool) {
	p := &lrRatParser{s: strings.TrimSpace(src), nVar: nVar}
	e, ok := p.parseAdd()
	if !ok {
		return nil, false
	}
	p.skipWS()
	if p.pos != len(p.s) {
		return nil, false
	}
	return e, true
}

func lrPolyPosOnNat(p *ratPoly) bool {
	if len(p.terms) == 0 {
		return false
	}
	c0 := p.terms[monoKey(make([]int, len(p.vars)))]
	if c0 == nil || c0.Sign() <= 0 {
		return false
	}
	return rfPolyAllCoeffsNonneg(p)
}

func synthLetRecRatInduction(stmt string) (string, bool) {
	norm := strings.ReplaceAll(stmt, "\r\n", "\n")
	idx := strings.Index(norm, "let rec ")
	if idx < 0 {
		return "", false
	}
	rest := strings.TrimSpace(norm[idx+len("let rec "):])
	faIdx := strings.Index(rest, "∀")
	if faIdx < 0 {
		return "", false
	}
	defPart := strings.TrimSpace(strings.TrimSuffix(strings.TrimSpace(rest[:faIdx]), ";"))
	goalPart := strings.TrimSpace(rest[faIdx+len("∀"):])

	colonIdx := strings.IndexByte(defPart, ':')
	if colonIdx <= 0 {
		return "", false
	}
	fnName := strings.TrimSpace(defPart[:colonIdx])
	afterColon := strings.TrimSpace(defPart[colonIdx+1:])
	if !strings.HasPrefix(afterColon, "Nat → Rat") && !strings.HasPrefix(afterColon, "Nat -> Rat") {
		return "", false
	}
	arms := strings.Split(afterColon, "|")
	if len(arms) != 3 {
		return "", false
	}
	arm0 := strings.TrimSpace(arms[1])
	arm1 := strings.TrimSpace(arms[2])
	if !strings.HasPrefix(arm0, "0 =>") {
		return "", false
	}
	baseRaw := strings.TrimSpace(strings.TrimPrefix(arm0, "0 =>"))
	arrowIdx := strings.Index(arm1, "=>")
	if arrowIdx <= 0 {
		return "", false
	}
	pat1 := strings.TrimSpace(arm1[:arrowIdx])
	stepRaw := strings.TrimSpace(arm1[arrowIdx+2:])
	patParts := strings.Split(pat1, "+")
	if len(patParts) != 2 || strings.TrimSpace(patParts[1]) != "1" {
		return "", false
	}
	kVar := strings.TrimSpace(patParts[0])

	recCall := fnName + " " + kVar
	isMul := false
	var termRaw string
	stepOnLeft := false
	switch {
	case strings.HasPrefix(stepRaw, recCall+" + "):
		termRaw = strings.TrimSpace(strings.TrimPrefix(stepRaw, recCall+" + "))
		stepOnLeft = true
	case strings.HasPrefix(stepRaw, recCall+" * "):
		termRaw = strings.TrimSpace(strings.TrimPrefix(stepRaw, recCall+" * "))
		isMul = true
		stepOnLeft = true
	case strings.HasSuffix(stepRaw, " + "+recCall):
		termRaw = strings.TrimSpace(strings.TrimSuffix(stepRaw, " + "+recCall))
	case strings.HasSuffix(stepRaw, " * "+recCall):
		termRaw = strings.TrimSpace(strings.TrimSuffix(stepRaw, " * "+recCall))
		isMul = true
	default:
		return "", false
	}

	commaIdx := strings.IndexByte(goalPart, ',')
	if commaIdx <= 0 {
		return "", false
	}
	binder := strings.Trim(strings.TrimSpace(goalPart[:commaIdx]), "()")
	bParts := strings.Split(binder, ":")
	if len(bParts) != 2 || strings.TrimSpace(bParts[1]) != "Nat" {
		return "", false
	}
	nVar := strings.TrimSpace(bParts[0])
	eqPart := strings.TrimSpace(goalPart[commaIdx+1:])
	eqIdx := strings.IndexByte(eqPart, '=')
	if eqIdx <= 0 {
		return "", false
	}
	lhsGoal := strings.TrimSpace(eqPart[:eqIdx])
	rhsGoal := strings.TrimSpace(eqPart[eqIdx+1:])
	if lhsGoal != fnName+" "+nVar {
		return "", false
	}

	baseExpr, okB := parseLRRatExpr(baseRaw, kVar)
	termExpr, okT := parseLRRatExpr(termRaw, kVar)
	closedExpr, okC := parseLRRatExpr(rhsGoal, nVar)
	if !okB || !okT || !okC {
		return "", false
	}

	// Exact *big.Rat numerical soundness guard for n = 0..12.
	cur := baseExpr.eval(0)
	if cur.Cmp(closedExpr.eval(0)) != 0 {
		return "", false
	}
	for n := int64(0); n < 12; n++ {
		tv := termExpr.eval(n)
		if isMul {
			cur = new(big.Rat).Mul(cur, tv)
		} else {
			cur = new(big.Rat).Add(cur, tv)
		}
		if cur.Cmp(closedExpr.eval(n+1)) != 0 {
			return "", false
		}
	}

	// Exact Q(_rn) symbolic verification of step identity and denominator positivity for _rn >= 0.
	symVar := "_rn"
	fClosed, densClosed, okFC := closedExpr.toSymFrac(symVar)
	fClosedNext, densNext, okFN := closedExpr.shift(1).toSymFrac(symVar)
	fTerm, densTerm, okFT := termExpr.toSymFrac(symVar)
	if !okFC || !okFN || !okFT {
		return "", false
	}
	var allDens []*ratPoly
	allDens = append(allDens, densClosed...)
	allDens = append(allDens, densNext...)
	allDens = append(allDens, densTerm...)
	for _, dp := range allDens {
		if !lrPolyPosOnNat(dp) {
			return "", false
		}
	}
	var fLHS rfSymFrac
	if isMul {
		fLHS = rfFracMul(fClosed, fTerm, nil)
	} else {
		fLHS = rfFracAdd(fClosed, fTerm, nil)
	}
	diffStep := rfFracSub(fLHS, fClosedNext, nil)
	if !rfPolyIsZero(diffStep.num) {
		return "", false
	}

	var stepLHS *rfExpr
	if isMul {
		stepLHS = &rfExpr{kind: rfeMul, left: closedExpr.toRFExpr("_rx"), right: termExpr.toRFExpr("_rx")}
	} else {
		stepLHS = &rfExpr{kind: rfeAdd, left: closedExpr.toRFExpr("_rx"), right: termExpr.toRFExpr("_rx")}
	}
	stepRHS := closedExpr.shift(1).toRFExpr("_rx")
	stepRatStmt := fmt.Sprintf("∀ (_rx : Rat), (0 : Rat) ≤ _rx → %s = %s", rfRenderExpr(stepLHS), rfRenderExpr(stepRHS))
	stepRatProof, okSR := SynthesizeRatFieldProof(stepRatStmt)
	if !okSR {
		return "", false
	}

	var stepExprStr string
	if isMul {
		if stepOnLeft {
			stepExprStr = fmt.Sprintf("_f %s * %s", kVar, termRaw)
		} else {
			stepExprStr = fmt.Sprintf("%s * _f %s", termRaw, kVar)
		}
	} else {
		if stepOnLeft {
			stepExprStr = fmt.Sprintf("_f %s + %s", kVar, termRaw)
		} else {
			stepExprStr = fmt.Sprintf("%s + _f %s", termRaw, kVar)
		}
	}

	// Collect exact nonnegative integer constants used in base/zero and succ expressions so zero simp args go unused.
	collectConst := func(e *lrRatExpr, out map[int64]bool) {
		var walk func(*lrRatExpr)
		walk = func(cur *lrRatExpr) {
			if cur == nil {
				return
			}
			if cur.kind == lrRatOfNat {
				out[cur.bCoef] = true
				return
			}
			walk(cur.left)
			walk(cur.right)
		}
		walk(e)
	}
	zeroConsts := make(map[int64]bool)
	collectConst(closedExpr, zeroConsts)
	succConsts := make(map[int64]bool)
	collectConst(termExpr, succConsts)
	collectConst(closedExpr, succConsts)
	collectConst(closedExpr.shift(1), succConsts)

	var zeroConstKeys []int64
	for c := range zeroConsts {
		if c >= 0 && c <= 8 {
			zeroConstKeys = append(zeroConstKeys, c)
		}
	}
	sort.Slice(zeroConstKeys, func(i, j int) bool { return zeroConstKeys[i] < zeroConstKeys[j] })
	var succConstKeys []int64
	for c := range succConsts {
		if c >= 1 && c <= 8 && c == 1 {
			succConstKeys = append(succConstKeys, c)
		}
	}
	sort.Slice(succConstKeys, func(i, j int) bool { return succConstKeys[i] < succConstKeys[j] })

	var sb strings.Builder
	sb.WriteString("have _rf_step : " + stepRatStmt + " := by\n")
	sb.WriteString(indentBlock(stepRatProof, "  "))
	sb.WriteByte('\n')
	sb.WriteString("have _rf_cast_add : ∀ (_a _b : Nat), Rat.ofInt (Int.ofNat (_a + _b)) = Rat.ofInt (Int.ofNat _a) + Rat.ofInt (Int.ofNat _b) := by\n")
	sb.WriteString("  intro _a _b\n")
	sb.WriteString("  have _hi : Int.ofNat (_a + _b) = Int.ofNat _a + Int.ofNat _b := rfl\n")
	sb.WriteString("  rw [_hi]; exact Rat.intCast_add (Int.ofNat _a) (Int.ofNat _b)\n")
	sb.WriteString("have _rf_cast_nn : ∀ (_a : Nat), (0 : Rat) ≤ Rat.ofInt (Int.ofNat _a) := by\n")
	sb.WriteString("  intro _a\n")
	sb.WriteString("  induction _a with\n")
	sb.WriteString("  | zero => show (0 : Rat) ≤ (0 : Rat); exact Rat.le_refl\n")
	sb.WriteString("  | succ _m _ih =>\n")
	sb.WriteString("    rw [_rf_cast_add _m 1]\n")
	sb.WriteString("    exact Rat.add_nonneg _ih (by decide : (0 : Rat) ≤ Rat.ofInt (Int.ofNat 1))\n")
	fmt.Fprintf(&sb, "have _rf_main : ∀ (_f : Nat → Rat), _f 0 = %s → (∀ (%s : Nat), _f (%s + 1) = %s) → ∀ (%s : Nat), _f %s = %s := by\n",
		baseRaw, kVar, kVar, stepExprStr, nVar, nVar, rhsGoal)
	fmt.Fprintf(&sb, "  intro _f _h0 _hstep %s\n", nVar)
	fmt.Fprintf(&sb, "  induction %s with\n", nVar)
	sb.WriteString("  | zero =>\n")
	sb.WriteString("    rw [_h0]\n")
	sb.WriteString("    simp only [Nat.zero_add]\n")
	var zArgs []string
	for _, c := range zeroConstKeys {
		nm := fmt.Sprintf("_hz%d", c)
		fmt.Fprintf(&sb, "    have %s : Rat.ofInt (Int.ofNat %d) = (%d : Rat) := rfl\n", nm, c, c)
		zArgs = append(zArgs, nm)
	}
	if len(zArgs) > 0 {
		fmt.Fprintf(&sb, "    rw [%s]; try (first | rfl | grind)\n", strings.Join(zArgs, ", "))
	} else {
		sb.WriteString("    try (first | rfl | grind)\n")
	}
	fmt.Fprintf(&sb, "  | succ %s _ih =>\n", kVar)
	fmt.Fprintf(&sb, "    rw [_hstep %s, _ih]\n", kVar)
	fmt.Fprintf(&sb, "    have _hnn : (0 : Rat) ≤ Rat.ofInt (Int.ofNat %s) := _rf_cast_nn %s\n", kVar, kVar)
	fmt.Fprintf(&sb, "    have _hs := _rf_step (Rat.ofInt (Int.ofNat %s)) _hnn\n", kVar)
	sb.WriteString("    have _hc1 : Rat.ofInt (Int.ofNat 1) = (1 : Rat) := rfl\n")
	sb.WriteString("    simp only [Nat.add_assoc, _rf_cast_add, _hc1] at _hs ⊢\n")
	sb.WriteString("    have _h11 : (1 : Rat) + (1 : Rat) = (2 : Rat) := by grind\n")
	sb.WriteString("    simp only [_h11] at _hs ⊢\n")
	sb.WriteString("    first | exact _hs | grind\n")
	sb.WriteString("apply _rf_main\n")
	sb.WriteString("· rfl\n")
	sb.WriteString("· intro _; rfl")
	return sb.String(), true
}

// ============================================================================
// Section 11: Wave 2 General Upgrades — Signed 4-Term AM-GM, Titu/Engel,
// Unit-Product Swap & Homogenizing Denom, Simplex Tangent-Line, Additive Denom
// Split, Multilinear Box Interpolation, and Piecewise Let-If Simplex Certifier
// ============================================================================

// synthRatSignedFourTermAMGM proves A^2 + B^2 + C^2 + D^2 ± 4*M ≥ 0 over Rat
// by case-splitting on the sign of the common monomial factor G.
func synthRatSignedFourTermAMGM(redP *ratPoly, targetExpr string, outerScale *big.Rat, strict bool, env *rfHypEnv) (rfPolyCert, bool) {
	if strict {
		return rfPolyCert{}, false
	}
	m, ok := matchSignedFourTermAMGM(redP)
	if !ok {
		return rfPolyCert{}, false
	}
	totScale := new(big.Rat).Mul(outerScale, m.scale)
	if totScale.Sign() <= 0 {
		return rfPolyCert{}, false
	}
	aE := formatMonomialExpr(redP.vars, m.A, nil)
	bE := formatMonomialExpr(redP.vars, m.B, nil)
	cE := formatMonomialExpr(redP.vars, m.C, nil)
	dE := formatMonomialExpr(redP.vars, m.D, nil)
	gE := formatMonomialExpr(redP.vars, m.G, nil)
	uE := formatMonomialExpr(redP.vars, m.U, nil)
	vE := formatMonomialExpr(redP.vars, m.V, nil)

	posOp1, posOp2 := "-", "-"
	negOp1, negOp2 := "+", "+"
	if !m.negSign {
		posOp2 = "+"
		negOp2 = "-"
	}
	lhsStr := targetExpr
	if totScale.Cmp(big.NewRat(1, 1)) != 0 {
		sStr := rfFormatConstRat(totScale)
		lhsStr = fmt.Sprintf("(%s * (%s))", sStr, targetExpr)
	}
	rhsPos := fmt.Sprintf("((%s %s %s) * (%s %s %s) + (%s %s %s) * (%s %s %s) + 2 * (%s) * ((%s %s %s) * (%s %s %s)))",
		aE, posOp1, bE, aE, posOp1, bE,
		cE, posOp1, dE, cE, posOp1, dE,
		gE, uE, posOp2, vE, uE, posOp2, vE)
	rhsNeg := fmt.Sprintf("((%s %s %s) * (%s %s %s) + (%s %s %s) * (%s %s %s) + 2 * (-(%s)) * ((%s %s %s) * (%s %s %s)))",
		aE, negOp1, bE, aE, negOp1, bE,
		cE, negOp1, dE, cE, negOp1, dE,
		gE, uE, negOp2, vE, uE, negOp2, vE)

	env.needSq = true
	pn := freshLocalName("_h4am", env.used)
	hscaled := freshLocalName("_h4sc", env.used)
	hg := freshLocalName("_h4g", env.used)
	var lines []string
	lines = append(lines, fmt.Sprintf("have %s : (0 : Rat) ≤ %s := by", hscaled, lhsStr))
	lines = append(lines, fmt.Sprintf("  rcases @Rat.le_total 0 (%s) with %s | %s", gE, hg, hg))
	lines = append(lines, fmt.Sprintf("  · have _hid : %s = %s := by grind only", lhsStr, rhsPos))
	lines = append(lines, fmt.Sprintf("    have _s1 := %s (%s %s %s)", env.hsqName, aE, posOp1, bE))
	lines = append(lines, fmt.Sprintf("    have _s2 := %s (%s %s %s)", env.hsqName, cE, posOp1, dE))
	lines = append(lines, fmt.Sprintf("    have _s3 := %s (%s %s %s)", env.hsqName, uE, posOp2, vE))
	lines = append(lines, fmt.Sprintf("    have _t3 := Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 2) %s) _s3", hg))
	lines = append(lines, "    exact _hid.symm ▸ Rat.add_nonneg (Rat.add_nonneg _s1 _s2) _t3")
	lines = append(lines, fmt.Sprintf("  · have _hid : %s = %s := by grind only", lhsStr, rhsNeg))
	lines = append(lines, fmt.Sprintf("    have _hgn : (0 : Rat) ≤ -(%s) := by grind", gE))
	lines = append(lines, fmt.Sprintf("    have _s1 := %s (%s %s %s)", env.hsqName, aE, negOp1, bE))
	lines = append(lines, fmt.Sprintf("    have _s2 := %s (%s %s %s)", env.hsqName, cE, negOp1, dE))
	lines = append(lines, fmt.Sprintf("    have _s3 := %s (%s %s %s)", env.hsqName, uE, negOp2, vE))
	lines = append(lines, "    have _t3 := Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 2) _hgn) _s3")
	lines = append(lines, "    exact _hid.symm ▸ Rat.add_nonneg (Rat.add_nonneg _s1 _s2) _t3")

	if totScale.Cmp(big.NewRat(1, 1)) == 0 {
		lines = append(lines, fmt.Sprintf("have %s : (0 : Rat) ≤ %s := %s", pn, targetExpr, hscaled))
	} else {
		invStr := rfFormatConstRat(new(big.Rat).Inv(totScale))
		sStr := rfFormatConstRat(totScale)
		lines = append(lines, fmt.Sprintf("have %s : (0 : Rat) ≤ %s := by", pn, targetExpr))
		lines = append(lines, fmt.Sprintf("  have _hm := Rat.mul_nonneg (by grind : (0 : Rat) ≤ %s) %s", invStr, hscaled))
		lines = append(lines, fmt.Sprintf("  have _heq : %s * (%s * (%s)) = %s := by grind", invStr, sStr, targetExpr, targetExpr))
		lines = append(lines, "  exact _heq ▸ _hm")
	}
	return rfPolyCert{bodyLines: lines, proofName: pn}, true
}

// rfMatchSquareNumerator checks if e is `u ^ 2` or `u * u` or a square rational constant `c^2`.
func rfMatchSquareNumerator(e *rfExpr) (*rfExpr, bool) {
	if e == nil {
		return nil, false
	}
	switch e.kind {
	case rfePow:
		if e.exp == 2 {
			return e.left, true
		}
		if e.exp > 2 && e.exp%2 == 0 {
			return &rfExpr{kind: rfePow, left: e.left, exp: e.exp / 2}, true
		}
	case rfeMul:
		if rfRenderExpr(e.left) == rfRenderExpr(e.right) {
			return e.left, true
		}
	case rfeConst:
		if e.val.Sign() >= 0 {
			sr := new(big.Int).Sqrt(e.val)
			if new(big.Int).Mul(sr, sr).Cmp(e.val) == 0 {
				return &rfExpr{kind: rfeConst, val: sr}, true
			}
		}
	}
	return nil, false
}

// synthRatTituEngel proves `loExpr ≤ ∑_{i=1}^k u_i^2 / d_i` via k-1 folds of
// Titu's Lemma `(u + v)^2 / (d1 + d2) ≤ u^2 / d1 + v^2 / d2` for `d_i > 0`,
// reducing the target to `loExpr ≤ (∑ u_i)^2 / (∑ d_i)`.
func synthRatTituEngel(parsed *rfParsedStmt, loExpr, hiExpr *rfExpr, strict bool, env *rfHypEnv) (string, bool) {
	if strict {
		return "", false
	}
	terms := rfFlattenAddExpr(hiExpr)
	if len(terms) < 2 || len(terms) > 12 {
		return "", false
	}
	type tituTerm struct {
		u    *rfExpr
		d    *rfExpr
		dPol *ratPoly
	}
	var ts []tituTerm
	for _, t := range terms {
		if t.kind != rfeDiv {
			return "", false
		}
		u, okU := rfMatchSquareNumerator(t.left)
		if !okU {
			return "", false
		}
		df, _, okD := rfExprToSymFrac(t.right, parsed.vars)
		if !okD {
			return "", false
		}
		if c1, isOne := rfPolyIsConst(df.den); !isOne || c1.Cmp(big.NewRat(1, 1)) != 0 {
			return "", false
		}
		ts = append(ts, tituTerm{u: u, d: t.right, dPol: df.num})
	}

	// Verify every denominator is strictly positive under env.
	denPosProofs := make([]string, len(ts))
	var denSetupLines []string
	for i, t := range ts {
		pn, lines, okP := env.certifyPolyPos(t.dPol, rfRenderExpr(t.d))
		if !okP {
			return "", false
		}
		denPosProofs[i] = pn
		denSetupLines = append(denSetupLines, lines...)
	}

	// Build summed numerator `U = ∑ u_i` and denominator `D = ∑ d_i`.
	sumU := ts[0].u
	sumD := ts[0].d
	for i := 1; i < len(ts); i++ {
		sumU = &rfExpr{kind: rfeAdd, left: sumU, right: ts[i].u}
		sumD = &rfExpr{kind: rfeAdd, left: sumD, right: ts[i].d}
	}
	// Check exact rational lower bound: `loExpr ≤ (sumU)^2 / sumD`.
	engelLHS := &rfExpr{kind: rfeDiv, left: &rfExpr{kind: rfePow, left: sumU, exp: 2}, right: sumD}
	var hypPrefix strings.Builder
	for _, h := range parsed.hyps {
		fmt.Fprintf(&hypPrefix, "%s → ", rfRenderCmp(h.cmp))
	}
	subStmt := fmt.Sprintf("∀ (%s : Rat), %s%s ≤ %s",
		strings.Join(parsed.vars, " "), hypPrefix.String(), rfRenderExpr(loExpr), rfRenderExpr(engelLHS))
	subParsed, okSP := parseRatFieldStmt(subStmt)
	if !okSP || !rfSoundnessCheck(subParsed, false) {
		return "", false
	}
	// Avoid infinite recursion if loExpr == engelLHS (check directly via field identity or clear!).
	var subProof string
	var okSub bool
	eqStmt := fmt.Sprintf("∀ (%s : Rat), %s%s = %s",
		strings.Join(parsed.vars, " "), hypPrefix.String(), rfRenderExpr(loExpr), rfRenderExpr(engelLHS))
	if eqP, okE := parseRatFieldStmt(eqStmt); okE && rfSoundnessCheck(eqP, true) {
		if idPr, okID := synthRatFieldIdentity(eqP); okID {
			subProof = fmt.Sprintf("have _hred_eq : %s := by\n%s\nintro %s %s\nexact (_hred_eq %s %s) ▸ Rat.le_refl",
				eqStmt, indentBlock(idPr, "  "),
				strings.Join(parsed.vars, " "), strings.Join(parsed.topHypNames, " "),
				strings.Join(parsed.vars, " "), strings.Join(parsed.topHypNames, " "))
			okSub = true
		}
	}
	if !okSub {
		// Prevent re-entering Titu on a single fraction.
		subProof, okSub = synthRatFieldInequalityNoTitu(subParsed)
	}
	if !okSub {
		return "", false
	}

	hTitu := freshLocalName("_htitu", env.used)
	hRed := freshLocalName("_hred", env.used)
	var sb strings.Builder
	fmt.Fprintf(&sb, "have %s : ∀ (_u _v _d1 _d2 : Rat), (0 : Rat) < _d1 → (0 : Rat) < _d2 → (_u + _v) ^ 2 / (_d1 + _d2) ≤ _u ^ 2 / _d1 + _v ^ 2 / _d2 := by\n", hTitu)
	sb.WriteString("  intro _u _v _d1 _d2 _hd1 _hd2\n")
	sb.WriteString("  have _hds : (0 : Rat) < _d1 + _d2 := by grind\n")
	sb.WriteString("  have _hp : (0 : Rat) < _d1 * _d2 * (_d1 + _d2) := Rat.mul_pos (Rat.mul_pos _hd1 _hd2) _hds\n")
	sb.WriteString("  have _hsq : (0 : Rat) ≤ (_u * _d2 - _v * _d1) * (_u * _d2 - _v * _d1) := by\n")
	sb.WriteString("    rcases @Rat.le_total 0 (_u * _d2 - _v * _d1) with _h | _h\n")
	sb.WriteString("    · exact Rat.mul_nonneg _h _h\n")
	sb.WriteString("    · have _hm := Rat.mul_nonneg (by grind : (0 : Rat) ≤ -(_u * _d2 - _v * _d1)) (by grind : (0 : Rat) ≤ -(_u * _d2 - _v * _d1)); grind\n")
	sb.WriteString("  have _hdiff : (_u ^ 2 / _d1 + _v ^ 2 / _d2) - (_u + _v) ^ 2 / (_d1 + _d2) = ((_u * _d2 - _v * _d1) * (_u * _d2 - _v * _d1)) / (_d1 * _d2 * (_d1 + _d2)) := by\n")
	sb.WriteString("    have _n1 : _d1 ≠ 0 := Rat.ne_of_gt _hd1\n")
	sb.WriteString("    have _n2 : _d2 ≠ 0 := Rat.ne_of_gt _hd2\n")
	sb.WriteString("    have _n3 : _d1 + _d2 ≠ 0 := Rat.ne_of_gt _hds\n")
	sb.WriteString("    have _n4 : _d1 * _d2 * (_d1 + _d2) ≠ 0 := Rat.ne_of_gt _hp\n")
	sb.WriteString("    have _hmul : ((_u ^ 2 / _d1 + _v ^ 2 / _d2) - (_u + _v) ^ 2 / (_d1 + _d2)) * (_d1 * _d2 * (_d1 + _d2)) = (_u * _d2 - _v * _d1) * (_u * _d2 - _v * _d1) := by\n")
	sb.WriteString("      have _e1 : _u ^ 2 / _d1 * _d1 = _u ^ 2 := by rw [Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel _d1 _n1, Rat.mul_one]\n")
	sb.WriteString("      have _e2 : _v ^ 2 / _d2 * _d2 = _v ^ 2 := by rw [Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel _d2 _n2, Rat.mul_one]\n")
	sb.WriteString("      have _e3 : (_u + _v) ^ 2 / (_d1 + _d2) * (_d1 + _d2) = (_u + _v) ^ 2 := by rw [Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel (_d1 + _d2) _n3, Rat.mul_one]\n")
	sb.WriteString("      grind\n")
	sb.WriteString("    have _hdiv_c : ∀ _a _b : Rat, _b ≠ 0 → _a * _b / _b = _a := fun _a _b _hb => by rw [Rat.div_def, Rat.mul_assoc, Rat.mul_inv_cancel _ _hb, Rat.mul_one]\n    exact (_hdiv_c _ _ _n4).symm.trans (congrArg (· / _) _hmul)\n")
	sb.WriteString("  have _hqnn : (0 : Rat) ≤ ((_u * _d2 - _v * _d1) * (_u * _d2 - _v * _d1)) / (_d1 * _d2 * (_d1 + _d2)) := by\n")
	sb.WriteString("    rw [Rat.div_def]; exact Rat.mul_nonneg _hsq (Rat.le_of_lt (Rat.inv_pos.mpr _hp))\n")
	sb.WriteString("  have _hsub : (0 : Rat) ≤ (_u ^ 2 / _d1 + _v ^ 2 / _d2) - (_u + _v) ^ 2 / (_d1 + _d2) := _hdiff.symm ▸ _hqnn\n")
	sb.WriteString("  grind\n")
	fmt.Fprintf(&sb, "have %s : %s := by\n", hRed, subStmt)
	sb.WriteString(indentBlock(subProof, "  ") + "\n")
	sb.WriteString(env.emitHelperLemmas())
	if len(parsed.topHypNames) > 0 {
		fmt.Fprintf(&sb, "intro %s %s\n", strings.Join(parsed.vars, " "), strings.Join(parsed.topHypNames, " "))
	} else {
		fmt.Fprintf(&sb, "intro %s\n", strings.Join(parsed.vars, " "))
	}
	for _, rc := range parsed.rcasesLines {
		sb.WriteString(rc + "\n")
	}
	for _, ln := range env.setupLines {
		sb.WriteString(ln + "\n")
	}
	for _, ln := range denSetupLines {
		sb.WriteString(ln + "\n")
	}

	// Normalize each term `t.left / t.right` to `u^2 / d` if `t.left` was written `u*u` or `c`.
	termNorms := make([]string, len(ts))
	for i, t := range ts {
		canon := fmt.Sprintf("(%s) ^ 2 / (%s)", rfRenderExpr(t.u), rfRenderExpr(t.d))
		orig := rfRenderExpr(terms[i])
		if canon != orig {
			tn := freshLocalName(fmt.Sprintf("_htn%d", i), env.used)
			fmt.Fprintf(&sb, "have %s : %s = %s := by grind\n", tn, canon, orig)
			termNorms[i] = tn
		}
	}

	// Fold Titu left-to-right across ts[0..k-1].
	accU := rfRenderExpr(ts[0].u)
	accD := rfRenderExpr(ts[0].d)
	accDPos := denPosProofs[0]
	accSum := fmt.Sprintf("(%s) ^ 2 / (%s)", accU, accD)
	accProof := freshLocalName("_hacc", env.used)
	fmt.Fprintf(&sb, "have %s : (%s) ^ 2 / (%s) ≤ %s := Rat.le_refl\n", accProof, accU, accD, accSum)
	for i := 1; i < len(ts); i++ {
		ui := rfRenderExpr(ts[i].u)
		di := rfRenderExpr(ts[i].d)
		newU := fmt.Sprintf("(%s + %s)", accU, ui)
		newD := fmt.Sprintf("(%s + %s)", accD, di)
		newDPos := freshLocalName(fmt.Sprintf("_hdpos%d", i), env.used)
		stepPr := freshLocalName(fmt.Sprintf("_htstep%d", i), env.used)
		nextAcc := freshLocalName(fmt.Sprintf("_hacc%d", i), env.used)
		newSum := fmt.Sprintf("%s + (%s) ^ 2 / (%s)", accSum, ui, di)
		fmt.Fprintf(&sb, "have %s : (0 : Rat) < %s := by grind\n", newDPos, newD)
		fmt.Fprintf(&sb, "have %s := %s (%s) (%s) (%s) (%s) %s %s\n", stepPr, hTitu, accU, ui, accD, di, accDPos, denPosProofs[i])
		fmt.Fprintf(&sb, "have %s : (%s) ^ 2 / (%s) ≤ %s := Rat.le_trans %s (Rat.add_le_add_right.mpr %s)\n", nextAcc, newU, newD, newSum, stepPr, accProof)
		accU, accD, accDPos, accSum, accProof = newU, newD, newDPos, newSum, nextAcc
	}
	var args string
	if len(parsed.topHypNames) > 0 {
		args = strings.Join(parsed.vars, " ") + " " + strings.Join(parsed.topHypNames, " ")
	} else {
		args = strings.Join(parsed.vars, " ")
	}
	fmt.Fprintf(&sb, "have _hlo := %s %s\n", hRed, args)
	fmt.Fprintf(&sb, "have _hchain : %s ≤ %s := Rat.le_trans _hlo %s\n", rfRenderExpr(loExpr), accSum, accProof)
	sb.WriteString("have _heq_rhs : " + accSum + " = " + rfRenderExpr(hiExpr) + " := by grind\n")
	sb.WriteString("exact _heq_rhs ▸ _hchain")
	return sb.String(), true
}

func synthRatFieldInequalityNoTitu(parsed *rfParsedStmt) (string, bool) {
	var loExpr, hiExpr *rfExpr
	var strict bool
	switch parsed.conc.op {
	case rfOpLe:
		loExpr, hiExpr, strict = parsed.conc.left, parsed.conc.right, false
	case rfOpGe:
		loExpr, hiExpr, strict = parsed.conc.right, parsed.conc.left, false
	case rfOpLt:
		loExpr, hiExpr, strict = parsed.conc.left, parsed.conc.right, true
	case rfOpGt:
		loExpr, hiExpr, strict = parsed.conc.right, parsed.conc.left, true
	default:
		return "", false
	}
	env := newRFHypEnv(parsed)
	comp := newRFFracCompiler(env, true)
	diffExpr := &rfExpr{kind: rfeSub, left: hiExpr, right: loExpr}
	cf, ok := comp.compile(diffExpr)
	if !ok {
		return "", false
	}
	polyCert, okCert := certifyRatPolySign(cf.numPoly, cf.numStr, strict, env)
	if !okCert {
		return "", false
	}
	hFinName := freshLocalName("_hfin", env.used)
	var hFinDef string
	if strict {
		hFinDef = fmt.Sprintf("have %s : ∀ _u _v : Rat, (0 : Rat) < _v - _u → _u < _v := by intro _u _v _h; grind\n", hFinName)
	} else {
		hFinDef = fmt.Sprintf("have %s : ∀ _u _v : Rat, (0 : Rat) ≤ _v - _u → _u ≤ _v := by intro _u _v _h; grind\n", hFinName)
	}
	var tailLines []string
	var finalLine string
	if cf.isPoly {
		finalLine = fmt.Sprintf("exact %s _ _ %s", hFinName, polyCert.proofName)
	} else {
		hqName := freshLocalName("_hq", env.used)
		if strict {
			tailLines = append(tailLines, fmt.Sprintf("have %s := %s _ _ %s %s", hqName, comp.use("pos"), cf.denProof, polyCert.proofName))
		} else {
			tailLines = append(tailLines, fmt.Sprintf("have %s := %s _ _ %s %s", hqName, comp.use("nonneg"), cf.denProof, polyCert.proofName))
		}
		if cf.eqProof != "" {
			finalLine = fmt.Sprintf("exact %s _ _ (%s.symm ▸ %s)", hFinName, cf.eqProof, hqName)
		} else {
			finalLine = fmt.Sprintf("exact %s _ _ %s", hFinName, hqName)
		}
	}
	var sb strings.Builder
	for _, tl := range polyCert.topLemmas {
		sb.WriteString(tl)
		if !strings.HasSuffix(tl, "\n") {
			sb.WriteByte('\n')
		}
	}
	sb.WriteString(env.emitHelperLemmas())
	sb.WriteString(comp.emitFractionLemmas())
	sb.WriteString(hFinDef)
	if len(parsed.topHypNames) > 0 {
		fmt.Fprintf(&sb, "intro %s %s\n", strings.Join(parsed.vars, " "), strings.Join(parsed.topHypNames, " "))
	} else {
		fmt.Fprintf(&sb, "intro %s\n", strings.Join(parsed.vars, " "))
	}
	for _, rc := range parsed.rcasesLines {
		sb.WriteString(rc + "\n")
	}
	for _, ln := range env.setupLines {
		sb.WriteString(ln + "\n")
	}
	for _, ln := range comp.lines {
		sb.WriteString(ln + "\n")
	}
	for _, ln := range polyCert.bodyLines {
		sb.WriteString(ln + "\n")
	}
	for _, ln := range tailLines {
		sb.WriteString(ln + "\n")
	}
	sb.WriteString(finalLine)
	return sb.String(), true
}

// synthUnitProductSwapSumGeN proves `∀ x_1..x_n > 0, ∏ x_i = 1 → n ≤ ∑ x_i^p`
// over Rat via pure swap-to-1 induction (`(1 - u)(v - 1) ≥ 0 ⇒ u + v ≥ 1 + u*v`)
// with zero square roots and zero degree blowup.
func synthUnitProductSwapSumGeN(parsed *rfParsedStmt, loExpr, hiExpr *rfExpr, strict bool, env *rfHypEnv) (string, bool) {
	if strict {
		return "", false
	}
	n := len(parsed.vars)
	if n < 2 || n > 8 {
		return "", false
	}
	for _, v := range parsed.vars {
		if _, ok := env.posVars[v]; !ok {
			return "", false
		}
	}
	var prodEqName string
	for _, ef := range env.eqPolys {
		if rfMatchUnitProdEq(ef.poly) {
			prodEqName = ef.proofName
			break
		}
	}
	if prodEqName == "" {
		return "", false
	}
	cVal, isC := rfEvalConstExpr(loExpr)
	if !isC || cVal.Cmp(big.NewRat(int64(n), 1)) > 0 || cVal.Sign() <= 0 {
		return "", false
	}
	// Check hiExpr is `∑_{i=0}^{n-1} x_i^p` (uniform positive power p).
	hiSym, _, okH := rfExprToSymFrac(hiExpr, parsed.vars)
	if !okH {
		return "", false
	}
	if c1, isOne := rfPolyIsConst(hiSym.den); !isOne || c1.Cmp(big.NewRat(1, 1)) != 0 {
		return "", false
	}
	if len(hiSym.num.terms) != n {
		return "", false
	}
	pow := -1
	for i := 0; i < n; i++ {
		found := false
		for k, c := range hiSym.num.terms {
			e := parseMonoKey(k, n)
			if e[i] > 0 {
				onlyI := true
				for j := 0; j < n; j++ {
					if j != i && e[j] != 0 {
						onlyI = false
						break
					}
				}
				if onlyI && c.Cmp(big.NewRat(1, 1)) == 0 {
					if pow == -1 {
						pow = e[i]
					} else if pow != e[i] {
						return "", false
					}
					found = true
					break
				}
			}
		}
		if !found {
			return "", false
		}
	}
	if pow < 1 || pow > 6 {
		return "", false
	}

	// Build swap-to-1 helper lemmas for k = 2..n:
	//   `∀ u_1..u_k > 0, ∏ u_i = 1 → (k : Rat) ≤ ∑ u_i`.
	var sb strings.Builder
	sb.WriteString("have _hup2 : ∀ _a _b : Rat, (0 : Rat) < _a → (0 : Rat) < _b → _a * _b = 1 → (2 : Rat) ≤ _a + _b := by\n")
	sb.WriteString("  intro _a _b _ha _hb _hp\n")
	sb.WriteString("  have _hsq : (0 : Rat) ≤ (_a - 1) * (_a - 1) := by\n")
	sb.WriteString("    rcases @Rat.le_total 0 (_a - 1) with _h | _h\n")
	sb.WriteString("    · exact Rat.mul_nonneg _h _h\n")
	sb.WriteString("    · have _hm := Rat.mul_nonneg (by grind : (0 : Rat) ≤ -(_a - 1)) (by grind : (0 : Rat) ≤ -(_a - 1)); grind\n")
	sb.WriteString("  have _hm : (_a + _b - 2) * _a = (_a - 1) * (_a - 1) := by grind\n")
	sb.WriteString("  have _hsub : (0 : Rat) ≤ _a + _b - 2 := by\n")
	sb.WriteString("    have _h := Rat.mul_nonneg (_hm.symm ▸ _hsq) (Rat.le_of_lt (Rat.inv_pos.mpr _ha))\n")
	sb.WriteString("    have _he : (_a + _b - 2) * _a * _a⁻¹ = _a + _b - 2 := by rw [Rat.mul_assoc, Rat.mul_inv_cancel _ (Rat.ne_of_gt _ha), Rat.mul_one]\n")
	sb.WriteString("    exact _he ▸ _h\n")
	sb.WriteString("  grind\n")
	sb.WriteString("have _hswap : ∀ _u _v : Rat, (_u ≤ 1 ∧ 1 ≤ _v) ∨ (_v ≤ 1 ∧ 1 ≤ _u) → 1 + _u * _v ≤ _u + _v := by\n")
	sb.WriteString("  intro _u _v _hs\n")
	sb.WriteString("  rcases _hs with ⟨_h1, _h2⟩ | ⟨_h1, _h2⟩\n")
	sb.WriteString("  · have _hm : (0 : Rat) ≤ (1 - _u) * (_v - 1) := Rat.mul_nonneg (by grind) (by grind)\n")
	sb.WriteString("    grind\n")
	sb.WriteString("  · have _hm : (0 : Rat) ≤ (1 - _v) * (_u - 1) := Rat.mul_nonneg (by grind) (by grind)\n")
	sb.WriteString("    grind\n")

	// Recursively emit _hup3 .. _hup<n>.
	for k := 3; k <= n; k++ {
		vs := make([]string, k)
		hs := make([]string, k)
		for i := 0; i < k; i++ {
			vs[i] = fmt.Sprintf("_x%d", i)
			hs[i] = fmt.Sprintf("_hp%d", i)
		}
		posHyps := make([]string, k)
		for i := 0; i < k; i++ {
			posHyps[i] = fmt.Sprintf("(0 : Rat) < %s", vs[i])
		}
		fmt.Fprintf(&sb, "have _hup%d : ∀ %s : Rat, %s → %s = 1 → (%d : Rat) ≤ %s := by\n",
			k, strings.Join(vs, " "), strings.Join(posHyps, " → "), strings.Join(vs, " * "), k, strings.Join(vs, " + "))
		fmt.Fprintf(&sb, "  intro %s %s _hprod\n", strings.Join(vs, " "), strings.Join(hs, " "))
		// Case split on whether vs[0] ≤ 1:
		// If vs[0] ≤ 1, some vs[j] (j >= 1) must be ≥ 1 (otherwise product < 1).
		// If 1 ≤ vs[0], some vs[j] (j >= 1) must be ≤ 1 (otherwise product > 1).
		emitCase := func(firstLeOne bool, basePad string) {
			oppCheck := "1 ≤ %s"
			if !firstLeOne {
				oppCheck = "%s ≤ 1"
			}
			pad := basePad
			for j := 1; j < k; j++ {
				cond := fmt.Sprintf(oppCheck, vs[j])
				fmt.Fprintf(&sb, "%sby_cases _hc%d : %s\n", pad, j, cond)
				remV := []string{fmt.Sprintf("(%s * %s)", vs[0], vs[j])}
				remP := []string{fmt.Sprintf("(Rat.mul_pos %s %s)", hs[0], hs[j])}
				for r := 1; r < k; r++ {
					if r != j {
						remV = append(remV, vs[r])
						remP = append(remP, hs[r])
					}
				}
				swPair := fmt.Sprintf("(_hswap %s %s ", vs[0], vs[j])
				if firstLeOne {
					swPair += fmt.Sprintf("(Or.inl ⟨_h0, _hc%d⟩))", j)
				} else {
					swPair += fmt.Sprintf("(Or.inr ⟨_hc%d, (by grind : 1 ≤ %s)⟩))", j, vs[0])
				}
				fmt.Fprintf(&sb, "%s· have _hpr' : %s = 1 := by grind\n", pad, strings.Join(remV, " * "))
				fmt.Fprintf(&sb, "%s  have _hih := _hup%d %s %s _hpr'\n", pad, k-1, strings.Join(remV, " "), strings.Join(remP, " "))
				fmt.Fprintf(&sb, "%s  have _hsw := %s\n", pad, swPair)
				fmt.Fprintf(&sb, "%s  grind\n", pad)
				fmt.Fprintf(&sb, "%s·\n", pad)
				pad += "  "
			}
			// All vs[1..k-1] lie strictly on the same side of 1 as vs[0]!
			cmpSym := "<"
			ineqFmt := "%s < 1"
			if !firstLeOne {
				cmpSym = ">"
				ineqFmt = "1 < %s"
			}
			_ = cmpSym
			fmt.Fprintf(&sb, "%shave _h1 : %s := by\n", pad, fmt.Sprintf(ineqFmt, strings.Join(vs, " * ")))
			accV := vs[0]
			for r := 1; r < k; r++ {
				nextV := fmt.Sprintf("(%s * %s)", accV, vs[r])
				fmt.Fprintf(&sb, "%s  have _p%d : %s := by\n", pad, r, fmt.Sprintf(ineqFmt, nextV))
				if r == 1 {
					fmt.Fprintf(&sb, "%s    have _m := Rat.mul_lt_mul_of_pos_left (by grind : %s) %s\n", pad, fmt.Sprintf(ineqFmt, vs[r]), hs[0])
				} else {
					fmt.Fprintf(&sb, "%s    have _m := Rat.mul_lt_mul_of_pos_right _p%d %s\n", pad, r-1, hs[r])
				}
				fmt.Fprintf(&sb, "%s    grind\n", pad)
				accV = nextV
			}
			fmt.Fprintf(&sb, "%s  grind\n", pad)
			fmt.Fprintf(&sb, "%sgrind\n", pad)
		}
		sb.WriteString("  rcases @Rat.le_total " + vs[0] + " 1 with _h0 | _h0\n")
		sb.WriteString("  ·\n")
		emitCase(true, "    ")
		sb.WriteString("  ·\n")
		emitCase(false, "    ")
	}

	sb.WriteString(env.emitHelperLemmas())
	if len(parsed.topHypNames) > 0 {
		fmt.Fprintf(&sb, "intro %s %s\n", strings.Join(parsed.vars, " "), strings.Join(parsed.topHypNames, " "))
	} else {
		fmt.Fprintf(&sb, "intro %s\n", strings.Join(parsed.vars, " "))
	}
	for _, rc := range parsed.rcasesLines {
		sb.WriteString(rc + "\n")
	}
	for _, ln := range env.setupLines {
		sb.WriteString(ln + "\n")
	}
	// Apply _hup<n> to x_i^p.
	if pow == 1 {
		var pArgs []string
		for _, v := range parsed.vars {
			pArgs = append(pArgs, env.posVars[v])
		}
		fmt.Fprintf(&sb, "have _hup := _hup%d %s %s (by grind : %s = 1)\n", n, strings.Join(parsed.vars, " "), strings.Join(pArgs, " "), strings.Join(parsed.vars, " * "))
		sb.WriteString("grind")
	} else {
		powVars := make([]string, n)
		powPos := make([]string, n)
		for i, v := range parsed.vars {
			powVars[i] = fmt.Sprintf("(%s ^ %d)", v, pow)
			pn := fmt.Sprintf("_hpw%d", i)
			acc := env.posVars[v]
			for t := 1; t < pow; t++ {
				acc = fmt.Sprintf("(Rat.mul_pos %s %s)", acc, env.posVars[v])
			}
			fmt.Fprintf(&sb, "have %s : (0 : Rat) < %s ^ %d := by grind only [Rat.mul_pos, %s]\n", pn, v, pow, env.posVars[v])
			_ = acc
			// Better: use exact term-mode Rat.mul_pos chain without grind guessing!
			powPos[i] = pn
		}
		// Replace the placeholder powPos lines with exact term-mode proofs.
		resStr := sb.String()
		for i, v := range parsed.vars {
			oldLn := fmt.Sprintf("have _hpw%d : (0 : Rat) < %s ^ %d := by grind only [Rat.mul_pos, %s]\n", i, v, pow, env.posVars[v])
			var fac string
			for t := 0; t < pow; t++ {
				if t == 0 {
					fac = env.posVars[v]
				} else {
					fac = fmt.Sprintf("(Rat.mul_pos %s %s)", fac, env.posVars[v])
				}
			}
			newLn := fmt.Sprintf("have _hpw%d : (0 : Rat) < %s ^ %d := by\n  have _pe : %s ^ %d = %s := by grind only\n  rw [_pe]; exact %s\n",
				i, v, pow, v, pow, strings.Repeat(v+" * ", pow-1)+v, fac)
			resStr = strings.Replace(resStr, oldLn, newLn, 1)
		}
		sb.Reset()
		sb.WriteString(resStr)
		fmt.Fprintf(&sb, "have _hprod_p : %s = 1 := by\n  have _he : %s = (%s) ^ %d := by grind only\n  rw [_he, %s]; grind\n",
			strings.Join(powVars, " * "), strings.Join(powVars, " * "), strings.Join(parsed.vars, " * "), pow, prodEqName)
		fmt.Fprintf(&sb, "have _hup := _hup%d %s %s _hprod_p\n", n, strings.Join(powVars, " "), strings.Join(powPos, " "))
		sb.WriteString("grind")
	}
	return sb.String(), true
}

// synthUnitProductHomogDenom proves `∑ c_i / D_i ≤ C` under `x_i > 0, ∏ x_i = 1`
// by homogenizing each denominator `D_i` via `1 = ∏ x_j`, certifying
// `m_i * (∑ x_j) ≤ D_i^hom` for `m_i = (∏ x_j) / x_{r_i}`, and summing
// `c_i / D_i ≤ c_i * x_{r_i} / (∑ x_j)`.
func synthUnitProductHomogDenom(parsed *rfParsedStmt, loExpr, hiExpr *rfExpr, strict bool, env *rfHypEnv) (string, bool) {
	if strict {
		return "", false
	}
	n := len(parsed.vars)
	if n < 2 || n > 6 {
		return "", false
	}
	for _, v := range parsed.vars {
		if _, ok := env.posVars[v]; !ok {
			return "", false
		}
	}
	var prodEqName string
	for _, ef := range env.eqPolys {
		if rfMatchUnitProdEq(ef.poly) {
			prodEqName = ef.proofName
			break
		}
	}
	if prodEqName == "" {
		return "", false
	}
	cVal, isC := rfEvalConstExpr(hiExpr)
	if !isC || cVal.Sign() <= 0 {
		return "", false
	}
	terms := rfFlattenAddExpr(loExpr)
	if len(terms) < 2 || len(terms) > 8 {
		return "", false
	}

	prodExpr := &rfExpr{kind: rfeVar, name: parsed.vars[0]}
	sumExpr := &rfExpr{kind: rfeVar, name: parsed.vars[0]}
	for i := 1; i < n; i++ {
		vi := &rfExpr{kind: rfeVar, name: parsed.vars[i]}
		prodExpr = &rfExpr{kind: rfeMul, left: prodExpr, right: vi}
		sumExpr = &rfExpr{kind: rfeAdd, left: sumExpr, right: vi}
	}
	prodPoly := newRatPolyConst(parsed.vars, big.NewRat(1, 1))
	for i := 0; i < n; i++ {
		prodPoly = prodPoly.mul(rfPolyVar(parsed.vars, i))
	}
	sumPoly := newRatPoly(parsed.vars)
	for i := 0; i < n; i++ {
		sumPoly = sumPoly.add(rfPolyVar(parsed.vars, i))
	}

	type termPlan struct {
		numVal   *big.Rat
		denOrig  *rfExpr
		denHom   *ratPoly
		denHomE  *rfExpr
		missing  int // index r such that m_i = prod / x_r
		mExpr    *rfExpr
		mPoly    *ratPoly
		gapCert  rfPolyCert
		denPosP  string
		denPosLs []string
		rhsTerm  *rfExpr
		mSExpr   *rfExpr
	}
	var plans []termPlan
	totalVarCoeffs := make([]*big.Rat, n)
	for i := 0; i < n; i++ {
		totalVarCoeffs[i] = new(big.Rat)
	}

	for _, t := range terms {
		if t.kind != rfeDiv {
			return "", false
		}
		nv, okN := rfEvalConstExpr(t.left)
		if !okN || nv.Sign() <= 0 {
			return "", false
		}
		df, _, okD := rfExprToSymFrac(t.right, parsed.vars)
		if !okD {
			return "", false
		}
		if c1, isOne := rfPolyIsConst(df.den); !isOne || c1.Cmp(big.NewRat(1, 1)) != 0 {
			return "", false
		}
		// Find target homogeneous degree d = max degree of terms in df.num.
		maxD := 0
		for k := range df.num.terms {
			e := parseMonoKey(k, n)
			d := 0
			for _, ex := range e {
				d += ex
			}
			if d > maxD {
				maxD = d
			}
		}
		if maxD < n || maxD%n != 0 {
			return "", false
		}
		// Replace each term of degree d' < maxD by multiplying by prod^{(maxD - d') / n}.
		denHom := newRatPoly(parsed.vars)
		for k, c := range df.num.terms {
			e := parseMonoKey(k, n)
			d := 0
			for _, ex := range e {
				d += ex
			}
			if (maxD-d)%n != 0 {
				return "", false
			}
			reps := (maxD - d) / n
			ne := make([]int, n)
			for j := 0; j < n; j++ {
				ne[j] = e[j] + reps
			}
			denHom.addExp(ne, c)
		}
		// Match missing var r so m_r = prod^{maxD/n - 1} * (prod / x_r) -> degree maxD - 1.
		matched := false
		for r := 0; r < n; r++ {
			mP := newRatPoly(parsed.vars)
			me := make([]int, n)
			for j := 0; j < n; j++ {
				me[j] = maxD / n
				if j == r {
					me[j]--
				}
			}
			mP.setExp(me, big.NewRat(1, 1))
			diff := denHom.sub(mP.mul(sumPoly))
			mExpr := rfPolyToExpr(mP)
			mSExpr := &rfExpr{kind: rfeMul, left: mExpr, right: sumExpr}
			denHomE := rfPolyToExpr(denHom)
			envClone := env
			_ = envClone
			gapStr := fmt.Sprintf("(%s) - (%s)", rfRenderExpr(denHomE), rfRenderExpr(mSExpr))
			if cert, okC := certifyRatPolySign(diff, gapStr, false, env); okC {
				dp, dls, okDP := env.certifyPolyPos(df.num, rfRenderExpr(t.right))
				if !okDP {
					continue
				}
				totalVarCoeffs[r].Add(totalVarCoeffs[r], nv)
				plans = append(plans, termPlan{
					numVal:   nv,
					denOrig:  t.right,
					denHom:   denHom,
					denHomE:  denHomE,
					missing:  r,
					mExpr:    mExpr,
					mPoly:    mP,
					gapCert:  cert,
					denPosP:  dp,
					denPosLs: dls,
					rhsTerm:  &rfExpr{kind: rfeDiv, left: &rfExpr{kind: rfeMul, left: rfRatConstExpr(nv), right: &rfExpr{kind: rfeVar, name: parsed.vars[r]}}, right: sumExpr},
					mSExpr:   mSExpr,
				})
				matched = true
				break
			}
		}
		if !matched {
			return "", false
		}
	}
	// Verify ∑ c_i * x_{r_i} = cVal * (∑ x_j).
	for i := 0; i < n; i++ {
		if totalVarCoeffs[i].Cmp(cVal) != 0 {
			return "", false
		}
	}

	var sb strings.Builder
	for _, pl := range plans {
		for _, tl := range pl.gapCert.topLemmas {
			sb.WriteString(tl)
			if !strings.HasSuffix(tl, "\n") {
				sb.WriteByte('\n')
			}
		}
	}
	sb.WriteString(env.emitHelperLemmas())
	if len(parsed.topHypNames) > 0 {
		fmt.Fprintf(&sb, "intro %s %s\n", strings.Join(parsed.vars, " "), strings.Join(parsed.topHypNames, " "))
	} else {
		fmt.Fprintf(&sb, "intro %s\n", strings.Join(parsed.vars, " "))
	}
	for _, rc := range parsed.rcasesLines {
		sb.WriteString(rc + "\n")
	}
	for _, ln := range env.setupLines {
		sb.WriteString(ln + "\n")
	}
	prodStr := rfRenderExpr(prodExpr)
	sumStr := rfRenderExpr(sumExpr)
	fmt.Fprintf(&sb, "have _hSpos : (0 : Rat) < %s := by grind\n", sumStr)
	_ = env.posVars[parsed.vars[0]]
	fmt.Fprintf(&sb, "have _hpr_eq : %s = (1 : Rat) := by grind\n", prodStr)
	sb.WriteString("have _hinv_le : ∀ _u _v : Rat, (0 : Rat) < _u → _u ≤ _v → 1 / _v ≤ 1 / _u := by\n")
	sb.WriteString("  intro _u _v _hu _huv\n")
	sb.WriteString("  have _hv : (0 : Rat) < _v := by grind\n")
	sb.WriteString("  have _hd : 1 / _u - 1 / _v = (_v - _u) / (_u * _v) := by\n")
	sb.WriteString("    have _nu : _u ≠ 0 := Rat.ne_of_gt _hu\n")
	sb.WriteString("    have _nv : _v ≠ 0 := Rat.ne_of_gt _hv\n")
	sb.WriteString("    have _huvp : _u * _v ≠ 0 := Rat.ne_of_gt (Rat.mul_pos _hu _hv)\n")
	sb.WriteString("    have _hm : (1 / _u - 1 / _v) * (_u * _v) = _v - _u := by\n")
	sb.WriteString("      have _e1 : 1 / _u * _u = 1 := by rw [Rat.div_def, Rat.one_mul, Rat.inv_mul_cancel _ _nu]\n")
	sb.WriteString("      have _e2 : 1 / _v * _v = 1 := by rw [Rat.div_def, Rat.one_mul, Rat.inv_mul_cancel _ _nv]\n")
	sb.WriteString("      grind\n")
	sb.WriteString("    have _hdiv_c : ∀ _a _b : Rat, _b ≠ 0 → _a * _b / _b = _a := fun _a _b _hb => by rw [Rat.div_def, Rat.mul_assoc, Rat.mul_inv_cancel _ _hb, Rat.mul_one]\n    exact (_hdiv_c _ _ _huvp).symm.trans (congrArg (· / _) _hm)\n")
	sb.WriteString("  have _hqnn : (0 : Rat) ≤ (_v - _u) / (_u * _v) := by\n")
	sb.WriteString("    rw [Rat.div_def]; exact Rat.mul_nonneg (by grind) (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.mul_pos _hu _hv)))\n")
	sb.WriteString("  have _hsub : (0 : Rat) ≤ 1 / _u - 1 / _v := _hd.symm ▸ _hqnn\n")
	sb.WriteString("  grind\n")

	var boundNames []string
	var rhsTerms []string
	for i, pl := range plans {
		for _, ln := range pl.denPosLs {
			sb.WriteString(ln + "\n")
		}
		for _, ln := range pl.gapCert.bodyLines {
			sb.WriteString(ln + "\n")
		}
		dOrigS := rfRenderExpr(pl.denOrig)
		dHomS := rfRenderExpr(pl.denHomE)
		mSS := rfRenderExpr(pl.mSExpr)
		mS := rfRenderExpr(pl.mExpr)
		xr := parsed.vars[pl.missing]
		cS := rfFormatConstRat(pl.numVal)
		// Prove m * sum > 0.
		mPosExpr := env.posVars[parsed.vars[(pl.missing+1)%n]]
		_ = mPosExpr
		fmt.Fprintf(&sb, "have _hdeq%d : %s = %s := by\n", i, dOrigS, dHomS)
		fmt.Fprintf(&sb, "  grind\n")
		fmt.Fprintf(&sb, "have _hmpos%d : (0 : Rat) < %s := by\n", i, mS)
		// Certify mPoly > 0 directly.
		mp, mls, okMP := env.certifyPolyPos(pl.mPoly, mS)
		if !okMP {
			return "", false
		}
		for _, ln := range mls {
			sb.WriteString("  " + strings.ReplaceAll(ln, "\n", "\n  ") + "\n")
		}
		fmt.Fprintf(&sb, "  exact %s\n", mp)
		fmt.Fprintf(&sb, "have _hms_pos%d : (0 : Rat) < %s := Rat.mul_pos _hmpos%d _hSpos\n", i, mSS, i)
		fmt.Fprintf(&sb, "have _hle_d%d : %s ≤ %s := by rw [_hdeq%d]; grind\n", i, mSS, dOrigS, i)
		fmt.Fprintf(&sb, "have _hinv%d : 1 / (%s) ≤ 1 / (%s) := _hinv_le (%s) (%s) _hms_pos%d _hle_d%d\n", i, dOrigS, mSS, mSS, dOrigS, i, i)
		fmt.Fprintf(&sb, "have _heq_r%d : %s * (1 / (%s)) = (%s * %s) / (%s) := by\n", i, cS, mSS, cS, xr, sumStr)
		fmt.Fprintf(&sb, "  have _hmx : (%s) * %s = 1 := by grind\n", mS, xr)
		fmt.Fprintf(&sb, "  have _hn1 : (%s) ≠ 0 := Rat.ne_of_gt _hms_pos%d\n", mSS, i)
		fmt.Fprintf(&sb, "  have _hn2 : (%s) ≠ 0 := Rat.ne_of_gt _hSpos\n", sumStr)
		fmt.Fprintf(&sb, "  have _hcr : (%s * 1) * (%s) = (%s * %s) * (%s) := by grind\n", cS, sumStr, cS, xr, mSS)
		fmt.Fprintf(&sb, "  have _hdiv_eq : ∀ _a _b _c _d : Rat, _b ≠ 0 → _d ≠ 0 → _a * _d = _c * _b → _a / _b = _c / _d := by intro _a _b _c _d _hb _hd _hm; grind\n")
		fmt.Fprintf(&sb, "  have _hd0 : %s * (1 / (%s)) = (%s * 1) / (%s) := by grind\n", cS, mSS, cS, mSS)
		fmt.Fprintf(&sb, "  rw [_hd0]; exact _hdiv_eq _ _ _ _ _hn1 _hn2 _hcr\n")
		bn := fmt.Sprintf("_hb%d", i)
		fmt.Fprintf(&sb, "have %s : %s ≤ (%s * %s) / (%s) := by\n", bn, rfRenderExpr(terms[i]), cS, xr, sumStr)
		fmt.Fprintf(&sb, "  have _hs := Rat.mul_le_mul_of_nonneg_left _hinv%d (by grind : (0 : Rat) ≤ %s)\n", i, cS)
		fmt.Fprintf(&sb, "  rw [_heq_r%d] at _hs\n", i)
		fmt.Fprintf(&sb, "  have _hl : %s * (1 / (%s)) = %s := by grind\n", cS, dOrigS, rfRenderExpr(terms[i]))
		sb.WriteString("  rw [_hl] at _hs; exact _hs\n")
		boundNames = append(boundNames, bn)
		rhsTerms = append(rhsTerms, fmt.Sprintf("(%s * %s) / (%s)", cS, xr, sumStr))
	}
	fmt.Fprintf(&sb, "have _hsum_r : %s = %s := by\n", strings.Join(rhsTerms, " + "), rfRenderExpr(hiExpr))
	fmt.Fprintf(&sb, "  have _hnS : (%s) ≠ 0 := Rat.ne_of_gt _hSpos\n", sumStr)
	fmt.Fprintf(&sb, "  grind\n")
	sb.WriteString("grind")
	_ = boundNames
	return sb.String(), true
}

// synthRatSimplexTangentLine proves `C ≤ ∑_{i=1}^n f(x_i)` under `∑ x_i = S`
// (and optional `x_i ≥ 0`/`> 0`) using the univariate tangent line at `x0 = S/n`:
//
//	t(x) = f(x0) + f'(x0) * (x - x0),   f(x) - t(x) ≥ 0.
func synthRatSimplexTangentLine(parsed *rfParsedStmt, loExpr, hiExpr *rfExpr, strict bool, env *rfHypEnv) (string, bool) {
	if strict {
		return "", false
	}
	n := len(parsed.vars)
	if n < 2 || n > 8 {
		return "", false
	}
	cVal, isC := rfEvalConstExpr(loExpr)
	if !isC {
		return "", false
	}
	// Find linear equality hyp `∑ x_i = S`.
	var sumVal *big.Rat
	var sumEqName string
	for _, ef := range env.eqPolys {
		if ef.poly.totalDegree() != 1 || len(ef.poly.terms) != n+1 {
			continue
		}
		allOne := true
		var cTerm *big.Rat
		for k, c := range ef.poly.terms {
			e := parseMonoKey(k, n)
			d := 0
			for _, ex := range e {
				d += ex
			}
			if d == 0 {
				cTerm = c
			} else if d == 1 {
				if c.Cmp(big.NewRat(1, 1)) != 0 {
					allOne = false
					break
				}
			} else {
				allOne = false
				break
			}
		}
		if allOne && cTerm != nil {
			sumVal = new(big.Rat).Neg(cTerm)
			sumEqName = ef.proofName
			break
		}
	}
	if sumVal == nil {
		return "", false
	}
	// Check hiExpr is a pure separable sum `∑_{i=0}^{n-1} f(x_i)` of identical univariate polynomial f.
	hiSym, _, okH := rfExprToSymFrac(hiExpr, parsed.vars)
	if !okH {
		return "", false
	}
	if c1, isOne := rfPolyIsConst(hiSym.den); !isOne || c1.Cmp(big.NewRat(1, 1)) != 0 {
		return "", false
	}
	fCoeffs := make(map[int]*big.Rat)
	for k, c := range hiSym.num.terms {
		e := parseMonoKey(k, n)
		nzIdx := -1
		nzDeg := 0
		for i, ex := range e {
			if ex > 0 {
				if nzIdx != -1 {
					return "", false
				}
				nzIdx = i
				nzDeg = ex
			}
		}
		if nzIdx == -1 {
			// Constant term split equally: c / n
			divN := new(big.Rat).Quo(c, big.NewRat(int64(n), 1))
			if prev, ok := fCoeffs[0]; ok {
				fCoeffs[0] = new(big.Rat).Add(prev, divN)
			} else {
				fCoeffs[0] = divN
			}
		} else if nzIdx == 0 {
			fCoeffs[nzDeg] = new(big.Rat).Set(c)
		}
	}
	maxDeg := 0
	for d := range fCoeffs {
		if d > maxDeg {
			maxDeg = d
		}
	}
	if maxDeg < 2 || maxDeg > 6 {
		return "", false
	}
	// Verify every variable has the exact same univariate polynomial f(x_i).
	for i := 0; i < n; i++ {
		for d, coeff := range fCoeffs {
			if d == 0 {
				continue
			}
			e := make([]int, n)
			e[i] = d
			got := hiSym.num.terms[monoKey(e)]
			if got == nil || got.Cmp(coeff) != 0 {
				return "", false
			}
		}
	}

	x0 := new(big.Rat).Quo(sumVal, big.NewRat(int64(n), 1))
	// Compute f(x0) and f'(x0).
	fx0 := new(big.Rat)
	fpx0 := new(big.Rat)
	for d, coeff := range fCoeffs {
		xp := big.NewRat(1, 1)
		for t := 0; t < d; t++ {
			xp = new(big.Rat).Mul(xp, x0)
		}
		fx0.Add(fx0, new(big.Rat).Mul(coeff, xp))
		if d >= 1 {
			xm := big.NewRat(1, 1)
			for t := 0; t < d-1; t++ {
				xm = new(big.Rat).Mul(xm, x0)
			}
			fpx0.Add(fpx0, new(big.Rat).Mul(new(big.Rat).Mul(coeff, big.NewRat(int64(d), 1)), xm))
		}
	}
	if new(big.Rat).Mul(big.NewRat(int64(n), 1), fx0).Cmp(cVal) < 0 {
		return "", false
	}

	// Build univariate gap polynomial g(t) = f(t) - (f(x0) + f'(x0)*(t - x0)).
	tVar := "_t"
	gPoly := newRatPoly([]string{tVar})
	for d, coeff := range fCoeffs {
		gPoly.addExp([]int{d}, coeff)
	}
	tConst := new(big.Rat).Sub(fx0, new(big.Rat).Mul(fpx0, x0))
	gPoly.addExp([]int{0}, new(big.Rat).Neg(tConst))
	gPoly.addExp([]int{1}, new(big.Rat).Neg(fpx0))

	// Check if g(t) ≥ 0 globally (SOS) or for t ≥ 0.
	gEnv := newRFHypEnv(&rfParsedStmt{vars: []string{tVar}, used: map[string]bool{tVar: true}})
	allNonneg := true
	for _, v := range parsed.vars {
		if _, ok := env.nonnegVars[v]; !ok {
			if _, ok2 := env.posVars[v]; !ok2 {
				allNonneg = false
				break
			}
		}
	}
	gExprStr := rfFormatRatPoly(gPoly, nil)
	gCert, okG := certifyRatPolySign(gPoly, gExprStr, false, gEnv)
	needNNArg := false
	if !okG && allNonneg {
		gEnv.nonnegVars[tVar] = "_htnn"
		gCert, okG = certifyRatPolySign(gPoly, gExprStr, false, gEnv)
		needNNArg = true
	}
	if !okG {
		return "", false
	}

	var fTermsT []string
	for d := maxDeg; d >= 0; d-- {
		cf, ok := fCoeffs[d]
		if !ok || cf.Sign() == 0 {
			continue
		}
		cs := rfFormatConstRat(cf)
		if d == 0 {
			fTermsT = append(fTermsT, cs)
		} else if d == 1 {
			fTermsT = append(fTermsT, fmt.Sprintf("(%s * %s)", cs, tVar))
		} else {
			fTermsT = append(fTermsT, fmt.Sprintf("(%s * %s ^ %d)", cs, tVar, d))
		}
	}
	fOfT := strings.Join(fTermsT, " + ")
	tOfT := fmt.Sprintf("(%s + %s * %s)", rfFormatConstRat(tConst), rfFormatConstRat(fpx0), tVar)

	var sb strings.Builder
	for _, tl := range gCert.topLemmas {
		sb.WriteString(tl)
		if !strings.HasSuffix(tl, "\n") {
			sb.WriteByte('\n')
		}
	}
	sb.WriteString(gEnv.emitHelperLemmas())
	if needNNArg {
		fmt.Fprintf(&sb, "have _htan : ∀ %s : Rat, (0 : Rat) ≤ %s → %s ≤ %s := by\n", tVar, tVar, tOfT, fOfT)
		sb.WriteString("  intro " + tVar + " _htnn\n")
	} else {
		fmt.Fprintf(&sb, "have _htan : ∀ %s : Rat, %s ≤ %s := by\n", tVar, tOfT, fOfT)
		sb.WriteString("  intro " + tVar + "\n")
	}
	for _, ln := range gCert.bodyLines {
		sb.WriteString("  " + strings.ReplaceAll(ln, "\n", "\n  ") + "\n")
	}
	fmt.Fprintf(&sb, "  have _hdiff : (%s) - (%s) = %s := by grind only\n", fOfT, tOfT, gExprStr)
	fmt.Fprintf(&sb, "  have _hsub : (0 : Rat) ≤ (%s) - (%s) := _hdiff.symm ▸ %s\n", fOfT, tOfT, gCert.proofName)
	sb.WriteString("  grind\n")
	sb.WriteString(env.emitHelperLemmas())
	if len(parsed.topHypNames) > 0 {
		fmt.Fprintf(&sb, "intro %s %s\n", strings.Join(parsed.vars, " "), strings.Join(parsed.topHypNames, " "))
	} else {
		fmt.Fprintf(&sb, "intro %s\n", strings.Join(parsed.vars, " "))
	}
	for _, rc := range parsed.rcasesLines {
		sb.WriteString(rc + "\n")
	}
	for _, ln := range env.setupLines {
		sb.WriteString(ln + "\n")
	}
	for i, v := range parsed.vars {
		if needNNArg {
			fmt.Fprintf(&sb, "have _ht%d := _htan %s %s\n", i, v, env.nonnegVars[v])
		} else {
			fmt.Fprintf(&sb, "have _ht%d := _htan %s\n", i, v)
		}
	}
	_ = sumEqName
	sb.WriteString("grind")
	return sb.String(), true
}

// synthRatAddDenomSplit proves `loExpr ≤ ∑ N_i / (c_i + d_i * y_i^2)` by
// applying the exact AM-GM denominator bound `c_i + d_i * y_i^2 ≥ 2 * s_i * y_i`
// (where `s_i^2 = c_i * d_i`), yielding
//
//	N_i / (c_i + d_i * y_i^2) ≥ N_i / c_i - (N_i * d_i * y_i) / (2 * c_i * s_i),
//
// and recursively certifying the resulting polynomial inequality.
func synthRatAddDenomSplit(parsed *rfParsedStmt, loExpr, hiExpr *rfExpr, strict bool, env *rfHypEnv) (string, bool) {
	if strict {
		return "", false
	}
	terms := rfFlattenAddExpr(hiExpr)
	if len(terms) < 2 || len(terms) > 8 {
		return "", false
	}
	type splitTerm struct {
		numE  *rfExpr
		denE  *rfExpr
		c     *big.Rat
		d     *big.Rat
		s     *big.Rat // sqrt(c * d)
		yE    *rfExpr
		yPol  *ratPoly
		nPol  *ratPoly
		lbE   *rfExpr
		nPosP string
		yPosP string
		nLs   []string
		yLs   []string
	}
	var st []splitTerm
	for _, t := range terms {
		if t.kind != rfeDiv {
			return "", false
		}
		nf, _, okN := rfExprToSymFrac(t.left, parsed.vars)
		df, _, okD := rfExprToSymFrac(t.right, parsed.vars)
		if !okN || !okD {
			return "", false
		}
		if c1, ok1 := rfPolyIsConst(nf.den); !ok1 || c1.Cmp(big.NewRat(1, 1)) != 0 {
			return "", false
		}
		if c1, ok1 := rfPolyIsConst(df.den); !ok1 || c1.Cmp(big.NewRat(1, 1)) != 0 {
			return "", false
		}
		// Match df.num == c + d * y^2 where c > 0, d > 0, y is a single variable (or monomial).
		if len(df.num.terms) != 2 {
			return "", false
		}
		var cRat, dRat *big.Rat
		var yExps []int
		for k, coeff := range df.num.terms {
			e := parseMonoKey(k, len(parsed.vars))
			deg := 0
			for _, ex := range e {
				deg += ex
			}
			if deg == 0 {
				cRat = new(big.Rat).Set(coeff)
			} else {
				allEven := true
				ye := make([]int, len(e))
				for j, ex := range e {
					if ex%2 != 0 {
						allEven = false
						break
					}
					ye[j] = ex / 2
				}
				if !allEven {
					return "", false
				}
				dRat = new(big.Rat).Set(coeff)
				yExps = ye
			}
		}
		if cRat == nil || dRat == nil || cRat.Sign() <= 0 || dRat.Sign() <= 0 {
			return "", false
		}
		cd := new(big.Rat).Mul(cRat, dRat)
		numSq := new(big.Int).Sqrt(cd.Num())
		denSq := new(big.Int).Sqrt(cd.Denom())
		if new(big.Int).Mul(numSq, numSq).Cmp(cd.Num()) != 0 || new(big.Int).Mul(denSq, denSq).Cmp(cd.Denom()) != 0 {
			return "", false
		}
		sRat := new(big.Rat).SetFrac(numSq, denSq)
		yPol := newRatPoly(parsed.vars)
		yPol.setExp(yExps, big.NewRat(1, 1))
		yE := rfPolyToExpr(yPol)
		np, nls, okNP := env.certifyPolyPos(nf.num, rfRenderExpr(t.left))
		if !okNP {
			return "", false
		}
		yp, yls, okYP := env.certifyPolyPos(yPol, rfRenderExpr(yE))
		if !okYP {
			return "", false
		}
		// lb = N / c - (d / (2 * c * s)) * N * y
		invC := new(big.Rat).Inv(cRat)
		coef2 := new(big.Rat).Quo(dRat, new(big.Rat).Mul(big.NewRat(2, 1), new(big.Rat).Mul(cRat, sRat)))
		lbE := &rfExpr{
			kind:  rfeSub,
			left:  &rfExpr{kind: rfeMul, left: rfRatConstExpr(invC), right: t.left},
			right: &rfExpr{kind: rfeMul, left: rfRatConstExpr(coef2), right: &rfExpr{kind: rfeMul, left: t.left, right: yE}},
		}
		st = append(st, splitTerm{
			numE: t.left, denE: t.right, c: cRat, d: dRat, s: sRat,
			yE: yE, yPol: yPol, nPol: nf.num, lbE: lbE,
			nPosP: np, yPosP: yp, nLs: nls, yLs: yls,
		})
	}
	sumLB := st[0].lbE
	for i := 1; i < len(st); i++ {
		sumLB = &rfExpr{kind: rfeAdd, left: sumLB, right: st[i].lbE}
	}
	var hypPrefix strings.Builder
	for _, h := range parsed.hyps {
		fmt.Fprintf(&hypPrefix, "%s → ", rfRenderCmp(h.cmp))
	}
	subStmt := fmt.Sprintf("∀ (%s : Rat), %s%s ≤ %s",
		strings.Join(parsed.vars, " "), hypPrefix.String(), rfRenderExpr(loExpr), rfRenderExpr(sumLB))
	subParsed, okSP := parseRatFieldStmt(subStmt)
	if !okSP || !rfSoundnessCheck(subParsed, false) {
		return "", false
	}
	subProof, okSub := synthRatFieldInequalityNoTitu(subParsed)
	if !okSub {
		return "", false
	}

	hSplit := freshLocalName("_hdspl", env.used)
	hRed := freshLocalName("_hdred", env.used)
	var sb strings.Builder
	fmt.Fprintf(&sb, "have %s : ∀ (_n _y _c _d _s : Rat), (0 : Rat) < _n → (0 : Rat) < _y → (0 : Rat) < _c → (0 : Rat) < _d → (0 : Rat) < _s → _s * _s = _c * _d → (1 / _c) * _n - (_d / (2 * _c * _s)) * (_n * _y) ≤ _n / (_c + _d * _y ^ 2) := by\n", hSplit)
	sb.WriteString("  intro _n _y _c _d _s _hn _hy _hc _hd _hs _hs2\n")
	sb.WriteString("  have _hden : (0 : Rat) < _c + _d * _y ^ 2 := by\n")
	sb.WriteString("    have _hy2 : (0 : Rat) < _y * _y := Rat.mul_pos _hy _hy\n")
	sb.WriteString("    have _hdy : (0 : Rat) < _d * (_y * _y) := Rat.mul_pos _hd _hy2\n")
	sb.WriteString("    have _he : _c + _d * _y ^ 2 = _c + _d * (_y * _y) := by grind only\n")
	sb.WriteString("    rw [_he]; grind\n")
	sb.WriteString("  have _h2sy : (0 : Rat) < 2 * _s * _y := Rat.mul_pos (Rat.mul_pos (by decide : (0 : Rat) < 2) _hs) _hy\n")
	sb.WriteString("  have _hsq : (0 : Rat) ≤ (_s - _d * _y) * (_s - _d * _y) := by\n")
	sb.WriteString("    rcases @Rat.le_total 0 (_s - _d * _y) with _h | _h\n")
	sb.WriteString("    · exact Rat.mul_nonneg _h _h\n")
	sb.WriteString("    · have _hm := Rat.mul_nonneg (by grind : (0 : Rat) ≤ -(_s - _d * _y)) (by grind : (0 : Rat) ≤ -(_s - _d * _y)); grind\n")
	sb.WriteString("  have _ham : 2 * _s * _y ≤ _c + _d * _y ^ 2 := by\n")
	sb.WriteString("    have _hm : _d * ((_c + _d * _y ^ 2) - 2 * _s * _y) = (_s - _d * _y) * (_s - _d * _y) := by\n")
	sb.WriteString("      have _he : _d * (_c + _d * _y ^ 2 - 2 * _s * _y) - (_s - _d * _y) * (_s - _d * _y) = _c * _d - _s * _s := by grind only\n")
	sb.WriteString("      grind\n")
	sb.WriteString("    have _hnn := Rat.mul_nonneg (_hm.symm ▸ _hsq) (Rat.le_of_lt (Rat.inv_pos.mpr _hd))\n")
	sb.WriteString("    have _he2 : _d * ((_c + _d * _y ^ 2) - 2 * _s * _y) * _d⁻¹ = (_c + _d * _y ^ 2) - 2 * _s * _y := by\n")
	sb.WriteString("      have _nd : _d ≠ 0 := Rat.ne_of_gt _hd\n")
	sb.WriteString("      grind\n")
	sb.WriteString("    grind\n")
	sb.WriteString("  have _hgap : (_n / (_c + _d * _y ^ 2)) - ((1 / _c) * _n - (_d / (2 * _c * _s)) * (_n * _y)) = (_n * _d * _y * ((_c + _d * _y ^ 2) - 2 * _s * _y)) / (2 * _c * _s * (_c + _d * _y ^ 2)) := by\n")
	sb.WriteString("    have _nc : _c ≠ 0 := Rat.ne_of_gt _hc\n")
	sb.WriteString("    have _n2cs : 2 * _c * _s ≠ 0 := Rat.ne_of_gt (Rat.mul_pos (Rat.mul_pos (by decide : (0 : Rat) < 2) _hc) _hs)\n")
	sb.WriteString("    have _nden : _c + _d * _y ^ 2 ≠ 0 := Rat.ne_of_gt _hden\n")
	sb.WriteString("    have _hbig : 2 * _c * _s * (_c + _d * _y ^ 2) ≠ 0 := Rat.ne_of_gt (Rat.mul_pos (Rat.mul_pos (Rat.mul_pos (by decide : (0 : Rat) < 2) _hc) _hs) _hden)\n")
	sb.WriteString("    have _hmul : (_n / (_c + _d * _y ^ 2) - (1 / _c * _n - _d / (2 * _c * _s) * (_n * _y))) * (2 * _c * _s * (_c + _d * _y ^ 2)) = _n * _d * _y * (_c + _d * _y ^ 2 - 2 * _s * _y) := by\n")
	sb.WriteString("      have _e1 : _n / (_c + _d * _y ^ 2) * (_c + _d * _y ^ 2) = _n := by rw [Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel _ _nden, Rat.mul_one]\n")
	sb.WriteString("      have _e2 : (1 / _c) * _c = 1 := by rw [Rat.div_def, Rat.one_mul, Rat.inv_mul_cancel _ _nc]\n")
	sb.WriteString("      have _e3 : (_d / (2 * _c * _s)) * (2 * _c * _s) = _d := by rw [Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel _ _n2cs, Rat.mul_one]\n")
	sb.WriteString("      grind\n")
	sb.WriteString("    have _hdiv_c : ∀ _a _b : Rat, _b ≠ 0 → _a * _b / _b = _a := fun _a _b _hb => by rw [Rat.div_def, Rat.mul_assoc, Rat.mul_inv_cancel _ _hb, Rat.mul_one]\n    exact (_hdiv_c _ _ _hbig).symm.trans (congrArg (· / _) _hmul)\n")
	sb.WriteString("  have _hnum_nn : (0 : Rat) ≤ _n * _d * _y * ((_c + _d * _y ^ 2) - 2 * _s * _y) := Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (Rat.le_of_lt _hn) (Rat.le_of_lt _hd)) (Rat.le_of_lt _hy)) (by grind)\n")
	sb.WriteString("  have _hdp : (0 : Rat) < 2 * _c * _s * (_c + _d * _y ^ 2) := Rat.mul_pos (Rat.mul_pos (Rat.mul_pos (by decide : (0 : Rat) < 2) _hc) _hs) _hden\n")
	sb.WriteString("  have _hqnn : (0 : Rat) ≤ (_n * _d * _y * ((_c + _d * _y ^ 2) - 2 * _s * _y)) / (2 * _c * _s * (_c + _d * _y ^ 2)) := by\n")
	sb.WriteString("    rw [Rat.div_def]; exact Rat.mul_nonneg _hnum_nn (Rat.le_of_lt (Rat.inv_pos.mpr _hdp))\n")
	sb.WriteString("  have _hsub : (0 : Rat) ≤ (_n / (_c + _d * _y ^ 2)) - ((1 / _c) * _n - (_d / (2 * _c * _s)) * (_n * _y)) := _hgap.symm ▸ _hqnn\n")
	sb.WriteString("  grind\n")
	fmt.Fprintf(&sb, "have %s : %s := by\n", hRed, subStmt)
	sb.WriteString(indentBlock(subProof, "  ") + "\n")
	sb.WriteString(env.emitHelperLemmas())
	if len(parsed.topHypNames) > 0 {
		fmt.Fprintf(&sb, "intro %s %s\n", strings.Join(parsed.vars, " "), strings.Join(parsed.topHypNames, " "))
	} else {
		fmt.Fprintf(&sb, "intro %s\n", strings.Join(parsed.vars, " "))
	}
	for _, rc := range parsed.rcasesLines {
		sb.WriteString(rc + "\n")
	}
	for _, ln := range env.setupLines {
		sb.WriteString(ln + "\n")
	}
	for i, t := range st {
		for _, ln := range t.nLs {
			sb.WriteString(ln + "\n")
		}
		for _, ln := range t.yLs {
			sb.WriteString(ln + "\n")
		}
		cS := rfFormatConstRat(t.c)
		dS := rfFormatConstRat(t.d)
		sS := rfFormatConstRat(t.s)
		fmt.Fprintf(&sb, "have _hsp%d := %s (%s) (%s) (%s) (%s) (%s) %s %s (by grind) (by grind) (by grind) (by grind)\n",
			i, hSplit, rfRenderExpr(t.numE), rfRenderExpr(t.yE), cS, dS, sS, t.nPosP, t.yPosP)
		fmt.Fprintf(&sb, "have _hspe%d : %s ≤ %s := by grind\n", i, rfRenderExpr(t.lbE), rfRenderExpr(terms[i]))
	}
	args := strings.Join(parsed.vars, " ")
	if len(parsed.topHypNames) > 0 {
		args += " " + strings.Join(parsed.topHypNames, " ")
	}
	fmt.Fprintf(&sb, "have _hlo := %s %s\n", hRed, args)
	sb.WriteString("grind")
	return sb.String(), true
}

// synthRatMultilinearBox proves any multilinear inequality `lo ≤ hi` (degree ≤ 1
// in each active variable) on a closed rational box `lo_i ≤ x_i ≤ hi_i` by
// verifying all 2^n corners and emitting a recursive affine-interpolation proof.
func synthRatMultilinearBox(parsed *rfParsedStmt, loExpr, hiExpr *rfExpr, strict bool, env *rfHypEnv) (string, bool) {
	df, _, okF := rfExprToSymFrac(&rfExpr{kind: rfeSub, left: hiExpr, right: loExpr}, parsed.vars)
	if !okF {
		return "", false
	}
	if c1, isOne := rfPolyIsConst(df.den); !isOne || c1.Cmp(big.NewRat(1, 1)) != 0 {
		return "", false
	}
	diff := df.num
	activeVars := rfPolyUsedVars(diff)
	n := len(activeVars)
	if n == 0 || n > 6 {
		return "", false
	}
	redP, okR := rfPolyRestrict(diff, activeVars)
	if !okR {
		return "", false
	}
	// Verify multilinearity: degree ≤ 1 in every active variable.
	for k := range redP.terms {
		e := parseMonoKey(k, n)
		for _, ex := range e {
			if ex > 1 {
				return "", false
			}
		}
	}
	// Extract exact rational box bounds [lo_i, hi_i] for every active variable.
	loMap := make(map[string]*big.Rat, n)
	hiMap := make(map[string]*big.Rat, n)
	loProof := make(map[string]string, n)
	hiProof := make(map[string]string, n)
	for _, h := range parsed.hyps {
		if h.cmp.op != rfOpLe && h.cmp.op != rfOpGe {
			continue
		}
		lE, rE := h.cmp.left, h.cmp.right
		if h.cmp.op == rfOpGe {
			lE, rE = rE, lE
		}
		if lv, okC := rfEvalConstExpr(lE); okC && rE.kind == rfeVar {
			loMap[rE.name] = lv
			loProof[rE.name] = h.name
		} else if rv, okC := rfEvalConstExpr(rE); okC && lE.kind == rfeVar {
			hiMap[lE.name] = rv
			hiProof[lE.name] = h.name
		}
	}
	loVals := make([]*big.Rat, n)
	hiVals := make([]*big.Rat, n)
	for i, v := range activeVars {
		lv, okL := loMap[v]
		hv, okH := hiMap[v]
		if !okL || !okH || lv.Cmp(hv) >= 0 {
			return "", false
		}
		loVals[i] = lv
		hiVals[i] = hv
	}

	// Soundness check across all 2^n corners!
	pt := make([]*big.Rat, n)
	for mask := 0; mask < (1 << n); mask++ {
		for i := 0; i < n; i++ {
			if (mask>>i)&1 == 0 {
				pt[i] = loVals[i]
			} else {
				pt[i] = hiVals[i]
			}
		}
		val := redP.eval(pt)
		if (strict && val.Sign() <= 0) || (!strict && val.Sign() < 0) {
			return "", false
		}
	}

	op := "≤"
	if strict {
		op = "<"
	}
	// Recursive depth-n affine interpolation proof:
	//   (hi - lo) * p(x) = (hi - x) * p(lo) + (x - lo) * p(hi).
	var emitInterp func(idx int, curPoly *ratPoly, indent string) string
	emitInterp = func(idx int, curPoly *ratPoly, indent string) string {
		if idx == n {
			c, _ := rfPolyIsConst(curPoly)
			if c == nil {
				c = new(big.Rat)
			}
			return fmt.Sprintf("%s(by grind : (0 : Rat) %s %s)", indent, op, rfFormatConstRat(c))
		}
		v := activeVars[idx]
		lv := loVals[idx]
		hv := hiVals[idx]
		lStr := rfFormatConstRat(lv)
		hStr := rfFormatConstRat(hv)
		span := new(big.Rat).Sub(hv, lv)
		spanStr := rfFormatConstRat(span)

		// Build pLo = curPoly|_{v = lv} and pHi = curPoly|_{v = hv}.
		subLo := make([]*ratPoly, len(curPoly.vars))
		subHi := make([]*ratPoly, len(curPoly.vars))
		for j, cv := range curPoly.vars {
			if cv == v {
				subLo[j] = newRatPolyConst(curPoly.vars, lv)
				subHi[j] = newRatPolyConst(curPoly.vars, hv)
			} else {
				subLo[j] = rfPolyVar(curPoly.vars, j)
				subHi[j] = rfPolyVar(curPoly.vars, j)
			}
		}
		pLo := substituteRatPoly(curPoly, curPoly.vars, subLo)
		pHi := substituteRatPoly(curPoly, curPoly.vars, subHi)
		pCurS := rfFormatRatPoly(curPoly, nil)
		pLoS := rfFormatRatPoly(pLo, nil)
		pHiS := rfFormatRatPoly(pHi, nil)
		var b strings.Builder
		fmt.Fprintf(&b, "%sby\n", indent)
		fmt.Fprintf(&b, "%s  have _hlo%d : (0 : Rat) %s %s := %s\n", indent, idx, op, pLoS, strings.TrimPrefix(emitInterp(idx+1, pLo, indent+"    "), indent+"    "))
		fmt.Fprintf(&b, "%s  have _hhi%d : (0 : Rat) %s %s := %s\n", indent, idx, op, pHiS, strings.TrimPrefix(emitInterp(idx+1, pHi, indent+"    "), indent+"    "))
		fmt.Fprintf(&b, "%s  have _hid%d : %s * (%s) = (%s - %s) * (%s) + (%s - %s) * (%s) := by grind only\n",
			indent, idx, spanStr, pCurS, hStr, v, pLoS, v, lStr, pHiS)
		if !strict {
			fmt.Fprintf(&b, "%s  have _ht1%d : (0 : Rat) ≤ (%s - %s) * (%s) := Rat.mul_nonneg (by grind) _hlo%d\n", indent, idx, hStr, v, pLoS, idx)
			fmt.Fprintf(&b, "%s  have _ht2%d : (0 : Rat) ≤ (%s - %s) * (%s) := Rat.mul_nonneg (by grind) _hhi%d\n", indent, idx, v, lStr, pHiS, idx)
			fmt.Fprintf(&b, "%s  have _hsp%d : (0 : Rat) ≤ %s * (%s) := _hid%d.symm ▸ Rat.add_nonneg _ht1%d _ht2%d\n", indent, idx, spanStr, pCurS, idx, idx, idx)
			fmt.Fprintf(&b, "%s  have _hd%d := Rat.mul_nonneg _hsp%d (Rat.le_of_lt (Rat.inv_pos.mpr (by grind : (0 : Rat) < %s)))\n", indent, idx, idx, spanStr)
			fmt.Fprintf(&b, "%s  grind", indent)
		} else {
			fmt.Fprintf(&b, "%s  have _hsp%d : (0 : Rat) < %s * (%s) := by\n", indent, idx, spanStr, pCurS)
			fmt.Fprintf(&b, "%s    rw [_hid%d]\n", indent, idx)
			fmt.Fprintf(&b, "%s    rcases @Rat.le_total (%s) %s with _heq | _hne\n", indent, v, lStr)
			fmt.Fprintf(&b, "%s    · have _t1 : (0 : Rat) < (%s - %s) * (%s) := Rat.mul_pos (by grind) _hlo%d\n", indent, hStr, v, pLoS, idx)
			fmt.Fprintf(&b, "%s      have _t2 : (0 : Rat) ≤ (%s - %s) * (%s) := Rat.mul_nonneg (by grind) (Rat.le_of_lt _hhi%d)\n", indent, v, lStr, pHiS, idx)
			fmt.Fprintf(&b, "%s      grind\n", indent)
			fmt.Fprintf(&b, "%s    · have _t1 : (0 : Rat) ≤ (%s - %s) * (%s) := Rat.mul_nonneg (by grind) (Rat.le_of_lt _hlo%d)\n", indent, hStr, v, pLoS, idx)
			fmt.Fprintf(&b, "%s      have _t2 : (0 : Rat) < (%s - %s) * (%s) := Rat.mul_pos (by grind) _hhi%d\n", indent, v, lStr, pHiS, idx)
			fmt.Fprintf(&b, "%s      grind\n", indent)
			fmt.Fprintf(&b, "%s  have _hd%d := Rat.mul_pos _hsp%d (Rat.inv_pos.mpr (by grind : (0 : Rat) < %s))\n", indent, idx, idx, spanStr)
			fmt.Fprintf(&b, "%s  grind", indent)
		}
		return b.String()
	}

	var sb strings.Builder
	if len(parsed.topHypNames) > 0 {
		fmt.Fprintf(&sb, "intro %s %s\n", strings.Join(parsed.vars, " "), strings.Join(parsed.topHypNames, " "))
	} else {
		fmt.Fprintf(&sb, "intro %s\n", strings.Join(parsed.vars, " "))
	}
	for _, rc := range parsed.rcasesLines {
		sb.WriteString(rc + "\n")
	}
	fmt.Fprintf(&sb, "have _hpoly : (0 : Rat) %s %s := %s\n", op, rfFormatRatPoly(redP, nil), strings.TrimPrefix(emitInterp(0, redP, ""), ""))
	fmt.Fprintf(&sb, "have _hd_eq : (%s) - (%s) = %s := by grind only\n", rfRenderExpr(hiExpr), rfRenderExpr(loExpr), rfFormatRatPoly(redP, nil))
	sb.WriteString("grind")
	return sb.String(), true
}

// ============================================================================
// Section 12: Piecewise `let`-lambda `if` Case-Split & Exact `*big.Rat`
// Farkas / Krivine-Handelman Simplex Certifier
// ============================================================================

type rfPwExprKind int

const (
	rfpwConst rfPwExprKind = iota
	rfpwVar
	rfpwNeg
	rfpwAdd
	rfpwSub
	rfpwMul
	rfpwDiv
	rfpwIf
)

type rfPwCmp struct {
	op    rfCmpOp
	left  *rfPwExpr
	right *rfPwExpr
}

type rfPwExpr struct {
	kind  rfPwExprKind
	val   *big.Rat
	name  string
	left  *rfPwExpr
	right *rfPwExpr
	cond  rfPwCmp
	thenE *rfPwExpr
	elseE *rfPwExpr
}

func (e *rfPwExpr) eval(env map[string]*big.Rat) *big.Rat {
	switch e.kind {
	case rfpwConst:
		return new(big.Rat).Set(e.val)
	case rfpwVar:
		return new(big.Rat).Set(env[e.name])
	case rfpwNeg:
		return new(big.Rat).Neg(e.left.eval(env))
	case rfpwAdd:
		return new(big.Rat).Add(e.left.eval(env), e.right.eval(env))
	case rfpwSub:
		return new(big.Rat).Sub(e.left.eval(env), e.right.eval(env))
	case rfpwMul:
		return new(big.Rat).Mul(e.left.eval(env), e.right.eval(env))
	case rfpwDiv:
		r := e.right.eval(env)
		if r.Sign() == 0 {
			return new(big.Rat)
		}
		return new(big.Rat).Quo(e.left.eval(env), r)
	case rfpwIf:
		l := e.cond.left.eval(env)
		r := e.cond.right.eval(env)
		c := l.Cmp(r)
		hold := false
		switch e.cond.op {
		case rfOpLe:
			hold = c <= 0
		case rfOpLt:
			hold = c < 0
		case rfOpGe:
			hold = c >= 0
		case rfOpGt:
			hold = c > 0
		case rfOpEq:
			hold = c == 0
		}
		if hold {
			return e.thenE.eval(env)
		}
		return e.elseE.eval(env)
	}
	return new(big.Rat)
}

func (e *rfPwExpr) render() string {
	switch e.kind {
	case rfpwConst:
		return rfFormatConstRat(e.val)
	case rfpwVar:
		return e.name
	case rfpwNeg:
		return fmt.Sprintf("(-(%s))", e.left.render())
	case rfpwAdd:
		return fmt.Sprintf("(%s + %s)", e.left.render(), e.right.render())
	case rfpwSub:
		return fmt.Sprintf("(%s - %s)", e.left.render(), e.right.render())
	case rfpwMul:
		return fmt.Sprintf("(%s * %s)", e.left.render(), e.right.render())
	case rfpwDiv:
		return fmt.Sprintf("(%s / %s)", e.left.render(), e.right.render())
	case rfpwIf:
		return fmt.Sprintf("(if %s then %s else %s)", e.cond.render(), e.thenE.render(), e.elseE.render())
	}
	return "0"
}

func (c rfPwCmp) render() string {
	op := "≤"
	switch c.op {
	case rfOpLt:
		op = "<"
	case rfOpGe:
		op = "≥"
	case rfOpGt:
		op = ">"
	case rfOpEq:
		op = "="
	}
	return fmt.Sprintf("%s %s %s", c.left.render(), op, c.right.render())
}

func (e *rfPwExpr) toRatPoly(vars []string) (*ratPoly, bool) {
	switch e.kind {
	case rfpwConst:
		return newRatPolyConst(vars, e.val), true
	case rfpwVar:
		for i, v := range vars {
			if v == e.name {
				return rfPolyVar(vars, i), true
			}
		}
		return nil, false
	case rfpwNeg:
		p, ok := e.left.toRatPoly(vars)
		if !ok {
			return nil, false
		}
		return rfPolyScale(p, big.NewRat(-1, 1)), true
	case rfpwAdd:
		l, okL := e.left.toRatPoly(vars)
		r, okR := e.right.toRatPoly(vars)
		if !okL || !okR {
			return nil, false
		}
		return l.add(r), true
	case rfpwSub:
		l, okL := e.left.toRatPoly(vars)
		r, okR := e.right.toRatPoly(vars)
		if !okL || !okR {
			return nil, false
		}
		return l.sub(r), true
	case rfpwMul:
		l, okL := e.left.toRatPoly(vars)
		r, okR := e.right.toRatPoly(vars)
		if !okL || !okR {
			return nil, false
		}
		return l.mul(r), true
	case rfpwDiv:
		l, okL := e.left.toRatPoly(vars)
		r, okR := e.right.toRatPoly(vars)
		if !okL || !okR {
			return nil, false
		}
		c, isC := rfPolyIsConst(r)
		if !isC || c.Sign() == 0 {
			return nil, false
		}
		return rfPolyScale(l, new(big.Rat).Inv(c)), true
	default:
		return nil, false
	}
}

func (e *rfPwExpr) findFirstIf() (rfPwCmp, bool) {
	switch e.kind {
	case rfpwIf:
		if c, ok := e.cond.left.findFirstIf(); ok {
			return c, true
		}
		if c, ok := e.cond.right.findFirstIf(); ok {
			return c, true
		}
		return e.cond, true
	case rfpwNeg:
		return e.left.findFirstIf()
	case rfpwAdd, rfpwSub, rfpwMul, rfpwDiv:
		if c, ok := e.left.findFirstIf(); ok {
			return c, true
		}
		return e.right.findFirstIf()
	}
	return rfPwCmp{}, false
}

func (e *rfPwExpr) specializeIf(target string, val bool) *rfPwExpr {
	switch e.kind {
	case rfpwIf:
		cl := e.cond.left.specializeIf(target, val)
		cr := e.cond.right.specializeIf(target, val)
		cond := rfPwCmp{op: e.cond.op, left: cl, right: cr}
		if cond.render() == target {
			if val {
				return e.thenE.specializeIf(target, val)
			}
			return e.elseE.specializeIf(target, val)
		}
		return &rfPwExpr{kind: rfpwIf, cond: cond, thenE: e.thenE.specializeIf(target, val), elseE: e.elseE.specializeIf(target, val)}
	case rfpwNeg:
		return &rfPwExpr{kind: rfpwNeg, left: e.left.specializeIf(target, val)}
	case rfpwAdd, rfpwSub, rfpwMul, rfpwDiv:
		return &rfPwExpr{kind: e.kind, left: e.left.specializeIf(target, val), right: e.right.specializeIf(target, val)}
	}
	return e
}

// rfPwSolveNonnegLP checks if `A * x = b, x >= 0` has an exact `*big.Rat`
// solution using Phase-I Simplex with Bland's anti-cycling rule.
func rfPwSolveNonnegLP(A [][]*big.Rat, b []*big.Rat) (x []*big.Rat, ok bool) {
	m := len(b)
	if m == 0 || m > 16 {
		return nil, false
	}
	n := len(A[0])
	if n == 0 || n > 64 {
		return nil, false
	}
	// Copy and make RHS nonnegative.
	rows := make([][]*big.Rat, m)
	rhs := make([]*big.Rat, m)
	for i := 0; i < m; i++ {
		rows[i] = make([]*big.Rat, n)
		rhs[i] = new(big.Rat).Set(b[i])
		flip := rhs[i].Sign() < 0
		if flip {
			rhs[i].Neg(rhs[i])
		}
		for j := 0; j < n; j++ {
			v := new(big.Rat).Set(A[i][j])
			if flip {
				v.Neg(v)
			}
			rows[i][j] = v
		}
	}
	// Phase-I tableau with m artificial variables.
	totCols := n + m
	tab := make([][]*big.Rat, m+1)
	for i := 0; i < m; i++ {
		tab[i] = make([]*big.Rat, totCols+1)
		for j := 0; j < n; j++ {
			tab[i][j] = rows[i][j]
		}
		for j := 0; j < m; j++ {
			if i == j {
				tab[i][n+j] = big.NewRat(1, 1)
			} else {
				tab[i][n+j] = new(big.Rat)
			}
		}
		tab[i][totCols] = rhs[i]
	}
	tab[m] = make([]*big.Rat, totCols+1)
	for j := 0; j <= totCols; j++ {
		tab[m][j] = new(big.Rat)
	}
	// Minimize sum of artificials => objective row = -sum of rows[i] for non-artificial cols.
	for i := 0; i < m; i++ {
		for j := 0; j < n; j++ {
			tab[m][j].Sub(tab[m][j], tab[i][j])
		}
		tab[m][totCols].Sub(tab[m][totCols], tab[i][totCols])
	}
	basis := make([]int, m)
	for i := 0; i < m; i++ {
		basis[i] = n + i
	}
	pivot := func(pr, pc int) {
		pv := new(big.Rat).Set(tab[pr][pc])
		for j := 0; j <= totCols; j++ {
			tab[pr][j].Quo(tab[pr][j], pv)
		}
		for i := 0; i <= m; i++ {
			if i == pr || tab[i][pc].Sign() == 0 {
				continue
			}
			f := new(big.Rat).Set(tab[i][pc])
			for j := 0; j <= totCols; j++ {
				if tab[pr][j].Sign() != 0 {
					tab[i][j].Sub(tab[i][j], new(big.Rat).Mul(f, tab[pr][j]))
				}
			}
		}
		basis[pr] = pc
	}
	for iter := 0; iter < 500; iter++ {
		// Bland's rule: smallest col index j < n with reduced cost < 0.
		pc := -1
		for j := 0; j < n; j++ {
			if tab[m][j].Sign() < 0 {
				pc = j
				break
			}
		}
		if pc < 0 {
			break
		}
		pr := -1
		var bestRatio *big.Rat
		for i := 0; i < m; i++ {
			if tab[i][pc].Sign() <= 0 {
				continue
			}
			ratio := new(big.Rat).Quo(tab[i][totCols], tab[i][pc])
			if pr < 0 || ratio.Cmp(bestRatio) < 0 || (ratio.Cmp(bestRatio) == 0 && basis[i] < basis[pr]) {
				pr = i
				bestRatio = ratio
			}
		}
		if pr < 0 {
			return nil, false
		}
		pivot(pr, pc)
	}
	if tab[m][totCols].Sign() != 0 {
		return nil, false
	}
	x = make([]*big.Rat, n)
	for j := 0; j < n; j++ {
		x[j] = new(big.Rat)
	}
	for i := 0; i < m; i++ {
		if basis[i] < n {
			x[basis[i]] = new(big.Rat).Set(tab[i][totCols])
		} else if tab[i][totCols].Sign() != 0 {
			return nil, false
		}
	}
	return x, true
}

// rfPwSolveFarkas checks whether `L_i(x) >= 0` (with optional strict `<`/`>`) is
// infeasible by finding `c_i >= 0` with `∑ c_i L_i = -1` (or `∑ c_i L_i = 0` with
// at least one strict constraint having `c_i > 0`).
func rfPwSolveFarkas(vars []string, linPolys []*ratPoly, stricts []bool) ([]*big.Rat, bool) {
	m := len(linPolys)
	if m == 0 || m > 12 {
		return nil, false
	}
	nv := len(vars)
	// Try strict contradiction: ∑ c_i L_i = -1, c_i >= 0.
	A := make([][]*big.Rat, nv+1)
	b := make([]*big.Rat, nv+1)
	for r := 0; r <= nv; r++ {
		A[r] = make([]*big.Rat, m)
		for j := 0; j < m; j++ {
			e := make([]int, nv)
			if r > 0 {
				e[r-1] = 1
			}
			c := linPolys[j].terms[monoKey(e)]
			if c == nil {
				c = new(big.Rat)
			}
			A[r][j] = new(big.Rat).Set(c)
		}
		if r == 0 {
			b[r] = big.NewRat(-1, 1)
		} else {
			b[r] = new(big.Rat)
		}
	}
	if cs, ok := rfPwSolveNonnegLP(A, b); ok {
		return cs, true
	}
	// Also try homogeneous strict contradiction: c_k >= 1 for some strict k, ∑ c_i L_i = 0.
	for k := 0; k < m; k++ {
		if !stricts[k] {
			continue
		}
		A2 := make([][]*big.Rat, nv+1)
		b2 := make([]*big.Rat, nv+1)
		for r := 0; r <= nv; r++ {
			A2[r] = make([]*big.Rat, m)
			b2[r] = new(big.Rat)
			for j := 0; j < m; j++ {
				e := make([]int, nv)
				if r > 0 {
					e[r-1] = 1
				}
				c := linPolys[j].terms[monoKey(e)]
				if c == nil {
					c = new(big.Rat)
				}
				A2[r][j] = new(big.Rat).Set(c)
				if j == k {
					b2[r].Sub(b2[r], c)
				}
			}
		}
		if cs, ok := rfPwSolveNonnegLP(A2, b2); ok {
			cs[k] = new(big.Rat).Add(cs[k], big.NewRat(1, 1))
			return cs, true
		}
	}
	return nil, false
}

// rfPwCertifyQuadraticLeaf certifies `q >= 0` under linear hypotheses `L_i >= 0`
// via (1) Farkas infeasibility, (2) global SOS, or (3) exact `*big.Rat` simplex
// Krivine-Handelman degree-2 cone `q = c0 + ∑ c_i L_i + ∑_{i<=j} c_{ij} L_i L_j`.
func rfPwCertifyQuadraticLeaf(vars []string, q *ratPoly, linPolys []*ratPoly, hypNames []string, stricts []bool) (string, bool) {
	if cs, okF := rfPwSolveFarkas(vars, linPolys, stricts); okF {
		var parts []string
		var pTerms []string
		for i, c := range cs {
			if c.Sign() <= 0 {
				continue
			}
			cStr := rfFormatConstRat(c)
			lStr := rfFormatRatPoly(linPolys[i], nil)
			parts = append(parts, fmt.Sprintf("(%s * (%s))", cStr, lStr))
			if stricts[i] {
				pTerms = append(pTerms, fmt.Sprintf("(Rat.mul_pos (by grind : (0 : Rat) < %s) %s)", cStr, hypNames[i]))
			} else {
				pTerms = append(pTerms, fmt.Sprintf("(Rat.mul_nonneg (by grind : (0 : Rat) ≤ %s) %s)", cStr, hypNames[i]))
			}
		}
		if len(parts) > 0 {
			// Compute constant sum.
			sumP := newRatPoly(vars)
			anyStrict := false
			for i, c := range cs {
				if c.Sign() > 0 {
					sumP = sumP.add(rfPolyScale(linPolys[i], c))
					if stricts[i] {
						anyStrict = true
					}
				}
			}
			cv, isC := rfPolyIsConst(sumP)
			if isC && (cv.Sign() < 0 || (cv.Sign() == 0 && anyStrict)) {
				cStr := rfFormatConstRat(cv)
				return fmt.Sprintf("exfalso; have _hfid : %s = %s := by grind only\nhave _hfnn : (0 : Rat) %s %s := by grind\ngrind",
					strings.Join(parts, " + "), cStr, func() string {
						if anyStrict {
							return "<"
						}
						return "≤"
					}(), strings.Join(parts, " + ")), true
			}
		}
	}
	if rfPolyIsZero(q) {
		return "grind only", true
	}
	if cv, isC := rfPolyIsConst(q); isC && cv.Sign() >= 0 {
		return "grind", true
	}
	// Global exact rational SOS check (handles `(x-y)^2/2`, `(1-x)^2`, etc.!).
	if terms, okS := findRatSOSTerms(q); okS && len(terms) > 0 {
		scale, cleared, okC := clearSOSTermDenominators(terms, vars)
		if okC && verifyClearedSOSIdentity(q, scale, cleared) {
			var sqParts []string
			var prParts []string
			for i, ct := range cleared {
				qs := rfFormatRatPoly(ct.poly, nil)
				wS := ct.weight.String()
				if ct.weight.Cmp(big.NewInt(1)) == 0 {
					sqParts = append(sqParts, fmt.Sprintf("((%s) * (%s))", qs, qs))
					prParts = append(prParts, fmt.Sprintf("_hsq (%s)", qs))
				} else {
					sqParts = append(sqParts, fmt.Sprintf("((%s : Rat) * ((%s) * (%s)))", wS, qs, qs))
					prParts = append(prParts, fmt.Sprintf("Rat.mul_nonneg (by decide : (0 : Rat) ≤ %s) (_hsq (%s))", wS, qs))
				}
				_ = i
			}
			acc := prParts[0]
			for _, pr := range prParts[1:] {
				acc = fmt.Sprintf("Rat.add_nonneg (%s) (%s)", acc, pr)
			}
			sStr := scale.String()
			qStr := rfFormatRatPoly(q, nil)
			return fmt.Sprintf("have _hid : (%s : Rat) * (%s) = %s := by grind only\nhave _hpos := %s\nhave _hnn : (0 : Rat) ≤ (%s : Rat) * (%s) := _hid.symm ▸ (%s)\nhave _hfin := Rat.mul_nonneg _hnn (Rat.le_of_lt (Rat.inv_pos.mpr (by decide : (0 : Rat) < %s)))\ngrind",
				sStr, qStr, strings.Join(sqParts, " + "), acc, sStr, qStr, acc, sStr), true
		}
	}

	// Build Krivine-Handelman degree-2 dictionary: {1, L_i, L_i * L_j (i<=j)}.
	type khBasis struct {
		poly  *ratPoly
		expr  string
		proof string
	}
	var basis []khBasis
	basis = append(basis, khBasis{
		poly:  newRatPolyConst(vars, big.NewRat(1, 1)),
		expr:  "(1 : Rat)",
		proof: "(by decide : (0 : Rat) ≤ 1)",
	})
	for _, lp := range linPolys {
		hp := fmt.Sprintf("(by grind : (0 : Rat) ≤ %s)", rfFormatRatPoly(lp, nil))
		basis = append(basis, khBasis{
			poly:  lp,
			expr:  fmt.Sprintf("(%s)", rfFormatRatPoly(lp, nil)),
			proof: hp,
		})
	}
	if q.totalDegree() <= 2 {
		for i := 0; i < len(linPolys); i++ {
			hi := fmt.Sprintf("(by grind : (0 : Rat) ≤ %s)", rfFormatRatPoly(linPolys[i], nil))
			for j := i; j < len(linPolys); j++ {
				if len(basis) >= 60 {
					break
				}
				hj := fmt.Sprintf("(by grind : (0 : Rat) ≤ %s)", rfFormatRatPoly(linPolys[j], nil))
				prodP := linPolys[i].mul(linPolys[j])
				basis = append(basis, khBasis{
					poly:  prodP,
					expr:  fmt.Sprintf("((%s) * (%s))", rfFormatRatPoly(linPolys[i], nil), rfFormatRatPoly(linPolys[j], nil)),
					proof: fmt.Sprintf("(Rat.mul_nonneg %s %s)", hi, hj),
				})
			}
		}
	}

	// Collect all monomials appearing in q or basis.
	monoSet := make(map[string]bool)
	for k := range q.terms {
		monoSet[k] = true
	}
	for _, bi := range basis {
		for k := range bi.poly.terms {
			monoSet[k] = true
		}
	}
	var monos []string
	for k := range monoSet {
		monos = append(monos, k)
	}
	sort.Strings(monos)
	if len(monos) > 16 || len(basis) > 64 {
		return "", false
	}
	A := make([][]*big.Rat, len(monos))
	b := make([]*big.Rat, len(monos))
	for r, mk := range monos {
		A[r] = make([]*big.Rat, len(basis))
		for c, bi := range basis {
			v := bi.poly.terms[mk]
			if v == nil {
				v = new(big.Rat)
			}
			A[r][c] = new(big.Rat).Set(v)
		}
		bv := q.terms[mk]
		if bv == nil {
			bv = new(big.Rat)
		}
		b[r] = new(big.Rat).Set(bv)
	}
	sol, okLP := rfPwSolveNonnegLP(A, b)
	if !okLP {
		return "", false
	}
	// Verify exact polynomial identity.
	chk := newRatPoly(vars)
	var exprParts []string
	var prParts []string
	for c, w := range sol {
		if w.Sign() <= 0 {
			continue
		}
		chk = chk.add(rfPolyScale(basis[c].poly, w))
		wStr := rfFormatConstRat(w)
		exprParts = append(exprParts, fmt.Sprintf("(%s * %s)", wStr, basis[c].expr))
		prParts = append(prParts, fmt.Sprintf("(Rat.mul_nonneg (by grind : (0 : Rat) ≤ %s) %s)", wStr, basis[c].proof))
	}
	if !rfPolyEqual(chk, q) || len(exprParts) == 0 {
		return "", false
	}
	acc := prParts[0]
	for _, p := range prParts[1:] {
		acc = fmt.Sprintf("(Rat.add_nonneg %s %s)", acc, p)
	}
	return fmt.Sprintf("have _hkh : %s = %s := by grind only\nhave _hnn : (0 : Rat) ≤ %s := _hkh.symm ▸ %s\ngrind",
		rfFormatRatPoly(q, nil), strings.Join(exprParts, " + "), rfFormatRatPoly(q, nil), acc), true
}

// rfPwParse parses a Rat expression with nested `if cond then e1 else e2` and `let name := rhs`.
func rfPwParseExpr(src string, envVars map[string]bool, letFns map[string]struct {
	params []string
	body   string
}) (*rfPwExpr, bool) {
	s := strings.TrimSpace(src)
	for len(s) >= 2 && s[0] == '(' && s[len(s)-1] == ')' {
		d := 0
		match := true
		for i := 0; i < len(s)-1; i++ {
			switch s[i] {
			case '(':
				d++
			case ')':
				d--
				if d == 0 {
					match = false
				}
			}
			if !match {
				break
			}
		}
		if !match {
			break
		}
		s = strings.TrimSpace(s[1 : len(s)-1])
	}
	if s == "" {
		return nil, false
	}
	// Handle nested local `let a := expr\nbody` or `let a := expr; body`.
	if strings.HasPrefix(s, "let ") {
		after := strings.TrimLeft(s[4:], " \t")
		ni := 0
		for ni < len(after) && isIdentCharByte(after[ni]) {
			ni++
		}
		if ni == 0 {
			return nil, false
		}
		name := after[:ni]
		rest := strings.TrimLeft(after[ni:], " \t")
		if !strings.HasPrefix(rest, ":=") {
			return nil, false
		}
		rhsStart := strings.TrimLeft(rest[2:], " \t")
		d := 0
		end := -1
		for i := 0; i < len(rhsStart); i++ {
			switch rhsStart[i] {
			case '(':
				d++
			case ')':
				if d > 0 {
					d--
				}
			case ';', '\n':
				if d == 0 {
					end = i
				}
			}
			if end >= 0 {
				break
			}
		}
		if end < 0 {
			return nil, false
		}
		rhs := strings.TrimSpace(rhsStart[:end])
		body := strings.TrimSpace(rhsStart[end+1:])
		rhsNode, okR := rfPwParseExpr(rhs, envVars, letFns)
		if !okR {
			return nil, false
		}
		bodyNode, okB := rfPwParseExpr(body, mergeBoolSet(envVars, name), letFns)
		if !okB {
			return nil, false
		}
		return rfPwSubstVar(bodyNode, name, rhsNode), true
	}

	// Tokenize simple expressions supporting `if ... then ... else ...`, `+ - * /`, parens, function calls.
	toks := rfPwLex(s)
	pos := 0
	var parseE func() (*rfPwExpr, bool)
	var parseAdd func() (*rfPwExpr, bool)
	var parseMul func() (*rfPwExpr, bool)
	var parseUnary func() (*rfPwExpr, bool)
	var parseAtom func() (*rfPwExpr, bool)
	var parseCmp func() (rfPwCmp, bool)

	peek := func() string {
		if pos >= len(toks) {
			return ""
		}
		return toks[pos]
	}
	next := func() string {
		if pos >= len(toks) {
			return ""
		}
		t := toks[pos]
		pos++
		return t
	}

	parseCmp = func() (rfPwCmp, bool) {
		l, okL := parseAdd()
		if !okL {
			return rfPwCmp{}, false
		}
		opTok := next()
		var op rfCmpOp
		switch opTok {
		case "≤", "<=":
			op = rfOpLe
		case "<":
			op = rfOpLt
		case "≥", ">=":
			op = rfOpGe
		case ">":
			op = rfOpGt
		case "=":
			op = rfOpEq
		default:
			return rfPwCmp{}, false
		}
		r, okR := parseAdd()
		if !okR {
			return rfPwCmp{}, false
		}
		return rfPwCmp{op: op, left: l, right: r}, true
	}

	parseE = func() (*rfPwExpr, bool) {
		if peek() == "if" {
			next()
			c, okC := parseCmp()
			if !okC || next() != "then" {
				return nil, false
			}
			te, okT := parseE()
			if !okT || next() != "else" {
				return nil, false
			}
			ee, okEl := parseE()
			if !okEl {
				return nil, false
			}
			return &rfPwExpr{kind: rfpwIf, cond: c, thenE: te, elseE: ee}, true
		}
		return parseAdd()
	}

	parseAdd = func() (*rfPwExpr, bool) {
		l, okL := parseMul()
		if !okL {
			return nil, false
		}
		for peek() == "+" || peek() == "-" {
			op := next()
			r, okR := parseMul()
			if !okR {
				return nil, false
			}
			k := rfpwAdd
			if op == "-" {
				k = rfpwSub
			}
			l = &rfPwExpr{kind: k, left: l, right: r}
		}
		return l, true
	}

	parseMul = func() (*rfPwExpr, bool) {
		l, okL := parseUnary()
		if !okL {
			return nil, false
		}
		for peek() == "*" || peek() == "/" {
			op := next()
			r, okR := parseUnary()
			if !okR {
				return nil, false
			}
			k := rfpwMul
			if op == "/" {
				k = rfpwDiv
			}
			l = &rfPwExpr{kind: k, left: l, right: r}
		}
		return l, true
	}

	parseUnary = func() (*rfPwExpr, bool) {
		if peek() == "-" {
			next()
			sub, ok := parseUnary()
			if !ok {
				return nil, false
			}
			return &rfPwExpr{kind: rfpwNeg, left: sub}, true
		}
		return parseAtom()
	}

	parseAtom = func() (*rfPwExpr, bool) {
		t := peek()
		if t == "" {
			return nil, false
		}
		if t == "(" {
			next()
			sub, ok := parseE()
			if !ok || next() != ")" {
				return nil, false
			}
			return sub, true
		}
		if fn, isFn := letFns[t]; isFn {
			next()
			args := make([]*rfPwExpr, len(fn.params))
			for i := range fn.params {
				arg, okA := parseAtom()
				if !okA {
					return nil, false
				}
				args[i] = arg
			}
			innerVars := make(map[string]bool, len(envVars)+len(fn.params))
			for k, v := range envVars {
				innerVars[k] = v
			}
			for _, prm := range fn.params {
				innerVars[prm] = true
			}
			bodyNode, okB := rfPwParseExpr(fn.body, innerVars, letFns)
			if !okB {
				return nil, false
			}
			for i, prm := range fn.params {
				bodyNode = rfPwSubstVar(bodyNode, prm, args[i])
			}
			return bodyNode, true
		}
		if t[0] >= '0' && t[0] <= '9' {
			next()
			iv, okI := new(big.Int).SetString(t, 10)
			if !okI {
				return nil, false
			}
			return &rfPwExpr{kind: rfpwConst, val: new(big.Rat).SetInt(iv)}, true
		}
		if envVars[t] {
			next()
			return &rfPwExpr{kind: rfpwVar, name: t}, true
		}
		return nil, false
	}

	node, ok := parseE()
	if !ok || pos != len(toks) {
		return nil, false
	}
	return node, true
}

func mergeBoolSet(src map[string]bool, add string) map[string]bool {
	out := make(map[string]bool, len(src)+1)
	for k, v := range src {
		out[k] = v
	}
	out[add] = true
	return out
}

func rfPwSubstVar(e *rfPwExpr, target string, rep *rfPwExpr) *rfPwExpr {
	switch e.kind {
	case rfpwVar:
		if e.name == target {
			return rep
		}
		return e
	case rfpwConst:
		return e
	case rfpwNeg:
		return &rfPwExpr{kind: rfpwNeg, left: rfPwSubstVar(e.left, target, rep)}
	case rfpwAdd, rfpwSub, rfpwMul, rfpwDiv:
		return &rfPwExpr{kind: e.kind, left: rfPwSubstVar(e.left, target, rep), right: rfPwSubstVar(e.right, target, rep)}
	case rfpwIf:
		return &rfPwExpr{
			kind:  rfpwIf,
			cond:  rfPwCmp{op: e.cond.op, left: rfPwSubstVar(e.cond.left, target, rep), right: rfPwSubstVar(e.cond.right, target, rep)},
			thenE: rfPwSubstVar(e.thenE, target, rep),
			elseE: rfPwSubstVar(e.elseE, target, rep),
		}
	}
	return e
}

func rfPwLex(s string) []string {
	var toks []string
	for i := 0; i < len(s); {
		r, w := utf8.DecodeRuneInString(s[i:])
		if unicode.IsSpace(r) {
			i += w
			continue
		}
		switch r {
		case '(', ')', '+', '-', '*', '/', '=':
			toks = append(toks, string(r))
			i += w
		case '≤', '≥':
			toks = append(toks, string(r))
			i += w
		case '<':
			if i+1 < len(s) && s[i+1] == '=' {
				toks = append(toks, "<=")
				i += 2
			} else {
				toks = append(toks, "<")
				i += 1
			}
		case '>':
			if i+1 < len(s) && s[i+1] == '=' {
				toks = append(toks, ">=")
				i += 2
			} else {
				toks = append(toks, ">")
				i += 1
			}
		default:
			start := i
			for i < len(s) {
				r2, w2 := utf8.DecodeRuneInString(s[i:])
				if unicode.IsSpace(r2) || strings.ContainsRune("()+-*/=≤≥<>", r2) {
					break
				}
				i += w2
			}
			toks = append(toks, s[start:i])
		}
	}
	return toks
}

// synthRatPiecewiseLetIf handles Rat inequalities with leading `let f := fun ... => ...`
// definitions containing nested `let` and `if` branches (e.g. Huber convexity,
// piecewise absolute-value / hinge / spline inequalities).
func synthRatPiecewiseLetIf(stmt string) (string, bool) {
	norm := strings.ReplaceAll(stmt, "\r\n", "\n")
	if !strings.Contains(norm, "let ") || !strings.Contains(norm, "if ") || !strings.Contains(norm, "Rat") {
		return "", false
	}
	if strings.Contains(norm, "let rec ") || strings.Contains(norm, "match ") || strings.Contains(norm, "Option") || strings.Contains(norm, "∃") {
		return "", false
	}
	// Parse leading `let <name> := fun (<params> : Rat) => <body>` up to top-level `∀`.
	faIdx := strings.Index(norm, "∀")
	if faIdx <= 0 {
		return "", false
	}
	declPart := strings.TrimRight(strings.TrimSpace(norm[:faIdx]), "; \t\n")
	goalPart := strings.TrimSpace(norm[faIdx:])
	letFns := make(map[string]struct {
		params []string
		body   string
	})
	var letFnOrder []string
	cur := declPart
	for strings.HasPrefix(strings.TrimSpace(cur), "let ") {
		cur = strings.TrimSpace(cur)
		after := strings.TrimLeft(cur[4:], " \t")
		ni := 0
		for ni < len(after) && isIdentCharByte(after[ni]) {
			ni++
		}
		if ni == 0 {
			return "", false
		}
		fnName := after[:ni]
		rest := strings.TrimLeft(after[ni:], " \t")
		if !strings.HasPrefix(rest, ":=") {
			return "", false
		}
		rest = strings.TrimLeft(rest[2:], " \t")
		if !strings.HasPrefix(rest, "fun ") {
			return "", false
		}
		arrowIdx := strings.Index(rest, "=>")
		if arrowIdx < 0 {
			return "", false
		}
		paramRaw := strings.TrimSpace(rest[4:arrowIdx])
		paramRaw = strings.Trim(paramRaw, "()")
		colonIdx := strings.IndexByte(paramRaw, ':')
		if colonIdx < 0 || strings.TrimSpace(paramRaw[colonIdx+1:]) != "Rat" {
			return "", false
		}
		params := strings.Fields(paramRaw[:colonIdx])
		if len(params) == 0 {
			return "", false
		}
		bodyStart := rest[arrowIdx+2:]
		// Next top-level `let ` starts after a newline or a depth-0 `; `.
		nextLet := -1
		d := 0
		for i := 0; i < len(bodyStart); i++ {
			switch bodyStart[i] {
			case '(':
				d++
			case ')':
				if d > 0 {
					d--
				}
			case '\n':
				if d == 0 && strings.HasPrefix(bodyStart[i+1:], "let ") {
					nextLet = i
				}
			case ';':
				if d == 0 && strings.HasPrefix(strings.TrimLeft(bodyStart[i+1:], " \t"), "let ") {
					nextLet = i
				}
			}
			if nextLet >= 0 {
				break
			}
		}
		var body string
		if nextLet >= 0 {
			body = strings.TrimRight(strings.TrimSpace(bodyStart[:nextLet]), ";")
			cur = strings.TrimLeft(bodyStart[nextLet+1:], " \t\n")
		} else {
			body = strings.TrimRight(strings.TrimSpace(bodyStart), ";")
			cur = ""
		}
		letFnOrder = append(letFnOrder, fnName)
		letFns[fnName] = struct {
			params []string
			body   string
		}{params: params, body: body}
	}
	if len(letFns) == 0 || strings.TrimSpace(cur) != "" {
		return "", false
	}

	// Parse `∀ (x y : Rat), lhs ≤ rhs`.
	commaIdx := strings.IndexByte(goalPart, ',')
	if commaIdx < 0 {
		return "", false
	}
	bindRaw := strings.TrimPrefix(strings.TrimSpace(goalPart[:commaIdx]), "∀")
	bindRaw = strings.Trim(strings.TrimSpace(bindRaw), "()")
	colonIdx := strings.IndexByte(bindRaw, ':')
	if colonIdx < 0 || strings.TrimSpace(bindRaw[colonIdx+1:]) != "Rat" {
		return "", false
	}
	vars := strings.Fields(bindRaw[:colonIdx])
	if len(vars) == 0 || len(vars) > 4 {
		return "", false
	}
	varSet := make(map[string]bool, len(vars))
	for _, v := range vars {
		varSet[v] = true
	}
	concRaw := strings.TrimSpace(goalPart[commaIdx+1:])
	if strings.Contains(concRaw, "→") || strings.Contains(concRaw, "∧") {
		return "", false
	}
	// Split top-level comparison operator.
	var op rfCmpOp
	var lhsRaw, rhsRaw string
	for _, cand := range []struct {
		sym string
		op  rfCmpOp
	}{
		{"≤", rfOpLe}, {"<=", rfOpLe}, {"≥", rfOpGe}, {">=", rfOpGe}, {"<", rfOpLt}, {">", rfOpGt},
	} {
		idx := strings.Index(concRaw, cand.sym)
		if idx > 0 {
			op = cand.op
			lhsRaw = strings.TrimSpace(concRaw[:idx])
			rhsRaw = strings.TrimSpace(concRaw[idx+len(cand.sym):])
			break
		}
	}
	if lhsRaw == "" || rhsRaw == "" || op == rfOpEq {
		return "", false
	}
	lhsE, okL := rfPwParseExpr(lhsRaw, varSet, letFns)
	rhsE, okR := rfPwParseExpr(rhsRaw, varSet, letFns)
	if !okL || !okR {
		return "", false
	}
	if op == rfOpGe || op == rfOpGt {
		lhsE, rhsE = rhsE, lhsE
	}
	diffE := &rfPwExpr{kind: rfpwSub, left: rhsE, right: lhsE}

	// Soundness grid check on rational points.
	grid := []*big.Rat{
		big.NewRat(-3, 1), big.NewRat(-2, 1), big.NewRat(-3, 2), big.NewRat(-1, 1),
		big.NewRat(-1, 2), big.NewRat(0, 1), big.NewRat(1, 2), big.NewRat(1, 1),
		big.NewRat(3, 2), big.NewRat(2, 1), big.NewRat(3, 1),
	}
	if len(vars) >= 3 {
		grid = []*big.Rat{big.NewRat(-2, 1), big.NewRat(-1, 1), big.NewRat(0, 1), big.NewRat(1, 1), big.NewRat(2, 1)}
	}
	envEval := make(map[string]*big.Rat, len(vars))
	var checkGrid func(idx int) bool
	checkGrid = func(idx int) bool {
		if idx == len(vars) {
			v := diffE.eval(envEval)
			if op == rfOpLt || op == rfOpGt {
				return v.Sign() > 0
			}
			return v.Sign() >= 0
		}
		for _, g := range grid {
			envEval[vars[idx]] = g
			if !checkGrid(idx + 1) {
				return false
			}
		}
		return true
	}
	if !checkGrid(0) {
		return "", false
	}

	// Recursive case split on every `if` condition inside diffE with Farkas pruning.
	if op == rfOpLt || op == rfOpGt {
		return "", false
	}
	used := make(map[string]bool, len(vars)+16)
	for _, v := range vars {
		used[v] = true
	}
	nodeCount := 0
	var buildTree func(curDiff *rfPwExpr, linPolys []*ratPoly, hypNames []string, stricts []bool, indent string) (string, bool)
	buildTree = func(curDiff *rfPwExpr, linPolys []*ratPoly, hypNames []string, stricts []bool, indent string) (string, bool) {
		nodeCount++
		if nodeCount > 256 {
			return "", false
		}
		// Prune infeasible branches immediately using exact Farkas certificate.
		if cs, okF := rfPwSolveFarkas(vars, linPolys, stricts); okF {
			_ = cs
			// Emit Farkas contradiction leaf directly.
			if tac, ok := rfPwCertifyQuadraticLeaf(vars, newRatPoly(vars), linPolys, hypNames, stricts); ok {
				return indent + strings.ReplaceAll(tac, "\n", "\n"+indent), true
			}
			return "", false
		}
		cond, hasIf := curDiff.findFirstIf()
		if !hasIf {
			qPoly, okP := curDiff.toRatPoly(vars)
			if !okP {
				return "", false
			}
			tac, okT := rfPwCertifyQuadraticLeaf(vars, qPoly, linPolys, hypNames, stricts)
			if !okT {
				return "", false
			}
			return indent + strings.ReplaceAll(tac, "\n", "\n"+indent), true
		}
		lPol, okLP := cond.left.toRatPoly(vars)
		rPol, okRP := cond.right.toRatPoly(vars)
		if !okLP || !okRP {
			return "", false
		}
		// Pos branch: `lPol ≤ rPol` => `rPol - lPol ≥ 0`.
		// Neg branch: `¬ (lPol ≤ rPol)` => `lPol - rPol > 0`.
		if cond.op != rfOpLe && cond.op != rfOpLt {
			return "", false
		}
		var posP, negP *ratPoly
		var posS, negS bool
		if cond.op == rfOpLe {
			posP = rPol.sub(lPol)
			posS = false
			negP = lPol.sub(rPol)
			negS = true
		} else {
			posP = rPol.sub(lPol)
			posS = true
			negP = lPol.sub(rPol)
			negS = false
		}
		if posP.totalDegree() > 1 || negP.totalDegree() > 1 {
			return "", false
		}
		condKey := cond.render()
		hn := freshLocalName("_hc", used)
		lpT := append(append([]*ratPoly(nil), linPolys...), posP)
		hnT := append(append([]string(nil), hypNames...), hn)
		stT := append(append([]bool(nil), stricts...), posS)
		thenTac, okT := buildTree(curDiff.specializeIf(condKey, true), lpT, hnT, stT, indent+"  ")
		if !okT {
			return "", false
		}
		lpE := append(append([]*ratPoly(nil), linPolys...), negP)
		hnE := append(append([]string(nil), hypNames...), hn)
		stE := append(append([]bool(nil), stricts...), negS)
		elseTac, okE := buildTree(curDiff.specializeIf(condKey, false), lpE, hnE, stE, indent+"  ")
		if !okE {
			return "", false
		}
		var b strings.Builder
		fmt.Fprintf(&b, "%sby_cases %s : %s\n", indent, hn, condKey)
		fmt.Fprintf(&b, "%s· simp only [ite_eq_left %s]\n%s\n", indent, hn, thenTac)
		fmt.Fprintf(&b, "%s· simp only [ite_eq_right %s]\n%s", indent, hn, elseTac)
		return b.String(), true
	}

	treeTac, okTree := buildTree(diffE, nil, nil, nil, "")
	if !okTree {
		return "", false
	}
	var sb strings.Builder
	sb.WriteString("have _hsq : ∀ _x : Rat, (0 : Rat) ≤ _x * _x := fun _x => by\n")
	sb.WriteString("  rcases @Rat.le_total 0 _x with _h | _h\n")
	sb.WriteString("  · exact Rat.mul_nonneg _h _h\n")
	sb.WriteString("  · have _hm := Rat.mul_nonneg (by grind : (0 : Rat) ≤ -_x) (by grind : (0 : Rat) ≤ -_x); grind\n")
	fmt.Fprintf(&sb, "have _hpw : ∀ (%s : Rat), (0 : Rat) ≤ %s := by\n", strings.Join(vars, " "), diffE.render())
	fmt.Fprintf(&sb, "  intro %s\n", strings.Join(vars, " "))
	sb.WriteString(indentBlock(treeTac, "  ") + "\n")
	fmt.Fprintf(&sb, "intro %s %s\n", strings.Join(letFnOrder, " "), strings.Join(vars, " "))
	fmt.Fprintf(&sb, "dsimp only [%s]\n", strings.Join(letFnOrder, ", "))
	fmt.Fprintf(&sb, "have _hh := _hpw %s\n", strings.Join(vars, " "))
	sb.WriteString("grind")
	return sb.String(), true
}
