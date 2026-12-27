package vade

import (
	"fmt"
	"strconv"
	"strings"
	"unicode"
	"unicode/utf8"
)

// SynthesizeHOQuantifierProof is Noether's Engine #10 ("ho_quantifier"):
// a zero-AI, zero-Mathlib, pure-core Lean 4.37.1 synthesizer for higher-order
// and alternating-quantifier theorems across eight general mathematical families:
//  1. Galois connections / order adjunctions (unit, counit, monotonicity, triangle, idempotence)
//  2. Section-retraction pairs (injectivity, surjectivity, idempotence of s ∘ r, cancellation)
//  3. Balanced / shifted affine modulo ∀∃ Skolem witnesses over Int
//  4. Discrete Knaster-Tarski bounded monotone fixpoint induction on Nat
//  5. Exhaustive finite-domain endomorphism laws over Bool and Bool → Bool
//  6. Finite-window pigeonhole collisions over Nat → Bool
//  7. Discrete intermediate-value sign-crossing induction over Nat → Int / Nat → Nat
//  8. Cantor diagonalization over Prop- and Bool-valued binary relations
//
// All synthesized tactics use fresh `_ho_*` binder names to guarantee binder hygiene
// and never emit sorry, sorryAx, native_decide, ofReduceBool, or trustCompiler.
func SynthesizeHOQuantifierProof(stmt string) (string, bool) {
	norm := strings.TrimSpace(strings.ReplaceAll(stmt, "\r\n", "\n"))
	if norm == "" || strings.Contains(norm, "let rec ") {
		return "", false
	}
	if tac, ok := hoqSynthGaloisConnection(norm); ok {
		return tac, true
	}
	if tac, ok := hoqSynthSectionRetraction(norm); ok {
		return tac, true
	}
	if tac, ok := hoqSynthBalancedModulo(norm); ok {
		return tac, true
	}
	if tac, ok := hoqSynthDiscreteKnasterTarski(norm); ok {
		return tac, true
	}
	if tac, ok := hoqSynthBoolEndomorphism(norm); ok {
		return tac, true
	}
	if tac, ok := hoqSynthPigeonholeBoolWindow(norm); ok {
		return tac, true
	}
	if tac, ok := hoqSynthDiscreteIVT(norm); ok {
		return tac, true
	}
	if tac, ok := hoqSynthCantorDiagonal(norm); ok {
		return tac, true
	}
	if tac, ok := hoqSynthWave2(norm); ok {
		return tac, true
	}
	return "", false
}

// ---------------------------------------------------------------------------
// Shared Unicode-aware lexer & lightweight recursive-descent parser (prefix hoq)
// ---------------------------------------------------------------------------

type hoqTokKind int

const (
	hoqEOF hoqTokKind = iota
	hoqIdent
	hoqInt
	hoqLParen
	hoqRParen
	hoqLBrace
	hoqRBrace
	hoqColon
	hoqComma
	hoqForall
	hoqExists
	hoqArrow
	hoqIff
	hoqAnd
	hoqOr
	hoqNot
	hoqEq
	hoqNeq
	hoqLt
	hoqLe
	hoqGt
	hoqGe
	hoqPlus
	hoqMinus
	hoqStar
	hoqSlash
	hoqPercent
	hoqBoolAnd
	hoqBoolOr
	hoqBoolEq
	hoqBangEq
)

type hoqTok struct {
	kind hoqTokKind
	text string
}

func hoqIsIdentStart(r rune) bool {
	return r == '_' || unicode.IsLetter(r)
}

func hoqIsIdentCont(r rune) bool {
	return r == '_' || r == '\'' || unicode.IsLetter(r) || unicode.IsDigit(r)
}

func hoqLex(src string) ([]hoqTok, error) {
	var toks []hoqTok
	for i := 0; i < len(src); {
		r, w := utf8.DecodeRuneInString(src[i:])
		if unicode.IsSpace(r) {
			i += w
			continue
		}
		switch r {
		case '∀':
			toks = append(toks, hoqTok{hoqForall, "∀"})
			i += w
			continue
		case '∃':
			toks = append(toks, hoqTok{hoqExists, "∃"})
			i += w
			continue
		case '→':
			toks = append(toks, hoqTok{hoqArrow, "→"})
			i += w
			continue
		case '↔':
			toks = append(toks, hoqTok{hoqIff, "↔"})
			i += w
			continue
		case '∧':
			toks = append(toks, hoqTok{hoqAnd, "∧"})
			i += w
			continue
		case '∨':
			toks = append(toks, hoqTok{hoqOr, "∨"})
			i += w
			continue
		case '¬':
			toks = append(toks, hoqTok{hoqNot, "¬"})
			i += w
			continue
		case '≠':
			toks = append(toks, hoqTok{hoqNeq, "≠"})
			i += w
			continue
		case '≤':
			toks = append(toks, hoqTok{hoqLe, "≤"})
			i += w
			continue
		case '≥':
			toks = append(toks, hoqTok{hoqGe, "≥"})
			i += w
			continue
		}
		rest := src[i:]
		switch {
		case strings.HasPrefix(rest, "<->"):
			toks = append(toks, hoqTok{hoqIff, "<->"})
			i += 3
			continue
		case strings.HasPrefix(rest, "->"):
			toks = append(toks, hoqTok{hoqArrow, "->"})
			i += 2
			continue
		case strings.HasPrefix(rest, `/\`):
			toks = append(toks, hoqTok{hoqAnd, `/\`})
			i += 2
			continue
		case strings.HasPrefix(rest, `\/`):
			toks = append(toks, hoqTok{hoqOr, `\/`})
			i += 2
			continue
		case strings.HasPrefix(rest, "&&"):
			toks = append(toks, hoqTok{hoqBoolAnd, "&&"})
			i += 2
			continue
		case strings.HasPrefix(rest, "||"):
			toks = append(toks, hoqTok{hoqBoolOr, "||"})
			i += 2
			continue
		case strings.HasPrefix(rest, "=="):
			toks = append(toks, hoqTok{hoqBoolEq, "=="})
			i += 2
			continue
		case strings.HasPrefix(rest, "!="):
			toks = append(toks, hoqTok{hoqNeq, "!="})
			i += 2
			continue
		case strings.HasPrefix(rest, "<="):
			toks = append(toks, hoqTok{hoqLe, "<="})
			i += 2
			continue
		case strings.HasPrefix(rest, ">="):
			toks = append(toks, hoqTok{hoqGe, ">="})
			i += 2
			continue
		}
		switch r {
		case '(':
			toks = append(toks, hoqTok{hoqLParen, "("})
			i++
			continue
		case ')':
			toks = append(toks, hoqTok{hoqRParen, ")"})
			i++
			continue
		case '{':
			toks = append(toks, hoqTok{hoqLBrace, "{"})
			i++
			continue
		case '}':
			toks = append(toks, hoqTok{hoqRBrace, "}"})
			i++
			continue
		case ':':
			toks = append(toks, hoqTok{hoqColon, ":"})
			i++
			continue
		case ',':
			toks = append(toks, hoqTok{hoqComma, ","})
			i++
			continue
		case '!':
			toks = append(toks, hoqTok{hoqNot, "!"})
			i++
			continue
		case '=':
			toks = append(toks, hoqTok{hoqEq, "="})
			i++
			continue
		case '<':
			toks = append(toks, hoqTok{hoqLt, "<"})
			i++
			continue
		case '>':
			toks = append(toks, hoqTok{hoqGt, ">"})
			i++
			continue
		case '+':
			toks = append(toks, hoqTok{hoqPlus, "+"})
			i++
			continue
		case '-':
			toks = append(toks, hoqTok{hoqMinus, "-"})
			i++
			continue
		case '*':
			toks = append(toks, hoqTok{hoqStar, "*"})
			i++
			continue
		case '/':
			toks = append(toks, hoqTok{hoqSlash, "/"})
			i++
			continue
		case '%':
			toks = append(toks, hoqTok{hoqPercent, "%"})
			i++
			continue
		}
		if r >= '0' && r <= '9' {
			start := i
			for i < len(src) && src[i] >= '0' && src[i] <= '9' {
				i++
			}
			toks = append(toks, hoqTok{hoqInt, src[start:i]})
			continue
		}
		if hoqIsIdentStart(r) {
			start := i
			i += w
			for i < len(src) {
				nr, nw := utf8.DecodeRuneInString(src[i:])
				if !hoqIsIdentCont(nr) {
					break
				}
				i += nw
			}
			word := src[start:i]
			switch word {
			case "forall":
				toks = append(toks, hoqTok{hoqForall, word})
			case "exists":
				toks = append(toks, hoqTok{hoqExists, word})
			default:
				toks = append(toks, hoqTok{hoqIdent, word})
			}
			continue
		}
		return nil, fmt.Errorf("unexpected rune %q", r)
	}
	toks = append(toks, hoqTok{hoqEOF, ""})
	return toks, nil
}

// hoqType represents a Lean type parsed inside binder annotations.
type hoqType struct {
	name     string // non-empty for atomic type (e.g. "Nat", "Int", "Bool", "Type", "Prop", "α")
	universe string // optional universe arg on Type u
	dom, cod *hoqType
}

func (t *hoqType) isArrow() bool { return t != nil && t.dom != nil && t.cod != nil }
func (t *hoqType) isAtom(name string) bool {
	return t != nil && !t.isArrow() && t.name == name
}
func (t *hoqType) equal(o *hoqType) bool {
	if t == nil || o == nil {
		return t == o
	}
	if t.isArrow() != o.isArrow() {
		return false
	}
	if t.isArrow() {
		return t.dom.equal(o.dom) && t.cod.equal(o.cod)
	}
	return t.name == o.name && t.universe == o.universe
}

type hoqBinder struct {
	name     string
	typ      *hoqType
	implicit bool
}

// hoqExpr represents an arbitrary applicative/arithmetic/boolean term.
type hoqExprKind int

const (
	hoqEVar hoqExprKind = iota
	hoqEInt
	hoqEBool
	hoqEApp
	hoqEBin
	hoqENeg
	hoqEBNot
)

type hoqExpr struct {
	kind  hoqExprKind
	name  string
	intV  int64
	boolV bool
	op    hoqTokKind
	fn    *hoqExpr
	arg   *hoqExpr
	left  *hoqExpr
	right *hoqExpr
}

func (e *hoqExpr) isVar(name string) bool { return e != nil && e.kind == hoqEVar && e.name == name }

func (e *hoqExpr) isApp1(fnName string) (*hoqExpr, bool) {
	if e != nil && e.kind == hoqEApp && e.fn.isVar(fnName) {
		return e.arg, true
	}
	return nil, false
}

func (e *hoqExpr) isApp2(fnName string) (*hoqExpr, *hoqExpr, bool) {
	if e != nil && e.kind == hoqEApp && e.fn != nil && e.fn.kind == hoqEApp && e.fn.fn.isVar(fnName) {
		return e.fn.arg, e.arg, true
	}
	return nil, nil, false
}

// unrollIterApp recognizes f^(k)(base) returning (base, k).
func (e *hoqExpr) unrollIterApp(fnName string) (*hoqExpr, int) {
	cur := e
	k := 0
	for cur != nil && cur.kind == hoqEApp && cur.fn.isVar(fnName) {
		cur = cur.arg
		k++
	}
	return cur, k
}

// hoqProp represents a parsed Lean proposition.
type hoqPropKind int

const (
	hoqPConst hoqPropKind = iota
	hoqPCmp
	hoqPNot
	hoqPBin
	hoqPQuant
	hoqPPred // predicate application like `φ a x` or `P x`
)

type hoqProp struct {
	kind     hoqPropKind
	boolV    bool
	op       hoqTokKind
	left     *hoqExpr
	right    *hoqExpr
	pLeft    *hoqProp
	pRight   *hoqProp
	sub      *hoqProp
	isExists bool
	binders  []hoqBinder
	body     *hoqProp
	predExpr *hoqExpr
}

// hoqSplitConj flattens a conjunction tree (or single prop) into its leaf conjuncts.
// It also tracks exact binary tree structure via hoqBuildConjTerm.
func hoqSplitConj(p *hoqProp) []*hoqProp {
	if p == nil {
		return nil
	}
	if p.kind == hoqPBin && p.op == hoqAnd {
		return append(hoqSplitConj(p.pLeft), hoqSplitConj(p.pRight)...)
	}
	return []*hoqProp{p}
}

func hoqIsImp(p *hoqProp) bool { return p != nil && p.kind == hoqPBin && p.op == hoqArrow }

func hoqExtractHyps(p *hoqProp) ([]*hoqProp, *hoqProp) {
	var hyps []*hoqProp
	cur := p
	for hoqIsImp(cur) {
		hyps = append(hyps, cur.pLeft)
		cur = cur.pRight
	}
	return hyps, cur
}

// hoqBuildConjProof emits a Lean term proving a conjunction tree whose leaves
// are mapped by leafFn. Right-associated chains produce clean `⟨p1, p2, p3⟩`.
func hoqBuildConjProof(p *hoqProp, leafFn func(*hoqProp) (string, bool)) (string, bool) {
	if p == nil {
		return "", false
	}
	if p.kind == hoqPBin && p.op == hoqAnd {
		lt, ok1 := hoqBuildConjProof(p.pLeft, leafFn)
		if !ok1 {
			return "", false
		}
		rt, ok2 := hoqBuildConjProof(p.pRight, leafFn)
		if !ok2 {
			return "", false
		}
		return fmt.Sprintf("⟨%s, %s⟩", lt, rt), true
	}
	return leafFn(p)
}

type hoqParser struct {
	toks []hoqTok
	pos  int
}

func (p *hoqParser) peek() hoqTok {
	if p.pos >= len(p.toks) {
		return hoqTok{hoqEOF, ""}
	}
	return p.toks[p.pos]
}

func (p *hoqParser) next() hoqTok {
	t := p.peek()
	if p.pos < len(p.toks) {
		p.pos++
	}
	return t
}

func (p *hoqParser) parseType() (*hoqType, error) {
	lhs, err := p.parseAtomicType()
	if err != nil {
		return nil, err
	}
	if p.peek().kind == hoqArrow {
		p.next()
		rhs, err := p.parseType()
		if err != nil {
			return nil, err
		}
		return &hoqType{dom: lhs, cod: rhs}, nil
	}
	return lhs, nil
}

func (p *hoqParser) parseAtomicType() (*hoqType, error) {
	if p.peek().kind == hoqLParen {
		p.next()
		inner, err := p.parseType()
		if err != nil || p.peek().kind != hoqRParen {
			return nil, fmt.Errorf("expected ')' in type")
		}
		p.next()
		return inner, nil
	}
	t := p.peek()
	if t.kind != hoqIdent {
		return nil, fmt.Errorf("expected type ident, got %q", t.text)
	}
	p.next()
	ty := &hoqType{name: t.text}
	if t.text == "Type" && p.peek().kind == hoqIdent {
		// Allow `Type u` universe variable.
		ty.universe = p.next().text
	}
	return ty, nil
}

func (p *hoqParser) parseBinders() ([]hoqBinder, error) {
	var out []hoqBinder
	if p.peek().kind == hoqLParen || p.peek().kind == hoqLBrace {
		for p.peek().kind == hoqLParen || p.peek().kind == hoqLBrace {
			implicit := p.peek().kind == hoqLBrace
			closeK := hoqRParen
			if implicit {
				closeK = hoqRBrace
			}
			p.next()
			var names []string
			for p.peek().kind == hoqIdent {
				names = append(names, p.next().text)
			}
			if len(names) == 0 || p.peek().kind != hoqColon {
				return nil, fmt.Errorf("malformed binder group")
			}
			p.next()
			ty, err := p.parseType()
			if err != nil {
				return nil, err
			}
			if p.peek().kind != closeK {
				return nil, fmt.Errorf("unclosed binder group")
			}
			p.next()
			for _, n := range names {
				out = append(out, hoqBinder{name: n, typ: ty, implicit: implicit})
			}
		}
	} else {
		var names []string
		for p.peek().kind == hoqIdent {
			names = append(names, p.next().text)
		}
		if len(names) == 0 || p.peek().kind != hoqColon {
			return nil, fmt.Errorf("malformed unparenthesized binder")
		}
		p.next()
		ty, err := p.parseType()
		if err != nil {
			return nil, err
		}
		for _, n := range names {
			out = append(out, hoqBinder{name: n, typ: ty})
		}
	}
	if p.peek().kind != hoqComma {
		return nil, fmt.Errorf("expected ',' after binders")
	}
	p.next()
	return out, nil
}

func (p *hoqParser) parseProp() (*hoqProp, error) {
	return p.parseIff()
}

func (p *hoqParser) parseIff() (*hoqProp, error) {
	left, err := p.parseImp()
	if err != nil {
		return nil, err
	}
	for p.peek().kind == hoqIff {
		p.next()
		right, err := p.parseImp()
		if err != nil {
			return nil, err
		}
		left = &hoqProp{kind: hoqPBin, op: hoqIff, pLeft: left, pRight: right}
	}
	return left, nil
}

func (p *hoqParser) parseImp() (*hoqProp, error) {
	if p.peek().kind == hoqForall || p.peek().kind == hoqExists {
		isEx := p.next().kind == hoqExists
		binders, err := p.parseBinders()
		if err != nil {
			return nil, err
		}
		body, err := p.parseIff()
		if err != nil {
			return nil, err
		}
		return &hoqProp{kind: hoqPQuant, isExists: isEx, binders: binders, body: body}, nil
	}
	left, err := p.parseOr()
	if err != nil {
		return nil, err
	}
	if p.peek().kind == hoqArrow {
		p.next()
		right, err := p.parseImp()
		if err != nil {
			return nil, err
		}
		return &hoqProp{kind: hoqPBin, op: hoqArrow, pLeft: left, pRight: right}, nil
	}
	return left, nil
}

func (p *hoqParser) parseOr() (*hoqProp, error) {
	left, err := p.parseAnd()
	if err != nil {
		return nil, err
	}
	if p.peek().kind == hoqOr {
		p.next()
		right, err := p.parseOr()
		if err != nil {
			return nil, err
		}
		return &hoqProp{kind: hoqPBin, op: hoqOr, pLeft: left, pRight: right}, nil
	}
	return left, nil
}

func (p *hoqParser) parseAnd() (*hoqProp, error) {
	left, err := p.parseNot()
	if err != nil {
		return nil, err
	}
	if p.peek().kind == hoqAnd {
		p.next()
		right, err := p.parseAnd()
		if err != nil {
			return nil, err
		}
		return &hoqProp{kind: hoqPBin, op: hoqAnd, pLeft: left, pRight: right}, nil
	}
	return left, nil
}

func (p *hoqParser) parseNot() (*hoqProp, error) {
	if p.peek().kind == hoqNot {
		p.next()
		sub, err := p.parseNot()
		if err != nil {
			return nil, err
		}
		return &hoqProp{kind: hoqPNot, sub: sub}, nil
	}
	return p.parsePrimaryProp()
}

func hoqIsCmp(k hoqTokKind) bool {
	switch k {
	case hoqEq, hoqNeq, hoqLt, hoqLe, hoqGt, hoqGe:
		return true
	default:
		return false
	}
}

func (p *hoqParser) parsePrimaryProp() (*hoqProp, error) {
	if p.peek().kind == hoqIdent {
		if p.peek().text == "True" {
			p.next()
			return &hoqProp{kind: hoqPConst, boolV: true}, nil
		}
		if p.peek().text == "False" {
			p.next()
			return &hoqProp{kind: hoqPConst, boolV: false}, nil
		}
	}
	if p.peek().kind == hoqLParen {
		saved := p.pos
		p.next()
		sub, err := p.parseIff()
		if err == nil && p.peek().kind == hoqRParen {
			p.next()
			// Only accept parenthesized prop if NOT immediately followed by a comparison/arith op.
			nextK := p.peek().kind
			if !hoqIsCmp(nextK) && nextK != hoqPlus && nextK != hoqMinus && nextK != hoqStar && nextK != hoqSlash && nextK != hoqPercent {
				return sub, nil
			}
		}
		p.pos = saved
	}
	left, err := p.parseExpr()
	if err != nil {
		return nil, err
	}
	if hoqIsCmp(p.peek().kind) {
		op := p.next().kind
		right, err := p.parseExpr()
		if err != nil {
			return nil, err
		}
		return &hoqProp{kind: hoqPCmp, op: op, left: left, right: right}, nil
	}
	// Bare predicate application (e.g., `φ a x` or `P x`).
	if left.kind == hoqEApp || left.kind == hoqEVar {
		return &hoqProp{kind: hoqPPred, predExpr: left}, nil
	}
	return nil, fmt.Errorf("expected comparison or predicate")
}

func (p *hoqParser) parseExpr() (*hoqExpr, error) {
	return p.parseBoolOr()
}

func (p *hoqParser) parseBoolOr() (*hoqExpr, error) {
	left, err := p.parseBoolAnd()
	if err != nil {
		return nil, err
	}
	for p.peek().kind == hoqBoolOr {
		p.next()
		right, err := p.parseBoolAnd()
		if err != nil {
			return nil, err
		}
		left = &hoqExpr{kind: hoqEBin, op: hoqBoolOr, left: left, right: right}
	}
	return left, nil
}

func (p *hoqParser) parseBoolAnd() (*hoqExpr, error) {
	left, err := p.parseBoolEq()
	if err != nil {
		return nil, err
	}
	for p.peek().kind == hoqBoolAnd {
		p.next()
		right, err := p.parseBoolEq()
		if err != nil {
			return nil, err
		}
		left = &hoqExpr{kind: hoqEBin, op: hoqBoolAnd, left: left, right: right}
	}
	return left, nil
}

func (p *hoqParser) parseBoolEq() (*hoqExpr, error) {
	left, err := p.parseAdd()
	if err != nil {
		return nil, err
	}
	for p.peek().kind == hoqBoolEq || p.peek().kind == hoqBangEq {
		op := p.next().kind
		right, err := p.parseAdd()
		if err != nil {
			return nil, err
		}
		left = &hoqExpr{kind: hoqEBin, op: op, left: left, right: right}
	}
	return left, nil
}

func (p *hoqParser) parseAdd() (*hoqExpr, error) {
	left, err := p.parseMul()
	if err != nil {
		return nil, err
	}
	for p.peek().kind == hoqPlus || p.peek().kind == hoqMinus {
		op := p.next().kind
		right, err := p.parseMul()
		if err != nil {
			return nil, err
		}
		left = &hoqExpr{kind: hoqEBin, op: op, left: left, right: right}
	}
	return left, nil
}

func (p *hoqParser) parseMul() (*hoqExpr, error) {
	left, err := p.parseUnary()
	if err != nil {
		return nil, err
	}
	for p.peek().kind == hoqStar || p.peek().kind == hoqSlash || p.peek().kind == hoqPercent {
		op := p.next().kind
		right, err := p.parseUnary()
		if err != nil {
			return nil, err
		}
		left = &hoqExpr{kind: hoqEBin, op: op, left: left, right: right}
	}
	return left, nil
}

func (p *hoqParser) parseUnary() (*hoqExpr, error) {
	if p.peek().kind == hoqMinus {
		p.next()
		sub, err := p.parseUnary()
		if err != nil {
			return nil, err
		}
		return &hoqExpr{kind: hoqENeg, arg: sub}, nil
	}
	if p.peek().kind == hoqNot && p.peek().text == "!" {
		p.next()
		sub, err := p.parseUnary()
		if err != nil {
			return nil, err
		}
		return &hoqExpr{kind: hoqEBNot, arg: sub}, nil
	}
	return p.parseApp()
}

func (p *hoqParser) canStartAtom() bool {
	t := p.peek()
	switch t.kind {
	case hoqInt, hoqLParen:
		return true
	case hoqIdent:
		return t.text != "True" && t.text != "False" && t.text != "Prop" && t.text != "Type"
	default:
		return false
	}
}

func (p *hoqParser) parseApp() (*hoqExpr, error) {
	head, err := p.parseAtom()
	if err != nil {
		return nil, err
	}
	for p.canStartAtom() {
		arg, err := p.parseAtom()
		if err != nil {
			return nil, err
		}
		head = &hoqExpr{kind: hoqEApp, fn: head, arg: arg}
	}
	return head, nil
}

func (p *hoqParser) parseAtom() (*hoqExpr, error) {
	t := p.peek()
	switch t.kind {
	case hoqInt:
		p.next()
		v, err := strconv.ParseInt(t.text, 10, 64)
		if err != nil {
			return nil, err
		}
		return &hoqExpr{kind: hoqEInt, intV: v}, nil
	case hoqIdent:
		if t.text == "true" {
			p.next()
			return &hoqExpr{kind: hoqEBool, boolV: true}, nil
		}
		if t.text == "false" {
			p.next()
			return &hoqExpr{kind: hoqEBool, boolV: false}, nil
		}
		p.next()
		return &hoqExpr{kind: hoqEVar, name: t.text}, nil
	case hoqLParen:
		p.next()
		sub, err := p.parseExpr()
		if err != nil {
			return nil, err
		}
		if p.peek().kind != hoqRParen {
			return nil, fmt.Errorf("expected ')'")
		}
		p.next()
		return sub, nil
	default:
		return nil, fmt.Errorf("unexpected token %q in expr", t.text)
	}
}

func hoqParseStatement(stmt string) (*hoqProp, bool) {
	toks, err := hoqLex(stmt)
	if err != nil {
		return nil, false
	}
	p := &hoqParser{toks: toks}
	root, err := p.parseProp()
	if err != nil || p.peek().kind != hoqEOF {
		return nil, false
	}
	return root, true
}

// hoqFlattenLeadingForall unrolls consecutive leading ∀ quantifier blocks.
func hoqFlattenLeadingForall(p *hoqProp) ([]hoqBinder, *hoqProp) {
	var bs []hoqBinder
	cur := p
	for cur != nil && cur.kind == hoqPQuant && !cur.isExists {
		bs = append(bs, cur.binders...)
		cur = cur.body
	}
	return bs, cur
}

func hoqFlattenLeadingExists(p *hoqProp) ([]hoqBinder, *hoqProp) {
	var bs []hoqBinder
	cur := p
	for cur != nil && cur.kind == hoqPQuant && cur.isExists {
		bs = append(bs, cur.binders...)
		cur = cur.body
	}
	return bs, cur
}

// hoqNormalizeLeCmp normalizes `e1 ≤ e2` and `e2 ≥ e1` into `(lhs, rhs)` meaning `lhs ≤ rhs`.
func hoqNormalizeLeCmp(p *hoqProp) (*hoqExpr, *hoqExpr, bool) {
	if p == nil || p.kind != hoqPCmp {
		return nil, nil, false
	}
	switch p.op {
	case hoqLe:
		return p.left, p.right, true
	case hoqGe:
		return p.right, p.left, true
	default:
		return nil, nil, false
	}
}

// hoqNormalizeLtCmp normalizes `e1 < e2` and `e2 > e1` into `(lhs, rhs)` meaning `lhs < rhs`.
func hoqNormalizeLtCmp(p *hoqProp) (*hoqExpr, *hoqExpr, bool) {
	if p == nil || p.kind != hoqPCmp {
		return nil, nil, false
	}
	switch p.op {
	case hoqLt:
		return p.left, p.right, true
	case hoqGt:
		return p.right, p.left, true
	default:
		return nil, nil, false
	}
}

// ---------------------------------------------------------------------------
// 1. Galois Connection / Order Adjunction Synthesizer
// ---------------------------------------------------------------------------

func hoqSynthGaloisConnection(stmt string) (string, bool) {
	root, ok := hoqParseStatement(stmt)
	if !ok {
		return "", false
	}
	bs, body := hoqFlattenLeadingForall(root)
	if len(bs) != 2 || !bs[0].typ.isArrow() || !bs[1].typ.isArrow() {
		return "", false
	}
	dom := bs[0].typ.dom
	if !dom.isAtom("Nat") && !dom.isAtom("Int") {
		return "", false
	}
	if !bs[0].typ.cod.equal(dom) || !bs[1].typ.dom.equal(dom) || !bs[1].typ.cod.equal(dom) {
		return "", false
	}
	hyps, concl := hoqExtractHyps(body)
	if len(hyps) != 1 {
		return "", false
	}
	gcVars, gcBody := hoqFlattenLeadingForall(hyps[0])
	if len(gcVars) != 2 || !gcVars[0].typ.equal(dom) || !gcVars[1].typ.equal(dom) {
		return "", false
	}
	if gcBody == nil || gcBody.kind != hoqPBin || gcBody.op != hoqIff {
		return "", false
	}
	xName, yName := gcVars[0].name, gcVars[1].name
	if xName == yName {
		return "", false
	}

	// Match (L x ≤ y ↔ x ≤ R y) in either iff order and identify (L, R).
	matchPair := func(lhs, rhs *hoqProp, f1, f2 string) bool {
		l1, r1, ok1 := hoqNormalizeLeCmp(lhs)
		l2, r2, ok2 := hoqNormalizeLeCmp(rhs)
		if !ok1 || !ok2 {
			return false
		}
		a1, isA1 := l1.isApp1(f1)
		a2, isA2 := r2.isApp1(f2)
		return isA1 && isA2 && a1.isVar(xName) && r1.isVar(yName) && l2.isVar(xName) && a2.isVar(yName)
	}

	b0, b1 := bs[0].name, bs[1].name
	var lPos, rPos int // index in {0, 1}
	iffFlipped := false
	switch {
	case matchPair(gcBody.pLeft, gcBody.pRight, b0, b1):
		lPos, rPos = 0, 1
	case matchPair(gcBody.pRight, gcBody.pLeft, b0, b1):
		lPos, rPos, iffFlipped = 0, 1, true
	case matchPair(gcBody.pLeft, gcBody.pRight, b1, b0):
		lPos, rPos = 1, 0
	case matchPair(gcBody.pRight, gcBody.pLeft, b1, b0):
		lPos, rPos, iffFlipped = 1, 0, true
	default:
		return "", false
	}
	_ = iffFlipped

	lVar := fmt.Sprintf("_ho_f%d", lPos)
	rVar := fmt.Sprintf("_ho_f%d", rPos)
	lOrig := bs[lPos].name
	rOrig := bs[rPos].name
	leRefl := dom.name + ".le_refl"
	leTrans := dom.name + ".le_trans"
	leAnti := dom.name + ".le_antisymm"

	proveLeaf := func(leaf *hoqProp) (string, bool) {
		qvs, qbody := hoqFlattenLeadingForall(leaf)
		if len(qvs) == 1 && qvs[0].typ.equal(dom) {
			v := qvs[0].name
			// Unit: ∀ x, x ≤ R (L x)
			if l, r, isLe := hoqNormalizeLeCmp(qbody); isLe && l.isVar(v) {
				if inner, ok1 := r.isApp1(rOrig); ok1 {
					if arg, ok2 := inner.isApp1(lOrig); ok2 && arg.isVar(v) {
						return fmt.Sprintf("(fun _ho_x => (_ho_hgc _ho_x (%s _ho_x)).mp (%s _))", lVar, leRefl), true
					}
				}
			}
			// Counit: ∀ y, L (R y) ≤ y
			if l, r, isLe := hoqNormalizeLeCmp(qbody); isLe && r.isVar(v) {
				if inner, ok1 := l.isApp1(lOrig); ok1 {
					if arg, ok2 := inner.isApp1(rOrig); ok2 && arg.isVar(v) {
						return fmt.Sprintf("(fun _ho_y => (_ho_hgc (%s _ho_y) _ho_y).mpr (%s _))", rVar, leRefl), true
					}
				}
			}
		}
		if len(qvs) == 2 && qvs[0].typ.equal(dom) && qvs[1].typ.equal(dom) {
			a, b := qvs[0].name, qvs[1].name
			qhyps, qconcl := hoqExtractHyps(qbody)
			if len(qhyps) == 1 {
				hl, hr, isHLe := hoqNormalizeLeCmp(qhyps[0])
				cl, cr, isCLe := hoqNormalizeLeCmp(qconcl)
				if isHLe && isCLe && hl.isVar(a) && hr.isVar(b) {
					// Mono L: a ≤ b → L a ≤ L b
					if ca, ok1 := cl.isApp1(lOrig); ok1 && ca.isVar(a) {
						if cb, ok2 := cr.isApp1(lOrig); ok2 && cb.isVar(b) {
							return fmt.Sprintf("(fun _ho_a _ho_b _ho_hab => (_ho_hgc _ho_a (%s _ho_b)).mpr (%s _ho_hab ((_ho_hgc _ho_b (%s _ho_b)).mp (%s _))))", lVar, leTrans, lVar, leRefl), true
						}
					}
					// Mono R: a ≤ b → R a ≤ R b
					if ca, ok1 := cl.isApp1(rOrig); ok1 && ca.isVar(a) {
						if cb, ok2 := cr.isApp1(rOrig); ok2 && cb.isVar(b) {
							return fmt.Sprintf("(fun _ho_a _ho_b _ho_hab => (_ho_hgc (%s _ho_a) _ho_b).mp (%s ((_ho_hgc (%s _ho_a) _ho_a).mpr (%s _)) _ho_hab))", rVar, leTrans, rVar, leRefl), true
						}
					}
				}
				if isHLe && isCLe && hl.isVar(b) && hr.isVar(a) {
					// Flipped binder order: b ≤ a → L b ≤ L a
					if cb, ok1 := cl.isApp1(lOrig); ok1 && cb.isVar(b) {
						if ca, ok2 := cr.isApp1(lOrig); ok2 && ca.isVar(a) {
							return fmt.Sprintf("(fun _ho_a _ho_b _ho_hab => (_ho_hgc _ho_b (%s _ho_a)).mpr (%s _ho_hab ((_ho_hgc _ho_a (%s _ho_a)).mp (%s _))))", lVar, leTrans, lVar, leRefl), true
						}
					}
					if cb, ok1 := cl.isApp1(rOrig); ok1 && cb.isVar(b) {
						if ca, ok2 := cr.isApp1(rOrig); ok2 && ca.isVar(a) {
							return fmt.Sprintf("(fun _ho_a _ho_b _ho_hab => (_ho_hgc (%s _ho_b) _ho_a).mp (%s ((_ho_hgc (%s _ho_b) _ho_b).mpr (%s _)) _ho_hab))", rVar, leTrans, rVar, leRefl), true
						}
					}
				}
			}
		}
		return "", false
	}

	// Verify triangle identities cleanly without the earlier dead branch.
	proveLeafClean := func(leaf *hoqProp) (string, bool) {
		qvs, qbody := hoqFlattenLeadingForall(leaf)
		if len(qvs) == 1 && qvs[0].typ.equal(dom) && qbody != nil && qbody.kind == hoqPCmp && qbody.op == hoqEq {
			v := qvs[0].name
			isTriple := func(e *hoqExpr, f1, f2, f3 string) bool {
				e1, ok1 := e.isApp1(f1)
				if !ok1 {
					return false
				}
				e2, ok2 := e1.isApp1(f2)
				if !ok2 {
					return false
				}
				e3, ok3 := e2.isApp1(f3)
				return ok3 && e3.isVar(v)
			}
			isSingle := func(e *hoqExpr, f1 string) bool {
				e1, ok1 := e.isApp1(f1)
				return ok1 && e1.isVar(v)
			}
			// L (R (L x)) = L x
			if (isTriple(qbody.left, lOrig, rOrig, lOrig) && isSingle(qbody.right, lOrig)) ||
				(isTriple(qbody.right, lOrig, rOrig, lOrig) && isSingle(qbody.left, lOrig)) {
				counitAtLx := fmt.Sprintf("((_ho_hgc (%s (%s _ho_x)) (%s _ho_x)).mpr (%s _))", rVar, lVar, lVar, leRefl)
				unitAtX := fmt.Sprintf("((_ho_hgc _ho_x (%s _ho_x)).mp (%s _))", lVar, leRefl)
				unitAtRLx := fmt.Sprintf("((_ho_hgc (%s (%s _ho_x)) (%s (%s (%s _ho_x)))).mp (%s _))", rVar, lVar, lVar, rVar, lVar, leRefl)
				step := fmt.Sprintf("((_ho_hgc _ho_x (%s (%s (%s _ho_x)))).mpr (%s %s %s))", lVar, rVar, lVar, leTrans, unitAtX, unitAtRLx)
				if isTriple(qbody.left, lOrig, rOrig, lOrig) {
					return fmt.Sprintf("(fun _ho_x => %s %s %s)", leAnti, counitAtLx, step), true
				}
				return fmt.Sprintf("(fun _ho_x => %s %s %s)", leAnti, step, counitAtLx), true
			}
			// R (L (R y)) = R y
			if (isTriple(qbody.left, rOrig, lOrig, rOrig) && isSingle(qbody.right, rOrig)) ||
				(isTriple(qbody.right, rOrig, lOrig, rOrig) && isSingle(qbody.left, rOrig)) {
				unitAtRy := fmt.Sprintf("((_ho_hgc (%s _ho_y) (%s (%s _ho_y))).mp (%s _))", rVar, lVar, rVar, leRefl)
				counitAtLRy := fmt.Sprintf("((_ho_hgc (%s (%s (%s _ho_y))) (%s (%s _ho_y))).mpr (%s _))", rVar, lVar, rVar, lVar, rVar, leRefl)
				counitAtY := fmt.Sprintf("((_ho_hgc (%s _ho_y) _ho_y).mpr (%s _))", rVar, leRefl)
				step := fmt.Sprintf("((_ho_hgc (%s (%s (%s _ho_y))) _ho_y).mp (%s %s %s))", rVar, lVar, rVar, leTrans, counitAtLRy, counitAtY)
				if isTriple(qbody.left, rOrig, lOrig, rOrig) {
					return fmt.Sprintf("(fun _ho_y => %s %s %s)", leAnti, step, unitAtRy), true
				}
				return fmt.Sprintf("(fun _ho_y => %s %s %s)", leAnti, unitAtRy, step), true
			}
		}
		return proveLeaf(leaf)
	}

	term, ok := hoqBuildConjProof(concl, proveLeafClean)
	if !ok {
		return "", false
	}
	if iffFlipped {
		return fmt.Sprintf("intro _ho_f0 _ho_f1 _ho_hgc0\nhave _ho_hgc := fun _ho_u _ho_v => (_ho_hgc0 _ho_u _ho_v).symm\nexact %s", term), true
	}
	return fmt.Sprintf("intro _ho_f0 _ho_f1 _ho_hgc\nexact %s", term), true
}

// ---------------------------------------------------------------------------
// 2. Section / Retraction Pair Synthesizer
// ---------------------------------------------------------------------------

func hoqSynthSectionRetraction(stmt string) (string, bool) {
	root, ok := hoqParseStatement(stmt)
	if !ok {
		return "", false
	}
	bs, body := hoqFlattenLeadingForall(root)
	if len(bs) != 4 {
		return "", false
	}
	if !bs[0].typ.isAtom("Type") || !bs[1].typ.isAtom("Type") {
		return "", false
	}
	aName, bName := bs[0].name, bs[1].name
	if !bs[2].typ.isArrow() || !bs[3].typ.isArrow() {
		return "", false
	}
	hyps, concl := hoqExtractHyps(body)
	if len(hyps) != 1 {
		return "", false
	}
	hVars, hBody := hoqFlattenLeadingForall(hyps[0])
	if len(hVars) != 1 || hBody == nil || hBody.kind != hoqPCmp || hBody.op != hoqEq {
		return "", false
	}
	hx := hVars[0].name

	// Identify which binder is the section `s : α → β` and which is the retraction `r : β → α`
	// from `∀ x : α, r (s x) = x` (in either equality orientation or binder order).
	f2Name, f3Name := bs[2].name, bs[3].name
	checkRetract := func(retIdx, secIdx int) (domTyName string, revEq bool, matched bool) {
		retB, secB := bs[retIdx], bs[secIdx]
		if !secB.typ.cod.equal(retB.typ.dom) || !retB.typ.cod.equal(secB.typ.dom) {
			return "", false, false
		}
		if !hVars[0].typ.equal(secB.typ.dom) {
			return "", false, false
		}
		if !secB.typ.dom.isAtom(aName) && !secB.typ.dom.isAtom(bName) {
			return "", false, false
		}
		checkSide := func(compSide, varSide *hoqExpr) bool {
			inner, ok1 := compSide.isApp1(retB.name)
			if !ok1 {
				return false
			}
			arg, ok2 := inner.isApp1(secB.name)
			return ok2 && arg.isVar(hx) && varSide.isVar(hx)
		}
		if checkSide(hBody.left, hBody.right) {
			return secB.typ.dom.name, false, true
		}
		if checkSide(hBody.right, hBody.left) {
			return secB.typ.dom.name, true, true
		}
		return "", false, false
	}

	var sOrig, rOrig, domTyName, codTyName string
	var sVar, rVar string
	var revEq bool
	if d, rv, m := checkRetract(3, 2); m {
		sOrig, rOrig, sVar, rVar, domTyName, revEq = f2Name, f3Name, "_ho_f2", "_ho_f3", d, rv
		codTyName = bs[2].typ.cod.name
	} else if d, rv, m := checkRetract(2, 3); m {
		sOrig, rOrig, sVar, rVar, domTyName, revEq = f3Name, f2Name, "_ho_f3", "_ho_f2", d, rv
		codTyName = bs[3].typ.cod.name
	} else {
		return "", false
	}

	hsrTerm := "_ho_hsr"
	if revEq {
		hsrTerm = "(fun _ho_z => (_ho_hsr _ho_z).symm)"
	}

	proveLeaf := func(leaf *hoqProp) (string, bool) {
		qvs, qbody := hoqFlattenLeadingForall(leaf)
		// Injectivity of s: ∀ x1 x2 : dom, s x1 = s x2 → x1 = x2
		if len(qvs) == 2 && qvs[0].typ.isAtom(domTyName) && qvs[1].typ.isAtom(domTyName) {
			x1, x2 := qvs[0].name, qvs[1].name
			qhyps, qconcl := hoqExtractHyps(qbody)
			if len(qhyps) == 1 && qhyps[0].kind == hoqPCmp && qhyps[0].op == hoqEq &&
				qconcl != nil && qconcl.kind == hoqPCmp && qconcl.op == hoqEq {
				matchEqS := func(e1, e2 *hoqExpr, u, v string) bool {
					a1, ok1 := e1.isApp1(sOrig)
					a2, ok2 := e2.isApp1(sOrig)
					return ok1 && ok2 && a1.isVar(u) && a2.isVar(v)
				}
				if (matchEqS(qhyps[0].left, qhyps[0].right, x1, x2) && qconcl.left.isVar(x1) && qconcl.right.isVar(x2)) ||
					(matchEqS(qhyps[0].left, qhyps[0].right, x2, x1) && qconcl.left.isVar(x2) && qconcl.right.isVar(x1)) {
					return fmt.Sprintf("(fun _ho_x1 _ho_x2 _ho_heq => by have _ho_c := congrArg %s _ho_heq; rw [%s _ho_x1, %s _ho_x2] at _ho_c; exact _ho_c)", rVar, hsrTerm, hsrTerm), true
				}
				if (matchEqS(qhyps[0].left, qhyps[0].right, x1, x2) && qconcl.left.isVar(x2) && qconcl.right.isVar(x1)) ||
					(matchEqS(qhyps[0].left, qhyps[0].right, x2, x1) && qconcl.left.isVar(x1) && qconcl.right.isVar(x2)) {
					return fmt.Sprintf("(fun _ho_x1 _ho_x2 _ho_heq => by have _ho_c := congrArg %s _ho_heq; rw [%s _ho_x1, %s _ho_x2] at _ho_c; exact _ho_c.symm)", rVar, hsrTerm, hsrTerm), true
				}
			}
		}
		// Surjectivity of r: ∀ a : dom, ∃ b : cod, r b = a (or a = r b)
		if len(qvs) == 1 && qvs[0].typ.isAtom(domTyName) && qbody != nil && qbody.kind == hoqPQuant && qbody.isExists && len(qbody.binders) == 1 && qbody.binders[0].typ.isAtom(codTyName) {
			aV := qvs[0].name
			bV := qbody.binders[0].name
			eb := qbody.body
			if eb != nil && eb.kind == hoqPCmp && eb.op == hoqEq {
				if arg, ok1 := eb.left.isApp1(rOrig); ok1 && arg.isVar(bV) && eb.right.isVar(aV) {
					return fmt.Sprintf("(fun _ho_a => ⟨%s _ho_a, %s _ho_a⟩)", sVar, hsrTerm), true
				}
				if arg, ok1 := eb.right.isApp1(rOrig); ok1 && arg.isVar(bV) && eb.left.isVar(aV) {
					return fmt.Sprintf("(fun _ho_a => ⟨%s _ho_a, (%s _ho_a).symm⟩)", sVar, hsrTerm), true
				}
			}
		}
		// Generalized idempotence of (s ∘ r): ∀ b : cod, (s ∘ r)^k b = (s ∘ r)^m b for k, m >= 1
		if len(qvs) == 1 && qvs[0].typ.isAtom(codTyName) && qbody != nil && qbody.kind == hoqPCmp && qbody.op == hoqEq {
			v := qvs[0].name
			countSR := func(e *hoqExpr) (int, bool) {
				k := 0
				cur := e
				for cur != nil {
					inner, ok1 := cur.isApp1(sOrig)
					if !ok1 {
						break
					}
					next, ok2 := inner.isApp1(rOrig)
					if !ok2 {
						return 0, false
					}
					k++
					cur = next
				}
				if k >= 1 && cur.isVar(v) {
					return k, true
				}
				return 0, false
			}
			kL, okL := countSR(qbody.left)
			kR, okR := countSR(qbody.right)
			if okL && okR {
				return fmt.Sprintf("(fun _ho_b => by repeat rw [%s])", hsrTerm), true
			}
			_ = kL
			_ = kR
			// Also handle r (s (r b)) = r b
			countRSR := func(e *hoqExpr) (int, bool) {
				cur, ok1 := e.isApp1(rOrig)
				if !ok1 {
					return 0, false
				}
				k := 0
				for {
					sArg, okS := cur.isApp1(sOrig)
					if !okS {
						break
					}
					rArg, okR := sArg.isApp1(rOrig)
					if !okR {
						return 0, false
					}
					k++
					cur = rArg
				}
				return k, cur.isVar(v)
			}
			if _, ok1 := countRSR(qbody.left); ok1 {
				if _, ok2 := countRSR(qbody.right); ok2 {
					return fmt.Sprintf("(fun _ho_b => by repeat rw [%s])", hsrTerm), true
				}
			}
		}
		// s (r (s a)) = s a
		if len(qvs) == 1 && qvs[0].typ.isAtom(domTyName) && qbody != nil && qbody.kind == hoqPCmp && qbody.op == hoqEq {
			v := qvs[0].name
			countSRS := func(e *hoqExpr) bool {
				cur := e
				inner, ok1 := cur.isApp1(sOrig)
				if !ok1 {
					return false
				}
				cur = inner
				for {
					rArg, okR := cur.isApp1(rOrig)
					if !okR {
						break
					}
					sArg, okS := rArg.isApp1(sOrig)
					if !okS {
						return false
					}
					cur = sArg
				}
				return cur.isVar(v)
			}
			if countSRS(qbody.left) && countSRS(qbody.right) {
				return fmt.Sprintf("(fun _ho_a => by repeat rw [%s])", hsrTerm), true
			}
		}
		return "", false
	}

	term, ok := hoqBuildConjProof(concl, proveLeaf)
	if !ok {
		return "", false
	}
	return fmt.Sprintf("intro _ho_A _ho_B _ho_f2 _ho_f3 _ho_hsr\nexact %s", term), true
}

// ---------------------------------------------------------------------------
// 3. Balanced / Shifted Affine Modulo ∀∃ Skolem Witness Synthesizer (Int)
// ---------------------------------------------------------------------------

type hoqLinBound struct {
	// Represents coeffR * r ≤ coeffM * m + offset  (if !strict)
	//         or coeffR * r < coeffM * m + offset  (if strict)
	//   OR lower bound:
	//            coeffM * m + offset ≤ coeffR * r  (if isLower && !strict)
	//            coeffM * m + offset < coeffR * r  (if isLower && strict)
	isLower bool
	strict  bool
	coeffR  int64
	coeffM  int64
	offset  int64
}

func (b hoqLinBound) eval(r, m int64) bool {
	lhs := b.coeffR * r
	rhs := b.coeffM*m + b.offset
	if b.isLower {
		if b.strict {
			return rhs < lhs
		}
		return rhs <= lhs
	}
	if b.strict {
		return lhs < rhs
	}
	return lhs <= rhs
}

// hoqExtractAffineExpr extracts cR * r + cM * m + off for an Int expression.
func hoqExtractAffineExpr(e *hoqExpr, rName, mName string) (cR, cM, off int64, ok bool) {
	if e == nil {
		return 0, 0, 0, false
	}
	switch e.kind {
	case hoqEInt:
		return 0, 0, e.intV, true
	case hoqEVar:
		if e.name == rName {
			return 1, 0, 0, true
		}
		if e.name == mName {
			return 0, 1, 0, true
		}
		return 0, 0, 0, false
	case hoqENeg:
		r1, m1, o1, ok1 := hoqExtractAffineExpr(e.arg, rName, mName)
		return -r1, -m1, -o1, ok1
	case hoqEBin:
		switch e.op {
		case hoqPlus:
			r1, m1, o1, ok1 := hoqExtractAffineExpr(e.left, rName, mName)
			r2, m2, o2, ok2 := hoqExtractAffineExpr(e.right, rName, mName)
			return r1 + r2, m1 + m2, o1 + o2, ok1 && ok2
		case hoqMinus:
			r1, m1, o1, ok1 := hoqExtractAffineExpr(e.left, rName, mName)
			r2, m2, o2, ok2 := hoqExtractAffineExpr(e.right, rName, mName)
			return r1 - r2, m1 - m2, o1 - o2, ok1 && ok2
		case hoqStar:
			r1, m1, o1, ok1 := hoqExtractAffineExpr(e.left, rName, mName)
			r2, m2, o2, ok2 := hoqExtractAffineExpr(e.right, rName, mName)
			if !ok1 || !ok2 {
				return 0, 0, 0, false
			}
			if r1 == 0 && m1 == 0 {
				return o1 * r2, o1 * m2, o1 * o2, true
			}
			if r2 == 0 && m2 == 0 {
				return o2 * r1, o2 * m1, o2 * o1, true
			}
		}
	}
	return 0, 0, 0, false
}

func hoqExtractLinBound(p *hoqProp, rName, mName string) (hoqLinBound, bool) {
	if p == nil || p.kind != hoqPCmp {
		return hoqLinBound{}, false
	}
	var strict bool
	var leL, leR *hoqExpr
	switch p.op {
	case hoqLe:
		leL, leR, strict = p.left, p.right, false
	case hoqLt:
		leL, leR, strict = p.left, p.right, true
	case hoqGe:
		leL, leR, strict = p.right, p.left, false
	case hoqGt:
		leL, leR, strict = p.right, p.left, true
	default:
		return hoqLinBound{}, false
	}
	r1, m1, o1, ok1 := hoqExtractAffineExpr(leL, rName, mName)
	r2, m2, o2, ok2 := hoqExtractAffineExpr(leR, rName, mName)
	if !ok1 || !ok2 {
		return hoqLinBound{}, false
	}
	// Normalized form: (r1 - r2) * r ≤/< (m2 - m1) * m + (o2 - o1)
	cr := r1 - r2
	cm := m2 - m1
	co := o2 - o1
	if cr == 0 {
		return hoqLinBound{}, false
	}
	if cr > 0 {
		return hoqLinBound{isLower: false, strict: strict, coeffR: cr, coeffM: cm, offset: co}, true
	}
	// Negative cr: flip to lower bound: (-cm) * m + (-co) ≤/< (-cr) * r
	return hoqLinBound{isLower: true, strict: strict, coeffR: -cr, coeffM: -cm, offset: -co}, true
}

func hoqSynthBalancedModulo(stmt string) (string, bool) {
	root, ok := hoqParseStatement(stmt)
	if !ok {
		return "", false
	}
	bs, body := hoqFlattenLeadingForall(root)
	if len(bs) != 2 || !bs[0].typ.isAtom("Int") || !bs[1].typ.isAtom("Int") {
		return "", false
	}
	hyps, concl := hoqExtractHyps(body)
	if len(hyps) == 0 || concl == nil || concl.kind != hoqPQuant || !concl.isExists {
		return "", false
	}
	exVars, exBody := hoqFlattenLeadingExists(concl)
	if len(exVars) != 2 || !exVars[0].typ.isAtom("Int") || !exVars[1].typ.isAtom("Int") {
		return "", false
	}

	// Identify which outer var is divisor `m` (bounded below by positive constant K >= 1)
	// and which is dividend `a`.
	var minM int64
	mIdx := -1
	for _, h := range hyps {
		for idx := 0; idx < 2; idx++ {
			v := bs[idx].name
			if l, r, isLe := hoqNormalizeLeCmp(h); isLe && l.kind == hoqEInt && r.isVar(v) && l.intV >= 1 {
				if mIdx == -1 || mIdx == idx {
					mIdx = idx
					if l.intV > minM {
						minM = l.intV
					}
				}
			}
			if l, r, isLt := hoqNormalizeLtCmp(h); isLt && l.kind == hoqEInt && r.isVar(v) && l.intV >= 0 {
				if mIdx == -1 || mIdx == idx {
					mIdx = idx
					if l.intV+1 > minM {
						minM = l.intV + 1
					}
				}
			}
		}
	}
	if mIdx == -1 || minM < 1 {
		return "", false
	}
	aIdx := 1 - mIdx
	aName, mName := bs[aIdx].name, bs[mIdx].name
	qOrig, rOrig := exVars[0].name, exVars[1].name
	qVar, rVar := "_ho_q", "_ho_r"

	conjuncts := hoqSplitConj(exBody)
	if len(conjuncts) < 2 {
		return "", false
	}

	// Find division equation `a = m * q + r` (in any side/term order) and identify (q, r) roles.
	matchDivEq := func(p *hoqProp, qN, rN string) bool {
		if p == nil || p.kind != hoqPCmp || p.op != hoqEq {
			return false
		}
		isProdMQ := func(e *hoqExpr) bool {
			return e != nil && e.kind == hoqEBin && e.op == hoqStar &&
				((e.left.isVar(mName) && e.right.isVar(qN)) || (e.left.isVar(qN) && e.right.isVar(mName)))
		}
		isMQR := func(e *hoqExpr) bool {
			return e != nil && e.kind == hoqEBin && e.op == hoqPlus &&
				((isProdMQ(e.left) && e.right.isVar(rN)) || (e.left.isVar(rN) && isProdMQ(e.right)))
		}
		return (p.left.isVar(aName) && isMQR(p.right)) || (p.right.isVar(aName) && isMQR(p.left))
	}

	divIdx := -1
	swapQR := false
	for i, c := range conjuncts {
		if matchDivEq(c, qOrig, rOrig) {
			divIdx = i
			swapQR = false
			break
		}
		if matchDivEq(c, rOrig, qOrig) {
			divIdx = i
			swapQR = true
			break
		}
	}
	if divIdx == -1 {
		return "", false
	}
	if swapQR {
		qOrig, rOrig = rOrig, qOrig
		qVar, rVar = "_ho_r", "_ho_q"
	}

	var bounds []hoqLinBound
	for i, c := range conjuncts {
		if i == divIdx {
			continue
		}
		lb, okB := hoqExtractLinBound(c, rOrig, mName)
		if !okB {
			return "", false
		}
		bounds = append(bounds, lb)
	}
	if len(bounds) == 0 {
		return "", false
	}

	// Verify shift strategy in Go over representative (a, m) pairs:
	// Shift 0: (a/m, a%m); Shift +1: (a/m + 1, a%m - m); Shift -1: (a/m - 1, a%m + m).
	allOK := func(r, m int64) bool {
		for _, b := range bounds {
			if !b.eval(r, m) {
				return false
			}
		}
		return true
	}
	testWithShifts := func(allowed []int64) bool {
		for m := minM; m <= minM+12; m++ {
			for r0 := int64(0); r0 < m; r0++ {
				hit := false
				for _, s := range allowed {
					if allOK(r0-s*m, m) {
						hit = true
						break
					}
				}
				if !hit {
					return false
				}
			}
		}
		return true
	}

	// Build exact case-split Lean proof for the smallest shift set covering all residues.
	aVar := fmt.Sprintf("_ho_v%d", aIdx)
	mVar := fmt.Sprintf("_ho_v%d", mIdx)
	_ = qVar
	_ = rVar

	renderWitness := func(s int64) string {
		var qExpr, rExpr string
		switch s {
		case 0:
			qExpr = fmt.Sprintf("(%s / %s)", aVar, mVar)
			rExpr = fmt.Sprintf("(%s %% %s)", aVar, mVar)
		case 1:
			qExpr = fmt.Sprintf("(%s / %s + 1)", aVar, mVar)
			rExpr = fmt.Sprintf("(%s %% %s - %s)", aVar, mVar, mVar)
		case -1:
			qExpr = fmt.Sprintf("(%s / %s - 1)", aVar, mVar)
			rExpr = fmt.Sprintf("(%s %% %s + %s)", aVar, mVar, mVar)
		}
		if swapQR {
			return rExpr + ", " + qExpr
		}
		return qExpr + ", " + rExpr
	}

	renderShiftBody := func(s int64) string {
		wit := renderWitness(s)
		var b strings.Builder
		fmt.Fprintf(&b, "refine ⟨%s, ?_⟩\n", wit)
		if s != 0 {
			b.WriteString("have _ho_eq : " + mVar + " * (" + aVar + " / " + mVar + " + 1) + (" + aVar + " % " + mVar + " - " + mVar + ") = " + aVar + " := by rw [Int.mul_add, Int.mul_one]; omega\n")
			if s == -1 {
				b.Reset()
				fmt.Fprintf(&b, "refine ⟨%s, ?_⟩\n", wit)
				b.WriteString("have _ho_eq : " + mVar + " * (" + aVar + " / " + mVar + " - 1) + (" + aVar + " % " + mVar + " + " + mVar + ") = " + aVar + " := by rw [Int.mul_sub, Int.mul_one]; omega\n")
			}
		}
		b.WriteString("repeat (first | exact ⟨by omega, by omega⟩ | constructor)\n")
		b.WriteString("all_goals omega")
		return b.String()
	}

	var sb strings.Builder
	fmt.Fprintf(&sb, "intro _ho_v0 _ho_v1\n")
	for i := range hyps {
		fmt.Fprintf(&sb, "intro _ho_h%d\n", i)
	}
	fmt.Fprintf(&sb, "have _ho_hd : %s * (%s / %s) + %s %% %s = %s := Int.mul_ediv_add_emod %s %s\n", mVar, aVar, mVar, aVar, mVar, aVar, aVar, mVar)
	fmt.Fprintf(&sb, "have _ho_hlo := Int.emod_nonneg %s (show %s ≠ 0 by omega)\n", aVar, mVar)
	fmt.Fprintf(&sb, "have _ho_hhi := Int.emod_lt_of_pos %s (show 0 < %s by omega)\n", aVar, mVar)

	renderBoundCond := func(lb hoqLinBound, rExpr string) string {
		lhs := fmt.Sprintf("%d * (%s)", lb.coeffR, rExpr)
		rhs := fmt.Sprintf("%d * %s + %d", lb.coeffM, mVar, lb.offset)
		if lb.isLower {
			if lb.strict {
				return rhs + " < " + lhs
			}
			return rhs + " ≤ " + lhs
		}
		if lb.strict {
			return lhs + " < " + rhs
		}
		return lhs + " ≤ " + rhs
	}
	renderAllCond := func(rExpr string) string {
		parts := make([]string, len(bounds))
		for i, lb := range bounds {
			parts[i] = renderBoundCond(lb, rExpr)
		}
		return strings.Join(parts, " ∧ ")
	}

	switch {
	case testWithShifts([]int64{0}):
		sb.WriteString(renderShiftBody(0))
		return sb.String(), true
	case testWithShifts([]int64{0, 1}):
		cond := renderAllCond(fmt.Sprintf("%s %% %s", aVar, mVar))
		fmt.Fprintf(&sb, "by_cases _ho_hc : %s\n", cond)
		sb.WriteString("· " + strings.ReplaceAll(renderShiftBody(0), "\n", "\n  ") + "\n")
		sb.WriteString("· " + strings.ReplaceAll(renderShiftBody(1), "\n", "\n  "))
		return sb.String(), true
	case testWithShifts([]int64{0, -1}):
		cond := renderAllCond(fmt.Sprintf("%s %% %s", aVar, mVar))
		fmt.Fprintf(&sb, "by_cases _ho_hc : %s\n", cond)
		sb.WriteString("· " + strings.ReplaceAll(renderShiftBody(0), "\n", "\n  ") + "\n")
		sb.WriteString("· " + strings.ReplaceAll(renderShiftBody(-1), "\n", "\n  "))
		return sb.String(), true
	case testWithShifts([]int64{0, 1, -1}):
		cond0 := renderAllCond(fmt.Sprintf("%s %% %s", aVar, mVar))
		cond1 := renderAllCond(fmt.Sprintf("%s %% %s - %s", aVar, mVar, mVar))
		fmt.Fprintf(&sb, "by_cases _ho_hc0 : %s\n", cond0)
		sb.WriteString("· " + strings.ReplaceAll(renderShiftBody(0), "\n", "\n  ") + "\n")
		fmt.Fprintf(&sb, "· by_cases _ho_hc1 : %s\n", cond1)
		sb.WriteString("  · " + strings.ReplaceAll(renderShiftBody(1), "\n", "\n    ") + "\n")
		sb.WriteString("  · " + strings.ReplaceAll(renderShiftBody(-1), "\n", "\n    "))
		return sb.String(), true
	default:
		return "", false
	}
}

// ---------------------------------------------------------------------------
// 4. Discrete Knaster-Tarski Bounded Monotone Fixpoint Induction (Nat)
// ---------------------------------------------------------------------------

func hoqSynthDiscreteKnasterTarski(stmt string) (string, bool) {
	root, ok := hoqParseStatement(stmt)
	if !ok {
		return "", false
	}
	bs, body := hoqFlattenLeadingForall(root)
	if len(bs) != 2 {
		return "", false
	}
	var fIdx, bIdx int
	switch {
	case bs[0].typ.isArrow() && bs[0].typ.dom.isAtom("Nat") && bs[0].typ.cod.isAtom("Nat") && bs[1].typ.isAtom("Nat"):
		fIdx, bIdx = 0, 1
	case bs[1].typ.isArrow() && bs[1].typ.dom.isAtom("Nat") && bs[1].typ.cod.isAtom("Nat") && bs[0].typ.isAtom("Nat"):
		fIdx, bIdx = 1, 0
	default:
		return "", false
	}
	fOrig, bOrig := bs[fIdx].name, bs[bIdx].name
	hyps, concl := hoqExtractHyps(body)
	if len(hyps) < 2 || concl == nil || concl.kind != hoqPQuant || !concl.isExists {
		return "", false
	}
	exVars, exBody := hoqFlattenLeadingExists(concl)
	if len(exVars) != 1 || !exVars[0].typ.isAtom("Nat") {
		return "", false
	}
	zOrig := exVars[0].name

	// Identify monotonicity hyp `∀ x y : Nat, x ≤ y → f x ≤ f y` and
	// invariance hyp `∀ x : Nat, x ≤ B → f x ≤ B` (plus optional extra Nat guards like B ≥ 1).
	monoIdx, boundIdx := -1, -1
	for i, h := range hyps {
		qvs, qb := hoqFlattenLeadingForall(h)
		if len(qvs) == 2 && qvs[0].typ.isAtom("Nat") && qvs[1].typ.isAtom("Nat") {
			xN, yN := qvs[0].name, qvs[1].name
			qh, qc := hoqExtractHyps(qb)
			if len(qh) == 1 {
				hl, hr, ok1 := hoqNormalizeLeCmp(qh[0])
				cl, cr, ok2 := hoqNormalizeLeCmp(qc)
				if ok1 && ok2 {
					fl, okL := cl.isApp1(fOrig)
					fr, okR := cr.isApp1(fOrig)
					if okL && okR &&
						((hl.isVar(xN) && hr.isVar(yN) && fl.isVar(xN) && fr.isVar(yN)) ||
							(hl.isVar(yN) && hr.isVar(xN) && fl.isVar(yN) && fr.isVar(xN))) {
						monoIdx = i
						continue
					}
				}
			}
		}
		if len(qvs) == 1 && qvs[0].typ.isAtom("Nat") {
			xN := qvs[0].name
			qh, qc := hoqExtractHyps(qb)
			if len(qh) == 1 {
				hl, hr, ok1 := hoqNormalizeLeCmp(qh[0])
				cl, cr, ok2 := hoqNormalizeLeCmp(qc)
				if ok1 && ok2 && hl.isVar(xN) && hr.isVar(bOrig) {
					if fx, okF := cl.isApp1(fOrig); okF && fx.isVar(xN) && cr.isVar(bOrig) {
						boundIdx = i
						continue
					}
				}
			}
		}
	}
	if monoIdx == -1 || boundIdx == -1 {
		return "", false
	}

	// Verify conclusion is `z ≤ B ∧ f z = z` (in either conjunct or eq orientation).
	conjs := hoqSplitConj(exBody)
	if len(conjs) != 2 {
		return "", false
	}
	isLeZ := func(p *hoqProp) bool {
		l, r, ok := hoqNormalizeLeCmp(p)
		return ok && l.isVar(zOrig) && r.isVar(bOrig)
	}
	isFixZ := func(p *hoqProp) bool {
		if p == nil || p.kind != hoqPCmp || p.op != hoqEq {
			return false
		}
		if a, ok := p.left.isApp1(fOrig); ok && a.isVar(zOrig) && p.right.isVar(zOrig) {
			return true
		}
		if a, ok := p.right.isApp1(fOrig); ok && a.isVar(zOrig) && p.left.isVar(zOrig) {
			return true
		}
		return false
	}
	if !((isLeZ(conjs[0]) && isFixZ(conjs[1])) || (isFixZ(conjs[0]) && isLeZ(conjs[1]))) {
		return "", false
	}

	fVar := fmt.Sprintf("_ho_v%d", fIdx)
	bVar := fmt.Sprintf("_ho_v%d", bIdx)
	hMono := fmt.Sprintf("_ho_h%d", monoIdx)
	hBound := fmt.Sprintf("_ho_h%d", boundIdx)

	var sb strings.Builder
	sb.WriteString("intro _ho_v0 _ho_v1\n")
	for i := range hyps {
		fmt.Fprintf(&sb, "intro _ho_h%d\n", i)
	}
	fmt.Fprintf(&sb, "have _ho_step : ∀ _ho_d _ho_x : Nat, _ho_x ≤ %s → %s ≤ _ho_x + _ho_d → _ho_x ≤ %s _ho_x → ∃ _ho_z : Nat, _ho_z ≤ %s ∧ %s _ho_z = _ho_z := by\n", bVar, bVar, fVar, bVar, fVar)
	sb.WriteString("  intro _ho_d\n")
	sb.WriteString("  induction _ho_d with\n")
	sb.WriteString("  | zero =>\n")
	fmt.Fprintf(&sb, "    intro _ho_x _ho_hx _ho_hbx _ho_hinc\n")
	fmt.Fprintf(&sb, "    have _ho_hfx := %s _ho_x _ho_hx\n", hBound)
	sb.WriteString("    exact ⟨_ho_x, _ho_hx, by omega⟩\n")
	sb.WriteString("  | succ _ho_d _ho_ih =>\n")
	fmt.Fprintf(&sb, "    intro _ho_x _ho_hx _ho_hbx _ho_hinc\n")
	fmt.Fprintf(&sb, "    by_cases _ho_hfix : %s _ho_x = _ho_x\n", fVar)
	sb.WriteString("    · exact ⟨_ho_x, _ho_hx, _ho_hfix⟩\n")
	fmt.Fprintf(&sb, "    · exact _ho_ih (%s _ho_x) (%s _ho_x _ho_hx) (by omega) (%s _ho_x (%s _ho_x) _ho_hinc)\n", fVar, hBound, hMono, fVar)
	fmt.Fprintf(&sb, "obtain ⟨_ho_z, _ho_hz1, _ho_hz2⟩ := _ho_step %s 0 (Nat.zero_le _) (by omega) (Nat.zero_le _)\n", bVar)
	sb.WriteString("exact ⟨_ho_z, by first | exact ⟨_ho_hz1, _ho_hz2⟩ | exact ⟨_ho_hz2, _ho_hz1⟩ | exact ⟨_ho_hz1, _ho_hz2.symm⟩ | exact ⟨_ho_hz2.symm, _ho_hz1⟩⟩")
	return sb.String(), true
}

// ---------------------------------------------------------------------------
// 5. Exhaustive Finite-Domain Endomorphism Synthesizer (Bool & Bool → Bool)
// ---------------------------------------------------------------------------

var hoqAllBoolFns = [4]func(bool) bool{
	func(_ bool) bool { return false },
	func(_ bool) bool { return true },
	func(b bool) bool { return b },
	func(b bool) bool { return !b },
}

func hoqEvalBoolExpr(e *hoqExpr, bEnv map[string]bool, fEnv map[string]func(bool) bool) (bool, bool) {
	if e == nil {
		return false, false
	}
	switch e.kind {
	case hoqEBool:
		return e.boolV, true
	case hoqEVar:
		v, ok := bEnv[e.name]
		return v, ok
	case hoqEBNot:
		v, ok := hoqEvalBoolExpr(e.arg, bEnv, fEnv)
		return !v, ok
	case hoqEBin:
		lv, ok1 := hoqEvalBoolExpr(e.left, bEnv, fEnv)
		rv, ok2 := hoqEvalBoolExpr(e.right, bEnv, fEnv)
		if !ok1 || !ok2 {
			return false, false
		}
		switch e.op {
		case hoqBoolAnd:
			return lv && rv, true
		case hoqBoolOr:
			return lv || rv, true
		case hoqBoolEq:
			return lv == rv, true
		case hoqBangEq:
			return lv != rv, true
		default:
			return false, false
		}
	case hoqEApp:
		if e.fn != nil && e.fn.kind == hoqEVar {
			fn, ok := fEnv[e.fn.name]
			if !ok {
				return false, false
			}
			av, ok2 := hoqEvalBoolExpr(e.arg, bEnv, fEnv)
			if !ok2 {
				return false, false
			}
			return fn(av), true
		}
		return false, false
	default:
		return false, false
	}
}

func hoqEvalBoolProp(p *hoqProp, bEnv map[string]bool, fEnv map[string]func(bool) bool) (bool, bool) {
	if p == nil {
		return false, false
	}
	switch p.kind {
	case hoqPConst:
		return p.boolV, true
	case hoqPNot:
		v, ok := hoqEvalBoolProp(p.sub, bEnv, fEnv)
		return !v, ok
	case hoqPCmp:
		lv, ok1 := hoqEvalBoolExpr(p.left, bEnv, fEnv)
		rv, ok2 := hoqEvalBoolExpr(p.right, bEnv, fEnv)
		if !ok1 || !ok2 {
			return false, false
		}
		switch p.op {
		case hoqEq:
			return lv == rv, true
		case hoqNeq:
			return lv != rv, true
		default:
			return false, false
		}
	case hoqPBin:
		lv, ok1 := hoqEvalBoolProp(p.pLeft, bEnv, fEnv)
		rv, ok2 := hoqEvalBoolProp(p.pRight, bEnv, fEnv)
		if !ok1 || !ok2 {
			return false, false
		}
		switch p.op {
		case hoqAnd:
			return lv && rv, true
		case hoqOr:
			return lv || rv, true
		case hoqArrow:
			return !lv || rv, true
		case hoqIff:
			return lv == rv, true
		default:
			return false, false
		}
	case hoqPQuant:
		// Only support inner Bool quantification (not inner Bool → Bool).
		for _, b := range p.binders {
			if !b.typ.isAtom("Bool") {
				return false, false
			}
		}
		var walk func(idx int) (bool, bool)
		walk = func(idx int) (bool, bool) {
			if idx == len(p.binders) {
				return hoqEvalBoolProp(p.body, bEnv, fEnv)
			}
			bn := p.binders[idx].name
			prev, had := bEnv[bn]
			defer func() {
				if had {
					bEnv[bn] = prev
				} else {
					delete(bEnv, bn)
				}
			}()
			for _, val := range []bool{false, true} {
				bEnv[bn] = val
				res, ok := walk(idx + 1)
				if !ok {
					return false, false
				}
				if p.isExists && res {
					return true, true
				}
				if !p.isExists && !res {
					return false, true
				}
			}
			if p.isExists {
				return false, true
			}
			return true, true
		}
		return walk(0)
	default:
		return false, false
	}
}

func hoqSynthBoolEndomorphism(stmt string) (string, bool) {
	root, ok := hoqParseStatement(stmt)
	if !ok {
		return "", false
	}
	bs, body := hoqFlattenLeadingForall(root)
	if len(bs) == 0 {
		return "", false
	}
	var fnIdxs, boolIdxs []int
	seenNames := make(map[string]bool)
	for i, b := range bs {
		if seenNames[b.name] {
			return "", false
		}
		seenNames[b.name] = true
		if b.typ.isAtom("Bool") {
			boolIdxs = append(boolIdxs, i)
		} else if b.typ.isArrow() && b.typ.dom.isAtom("Bool") && b.typ.cod.isAtom("Bool") {
			fnIdxs = append(fnIdxs, i)
		} else {
			return "", false
		}
	}
	if len(fnIdxs) == 0 || len(fnIdxs) > 2 || len(boolIdxs) > 4 {
		return "", false
	}

	bEnv := make(map[string]bool, len(boolIdxs))
	fEnv := make(map[string]func(bool) bool, len(fnIdxs))
	// Exhaustively check validity across ALL 4^|fn| * 2^|bool| models.
	var checkBool func(idx int) (bool, bool)
	checkBool = func(idx int) (bool, bool) {
		if idx == len(boolIdxs) {
			return hoqEvalBoolProp(body, bEnv, fEnv)
		}
		bEnv[bs[boolIdxs[idx]].name] = false
		r0, ok0 := checkBool(idx + 1)
		if !ok0 || !r0 {
			return r0, ok0
		}
		bEnv[bs[boolIdxs[idx]].name] = true
		return checkBool(idx + 1)
	}
	var checkFn func(idx int) (bool, bool)
	checkFn = func(idx int) (bool, bool) {
		if idx == len(fnIdxs) {
			return checkBool(0)
		}
		name := bs[fnIdxs[idx]].name
		for _, fn := range hoqAllBoolFns {
			fEnv[name] = fn
			res, ok := checkFn(idx + 1)
			if !ok || !res {
				return res, ok
			}
		}
		return true, true
	}
	valid, supported := checkFn(0)
	if !supported || !valid {
		return "", false
	}

	var introNames []string
	for i := range bs {
		introNames = append(introNames, fmt.Sprintf("_ho_v%d", i))
	}
	var splits []string
	var rewNames []string
	var fnEqLines []string
	for k, fi := range fnIdxs {
		fv := fmt.Sprintf("_ho_v%d", fi)
		ht := fmt.Sprintf("_ho_ht%d", k)
		hf := fmt.Sprintf("_ho_hf%d", k)
		heq := fmt.Sprintf("_ho_feq%d", k)
		splits = append(splits, fmt.Sprintf("cases %s : %s true <;> cases %s : %s false", ht, fv, hf, fv))
		rewNames = append(rewNames, ht, hf)
		fnEqLines = append(fnEqLines, fmt.Sprintf("have %s : %s = fun _ho_b => if _ho_b then %s true else %s false := by funext _ho_b; cases _ho_b <;> rfl", heq, fv, fv, fv))
	}
	for _, bi := range boolIdxs {
		bv := fmt.Sprintf("_ho_v%d", bi)
		splits = append(splits, fmt.Sprintf("cases %s", bv))
	}
	rew := strings.Join(rewNames, ", ")
	if len(boolIdxs) > 0 {
		// Quantifier-free over Bool variables: fast simp only closes directly.
		var sb strings.Builder
		fmt.Fprintf(&sb, "intro %s\n", strings.Join(introNames, " "))
		fmt.Fprintf(&sb, "%s <;> first | simp only [%s] | (simp [%s]; decide) | decide | simp_all",
			strings.Join(splits, " <;> "), rew, rew)
		return sb.String(), true
	}
	// Contains inner Bool quantifiers: split f true / f false first, then replace each f
	// with its concrete 2-entry table and close with decide.
	var sb strings.Builder
	fmt.Fprintf(&sb, "intro %s\n", strings.Join(introNames, " "))
	fmt.Fprintf(&sb, "%s\n", strings.Join(splits, " <;> "))
	sb.WriteString("all_goals\n")
	for k, l := range fnEqLines {
		sb.WriteString("  " + l + "\n")
		fmt.Fprintf(&sb, "  simp only [%s] at _ho_feq%d\n", rew, k)
	}
	var fnRews []string
	for k := range fnIdxs {
		fnRews = append(fnRews, fmt.Sprintf("_ho_feq%d", k))
	}
	fmt.Fprintf(&sb, "  rw [%s]\n", strings.Join(fnRews, ", "))
	sb.WriteString("  decide")
	return sb.String(), true
}

// ---------------------------------------------------------------------------
// 6. Finite-Window Pigeonhole Principle over Nat → Bool
// ---------------------------------------------------------------------------

// hoqExtractAffNat extracts `a * n + c` (a >= 0, c >= 0) for a Nat expression.
func hoqExtractAffNat(e *hoqExpr, nName string) (a, c int64, ok bool) {
	if e == nil {
		return 0, 0, false
	}
	switch e.kind {
	case hoqEInt:
		if e.intV < 0 {
			return 0, 0, false
		}
		return 0, e.intV, true
	case hoqEVar:
		if e.name == nName {
			return 1, 0, true
		}
		return 0, 0, false
	case hoqEBin:
		if e.op == hoqPlus {
			a1, c1, ok1 := hoqExtractAffNat(e.left, nName)
			a2, c2, ok2 := hoqExtractAffNat(e.right, nName)
			return a1 + a2, c1 + c2, ok1 && ok2
		}
		if e.op == hoqStar {
			if e.left.kind == hoqEInt && e.left.intV >= 0 {
				a2, c2, ok2 := hoqExtractAffNat(e.right, nName)
				return e.left.intV * a2, e.left.intV * c2, ok2
			}
			if e.right.kind == hoqEInt && e.right.intV >= 0 {
				a1, c1, ok1 := hoqExtractAffNat(e.left, nName)
				return e.right.intV * a1, e.right.intV * c1, ok1
			}
		}
	}
	return 0, 0, false
}

func hoqRenderAffNat(a, c int64, nVar string) string {
	switch {
	case a == 0:
		return strconv.FormatInt(c, 10)
	case a == 1 && c == 0:
		return nVar
	case a == 1:
		return fmt.Sprintf("(%s + %d)", nVar, c)
	case c == 0:
		return fmt.Sprintf("(%d * %s)", a, nVar)
	default:
		return fmt.Sprintf("(%d * %s + %d)", a, nVar, c)
	}
}

func hoqSynthPigeonholeBoolWindow(stmt string) (string, bool) {
	root, ok := hoqParseStatement(stmt)
	if !ok {
		return "", false
	}
	bs, body := hoqFlattenLeadingForall(root)
	if len(bs) != 2 {
		return "", false
	}
	var fIdx, nIdx int
	switch {
	case bs[0].typ.isArrow() && bs[0].typ.dom.isAtom("Nat") && bs[0].typ.cod.isAtom("Bool") && bs[1].typ.isAtom("Nat"):
		fIdx, nIdx = 0, 1
	case bs[1].typ.isArrow() && bs[1].typ.dom.isAtom("Nat") && bs[1].typ.cod.isAtom("Bool") && bs[0].typ.isAtom("Nat"):
		fIdx, nIdx = 1, 0
	default:
		return "", false
	}
	fOrig, nOrig := bs[fIdx].name, bs[nIdx].name
	if body == nil || body.kind != hoqPQuant || !body.isExists {
		return "", false
	}
	exVars, exBody := hoqFlattenLeadingExists(body)
	if len(exVars) != 2 || !exVars[0].typ.isAtom("Nat") || !exVars[1].typ.isAtom("Nat") {
		return "", false
	}
	iName, jName := exVars[0].name, exVars[1].name
	conjs := hoqSplitConj(exBody)
	if len(conjs) != 4 {
		return "", false
	}

	var hasLo, hasLt, hasHi, hasEq bool
	var loA, loC, hiA, hiC int64
	// Allow either (i < j) or (j < i) ordering.
	for _, c := range conjs {
		if l, r, ok := hoqNormalizeLeCmp(c); ok {
			if r.isVar(iName) {
				if a, k, okA := hoqExtractAffNat(l, nOrig); okA && !hasLo {
					loA, loC, hasLo = a, k, true
					continue
				}
			}
			if l.isVar(jName) {
				if a, k, okA := hoqExtractAffNat(r, nOrig); okA && !hasHi {
					hiA, hiC, hasHi = a, k, true
					continue
				}
			}
		}
		if l, r, ok := hoqNormalizeLtCmp(c); ok && l.isVar(iName) && r.isVar(jName) && !hasLt {
			hasLt = true
			continue
		}
		if c != nil && c.kind == hoqPCmp && c.op == hoqEq {
			a1, ok1 := c.left.isApp1(fOrig)
			a2, ok2 := c.right.isApp1(fOrig)
			if ok1 && ok2 && ((a1.isVar(iName) && a2.isVar(jName)) || (a1.isVar(jName) && a2.isVar(iName))) && !hasEq {
				hasEq = true
				continue
			}
		}
	}
	if !(hasLo && hasLt && hasHi && hasEq) {
		return "", false
	}
	// Soundness guarantee: window [loA*n + loC, hiA*n + hiC] must have at least 3 elements for all n >= 0.
	if hiA < loA || hiC-loC < 2 {
		return "", false
	}

	fVar := fmt.Sprintf("_ho_v%d", fIdx)
	nVar := fmt.Sprintf("_ho_v%d", nIdx)
	p0 := hoqRenderAffNat(loA, loC, nVar)
	p1 := hoqRenderAffNat(loA, loC+1, nVar)
	p2 := hoqRenderAffNat(loA, loC+2, nVar)

	var sb strings.Builder
	sb.WriteString("intro _ho_v0 _ho_v1\n")
	fmt.Fprintf(&sb, "by_cases _ho_c01 : %s %s = %s %s\n", fVar, p0, fVar, p1)
	fmt.Fprintf(&sb, "· exact ⟨%s, %s, by omega, by omega, by omega, by first | exact _ho_c01 | exact _ho_c01.symm⟩\n", p0, p1)
	fmt.Fprintf(&sb, "· by_cases _ho_c02 : %s %s = %s %s\n", fVar, p0, fVar, p2)
	fmt.Fprintf(&sb, "  · exact ⟨%s, %s, by omega, by omega, by omega, by first | exact _ho_c02 | exact _ho_c02.symm⟩\n", p0, p2)
	fmt.Fprintf(&sb, "  · refine ⟨%s, %s, by omega, by omega, by omega, ?_⟩\n", p1, p2)
	fmt.Fprintf(&sb, "    cases _ho_b0 : %s %s <;> cases _ho_b1 : %s %s <;> cases _ho_b2 : %s %s <;> simp_all", fVar, p0, fVar, p1, fVar, p2)
	return sb.String(), true
}

// ---------------------------------------------------------------------------
// 7. Discrete IVT / Sign-Crossing Existential Induction (Nat → Int / Nat)
// ---------------------------------------------------------------------------

type hoqThreshCmp struct {
	fnVar     string
	arg       *hoqExpr
	threshold int64
	// mode: "le" (f ≤ T), "lt" (f < T), "ge" (T ≤ f), "gt" (T < f)
	mode string
}

func hoqMatchThreshCmp(p *hoqProp, fnName string) (hoqThreshCmp, bool) {
	if p == nil || p.kind != hoqPCmp {
		return hoqThreshCmp{}, false
	}
	extractConst := func(e *hoqExpr) (int64, bool) {
		if e == nil {
			return 0, false
		}
		if e.kind == hoqEInt {
			return e.intV, true
		}
		if e.kind == hoqENeg && e.arg != nil && e.arg.kind == hoqEInt {
			return -e.arg.intV, true
		}
		return 0, false
	}
	// f(arg) op T
	if arg, ok := p.left.isApp1(fnName); ok {
		if c, okC := extractConst(p.right); okC {
			switch p.op {
			case hoqLe:
				return hoqThreshCmp{fnVar: fnName, arg: arg, threshold: c, mode: "le"}, true
			case hoqLt:
				return hoqThreshCmp{fnVar: fnName, arg: arg, threshold: c, mode: "lt"}, true
			case hoqGe:
				return hoqThreshCmp{fnVar: fnName, arg: arg, threshold: c, mode: "ge"}, true
			case hoqGt:
				return hoqThreshCmp{fnVar: fnName, arg: arg, threshold: c, mode: "gt"}, true
			}
		}
	}
	// T op f(arg)
	if arg, ok := p.right.isApp1(fnName); ok {
		if c, okC := extractConst(p.left); okC {
			switch p.op {
			case hoqLe:
				return hoqThreshCmp{fnVar: fnName, arg: arg, threshold: c, mode: "ge"}, true
			case hoqLt:
				return hoqThreshCmp{fnVar: fnName, arg: arg, threshold: c, mode: "gt"}, true
			case hoqGe:
				return hoqThreshCmp{fnVar: fnName, arg: arg, threshold: c, mode: "le"}, true
			case hoqGt:
				return hoqThreshCmp{fnVar: fnName, arg: arg, threshold: c, mode: "lt"}, true
			}
		}
	}
	return hoqThreshCmp{}, false
}

func hoqIsVarPlus(e *hoqExpr, vName string, k int64) bool {
	if k == 0 {
		return e.isVar(vName)
	}
	return e != nil && e.kind == hoqEBin && e.op == hoqPlus &&
		((e.left.isVar(vName) && e.right.kind == hoqEInt && e.right.intV == k) ||
			(e.right.isVar(vName) && e.left.kind == hoqEInt && e.left.intV == k))
}

func hoqIsIntConst(e *hoqExpr, k int64) bool {
	return e != nil && e.kind == hoqEInt && e.intV == k
}

func hoqRenderThreshProp(fnVar, argExpr string, thresh int64, mode string) string {
	tStr := strconv.FormatInt(thresh, 10)
	if thresh < 0 {
		tStr = "(" + tStr + ")"
	}
	switch mode {
	case "le":
		return fmt.Sprintf("%s %s ≤ %s", fnVar, argExpr, tStr)
	case "lt":
		return fmt.Sprintf("%s %s < %s", fnVar, argExpr, tStr)
	case "ge":
		return fmt.Sprintf("%s ≤ %s %s", tStr, fnVar, argExpr)
	case "gt":
		return fmt.Sprintf("%s < %s %s", tStr, fnVar, argExpr)
	default:
		return "False"
	}
}

func hoqAreComplementaryModes(m1, m2 string) bool {
	return (m1 == "le" && m2 == "gt") ||
		(m1 == "gt" && m2 == "le") ||
		(m1 == "lt" && m2 == "ge") ||
		(m1 == "ge" && m2 == "lt")
}

func hoqSynthDiscreteIVT(stmt string) (string, bool) {
	root, ok := hoqParseStatement(stmt)
	if !ok {
		return "", false
	}
	bs, body := hoqFlattenLeadingForall(root)
	if len(bs) != 2 {
		return "", false
	}
	var gIdx, nIdx int
	switch {
	case bs[0].typ.isArrow() && bs[0].typ.dom.isAtom("Nat") && (bs[0].typ.cod.isAtom("Int") || bs[0].typ.cod.isAtom("Nat")) && bs[1].typ.isAtom("Nat"):
		gIdx, nIdx = 0, 1
	case bs[1].typ.isArrow() && bs[1].typ.dom.isAtom("Nat") && (bs[1].typ.cod.isAtom("Int") || bs[1].typ.cod.isAtom("Nat")) && bs[0].typ.isAtom("Nat"):
		gIdx, nIdx = 1, 0
	default:
		return "", false
	}
	gOrig, nOrig := bs[gIdx].name, bs[nIdx].name
	hyps, concl := hoqExtractHyps(body)
	if len(hyps) != 2 || concl == nil || concl.kind != hoqPQuant || !concl.isExists {
		return "", false
	}
	exVars, exBody := hoqFlattenLeadingExists(concl)
	if len(exVars) != 1 || !exVars[0].typ.isAtom("Nat") {
		return "", false
	}
	kOrig := exVars[0].name

	// Match endpoint hypotheses: g 0 (mode1) T and g (N + 1 | N) (mode2) T.
	var startMode, endMode string
	var thresh int64
	endPlusOne := false
	hasStart, hasEnd := false, false
	for _, h := range hyps {
		tc, okT := hoqMatchThreshCmp(h, gOrig)
		if !okT {
			return "", false
		}
		if hoqIsIntConst(tc.arg, 0) && !hasStart {
			startMode = tc.mode
			thresh = tc.threshold
			hasStart = true
		} else if hoqIsVarPlus(tc.arg, nOrig, 1) && !hasEnd {
			endMode = tc.mode
			if hasStart && tc.threshold != thresh {
				return "", false
			}
			thresh = tc.threshold
			endPlusOne = true
			hasEnd = true
		} else if tc.arg.isVar(nOrig) && !hasEnd {
			endMode = tc.mode
			if hasStart && tc.threshold != thresh {
				return "", false
			}
			thresh = tc.threshold
			endPlusOne = false
			hasEnd = true
		} else {
			return "", false
		}
	}
	if !hasStart || !hasEnd || !hoqAreComplementaryModes(startMode, endMode) {
		return "", false
	}

	// Verify conclusion conjuncts: bound (k ≤ N if endPlusOne else k < N), g k (startMode) T, g (k + 1) (endMode) T.
	conjs := hoqSplitConj(exBody)
	if len(conjs) != 3 {
		return "", false
	}
	var hasBound, hasCk, hasCk1 bool
	for _, c := range conjs {
		if endPlusOne {
			if l, r, ok := hoqNormalizeLeCmp(c); ok && l.isVar(kOrig) && r.isVar(nOrig) && !hasBound {
				hasBound = true
				continue
			}
		} else {
			if l, r, ok := hoqNormalizeLtCmp(c); ok && l.isVar(kOrig) && r.isVar(nOrig) && !hasBound {
				hasBound = true
				continue
			}
		}
		if tc, okT := hoqMatchThreshCmp(c, gOrig); okT && tc.threshold == thresh {
			if tc.arg.isVar(kOrig) && tc.mode == startMode && !hasCk {
				hasCk = true
				continue
			}
			if hoqIsVarPlus(tc.arg, kOrig, 1) && tc.mode == endMode && !hasCk1 {
				hasCk1 = true
				continue
			}
		}
	}
	if !(hasBound && hasCk && hasCk1) {
		return "", false
	}

	gVar := fmt.Sprintf("_ho_v%d", gIdx)
	nVar := fmt.Sprintf("_ho_v%d", nIdx)
	var sb strings.Builder
	sb.WriteString("intro _ho_v0 _ho_v1 _ho_h0 _ho_h1\n")
	if endPlusOne {
		midCond := hoqRenderThreshProp(gVar, "(_ho_m + 1)", thresh, startMode)
		fmt.Fprintf(&sb, "induction %s with\n", nVar)
		sb.WriteString("| zero => exact ⟨0, by omega, by first | exact _ho_h0 | exact _ho_h1, by first | exact _ho_h1 | exact _ho_h0⟩\n")
		sb.WriteString("| succ _ho_m _ho_ih =>\n")
		fmt.Fprintf(&sb, "  by_cases _ho_hc : %s\n", midCond)
		sb.WriteString("  · exact ⟨_ho_m + 1, by omega, _ho_hc, by first | exact _ho_h1 | exact _ho_h0⟩\n")
		sb.WriteString("  · rcases _ho_ih (by omega) with ⟨_ho_k, _ho_hk, _ho_hg1, _ho_hg2⟩\n")
		sb.WriteString("    exact ⟨_ho_k, by omega, _ho_hg1, _ho_hg2⟩")
	} else {
		midCond := hoqRenderThreshProp(gVar, "_ho_m", thresh, startMode)
		fmt.Fprintf(&sb, "induction %s with\n", nVar)
		sb.WriteString("| zero => omega\n")
		sb.WriteString("| succ _ho_m _ho_ih =>\n")
		fmt.Fprintf(&sb, "  by_cases _ho_hc : %s\n", midCond)
		sb.WriteString("  · exact ⟨_ho_m, by omega, _ho_hc, by first | exact _ho_h1 | exact _ho_h0⟩\n")
		sb.WriteString("  · rcases _ho_ih (by omega) with ⟨_ho_k, _ho_hk, _ho_hg1, _ho_hg2⟩\n")
		sb.WriteString("    exact ⟨_ho_k, by omega, _ho_hg1, _ho_hg2⟩")
	}
	return sb.String(), true
}

// ---------------------------------------------------------------------------
// 8. Cantor Diagonalization Synthesizer (Prop & Bool relations)
// ---------------------------------------------------------------------------

func hoqIsBinRelType(ty *hoqType, alphaName, codName string) bool {
	return ty != nil && ty.isArrow() && ty.dom.isAtom(alphaName) &&
		ty.cod.isArrow() && ty.cod.dom.isAtom(alphaName) && ty.cod.cod.isAtom(codName)
}

func hoqMatchSurjClaim(p *hoqProp, alphaName, phiName, codName string) bool {
	if p == nil || p.kind != hoqPQuant || p.isExists || len(p.binders) != 1 {
		return false
	}
	pB := p.binders[0]
	if !pB.typ.isArrow() || !pB.typ.dom.isAtom(alphaName) || !pB.typ.cod.isAtom(codName) {
		return false
	}
	if p.body == nil || p.body.kind != hoqPQuant || !p.body.isExists || len(p.body.binders) != 1 {
		return false
	}
	aB := p.body.binders[0]
	if !aB.typ.isAtom(alphaName) {
		return false
	}
	if p.body.body == nil || p.body.body.kind != hoqPQuant || p.body.body.isExists || len(p.body.body.binders) != 1 {
		return false
	}
	xB := p.body.body.binders[0]
	if !xB.typ.isAtom(alphaName) {
		return false
	}
	rel := p.body.body.body
	if codName == "Prop" {
		if rel == nil || rel.kind != hoqPBin || rel.op != hoqIff {
			return false
		}
		matchSide := func(s1, s2 *hoqProp) bool {
			if s1 == nil || s2 == nil || s1.kind != hoqPPred || s2.kind != hoqPPred {
				return false
			}
			u1, u2, ok1 := s1.predExpr.isApp2(phiName)
			v, ok2 := s2.predExpr.isApp1(pB.name)
			return ok1 && ok2 && u1.isVar(aB.name) && u2.isVar(xB.name) && v.isVar(xB.name)
		}
		return matchSide(rel.pLeft, rel.pRight) || matchSide(rel.pRight, rel.pLeft)
	}
	// Bool variant: φ a x = P x (or P x = φ a x)
	if rel == nil || rel.kind != hoqPCmp || rel.op != hoqEq {
		return false
	}
	matchEq := func(e1, e2 *hoqExpr) bool {
		u1, u2, ok1 := e1.isApp2(phiName)
		v, ok2 := e2.isApp1(pB.name)
		return ok1 && ok2 && u1.isVar(aB.name) && u2.isVar(xB.name) && v.isVar(xB.name)
	}
	return matchEq(rel.left, rel.right) || matchEq(rel.right, rel.left)
}

func hoqSynthCantorDiagonal(stmt string) (string, bool) {
	root, ok := hoqParseStatement(stmt)
	if !ok {
		return "", false
	}
	bs, body := hoqFlattenLeadingForall(root)
	if len(bs) != 2 || !bs[0].typ.isAtom("Type") {
		return "", false
	}
	alphaName := bs[0].name
	phiName := bs[1].name
	var codName string
	switch {
	case hoqIsBinRelType(bs[1].typ, alphaName, "Prop"):
		codName = "Prop"
	case hoqIsBinRelType(bs[1].typ, alphaName, "Bool"):
		codName = "Bool"
	default:
		return "", false
	}

	// Negated form: `¬ (∀ P, ∃ a, ∀ x, φ a x ↔ P x)` or `(∀ P, ...) → False`
	var claim *hoqProp
	if body != nil && body.kind == hoqPNot {
		claim = body.sub
	} else if body != nil && body.kind == hoqPBin && body.op == hoqArrow && body.pRight != nil && body.pRight.kind == hoqPConst && !body.pRight.boolV {
		claim = body.pLeft
	}
	if claim != nil && hoqMatchSurjClaim(claim, alphaName, phiName, codName) {
		if codName == "Prop" {
			return "intro _ho_A _ho_phi _ho_hsurj\nobtain ⟨_ho_a, _ho_ha⟩ := _ho_hsurj (fun _ho_x => ¬ _ho_phi _ho_x _ho_x)\nhave _ho_hd : _ho_phi _ho_a _ho_a ↔ ¬ _ho_phi _ho_a _ho_a := by first | exact _ho_ha _ho_a | exact (_ho_ha _ho_a).symm\nhave _ho_hnp : ¬ _ho_phi _ho_a _ho_a := fun _ho_hp => _ho_hd.mp _ho_hp _ho_hp\nexact _ho_hnp (_ho_hd.mpr _ho_hnp)", true
		}
		return "intro _ho_A _ho_phi _ho_hsurj\nobtain ⟨_ho_a, _ho_ha⟩ := _ho_hsurj (fun _ho_x => !(_ho_phi _ho_x _ho_x))\nhave _ho_hd : _ho_phi _ho_a _ho_a = !(_ho_phi _ho_a _ho_a) := by first | exact _ho_ha _ho_a | exact (_ho_ha _ho_a).symm\ncases _ho_hc : _ho_phi _ho_a _ho_a <;> rw [_ho_hc] at _ho_hd <;> contradiction", true
	}

	// Positive dual form: `∃ P : α → Prop, ∀ a : α, ∃ x : α, ¬ (φ a x ↔ P x)`
	if body != nil && body.kind == hoqPQuant && body.isExists && len(body.binders) == 1 &&
		body.binders[0].typ.isArrow() && body.binders[0].typ.dom.isAtom(alphaName) && body.binders[0].typ.cod.isAtom(codName) {
		pName := body.binders[0].name
		inner := body.body
		if inner != nil && inner.kind == hoqPQuant && !inner.isExists && len(inner.binders) == 1 && inner.binders[0].typ.isAtom(alphaName) {
			aName := inner.binders[0].name
			inner2 := inner.body
			if inner2 != nil && inner2.kind == hoqPQuant && inner2.isExists && len(inner2.binders) == 1 && inner2.binders[0].typ.isAtom(alphaName) {
				xName := inner2.binders[0].name
				negBody := inner2.body
				if codName == "Prop" && negBody != nil && negBody.kind == hoqPNot && negBody.sub != nil && negBody.sub.kind == hoqPBin && negBody.sub.op == hoqIff {
					matchSide := func(s1, s2 *hoqProp) bool {
						if s1 == nil || s2 == nil || s1.kind != hoqPPred || s2.kind != hoqPPred {
							return false
						}
						u1, u2, ok1 := s1.predExpr.isApp2(phiName)
						v, ok2 := s2.predExpr.isApp1(pName)
						return ok1 && ok2 && u1.isVar(aName) && u2.isVar(xName) && v.isVar(xName)
					}
					if matchSide(negBody.sub.pLeft, negBody.sub.pRight) || matchSide(negBody.sub.pRight, negBody.sub.pLeft) {
						return "intro _ho_A _ho_phi\nrefine ⟨fun _ho_x => ¬ _ho_phi _ho_x _ho_x, fun _ho_a => ⟨_ho_a, fun _ho_hd => ?_⟩⟩\nhave _ho_hnp : ¬ _ho_phi _ho_a _ho_a := fun _ho_hp => _ho_hd.mp _ho_hp _ho_hp\nexact _ho_hnp (_ho_hd.mpr _ho_hnp)", true
					}
				}
			}
		}
	}
	return "", false
}

// ===========================================================================
// Wave 2 Higher-Order Quantifiers, Fixpoints, Closures, WF & Fin Pigeonhole
// ===========================================================================

func hoqSynthWave2(norm string) (string, bool) {
	if strings.Contains(norm, "let ") && strings.Contains(norm, "\n") {
		norm = normalizeBenchmarkStatement(norm)
	}
	if tac, ok := hoq2SynthImpredicativeFixpoint(norm); ok {
		return tac, true
	}
	if tac, ok := hoq2SynthTarskiClosureEnvelope(norm); ok {
		return tac, true
	}
	if tac, ok := hoq2SynthPredGaloisClosure(norm); ok {
		return tac, true
	}
	if tac, ok := hoq2SynthPreimageImage(norm); ok {
		return tac, true
	}
	if tac, ok := hoq2SynthImpredicativeTC(norm); ok {
		return tac, true
	}
	if tac, ok := hoq2SynthLawvereFixpoint(norm); ok {
		return tac, true
	}
	if tac, ok := hoq2SynthCSBBijection(norm); ok {
		return tac, true
	}
	if tac, ok := hoq2SynthWFLexAndDescent(norm); ok {
		return tac, true
	}
	if tac, ok := hoq2SynthWellOrderingMin(norm); ok {
		return tac, true
	}
	if tac, ok := hoq2SynthCauchyStabilization(norm); ok {
		return tac, true
	}
	if tac, ok := hoq2SynthBoolCofinalFiber(norm); ok {
		return tac, true
	}
	if tac, ok := hoq2SynthFinInfinitePigeonhole(norm); ok {
		return tac, true
	}
	if tac, ok := hoq2SynthFinPigeonholeCollision(norm); ok {
		return tac, true
	}
	if tac, ok := hoq2SynthFinEndoInjIffSurj(norm); ok {
		return tac, true
	}
	if tac, ok := hoq2SynthFinInjectionCyclePower(norm); ok {
		return tac, true
	}
	return "", false
}

// Lightweight structured token + recursive-descent AST for Wave 2 HO goals.
// Supports `let`, `fun`, `=>`, `;`, `.`, `×`, `:=`, `∀`, `∃`, `↔`, `→`, `∧`, `∨`,
// `¬`, `=`, `≠`, `<`, `≤`, `>`, `≥`, `+`, and arbitrary nested parentheses.
type hoq2TokKind int

const (
	h2EOF hoq2TokKind = iota
	h2Ident
	h2Int
	h2LParen
	h2RParen
	h2Colon
	h2Assign
	h2Semi
	h2Comma
	h2Dot
	h2Forall
	h2Exists
	h2Fun
	h2Let
	h2In
	h2FatArrow
	h2Arrow
	h2Iff
	h2And
	h2Or
	h2Not
	h2Times
	h2Eq
	h2Neq
	h2Lt
	h2Le
	h2Gt
	h2Ge
	h2Plus
)

type hoq2Tok struct {
	kind hoq2TokKind
	text string
}

func hoq2Lex(src string) ([]hoq2Tok, bool) {
	var toks []hoq2Tok
	for i := 0; i < len(src); {
		r, w := utf8.DecodeRuneInString(src[i:])
		if unicode.IsSpace(r) {
			i += w
			continue
		}
		switch r {
		case '∀':
			toks = append(toks, hoq2Tok{h2Forall, "∀"})
			i += w
			continue
		case '∃':
			toks = append(toks, hoq2Tok{h2Exists, "∃"})
			i += w
			continue
		case '→':
			toks = append(toks, hoq2Tok{h2Arrow, "→"})
			i += w
			continue
		case '↔':
			toks = append(toks, hoq2Tok{h2Iff, "↔"})
			i += w
			continue
		case '∧':
			toks = append(toks, hoq2Tok{h2And, "∧"})
			i += w
			continue
		case '∨':
			toks = append(toks, hoq2Tok{h2Or, "∨"})
			i += w
			continue
		case '¬':
			toks = append(toks, hoq2Tok{h2Not, "¬"})
			i += w
			continue
		case '≠':
			toks = append(toks, hoq2Tok{h2Neq, "≠"})
			i += w
			continue
		case '≤':
			toks = append(toks, hoq2Tok{h2Le, "≤"})
			i += w
			continue
		case '≥':
			toks = append(toks, hoq2Tok{h2Ge, "≥"})
			i += w
			continue
		case '×':
			toks = append(toks, hoq2Tok{h2Times, "×"})
			i += w
			continue
		case '(':
			toks = append(toks, hoq2Tok{h2LParen, "("})
			i += w
			continue
		case ')':
			toks = append(toks, hoq2Tok{h2RParen, ")"})
			i += w
			continue
		case ',':
			toks = append(toks, hoq2Tok{h2Comma, ","})
			i += w
			continue
		case ';':
			toks = append(toks, hoq2Tok{h2Semi, ";"})
			i += w
			continue
		case '.':
			toks = append(toks, hoq2Tok{h2Dot, "."})
			i += w
			continue
		case '+':
			toks = append(toks, hoq2Tok{h2Plus, "+"})
			i += w
			continue
		case '=':
			if i+1 < len(src) && src[i+1] == '>' {
				toks = append(toks, hoq2Tok{h2FatArrow, "=>"})
				i += 2
				continue
			}
			toks = append(toks, hoq2Tok{h2Eq, "="})
			i += w
			continue
		case ':':
			if i+1 < len(src) && src[i+1] == '=' {
				toks = append(toks, hoq2Tok{h2Assign, ":="})
				i += 2
				continue
			}
			toks = append(toks, hoq2Tok{h2Colon, ":"})
			i += w
			continue
		case '-':
			if i+1 < len(src) && src[i+1] == '>' {
				toks = append(toks, hoq2Tok{h2Arrow, "->"})
				i += 2
				continue
			}
			return nil, false
		case '<':
			if i+1 < len(src) && src[i+1] == '-' && i+2 < len(src) && src[i+2] == '>' {
				toks = append(toks, hoq2Tok{h2Iff, "<->"})
				i += 3
				continue
			}
			if i+1 < len(src) && src[i+1] == '=' {
				toks = append(toks, hoq2Tok{h2Le, "<="})
				i += 2
				continue
			}
			toks = append(toks, hoq2Tok{h2Lt, "<"})
			i += w
			continue
		case '>':
			if i+1 < len(src) && src[i+1] == '=' {
				toks = append(toks, hoq2Tok{h2Ge, ">="})
				i += 2
				continue
			}
			toks = append(toks, hoq2Tok{h2Gt, ">"})
			i += w
			continue
		case '!':
			if i+1 < len(src) && src[i+1] == '=' {
				toks = append(toks, hoq2Tok{h2Neq, "!="})
				i += 2
				continue
			}
			return nil, false
		case '/':
			if i+1 < len(src) && src[i+1] == '\\' {
				toks = append(toks, hoq2Tok{h2And, "/\\"})
				i += 2
				continue
			}
			return nil, false
		case '\\':
			if i+1 < len(src) && src[i+1] == '/' {
				toks = append(toks, hoq2Tok{h2Or, "\\/"})
				i += 2
				continue
			}
			return nil, false
		}
		if unicode.IsDigit(r) {
			j := i + w
			for j < len(src) {
				r2, w2 := utf8.DecodeRuneInString(src[j:])
				if !unicode.IsDigit(r2) {
					break
				}
				j += w2
			}
			toks = append(toks, hoq2Tok{h2Int, src[i:j]})
			i = j
			continue
		}
		if hoqIsIdentStart(r) {
			j := i + w
			for j < len(src) {
				r2, w2 := utf8.DecodeRuneInString(src[j:])
				if !hoqIsIdentCont(r2) {
					break
				}
				j += w2
			}
			txt := src[i:j]
			switch txt {
			case "forall":
				toks = append(toks, hoq2Tok{h2Forall, txt})
			case "exists":
				toks = append(toks, hoq2Tok{h2Exists, txt})
			case "fun":
				toks = append(toks, hoq2Tok{h2Fun, txt})
			case "let":
				toks = append(toks, hoq2Tok{h2Let, txt})
			case "in":
				toks = append(toks, hoq2Tok{h2In, txt})
			default:
				toks = append(toks, hoq2Tok{h2Ident, txt})
			}
			i = j
			continue
		}
		return nil, false
	}
	return toks, true
}

// Generic AST node covering both types, terms, and propositions.
type h2Kind int

const (
	h2NVar h2Kind = iota
	h2NInt
	h2NApp
	h2NProj // e.1 / e.2
	h2NQuant
	h2NLet
	h2NFun
	h2NBin
	h2NNot
)

type h2Binder struct {
	name string
	typ  *h2Node // may be nil (untyped binder)
}

type h2Node struct {
	kind     h2Kind
	name     string
	intV     int64
	left     *h2Node
	right    *h2Node
	sub      *h2Node
	op       hoq2TokKind
	isExists bool
	binders  []h2Binder
	letName  string
	letTyp   *h2Node
	letVal   *h2Node
}

type h2Parser struct {
	toks []hoq2Tok
	pos  int
}

func (p *h2Parser) peek() hoq2Tok {
	if p.pos >= len(p.toks) {
		return hoq2Tok{h2EOF, ""}
	}
	return p.toks[p.pos]
}

func (p *h2Parser) peekAt(off int) hoq2Tok {
	i := p.pos + off
	if i >= len(p.toks) {
		return hoq2Tok{h2EOF, ""}
	}
	return p.toks[i]
}

func (p *h2Parser) next() hoq2Tok {
	t := p.peek()
	if p.pos < len(p.toks) {
		p.pos++
	}
	return t
}

func (p *h2Parser) parseExpr() (*h2Node, bool) {
	return p.parseArrow()
}

func (p *h2Parser) parseBinders(stopKind hoq2TokKind) ([]h2Binder, bool) {
	var out []h2Binder
	for p.peek().kind != stopKind && p.peek().kind != h2EOF {
		if p.peek().kind == h2LParen {
			p.next()
			var names []string
			for p.peek().kind == h2Ident {
				names = append(names, p.next().text)
			}
			if len(names) == 0 {
				return nil, false
			}
			var typ *h2Node
			if p.peek().kind == h2Colon {
				p.next()
				var ok bool
				typ, ok = p.parseExpr()
				if !ok {
					return nil, false
				}
			}
			if p.next().kind != h2RParen {
				return nil, false
			}
			for _, n := range names {
				out = append(out, h2Binder{name: n, typ: typ})
			}
			continue
		}
		if p.peek().kind == h2Ident {
			var names []string
			for p.peek().kind == h2Ident {
				names = append(names, p.next().text)
			}
			var typ *h2Node
			if p.peek().kind == h2Colon {
				p.next()
				var ok bool
				typ, ok = p.parseExpr()
				if !ok {
					return nil, false
				}
				for _, n := range names {
					out = append(out, h2Binder{name: n, typ: typ})
				}
				break
			}
			for _, n := range names {
				out = append(out, h2Binder{name: n, typ: nil})
			}
			continue
		}
		return nil, false
	}
	if len(out) == 0 || p.peek().kind != stopKind {
		return nil, false
	}
	p.next()
	return out, true
}

func (p *h2Parser) parseArrow() (*h2Node, bool) {
	if p.peek().kind == h2Forall || p.peek().kind == h2Exists {
		isEx := p.next().kind == h2Exists
		bs, ok := p.parseBinders(h2Comma)
		if !ok {
			return nil, false
		}
		body, ok := p.parseExpr()
		if !ok {
			return nil, false
		}
		return &h2Node{kind: h2NQuant, isExists: isEx, binders: bs, sub: body}, true
	}
	if p.peek().kind == h2Fun {
		p.next()
		bs, ok := p.parseBinders(h2FatArrow)
		if !ok {
			return nil, false
		}
		body, ok := p.parseExpr()
		if !ok {
			return nil, false
		}
		return &h2Node{kind: h2NFun, binders: bs, sub: body}, true
	}
	if p.peek().kind == h2Let {
		p.next()
		if p.peek().kind != h2Ident {
			return nil, false
		}
		name := p.next().text
		var typ *h2Node
		if p.peek().kind == h2Colon {
			p.next()
			var ok bool
			typ, ok = p.parseExpr()
			if !ok {
				return nil, false
			}
		}
		if p.next().kind != h2Assign {
			return nil, false
		}
		val, ok := p.parseExpr()
		if !ok {
			return nil, false
		}
		if p.peek().kind == h2Semi || p.peek().kind == h2In {
			p.next()
		}
		body, ok := p.parseExpr()
		if !ok {
			return nil, false
		}
		return &h2Node{kind: h2NLet, letName: name, letTyp: typ, letVal: val, sub: body}, true
	}
	left, ok := p.parseIff()
	if !ok {
		return nil, false
	}
	if p.peek().kind == h2Arrow {
		p.next()
		right, ok := p.parseExpr()
		if !ok {
			return nil, false
		}
		return &h2Node{kind: h2NBin, op: h2Arrow, left: left, right: right}, true
	}
	return left, true
}

func (p *h2Parser) parseIff() (*h2Node, bool) {
	left, ok := p.parseOr()
	if !ok {
		return nil, false
	}
	if p.peek().kind == h2Iff {
		p.next()
		right, ok := p.parseIff()
		if !ok {
			return nil, false
		}
		return &h2Node{kind: h2NBin, op: h2Iff, left: left, right: right}, true
	}
	return left, true
}

func (p *h2Parser) parseOr() (*h2Node, bool) {
	left, ok := p.parseAnd()
	if !ok {
		return nil, false
	}
	if p.peek().kind == h2Or {
		p.next()
		right, ok := p.parseOr()
		if !ok {
			return nil, false
		}
		return &h2Node{kind: h2NBin, op: h2Or, left: left, right: right}, true
	}
	return left, true
}

func (p *h2Parser) parseAnd() (*h2Node, bool) {
	left, ok := p.parseNot()
	if !ok {
		return nil, false
	}
	if p.peek().kind == h2And {
		p.next()
		right, ok := p.parseAnd()
		if !ok {
			return nil, false
		}
		return &h2Node{kind: h2NBin, op: h2And, left: left, right: right}, true
	}
	return left, true
}

func (p *h2Parser) parseNot() (*h2Node, bool) {
	switch p.peek().kind {
	case h2Forall, h2Exists, h2Fun, h2Let:
		return p.parseArrow()
	case h2Not:
		p.next()
		sub, ok := p.parseNot()
		if !ok {
			return nil, false
		}
		return &h2Node{kind: h2NNot, sub: sub}, true
	}
	return p.parseCmp()
}

func (p *h2Parser) parseCmp() (*h2Node, bool) {
	left, ok := p.parseAdd()
	if !ok {
		return nil, false
	}
	switch p.peek().kind {
	case h2Eq, h2Neq, h2Lt, h2Le, h2Gt, h2Ge:
		op := p.next().kind
		right, ok := p.parseAdd()
		if !ok {
			return nil, false
		}
		return &h2Node{kind: h2NBin, op: op, left: left, right: right}, true
	}
	return left, true
}

func (p *h2Parser) parseAdd() (*h2Node, bool) {
	left, ok := p.parseTimes()
	if !ok {
		return nil, false
	}
	for p.peek().kind == h2Plus {
		p.next()
		right, ok := p.parseTimes()
		if !ok {
			return nil, false
		}
		left = &h2Node{kind: h2NBin, op: h2Plus, left: left, right: right}
	}
	return left, true
}

func (p *h2Parser) parseTimes() (*h2Node, bool) {
	left, ok := p.parseApp()
	if !ok {
		return nil, false
	}
	if p.peek().kind == h2Times {
		p.next()
		right, ok := p.parseTimes()
		if !ok {
			return nil, false
		}
		return &h2Node{kind: h2NBin, op: h2Times, left: left, right: right}, true
	}
	return left, true
}

func (p *h2Parser) parseApp() (*h2Node, bool) {
	fn, ok := p.parseAtom()
	if !ok {
		return nil, false
	}
	for {
		switch p.peek().kind {
		case h2Ident, h2Int, h2LParen:
			arg, ok := p.parseAtom()
			if !ok {
				return nil, false
			}
			fn = &h2Node{kind: h2NApp, left: fn, right: arg}
		default:
			return fn, true
		}
	}
}

func (p *h2Parser) parseAtom() (*h2Node, bool) {
	var n *h2Node
	switch p.peek().kind {
	case h2Ident:
		n = &h2Node{kind: h2NVar, name: p.next().text}
	case h2Int:
		v, err := strconv.ParseInt(p.next().text, 10, 64)
		if err != nil {
			return nil, false
		}
		n = &h2Node{kind: h2NInt, intV: v}
	case h2LParen:
		p.next()
		var ok bool
		n, ok = p.parseExpr()
		if !ok || p.next().kind != h2RParen {
			return nil, false
		}
	default:
		return nil, false
	}
	for p.peek().kind == h2Dot {
		if p.peekAt(1).kind == h2Int {
			p.next()
			iv, err := strconv.ParseInt(p.next().text, 10, 64)
			if err != nil {
				return nil, false
			}
			n = &h2Node{kind: h2NProj, sub: n, intV: iv}
		} else {
			break
		}
	}
	return n, true
}

func h2Parse(stmt string) (*h2Node, bool) {
	toks, ok := hoq2Lex(stmt)
	if !ok || len(toks) == 0 {
		return nil, false
	}
	p := &h2Parser{toks: toks}
	n, ok := p.parseExpr()
	if !ok || p.peek().kind != h2EOF {
		return nil, false
	}
	return n, true
}

// Structural helpers for h2Node.
func (n *h2Node) isVar(name string) bool {
	return n != nil && n.kind == h2NVar && n.name == name
}

func (n *h2Node) isFin(k *int64) bool {
	if n != nil && n.kind == h2NApp && n.left.isVar("Fin") && n.right != nil && n.right.kind == h2NInt && n.right.intV >= 1 {
		if k != nil {
			*k = n.right.intV
		}
		return true
	}
	return false
}

func (n *h2Node) isArrowType(dom, cod **h2Node) bool {
	if n != nil && n.kind == h2NBin && n.op == h2Arrow {
		if dom != nil {
			*dom = n.left
		}
		if cod != nil {
			*cod = n.right
		}
		return true
	}
	return false
}

func (n *h2Node) isPredType(alpha string) bool {
	var d, c *h2Node
	return n.isArrowType(&d, &c) && d.isVar(alpha) && c.isVar("Prop")
}

func (n *h2Node) isRelType(alpha string) bool {
	var d, c *h2Node
	return n.isArrowType(&d, &c) && d.isVar(alpha) && c.isPredType(alpha)
}

func (n *h2Node) isPredOpType(alpha, beta string) bool {
	var d, c *h2Node
	return n.isArrowType(&d, &c) && d.isPredType(alpha) && c.isPredType(beta)
}

func (n *h2Node) appHeadArgs() (*h2Node, []*h2Node) {
	var args []*h2Node
	cur := n
	for cur != nil && cur.kind == h2NApp {
		args = append(args, cur.right)
		cur = cur.left
	}
	for i, j := 0, len(args)-1; i < j; i, j = i+1, j-1 {
		args[i], args[j] = args[j], args[i]
	}
	return cur, args
}

func h2SplitConj(n *h2Node) []*h2Node {
	if n != nil && n.kind == h2NBin && n.op == h2And {
		return append(h2SplitConj(n.left), h2SplitConj(n.right)...)
	}
	return []*h2Node{n}
}

func h2FlattenForall(n *h2Node) ([]h2Binder, []*h2Node, *h2Node) {
	var bs []h2Binder
	var prems []*h2Node
	cur := n
	for cur != nil {
		if cur.kind == h2NQuant && !cur.isExists {
			bs = append(bs, cur.binders...)
			cur = cur.sub
			continue
		}
		if cur.kind == h2NBin && cur.op == h2Arrow {
			prems = append(prems, cur.left)
			cur = cur.right
			continue
		}
		break
	}
	return bs, prems, cur
}

func h2IsSubPred(p, q *h2Node, alpha string) bool {
	bs, prems, body := h2FlattenForall(p)
	if len(bs) != 1 || len(prems) != 1 {
		return false
	}
	_ = q
	x := bs[0].name
	if bs[0].typ != nil && !bs[0].typ.isVar(alpha) {
		return false
	}
	_ = x
	_ = body
	return true
}

func h2MatchSubPred(n *h2Node, alpha string) (lhsOp, rhsOp *h2Node, ok bool) {
	bs, prems, body := h2FlattenForall(n)
	if len(bs) != 1 || len(prems) != 1 || (bs[0].typ != nil && !bs[0].typ.isVar(alpha)) {
		return nil, nil, false
	}
	x := bs[0].name
	if prems[0].kind != h2NApp || !prems[0].right.isVar(x) || body.kind != h2NApp || !body.right.isVar(x) {
		return nil, nil, false
	}
	return prems[0].left, body.left, true
}

func h2MatchIffPred(n *h2Node, alpha string) (lhsOp, rhsOp *h2Node, ok bool) {
	bs, prems, body := h2FlattenForall(n)
	if len(bs) != 1 || len(prems) != 0 || (bs[0].typ != nil && !bs[0].typ.isVar(alpha)) {
		return nil, nil, false
	}
	if body == nil || body.kind != h2NBin || body.op != h2Iff {
		return nil, nil, false
	}
	x := bs[0].name
	if body.left.kind != h2NApp || !body.left.right.isVar(x) || body.right.kind != h2NApp || !body.right.right.isVar(x) {
		return nil, nil, false
	}
	return body.left.left, body.right.left, true
}

func h2MatchEqAny(n *h2Node, f func(l, r *h2Node) bool) bool {
	return n != nil && n.kind == h2NBin && n.op == h2Eq && (f(n.left, n.right) || f(n.right, n.left))
}

func h2MatchMonotone(n *h2Node, alpha, opName string) bool {
	bs, prems, body := h2FlattenForall(n)
	if len(bs) == 3 && len(prems) == 2 {
		pName, qName, xName := bs[0].name, bs[1].name, bs[2].name
		if (bs[0].typ != nil && !bs[0].typ.isPredType(alpha)) || (bs[1].typ != nil && !bs[1].typ.isPredType(alpha)) || (bs[2].typ != nil && !bs[2].typ.isVar(alpha)) {
			return false
		}
		l1, r1, ok1 := h2MatchSubPred(prems[0], alpha)
		if !ok1 || !l1.isVar(pName) || !r1.isVar(qName) {
			return false
		}
		if prems[1] == nil || prems[1].kind != h2NApp || !prems[1].right.isVar(xName) ||
			body == nil || body.kind != h2NApp || !body.right.isVar(xName) {
			return false
		}
		l2, r2 := prems[1].left, body.left
		return l2.kind == h2NApp && l2.left.isVar(opName) && l2.right.isVar(pName) &&
			r2.kind == h2NApp && r2.left.isVar(opName) && r2.right.isVar(qName)
	}
	if len(bs) != 2 || len(prems) != 1 {
		return false
	}
	pName, qName := bs[0].name, bs[1].name
	if (bs[0].typ != nil && !bs[0].typ.isPredType(alpha)) || (bs[1].typ != nil && !bs[1].typ.isPredType(alpha)) {
		return false
	}
	l1, r1, ok1 := h2MatchSubPred(prems[0], alpha)
	l2, r2, ok2 := h2MatchSubPred(body, alpha)
	if !ok1 || !ok2 || !l1.isVar(pName) || !r1.isVar(qName) {
		return false
	}
	return l2.kind == h2NApp && l2.left.isVar(opName) && l2.right.isVar(pName) &&
		r2.kind == h2NApp && r2.left.isVar(opName) && r2.right.isVar(qName)
}

func h2IsApp1(n *h2Node, fn string) (*h2Node, bool) {
	if n != nil && n.kind == h2NApp && n.left.isVar(fn) {
		return n.right, true
	}
	return nil, false
}

func h2Equal(a, b *h2Node) bool {
	if a == nil || b == nil {
		return a == b
	}
	if a.kind != b.kind || a.name != b.name || a.intV != b.intV || a.op != b.op || a.isExists != b.isExists || a.letName != b.letName {
		return false
	}
	if len(a.binders) != len(b.binders) {
		return false
	}
	for i := range a.binders {
		if a.binders[i].name != b.binders[i].name || !h2Equal(a.binders[i].typ, b.binders[i].typ) {
			return false
		}
	}
	return h2Equal(a.left, b.left) && h2Equal(a.right, b.right) && h2Equal(a.sub, b.sub) && h2Equal(a.letTyp, b.letTyp) && h2Equal(a.letVal, b.letVal)
}

// 1. Knaster-Tarski least & greatest fixpoints over predicates `(α → Prop)`.
func hoq2SynthImpredicativeFixpoint(norm string) (string, bool) {
	root, ok := h2Parse(norm)
	if !ok {
		return "", false
	}
	bs, prems, body := h2FlattenForall(root)
	if len(bs) != 2 || len(prems) != 1 || body == nil || body.kind != h2NLet {
		return "", false
	}
	if bs[0].typ == nil || !bs[0].typ.isVar("Type") {
		return "", false
	}
	alpha := bs[0].name
	opName := bs[1].name
	if bs[1].typ == nil || !bs[1].typ.isPredOpType(alpha, alpha) {
		return "", false
	}
	if !h2MatchMonotone(prems[0], alpha, opName) {
		return "", false
	}
	fpName := body.letName
	if body.letTyp != nil && !body.letTyp.isPredType(alpha) {
		return "", false
	}
	def := body.letVal
	if def == nil || def.kind != h2NFun || len(def.binders) != 1 {
		return "", false
	}
	xVar := def.binders[0].name
	conjs := h2SplitConj(body.sub)
	if len(conjs) != 2 {
		return "", false
	}

	// Detect LFP: fun x => ∀ P, (∀ y, F P y → P y) → P x
	if def.sub != nil && def.sub.kind == h2NQuant && !def.sub.isExists && len(def.sub.binders) == 1 {
		pVar := def.sub.binders[0].name
		if def.sub.binders[0].typ != nil && !def.sub.binders[0].typ.isPredType(alpha) {
			return "", false
		}
		if def.sub.sub != nil && def.sub.sub.kind == h2NBin && def.sub.sub.op == h2Arrow {
			lh, rh, okS := h2MatchSubPred(def.sub.sub.left, alpha)
			pApp, okP := h2IsApp1(def.sub.sub.right, pVar)
			if okS && okP && pApp.isVar(xVar) && rh.isVar(pVar) {
				fP, okFP := h2IsApp1(lh, opName)
				if okFP && fP.isVar(pVar) {
					// Check conjuncts: fixpoint (∀ x, F lfp x ↔ lfp x) & leastness (∀ Q, (∀ y, F Q y ↔ Q y) → ∀ x, lfp x → Q x)
					checkFix := func(c *h2Node) (swapped bool, ok bool) {
						l, r, okI := h2MatchIffPred(c, alpha)
						if !okI {
							return false, false
						}
						fl, okFL := h2IsApp1(l, opName)
						fr, okFR := h2IsApp1(r, opName)
						if okFL && fl.isVar(fpName) && r.isVar(fpName) {
							return false, true
						}
						if okFR && fr.isVar(fpName) && l.isVar(fpName) {
							return true, true
						}
						return false, false
					}
					checkLeast := func(c *h2Node) (strictPre bool, ok bool) {
						qbs, qps, qb := h2FlattenForall(c)
						if len(qbs) == 2 && len(qps) == 2 {
							qVar, xVar2 := qbs[0].name, qbs[1].name
							if qbs[0].typ != nil && !qbs[0].typ.isPredType(alpha) {
								return false, false
							}
							if qps[1].kind != h2NApp || !qps[1].left.isVar(fpName) || !qps[1].right.isVar(xVar2) ||
								qb.kind != h2NApp || !qb.left.isVar(qVar) || !qb.right.isVar(xVar2) {
								return false, false
							}
							if il, ir, okI := h2MatchIffPred(qps[0], alpha); okI {
								fl, okFL := h2IsApp1(il, opName)
								fr, okFR := h2IsApp1(ir, opName)
								if (okFL && fl.isVar(qVar) && ir.isVar(qVar)) || (okFR && fr.isVar(qVar) && il.isVar(qVar)) {
									return false, true
								}
							}
							if al, ar, okA := h2MatchSubPred(qps[0], alpha); okA {
								fa, okFA := h2IsApp1(al, opName)
								if okFA && fa.isVar(qVar) && ar.isVar(qVar) {
									return true, true
								}
							}
							return false, false
						}
						if len(qbs) != 1 || len(qps) != 1 {
							return false, false
						}
						qVar := qbs[0].name
						if qbs[0].typ != nil && !qbs[0].typ.isPredType(alpha) {
							return false, false
						}
						sl, sr, okSub := h2MatchSubPred(qb, alpha)
						if !okSub || !sl.isVar(fpName) || !sr.isVar(qVar) {
							return false, false
						}
						if il, ir, okI := h2MatchIffPred(qps[0], alpha); okI {
							fl, okFL := h2IsApp1(il, opName)
							fr, okFR := h2IsApp1(ir, opName)
							if (okFL && fl.isVar(qVar) && ir.isVar(qVar)) || (okFR && fr.isVar(qVar) && il.isVar(qVar)) {
								return false, true
							}
						}
						if al, ar, okA := h2MatchSubPred(qps[0], alpha); okA {
							fa, okFA := h2IsApp1(al, opName)
							if okFA && fa.isVar(qVar) && ar.isVar(qVar) {
								return true, true
							}
						}
						return false, false
					}
					buildLFP := func(fixFirst, fixSwapped, strictPre bool) string {
						fixTac := "⟨_ho_post _ho_x, _ho_pre _ho_x⟩"
						if fixSwapped {
							fixTac = "⟨_ho_pre _ho_x, _ho_post _ho_x⟩"
						}
						leastTac := "fun _ho_Q _ho_hQ _ho_x _ho_hx => _ho_hx _ho_Q (fun _ho_y _ho_hy => (_ho_hQ _ho_y).mp _ho_hy)"
						if strictPre {
							leastTac = "fun _ho_Q _ho_hQ _ho_x _ho_hx => _ho_hx _ho_Q _ho_hQ"
						}
						c1, c2 := fmt.Sprintf("fun _ho_x => %s", fixTac), leastTac
						if !fixFirst {
							c1, c2 = c2, c1
						}
						return strings.Join([]string{
							"intro _ho_A _ho_F _ho_hmono _ho_lfp",
							"have _ho_post : ∀ _ho_x, _ho_F _ho_lfp _ho_x → _ho_lfp _ho_x := fun _ho_x _ho_hFx _ho_P _ho_hP => _ho_hP _ho_x (_ho_hmono _ho_lfp _ho_P (fun _ho_y _ho_hy => _ho_hy _ho_P _ho_hP) _ho_x _ho_hFx)",
							"have _ho_pre : ∀ _ho_x, _ho_lfp _ho_x → _ho_F _ho_lfp _ho_x := fun _ho_x _ho_hx => _ho_hx (_ho_F _ho_lfp) (fun _ho_y _ho_hy => _ho_hmono (_ho_F _ho_lfp) _ho_lfp _ho_post _ho_y _ho_hy)",
							fmt.Sprintf("exact ⟨%s, %s⟩", c1, c2),
						}, "\n")
					}
					if sw, okF := checkFix(conjs[0]); okF {
						if sp, okL := checkLeast(conjs[1]); okL {
							return buildLFP(true, sw, sp), true
						}
					}
					if sw, okF := checkFix(conjs[1]); okF {
						if sp, okL := checkLeast(conjs[0]); okL {
							return buildLFP(false, sw, sp), true
						}
					}
				}
			}
		}
	}

	// Detect GFP: fun x => ∃ P, (∀ y, P y → F P y) ∧ P x
	if def.sub != nil && def.sub.kind == h2NQuant && def.sub.isExists && len(def.sub.binders) == 1 {
		pVar := def.sub.binders[0].name
		if def.sub.binders[0].typ != nil && !def.sub.binders[0].typ.isPredType(alpha) {
			return "", false
		}
		if def.sub.sub != nil && def.sub.sub.kind == h2NBin && def.sub.sub.op == h2And {
			subOK := func(a, b *h2Node) bool {
				lh, rh, okS := h2MatchSubPred(a, alpha)
				pApp, okP := h2IsApp1(b, pVar)
				if !okS || !okP || !pApp.isVar(xVar) || !lh.isVar(pVar) {
					return false
				}
				fP, okFP := h2IsApp1(rh, opName)
				return okFP && fP.isVar(pVar)
			}
			if subOK(def.sub.sub.left, def.sub.sub.right) || subOK(def.sub.sub.right, def.sub.sub.left) {
				checkFix := func(c *h2Node) (swapped bool, ok bool) {
					l, r, okI := h2MatchIffPred(c, alpha)
					if !okI {
						return false, false
					}
					fr, okFR := h2IsApp1(r, opName)
					fl, okFL := h2IsApp1(l, opName)
					if l.isVar(fpName) && okFR && fr.isVar(fpName) {
						return false, true
					}
					if r.isVar(fpName) && okFL && fl.isVar(fpName) {
						return true, true
					}
					return false, false
				}
				checkCoind := func(c *h2Node) bool {
					qbs, qps, qb := h2FlattenForall(c)
					if len(qbs) == 2 && len(qps) == 2 {
						qVar, xVar2 := qbs[0].name, qbs[1].name
						if qbs[0].typ != nil && !qbs[0].typ.isPredType(alpha) {
							return false
						}
						if qps[1].kind != h2NApp || !qps[1].left.isVar(qVar) || !qps[1].right.isVar(xVar2) ||
							qb.kind != h2NApp || !qb.left.isVar(fpName) || !qb.right.isVar(xVar2) {
							return false
						}
						pl, pr, okP := h2MatchSubPred(qps[0], alpha)
						if !okP || !pl.isVar(qVar) {
							return false
						}
						fq, okFQ := h2IsApp1(pr, opName)
						return okFQ && fq.isVar(qVar)
					}
					if len(qbs) != 1 || len(qps) != 1 {
						return false
					}
					qVar := qbs[0].name
					if qbs[0].typ != nil && !qbs[0].typ.isPredType(alpha) {
						return false
					}
					sl, sr, okSub := h2MatchSubPred(qb, alpha)
					if !okSub || !sl.isVar(qVar) || !sr.isVar(fpName) {
						return false
					}
					pl, pr, okP := h2MatchSubPred(qps[0], alpha)
					if !okP || !pl.isVar(qVar) {
						return false
					}
					fq, okFQ := h2IsApp1(pr, opName)
					return okFQ && fq.isVar(qVar)
				}
				buildGFP := func(fixFirst, fixSwapped bool) string {
					fixTac := "⟨_ho_post _ho_x, _ho_pre _ho_x⟩"
					if fixSwapped {
						fixTac = "⟨_ho_pre _ho_x, _ho_post _ho_x⟩"
					}
					coindTac := "fun _ho_Q _ho_hQ _ho_x _ho_hx => ⟨_ho_Q, _ho_hQ, _ho_hx⟩"
					c1, c2 := fmt.Sprintf("fun _ho_x => %s", fixTac), coindTac
					if !fixFirst {
						c1, c2 = c2, c1
					}
					return strings.Join([]string{
						"intro _ho_A _ho_F _ho_hmono _ho_gfp",
						"have _ho_post : ∀ _ho_x, _ho_gfp _ho_x → _ho_F _ho_gfp _ho_x := fun _ho_x ⟨_ho_P, _ho_hP, _ho_hPx⟩ => _ho_hmono _ho_P _ho_gfp (fun _ho_y _ho_hy => ⟨_ho_P, _ho_hP, _ho_hy⟩) _ho_x (_ho_hP _ho_x _ho_hPx)",
						"have _ho_pre : ∀ _ho_x, _ho_F _ho_gfp _ho_x → _ho_gfp _ho_x := fun _ho_x _ho_hFx => ⟨_ho_F _ho_gfp, fun _ho_y _ho_hy => _ho_hmono _ho_gfp (_ho_F _ho_gfp) _ho_post _ho_y _ho_hy, _ho_hFx⟩",
						fmt.Sprintf("exact ⟨%s, %s⟩", c1, c2),
					}, "\n")
				}
				if sw, okF := checkFix(conjs[0]); okF && checkCoind(conjs[1]) {
					return buildGFP(true, sw), true
				}
				if sw, okF := checkFix(conjs[1]); okF && checkCoind(conjs[0]) {
					return buildGFP(false, sw), true
				}
			}
		}
	}
	return "", false
}

// 2. Tarski closure operator equals intersection of closed supersets.
func hoq2SynthTarskiClosureEnvelope(norm string) (string, bool) {
	root, ok := h2Parse(norm)
	if !ok {
		return "", false
	}
	bs, prems, body := h2FlattenForall(root)
	if len(bs) < 4 || len(prems) != 3 || bs[0].typ == nil || !bs[0].typ.isVar("Type") {
		return "", false
	}
	alpha := bs[0].name
	clName := bs[1].name
	if bs[1].typ == nil || !bs[1].typ.isPredOpType(alpha, alpha) {
		return "", false
	}
	aName, xName := bs[2].name, bs[3].name
	if bs[2].typ == nil || !bs[2].typ.isPredType(alpha) || bs[3].typ == nil || !bs[3].typ.isVar(alpha) {
		return "", false
	}
	if len(bs) != 4 || body == nil || body.kind != h2NBin || body.op != h2Iff {
		return "", false
	}
	extIdx, monoIdx, idemIdx := -1, -1, -1
	for i, pr := range prems {
		// Extensiveness: ∀ A x, A x → cl A x
		if qbs, qps, qb := h2FlattenForall(pr); len(qbs) == 2 && len(qps) == 1 {
			an, xn := qbs[0].name, qbs[1].name
			pa, okA := h2IsApp1(qps[0], an)
			if okA && pa.isVar(xn) && qb != nil && qb.kind == h2NApp && qb.right.isVar(xn) {
				pcl, okCL := h2IsApp1(qb.left, clName)
				if okCL && pcl.isVar(an) {
					extIdx = i
					continue
				}
			}
		}
		if h2MatchMonotone(pr, alpha, clName) {
			monoIdx = i
			continue
		}
		// Idempotence: ∀ A x, cl (cl A) x → cl A x
		if qbs, qps, qb := h2FlattenForall(pr); len(qbs) == 2 && len(qps) == 1 {
			an, xn := qbs[0].name, qbs[1].name
			if qps[0] != nil && qps[0].kind == h2NApp && qps[0].right.isVar(xn) && qb != nil && qb.kind == h2NApp && qb.right.isVar(xn) {
				l, okL := h2IsApp1(qps[0].left, clName)
				r, okR := h2IsApp1(qb.left, clName)
				if okL && okR && r.isVar(an) {
					inner, okI := h2IsApp1(l, clName)
					if okI && inner.isVar(an) {
						idemIdx = i
						continue
					}
				}
			}
		}
	}
	if extIdx < 0 || monoIdx < 0 || idemIdx < 0 {
		return "", false
	}
	checkLHS := func(n *h2Node) bool {
		return n != nil && n.kind == h2NApp && n.right.isVar(xName) &&
			n.left.kind == h2NApp && n.left.left.isVar(clName) && n.left.right.isVar(aName)
	}
	checkRHS := func(n *h2Node) (closedFirst bool, ok bool) {
		qbs, qps, qb := h2FlattenForall(n)
		if len(qbs) != 1 || len(qps) != 2 {
			return false, false
		}
		kVar := qbs[0].name
		kp, okKP := h2IsApp1(qb, kVar)
		if !okKP || !kp.isVar(xName) {
			return false, false
		}
		isClosed := func(p *h2Node) bool {
			l, r, okS := h2MatchSubPred(p, alpha)
			if !okS || !r.isVar(kVar) {
				return false
			}
			clK, okC := h2IsApp1(l, clName)
			return okC && clK.isVar(kVar)
		}
		isSup := func(p *h2Node) bool {
			l, r, okS := h2MatchSubPred(p, alpha)
			return okS && l.isVar(aName) && r.isVar(kVar)
		}
		if isClosed(qps[0]) && isSup(qps[1]) {
			return true, true
		}
		if isSup(qps[0]) && isClosed(qps[1]) {
			return false, true
		}
		return false, false
	}
	pNames := make([]string, 3)
	pNames[extIdx] = "_ho_hext"
	pNames[monoIdx] = "_ho_hmono"
	pNames[idemIdx] = "_ho_hidem"
	build := func(swapped, closedFirst bool) string {
		fwd := "fun _ho_hcl _ho_K _ho_hclosed _ho_hAK => _ho_hclosed _ho_x (_ho_hmono _ho_A _ho_K _ho_hAK _ho_x _ho_hcl)"
		bwd := "fun _ho_hall => _ho_hall (_ho_cl _ho_A) (fun _ho_z _ho_hz => _ho_hidem _ho_A _ho_z _ho_hz) (fun _ho_z _ho_hz => _ho_hext _ho_A _ho_z _ho_hz)"
		if !closedFirst {
			fwd = "fun _ho_hcl _ho_K _ho_hAK _ho_hclosed => _ho_hclosed _ho_x (_ho_hmono _ho_A _ho_K _ho_hAK _ho_x _ho_hcl)"
			bwd = "fun _ho_hall => _ho_hall (_ho_cl _ho_A) (fun _ho_z _ho_hz => _ho_hext _ho_A _ho_z _ho_hz) (fun _ho_z _ho_hz => _ho_hidem _ho_A _ho_z _ho_hz)"
		}
		pair := fmt.Sprintf("exact ⟨%s, %s⟩", fwd, bwd)
		if swapped {
			pair = fmt.Sprintf("exact ⟨%s, %s⟩", bwd, fwd)
		}
		return fmt.Sprintf("intro _ho_ty _ho_cl %s %s %s _ho_A _ho_x\n%s", pNames[0], pNames[1], pNames[2], pair)
	}
	if checkLHS(body.left) {
		if cf, okR := checkRHS(body.right); okR {
			return build(false, cf), true
		}
	}
	if checkLHS(body.right) {
		if cf, okR := checkRHS(body.left); okR {
			return build(true, cf), true
		}
	}
	return "", false
}

// 3. Galois connection over predicate lattices induces closure operator L ∘ R / R ∘ L laws.
func hoq2SynthPredGaloisClosure(norm string) (string, bool) {
	root, ok := h2Parse(norm)
	if !ok {
		return "", false
	}
	bs, prems, body := h2FlattenForall(root)
	if len(bs) != 5 || len(prems) != 1 {
		return "", false
	}
	if bs[0].typ == nil || !bs[0].typ.isVar("Type") || bs[1].typ == nil || !bs[1].typ.isVar("Type") {
		return "", false
	}
	alpha, beta := bs[0].name, bs[1].name
	lName, rName, aName := bs[2].name, bs[3].name, bs[4].name
	if bs[2].typ == nil || !bs[2].typ.isPredOpType(alpha, beta) ||
		bs[3].typ == nil || !bs[3].typ.isPredOpType(beta, alpha) ||
		bs[4].typ == nil || !bs[4].typ.isPredType(alpha) {
		return "", false
	}
	// Check adjunction premise: ∀ A B, (∀ y, L A y → B y) ↔ (∀ x, A x → R B x)
	qbs, qps, qb := h2FlattenForall(prems[0])
	if len(qbs) != 2 || len(qps) != 0 || qb == nil || qb.kind != h2NBin || qb.op != h2Iff {
		return "", false
	}
	pa, pb := qbs[0].name, qbs[1].name
	checkAdj := func(left, right *h2Node) bool {
		ll, lr, ok1 := h2MatchSubPred(left, beta)
		rl, rr, ok2 := h2MatchSubPred(right, alpha)
		if !ok1 || !ok2 {
			return false
		}
		la, okLA := h2IsApp1(ll, lName)
		rb, okRB := h2IsApp1(rr, rName)
		return okLA && okRB && la.isVar(pa) && lr.isVar(pb) && rl.isVar(pa) && rb.isVar(pb)
	}
	adjSwapped := false
	if checkAdj(qb.left, qb.right) {
		adjSwapped = false
	} else if checkAdj(qb.right, qb.left) {
		adjSwapped = true
	} else {
		return "", false
	}

	isRL := func(n *h2Node, inner *h2Node) bool {
		rArg, okR := h2IsApp1(n, rName)
		if !okR {
			return false
		}
		lArg, okL := h2IsApp1(rArg, lName)
		return okL && h2Equal(lArg, inner)
	}
	isLR := func(n *h2Node, inner *h2Node) bool {
		lArg, okL := h2IsApp1(n, lName)
		if !okL {
			return false
		}
		rArg, okR := h2IsApp1(lArg, rName)
		return okR && h2Equal(rArg, inner)
	}
	aVar := &h2Node{kind: h2NVar, name: aName}
	laNode := &h2Node{kind: h2NApp, left: &h2Node{kind: h2NVar, name: lName}, right: aVar}

	var conjProofs []string
	for _, c := range h2SplitConj(body) {
		if l, r, okS := h2MatchSubPred(c, alpha); okS && l.isVar(aName) && isRL(r, aVar) {
			conjProofs = append(conjProofs, "fun _ho_x _ho_hx => _ho_unit _ho_A _ho_x _ho_hx")
			continue
		}
		if l, r, okI := h2MatchIffPred(c, alpha); okI {
			if isRL(l, &h2Node{kind: h2NApp, left: &h2Node{kind: h2NVar, name: rName}, right: laNode}) && isRL(r, aVar) {
				conjProofs = append(conjProofs, "fun _ho_x => ⟨fun _ho_hx => _ho_monoR _ _ (fun _ho_y _ho_hy => _ho_counit (_ho_L _ho_A) _ho_y _ho_hy) _ho_x _ho_hx, fun _ho_hx => _ho_unit (_ho_R (_ho_L _ho_A)) _ho_x _ho_hx⟩")
				continue
			}
			if isRL(r, &h2Node{kind: h2NApp, left: &h2Node{kind: h2NVar, name: rName}, right: laNode}) && isRL(l, aVar) {
				conjProofs = append(conjProofs, "fun _ho_x => ⟨fun _ho_hx => _ho_unit (_ho_R (_ho_L _ho_A)) _ho_x _ho_hx, fun _ho_hx => _ho_monoR _ _ (fun _ho_y _ho_hy => _ho_counit (_ho_L _ho_A) _ho_y _ho_hy) _ho_x _ho_hx⟩")
				continue
			}
		}
		if l, r, okI := h2MatchIffPred(c, beta); okI {
			if isLR(l, laNode) && h2Equal(r, laNode) {
				conjProofs = append(conjProofs, "fun _ho_y => ⟨fun _ho_hy => _ho_counit (_ho_L _ho_A) _ho_y _ho_hy, fun _ho_hy => _ho_monoL _ _ (fun _ho_x _ho_hx => _ho_unit _ho_A _ho_x _ho_hx) _ho_y _ho_hy⟩")
				continue
			}
			if isLR(r, laNode) && h2Equal(l, laNode) {
				conjProofs = append(conjProofs, "fun _ho_y => ⟨fun _ho_hy => _ho_monoL _ _ (fun _ho_x _ho_hx => _ho_unit _ho_A _ho_x _ho_hx) _ho_y _ho_hy, fun _ho_hy => _ho_counit (_ho_L _ho_A) _ho_y _ho_hy⟩")
				continue
			}
		}
		return "", false
	}
	if len(conjProofs) == 0 {
		return "", false
	}
	mp, mpr := "mp", "mpr"
	if adjSwapped {
		mp, mpr = "mpr", "mp"
	}
	lines := []string{
		"intro _ho_a _ho_b _ho_L _ho_R _ho_hadj _ho_A",
		fmt.Sprintf("have _ho_unit : ∀ _ho_X _ho_x, _ho_X _ho_x → _ho_R (_ho_L _ho_X) _ho_x := fun _ho_X => (_ho_hadj _ho_X (_ho_L _ho_X)).%s (fun _ _ho_h => _ho_h)", mp),
		fmt.Sprintf("have _ho_counit : ∀ _ho_Y _ho_y, _ho_L (_ho_R _ho_Y) _ho_y → _ho_Y _ho_y := fun _ho_Y => (_ho_hadj (_ho_R _ho_Y) _ho_Y).%s (fun _ _ho_h => _ho_h)", mpr),
		fmt.Sprintf("have _ho_monoL : ∀ _ho_X1 _ho_X2, (∀ _ho_x, _ho_X1 _ho_x → _ho_X2 _ho_x) → ∀ _ho_y, _ho_L _ho_X1 _ho_y → _ho_L _ho_X2 _ho_y := fun _ho_X1 _ho_X2 _ho_h => (_ho_hadj _ho_X1 (_ho_L _ho_X2)).%s (fun _ho_x _ho_hx => _ho_unit _ho_X2 _ho_x (_ho_h _ho_x _ho_hx))", mpr),
		fmt.Sprintf("have _ho_monoR : ∀ _ho_Y1 _ho_Y2, (∀ _ho_y, _ho_Y1 _ho_y → _ho_Y2 _ho_y) → ∀ _ho_x, _ho_R _ho_Y1 _ho_x → _ho_R _ho_Y2 _ho_x := fun _ho_Y1 _ho_Y2 _ho_h => (_ho_hadj (_ho_R _ho_Y1) _ho_Y2).%s (fun _ho_y _ho_hy => _ho_h _ho_y (_ho_counit _ho_Y1 _ho_y _ho_hy))", mp),
	}
	if len(conjProofs) == 1 {
		lines = append(lines, "exact "+conjProofs[0])
	} else {
		lines = append(lines, "exact ⟨"+strings.Join(conjProofs, ", ")+"⟩")
	}
	return strings.Join(lines, "\n"), true
}

// 4. Preimage/image characterization of injectivity and surjectivity.
func hoq2SynthPreimageImage(norm string) (string, bool) {
	root, ok := h2Parse(norm)
	if !ok {
		return "", false
	}
	bs, prems, body := h2FlattenForall(root)
	if len(bs) != 3 || len(prems) != 0 || bs[0].typ == nil || !bs[0].typ.isVar("Type") || bs[1].typ == nil || !bs[1].typ.isVar("Type") {
		return "", false
	}
	alpha, beta, fName := bs[0].name, bs[1].name, bs[2].name
	var fd, fc *h2Node
	if bs[2].typ == nil || !bs[2].typ.isArrowType(&fd, &fc) || !fd.isVar(alpha) || !fc.isVar(beta) {
		return "", false
	}
	if body == nil || body.kind != h2NLet {
		return "", false
	}
	let1 := body
	if let1.sub == nil || let1.sub.kind != h2NLet {
		return "", false
	}
	let2 := let1.sub

	isImgDef := func(val *h2Node) bool {
		if val == nil || val.kind != h2NFun || len(val.binders) != 2 || val.sub == nil || val.sub.kind != h2NQuant || !val.sub.isExists || len(val.sub.binders) != 1 {
			return false
		}
		aN, yN, xN := val.binders[0].name, val.binders[1].name, val.sub.binders[0].name
		if val.sub.sub == nil || val.sub.sub.kind != h2NBin || val.sub.sub.op != h2And {
			return false
		}
		chk := func(p, q *h2Node) bool {
			ax, okA := h2IsApp1(p, aN)
			return okA && ax.isVar(xN) && h2MatchEqAny(q, func(l, r *h2Node) bool {
				fx, okF := h2IsApp1(l, fName)
				return okF && fx.isVar(xN) && r.isVar(yN)
			})
		}
		return chk(val.sub.sub.left, val.sub.sub.right) || chk(val.sub.sub.right, val.sub.sub.left)
	}
	isPreDef := func(val *h2Node) bool {
		if val == nil || val.kind != h2NFun || len(val.binders) != 2 {
			return false
		}
		bN, xN := val.binders[0].name, val.binders[1].name
		arg, okB := h2IsApp1(val.sub, bN)
		if !okB {
			return false
		}
		fx, okF := h2IsApp1(arg, fName)
		return okF && fx.isVar(xN)
	}
	imgName, preName := "", ""
	if isImgDef(let1.letVal) && isPreDef(let2.letVal) {
		imgName, preName = let1.letName, let2.letName
	} else if isPreDef(let1.letVal) && isImgDef(let2.letVal) {
		preName, imgName = let1.letName, let2.letName
	} else {
		return "", false
	}

	isInj := func(n *h2Node) bool {
		ibs, ips, ib := h2FlattenForall(n)
		if len(ibs) != 2 || len(ips) != 1 {
			return false
		}
		x1, x2 := ibs[0].name, ibs[1].name
		eqF := h2MatchEqAny(ips[0], func(l, r *h2Node) bool {
			f1, ok1 := h2IsApp1(l, fName)
			f2, ok2 := h2IsApp1(r, fName)
			return ok1 && ok2 && f1.isVar(x1) && f2.isVar(x2)
		})
		eqX := h2MatchEqAny(ib, func(l, r *h2Node) bool {
			return l.isVar(x1) && r.isVar(x2)
		})
		return eqF && eqX
	}
	isSurj := func(n *h2Node) bool {
		sbs, sps, sb := h2FlattenForall(n)
		if len(sbs) != 1 || len(sps) != 0 || sb == nil || sb.kind != h2NQuant || !sb.isExists || len(sb.binders) != 1 {
			return false
		}
		yN, xN := sbs[0].name, sb.binders[0].name
		return h2MatchEqAny(sb.sub, func(l, r *h2Node) bool {
			fx, okF := h2IsApp1(l, fName)
			return okF && fx.isVar(xN) && r.isVar(yN)
		})
	}
	isPreImg := func(n *h2Node) bool {
		pbs, pps, pb := h2FlattenForall(n)
		if len(pbs) != 2 || len(pps) != 0 || pb == nil || pb.kind != h2NBin || pb.op != h2Iff {
			return false
		}
		aN, xN := pbs[0].name, pbs[1].name
		chk := func(l, r *h2Node) bool {
			ah, okA := h2IsApp1(r, aN)
			if !okA || !ah.isVar(xN) {
				return false
			}
			head, args := l.appHeadArgs()
			if !head.isVar(preName) || len(args) != 2 || !args[1].isVar(xN) {
				return false
			}
			ia, okI := h2IsApp1(args[0], imgName)
			return okI && ia.isVar(aN)
		}
		return chk(pb.left, pb.right) || chk(pb.right, pb.left)
	}
	isImgPre := func(n *h2Node) bool {
		pbs, pps, pb := h2FlattenForall(n)
		if len(pbs) != 2 || len(pps) != 0 || pb == nil || pb.kind != h2NBin || pb.op != h2Iff {
			return false
		}
		bN, yN := pbs[0].name, pbs[1].name
		chk := func(l, r *h2Node) bool {
			bh, okB := h2IsApp1(r, bN)
			if !okB || !bh.isVar(yN) {
				return false
			}
			head, args := l.appHeadArgs()
			if !head.isVar(imgName) || len(args) != 2 || !args[1].isVar(yN) {
				return false
			}
			pb1, okP := h2IsApp1(args[0], preName)
			return okP && pb1.isVar(bN)
		}
		return chk(pb.left, pb.right) || chk(pb.right, pb.left)
	}

	var conjProofs []string
	injTac := "⟨fun _ho_hinj _ho_A _ho_x => ⟨fun ⟨_ho_x', _ho_hA, _ho_heq⟩ => by have := _ho_hinj _ho_x' _ho_x _ho_heq; subst this; exact _ho_hA, fun _ho_hA => ⟨_ho_x, _ho_hA, rfl⟩⟩, fun _ho_h _ho_x1 _ho_x2 _ho_heq => ((_ho_h (fun _ho_t => _ho_t = _ho_x1) _ho_x2).mp ⟨_ho_x1, rfl, _ho_heq⟩).symm⟩"
	injTacRev := "⟨fun _ho_h _ho_x1 _ho_x2 _ho_heq => ((_ho_h (fun _ho_t => _ho_t = _ho_x1) _ho_x2).mp ⟨_ho_x1, rfl, _ho_heq⟩).symm, fun _ho_hinj _ho_A _ho_x => ⟨fun ⟨_ho_x', _ho_hA, _ho_heq⟩ => by have := _ho_hinj _ho_x' _ho_x _ho_heq; subst this; exact _ho_hA, fun _ho_hA => ⟨_ho_x, _ho_hA, rfl⟩⟩⟩"
	surjTac := "⟨fun _ho_hsurj _ho_B _ho_y => ⟨fun ⟨_ho_x, _ho_hB, _ho_heq⟩ => _ho_heq ▸ _ho_hB, fun _ho_hB => let ⟨_ho_x, _ho_hx⟩ := _ho_hsurj _ho_y; ⟨_ho_x, by show _ho_B (_ho_f _ho_x); rw [_ho_hx]; exact _ho_hB, _ho_hx⟩⟩, fun _ho_h _ho_y => let ⟨_ho_x, _, _ho_hx⟩ := (_ho_h (fun _ => True) _ho_y).mpr trivial; ⟨_ho_x, _ho_hx⟩⟩"
	surjTacRev := "⟨fun _ho_h _ho_y => let ⟨_ho_x, _, _ho_hx⟩ := (_ho_h (fun _ => True) _ho_y).mpr trivial; ⟨_ho_x, _ho_hx⟩, fun _ho_hsurj _ho_B _ho_y => ⟨fun ⟨_ho_x, _ho_hB, _ho_heq⟩ => _ho_heq ▸ _ho_hB, fun _ho_hB => let ⟨_ho_x, _ho_hx⟩ := _ho_hsurj _ho_y; ⟨_ho_x, by show _ho_B (_ho_f _ho_x); rw [_ho_hx]; exact _ho_hB, _ho_hx⟩⟩⟩"
	for _, c := range h2SplitConj(let2.sub) {
		if c == nil || c.kind != h2NBin || c.op != h2Iff {
			return "", false
		}
		switch {
		case isInj(c.left) && isPreImg(c.right):
			conjProofs = append(conjProofs, injTac)
		case isPreImg(c.left) && isInj(c.right):
			conjProofs = append(conjProofs, injTacRev)
		case isSurj(c.left) && isImgPre(c.right):
			conjProofs = append(conjProofs, surjTac)
		case isImgPre(c.left) && isSurj(c.right):
			conjProofs = append(conjProofs, surjTacRev)
		default:
			return "", false
		}
	}
	if len(conjProofs) == 0 {
		return "", false
	}
	header := "intro _ho_a _ho_b _ho_f _ho_img _ho_pre"
	if len(conjProofs) == 1 {
		return header + "\nexact " + conjProofs[0], true
	}
	return header + "\nexact ⟨" + strings.Join(conjProofs, ", ") + "⟩", true
}

// 5. Impredicative transitive closure extensiveness, transitivity, and idempotence.
func hoq2SynthImpredicativeTC(norm string) (string, bool) {
	root, ok := h2Parse(norm)
	if !ok {
		return "", false
	}
	bs, prems, body := h2FlattenForall(root)
	if len(bs) != 2 || len(prems) != 0 || bs[0].typ == nil || !bs[0].typ.isVar("Type") {
		return "", false
	}
	alpha, rName := bs[0].name, bs[1].name
	if bs[1].typ == nil || !bs[1].typ.isRelType(alpha) || body == nil || body.kind != h2NLet {
		return "", false
	}
	tcName := body.letName
	def := body.letVal
	if def == nil || def.kind != h2NFun || len(def.binders) != 3 {
		return "", false
	}
	sN, xN, yN := def.binders[0].name, def.binders[1].name, def.binders[2].name
	qbs, qps, qb := h2FlattenForall(def.sub)
	if len(qbs) != 1 || len(qps) != 2 {
		return "", false
	}
	tN := qbs[0].name
	headB, argsB := qb.appHeadArgs()
	if !headB.isVar(tN) || len(argsB) != 2 || !argsB[0].isVar(xN) || !argsB[1].isVar(yN) {
		return "", false
	}
	isExtAx := func(p *h2Node) bool {
		ebs, eps, eb := h2FlattenForall(p)
		if len(ebs) != 2 || len(eps) != 1 {
			return false
		}
		aN, bN := ebs[0].name, ebs[1].name
		h1, a1 := eps[0].appHeadArgs()
		h2, a2 := eb.appHeadArgs()
		return h1.isVar(sN) && len(a1) == 2 && a1[0].isVar(aN) && a1[1].isVar(bN) &&
			h2.isVar(tN) && len(a2) == 2 && a2[0].isVar(aN) && a2[1].isVar(bN)
	}
	isTransAx := func(p *h2Node) bool {
		tbs, tps, tb := h2FlattenForall(p)
		if len(tbs) != 3 || len(tps) != 2 {
			return false
		}
		aN, bN, cN := tbs[0].name, tbs[1].name, tbs[2].name
		h1, a1 := tps[0].appHeadArgs()
		h2, a2 := tps[1].appHeadArgs()
		h3, a3 := tb.appHeadArgs()
		return h1.isVar(tN) && len(a1) == 2 && a1[0].isVar(aN) && a1[1].isVar(bN) &&
			h2.isVar(tN) && len(a2) == 2 && a2[0].isVar(bN) && a2[1].isVar(cN) &&
			h3.isVar(tN) && len(a3) == 2 && a3[0].isVar(aN) && a3[1].isVar(cN)
	}
	extFirst := true
	if isExtAx(qps[0]) && isTransAx(qps[1]) {
		extFirst = true
	} else if isTransAx(qps[0]) && isExtAx(qps[1]) {
		extFirst = false
	} else {
		return "", false
	}

	isTCApp := func(n *h2Node, rel *h2Node, u, v string) bool {
		h, as := n.appHeadArgs()
		return h.isVar(tcName) && len(as) == 3 && h2Equal(as[0], rel) && as[1].isVar(u) && as[2].isVar(v)
	}
	rNode := &h2Node{kind: h2NVar, name: rName}
	tcRNode := &h2Node{kind: h2NApp, left: &h2Node{kind: h2NVar, name: tcName}, right: rNode}

	extTac := "fun _ho_x _ho_y _ho_h _ho_T _ho_hE _ho_hTr => _ho_hE _ho_x _ho_y _ho_h"
	transTac := "fun _ho_x _ho_y _ho_z _ho_h1 _ho_h2 _ho_T _ho_hE _ho_hTr => _ho_hTr _ho_x _ho_y _ho_z (_ho_h1 _ho_T _ho_hE _ho_hTr) (_ho_h2 _ho_T _ho_hE _ho_hTr)"
	idemTac := "fun _ho_x _ho_y => ⟨fun _ho_h _ho_T _ho_hE _ho_hTr => _ho_h _ho_T (fun _ho_a _ho_b _ho_hab => _ho_hab _ho_T _ho_hE _ho_hTr) _ho_hTr, fun _ho_h _ho_T _ho_hE _ho_hTr => _ho_hE _ho_x _ho_y _ho_h⟩"
	idemTacRev := "fun _ho_x _ho_y => ⟨fun _ho_h _ho_T _ho_hE _ho_hTr => _ho_hE _ho_x _ho_y _ho_h, fun _ho_h _ho_T _ho_hE _ho_hTr => _ho_h _ho_T (fun _ho_a _ho_b _ho_hab => _ho_hab _ho_T _ho_hE _ho_hTr) _ho_hTr⟩"
	if !extFirst {
		extTac = "fun _ho_x _ho_y _ho_h _ho_T _ho_hTr _ho_hE => _ho_hE _ho_x _ho_y _ho_h"
		transTac = "fun _ho_x _ho_y _ho_z _ho_h1 _ho_h2 _ho_T _ho_hTr _ho_hE => _ho_hTr _ho_x _ho_y _ho_z (_ho_h1 _ho_T _ho_hTr _ho_hE) (_ho_h2 _ho_T _ho_hTr _ho_hE)"
		idemTac = "fun _ho_x _ho_y => ⟨fun _ho_h _ho_T _ho_hTr _ho_hE => _ho_h _ho_T _ho_hTr (fun _ho_a _ho_b _ho_hab => _ho_hab _ho_T _ho_hTr _ho_hE), fun _ho_h _ho_T _ho_hTr _ho_hE => _ho_hE _ho_x _ho_y _ho_h⟩"
		idemTacRev = "fun _ho_x _ho_y => ⟨fun _ho_h _ho_T _ho_hTr _ho_hE => _ho_hE _ho_x _ho_y _ho_h, fun _ho_h _ho_T _ho_hTr _ho_hE => _ho_h _ho_T _ho_hTr (fun _ho_a _ho_b _ho_hab => _ho_hab _ho_T _ho_hTr _ho_hE)⟩"
	}

	var conjProofs []string
	for _, c := range h2SplitConj(body.sub) {
		cbs, cps, cb := h2FlattenForall(c)
		if len(cbs) == 2 && len(cps) == 1 {
			x, y := cbs[0].name, cbs[1].name
			hr, ar := cps[0].appHeadArgs()
			if hr.isVar(rName) && len(ar) == 2 && ar[0].isVar(x) && ar[1].isVar(y) && isTCApp(cb, rNode, x, y) {
				conjProofs = append(conjProofs, "_ho_ext")
				continue
			}
		}
		if len(cbs) == 3 && len(cps) == 2 {
			x, y, z := cbs[0].name, cbs[1].name, cbs[2].name
			if isTCApp(cps[0], rNode, x, y) && isTCApp(cps[1], rNode, y, z) && isTCApp(cb, rNode, x, z) {
				conjProofs = append(conjProofs, "_ho_trans")
				continue
			}
		}
		if len(cbs) == 2 && len(cps) == 0 && cb != nil && cb.kind == h2NBin && cb.op == h2Iff {
			x, y := cbs[0].name, cbs[1].name
			if isTCApp(cb.left, tcRNode, x, y) && isTCApp(cb.right, rNode, x, y) {
				conjProofs = append(conjProofs, idemTac)
				continue
			}
			if isTCApp(cb.right, tcRNode, x, y) && isTCApp(cb.left, rNode, x, y) {
				conjProofs = append(conjProofs, idemTacRev)
				continue
			}
		}
		return "", false
	}
	if len(conjProofs) == 0 {
		return "", false
	}
	lines := []string{
		"intro _ho_A _ho_R _ho_tc",
		"have _ho_ext : ∀ _ho_x _ho_y, _ho_R _ho_x _ho_y → _ho_tc _ho_R _ho_x _ho_y := " + extTac,
		"have _ho_trans : ∀ _ho_x _ho_y _ho_z, _ho_tc _ho_R _ho_x _ho_y → _ho_tc _ho_R _ho_y _ho_z → _ho_tc _ho_R _ho_x _ho_z := " + transTac,
	}
	if len(conjProofs) == 1 {
		lines = append(lines, "exact "+conjProofs[0])
	} else {
		lines = append(lines, "exact ⟨"+strings.Join(conjProofs, ", ")+"⟩")
	}
	return strings.Join(lines, "\n"), true
}

// 6. Lawvere fixed-point theorem for surjective parametrization Φ : α → α → β.
func hoq2SynthLawvereFixpoint(norm string) (string, bool) {
	root, ok := h2Parse(norm)
	if !ok {
		return "", false
	}
	bs, prems, body := h2FlattenForall(root)
	if len(bs) != 4 || len(prems) != 1 || bs[0].typ == nil || !bs[0].typ.isVar("Type") || bs[1].typ == nil || !bs[1].typ.isVar("Type") {
		return "", false
	}
	alpha, beta, phiName, sigName := bs[0].name, bs[1].name, bs[2].name, bs[3].name
	var d1, c1, d2, c2, sd, sc *h2Node
	if !bs[2].typ.isArrowType(&d1, &c1) || !d1.isVar(alpha) || !c1.isArrowType(&d2, &c2) || !d2.isVar(alpha) || !c2.isVar(beta) {
		return "", false
	}
	if !bs[3].typ.isArrowType(&sd, &sc) || !sd.isVar(beta) || !sc.isVar(beta) {
		return "", false
	}
	// Premise: ∀ g : α → β, ∃ a : α, ∀ x : α, Φ a x = g x
	pbs, pps, pb := h2FlattenForall(prems[0])
	if len(pbs) != 1 || len(pps) != 0 || pb == nil || pb.kind != h2NQuant || !pb.isExists || len(pb.binders) != 1 {
		return "", false
	}
	gName, aName := pbs[0].name, pb.binders[0].name
	var gd, gc *h2Node
	if pbs[0].typ != nil && (!pbs[0].typ.isArrowType(&gd, &gc) || !gd.isVar(alpha) || !gc.isVar(beta)) {
		return "", false
	}
	xbs, xps, xb := h2FlattenForall(pb.sub)
	if len(xbs) != 1 || len(xps) != 0 {
		return "", false
	}
	xName := xbs[0].name
	if !h2MatchEqAny(xb, func(l, r *h2Node) bool {
		lh, la := l.appHeadArgs()
		rh, ra := r.appHeadArgs()
		return lh.isVar(phiName) && len(la) == 2 && la[0].isVar(aName) && la[1].isVar(xName) &&
			rh.isVar(gName) && len(ra) == 1 && ra[0].isVar(xName)
	}) {
		return "", false
	}
	if body == nil || body.kind != h2NQuant || !body.isExists || len(body.binders) != 1 {
		return "", false
	}
	bName := body.binders[0].name
	if body.binders[0].typ != nil && !body.binders[0].typ.isVar(beta) {
		return "", false
	}
	if !h2MatchEqAny(body.sub, func(l, r *h2Node) bool {
		sl, okS := h2IsApp1(l, sigName)
		return okS && sl.isVar(bName) && r.isVar(bName)
	}) {
		return "", false
	}
	return strings.Join([]string{
		"intro _ho_a _ho_b _ho_phi _ho_sig _ho_hsurj",
		"obtain ⟨_ho_x0, _ho_hx0⟩ := _ho_hsurj (fun _ho_x => _ho_sig (_ho_phi _ho_x _ho_x))",
		"exact ⟨_ho_phi _ho_x0 _ho_x0, by first | exact (_ho_hx0 _ho_x0).symm | exact _ho_hx0 _ho_x0⟩",
	}, "\n"), true
}

// 7. Cantor-Schröder-Bernstein bijection graph relation from two injections.
func hoq2SynthCSBBijection(norm string) (string, bool) {
	root, ok := h2Parse(norm)
	if !ok {
		return "", false
	}
	bs, prems, body := h2FlattenForall(root)
	if len(bs) != 4 || len(prems) != 2 || bs[0].typ == nil || !bs[0].typ.isVar("Type") || bs[1].typ == nil || !bs[1].typ.isVar("Type") {
		return "", false
	}
	alpha, beta, fName, gName := bs[0].name, bs[1].name, bs[2].name, bs[3].name
	var fd, fc, gd, gc *h2Node
	if !bs[2].typ.isArrowType(&fd, &fc) || !fd.isVar(alpha) || !fc.isVar(beta) {
		return "", false
	}
	if !bs[3].typ.isArrowType(&gd, &gc) || !gd.isVar(beta) || !gc.isVar(alpha) {
		return "", false
	}
	isInj := func(p *h2Node, fn string) bool {
		ibs, ips, ib := h2FlattenForall(p)
		if len(ibs) != 2 || len(ips) != 1 {
			return false
		}
		u, v := ibs[0].name, ibs[1].name
		return h2MatchEqAny(ips[0], func(l, r *h2Node) bool {
			fl, ok1 := h2IsApp1(l, fn)
			fr, ok2 := h2IsApp1(r, fn)
			return ok1 && ok2 && fl.isVar(u) && fr.isVar(v)
		}) && h2MatchEqAny(ib, func(l, r *h2Node) bool {
			return l.isVar(u) && r.isVar(v)
		})
	}
	fFirst := true
	if isInj(prems[0], fName) && isInj(prems[1], gName) {
		fFirst = true
	} else if isInj(prems[0], gName) && isInj(prems[1], fName) {
		fFirst = false
	} else {
		return "", false
	}
	if body == nil || body.kind != h2NQuant || !body.isExists || len(body.binders) != 1 {
		return "", false
	}
	rName := body.binders[0].name
	conjs := h2SplitConj(body.sub)
	if len(conjs) != 2 {
		return "", false
	}
	isFunctional := func(c *h2Node, domVar, codVar string, relLeft bool) bool {
		qbs, qps, qb := h2FlattenForall(c)
		if len(qbs) != 1 || len(qps) != 0 || qb == nil || qb.kind != h2NQuant || !qb.isExists || len(qb.binders) != 1 {
			return false
		}
		if qb.sub == nil || qb.sub.kind != h2NBin || qb.sub.op != h2And {
			return false
		}
		xN, yN := qbs[0].name, qb.binders[0].name
		_ = domVar
		_ = codVar
		hr, ar := qb.sub.left.appHeadArgs()
		if !hr.isVar(rName) || len(ar) != 2 {
			return false
		}
		if relLeft && (!ar[0].isVar(xN) || !ar[1].isVar(yN)) {
			return false
		}
		if !relLeft && (!ar[0].isVar(yN) || !ar[1].isVar(xN)) {
			return false
		}
		ubs, ups, ub := h2FlattenForall(qb.sub.right)
		if len(ubs) != 1 || len(ups) != 1 {
			return false
		}
		y2 := ubs[0].name
		hu, au := ups[0].appHeadArgs()
		if !hu.isVar(rName) || len(au) != 2 {
			return false
		}
		if relLeft && (!au[0].isVar(xN) || !au[1].isVar(y2)) {
			return false
		}
		if !relLeft && (!au[0].isVar(y2) || !au[1].isVar(xN)) {
			return false
		}
		return h2MatchEqAny(ub, func(l, r *h2Node) bool {
			return l.isVar(y2) && r.isVar(yN)
		})
	}
	c1Left := true
	if isFunctional(conjs[0], alpha, beta, true) && isFunctional(conjs[1], beta, alpha, false) {
		c1Left = true
	} else if isFunctional(conjs[0], beta, alpha, false) && isFunctional(conjs[1], alpha, beta, true) {
		c1Left = false
	} else {
		return "", false
	}
	hinjOrder := "_ho_hf _ho_hg"
	if !fFirst {
		hinjOrder = "_ho_hg _ho_hf"
	}
	partOrder := "⟨_ho_left, _ho_right⟩"
	if !c1Left {
		partOrder = "⟨_ho_right, _ho_left⟩"
	}
	return strings.Join([]string{
		"intro _ho_A _ho_B _ho_f _ho_g " + hinjOrder,
		"let _ho_InA : _ho_A → Prop := fun _ho_x => ∀ _ho_P : _ho_A → Prop, (∀ _ho_a, (∀ _ho_b, _ho_g _ho_b ≠ _ho_a) → _ho_P _ho_a) → (∀ _ho_a, _ho_P _ho_a → _ho_P (_ho_g (_ho_f _ho_a))) → _ho_P _ho_x",
		"have _ho_inA_step : ∀ _ho_a, _ho_InA _ho_a → _ho_InA (_ho_g (_ho_f _ho_a)) := fun _ho_a _ho_ha _ho_P _ho_hb _ho_hs => _ho_hs _ho_a (_ho_ha _ho_P _ho_hb _ho_hs)",
		"have _ho_inA_cases : ∀ _ho_x, _ho_InA _ho_x → (∀ _ho_b, _ho_g _ho_b ≠ _ho_x) ∨ (∃ _ho_a, _ho_InA _ho_a ∧ _ho_g (_ho_f _ho_a) = _ho_x) := by",
		"  intro _ho_x _ho_hx",
		"  exact _ho_hx (fun _ho_z => (∀ _ho_b, _ho_g _ho_b ≠ _ho_z) ∨ (∃ _ho_a, _ho_InA _ho_a ∧ _ho_g (_ho_f _ho_a) = _ho_z)) (fun _ho_a _ho_h => Or.inl _ho_h) (fun _ho_a _ho_h => _ho_h.elim (fun _ho_h1 => Or.inr ⟨_ho_a, fun _ho_P _ho_hb _ho_hs => _ho_hb _ho_a _ho_h1, rfl⟩) (fun ⟨_ho_a0, _ho_ha0, _ho_heq⟩ => Or.inr ⟨_ho_a, _ho_heq ▸ _ho_inA_step _ho_a0 _ho_ha0, rfl⟩))",
		"have _ho_inA_g : ∀ _ho_y, _ho_InA (_ho_g _ho_y) → ∃ _ho_a, _ho_InA _ho_a ∧ _ho_f _ho_a = _ho_y := by",
		"  intro _ho_y _ho_hy",
		"  rcases _ho_inA_cases (_ho_g _ho_y) _ho_hy with _ho_hnone | ⟨_ho_a, _ho_ha, _ho_heq⟩",
		"  · exact False.elim (_ho_hnone _ho_y rfl)",
		"  · exact ⟨_ho_a, _ho_ha, _ho_hg _ _ _ho_heq⟩",
		"let _ho_R : _ho_A → _ho_B → Prop := fun _ho_x _ho_y => (_ho_InA _ho_x ∧ _ho_f _ho_x = _ho_y) ∨ (¬ _ho_InA _ho_x ∧ _ho_g _ho_y = _ho_x)",
		"have _ho_left : ∀ _ho_x, ∃ _ho_y, _ho_R _ho_x _ho_y ∧ ∀ _ho_y', _ho_R _ho_x _ho_y' → _ho_y' = _ho_y := by",
		"  intro _ho_x",
		"  by_cases _ho_hx : _ho_InA _ho_x",
		"  · refine ⟨_ho_f _ho_x, Or.inl ⟨_ho_hx, rfl⟩, fun _ho_y' _ho_h => ?_⟩",
		"    rcases _ho_h with ⟨_, _ho_heq⟩ | ⟨_ho_hn, _⟩",
		"    · exact _ho_heq.symm",
		"    · exact False.elim (_ho_hn _ho_hx)",
		"  · have _ho_hex : ∃ _ho_y, _ho_g _ho_y = _ho_x := Classical.byContradiction fun _ho_hn => _ho_hx (fun _ho_P _ho_hb _ => _ho_hb _ho_x (fun _ho_b _ho_heq => _ho_hn ⟨_ho_b, _ho_heq⟩))",
		"    obtain ⟨_ho_y, _ho_hy⟩ := _ho_hex",
		"    refine ⟨_ho_y, Or.inr ⟨_ho_hx, _ho_hy⟩, fun _ho_y' _ho_h => ?_⟩",
		"    rcases _ho_h with ⟨_ho_hin, _⟩ | ⟨_, _ho_hy'⟩",
		"    · exact False.elim (_ho_hx _ho_hin)",
		"    · exact _ho_hg _ _ (_ho_hy'.trans _ho_hy.symm)",
		"have _ho_right : ∀ _ho_y, ∃ _ho_x, _ho_R _ho_x _ho_y ∧ ∀ _ho_x', _ho_R _ho_x' _ho_y → _ho_x' = _ho_x := by",
		"  intro _ho_y",
		"  by_cases _ho_hy : _ho_InA (_ho_g _ho_y)",
		"  · obtain ⟨_ho_x, _ho_hx, _ho_hfx⟩ := _ho_inA_g _ho_y _ho_hy",
		"    refine ⟨_ho_x, Or.inl ⟨_ho_hx, _ho_hfx⟩, fun _ho_x' _ho_h => ?_⟩",
		"    rcases _ho_h with ⟨_, _ho_hfx'⟩ | ⟨_ho_hn, _ho_hgx'⟩",
		"    · exact _ho_hf _ _ (_ho_hfx'.trans _ho_hfx.symm)",
		"    · exact False.elim (_ho_hn (_ho_hgx'.symm ▸ _ho_hy))",
		"  · refine ⟨_ho_g _ho_y, Or.inr ⟨_ho_hy, rfl⟩, fun _ho_x' _ho_h => ?_⟩",
		"    rcases _ho_h with ⟨_ho_hx', _ho_hfx'⟩ | ⟨_, _ho_hgx'⟩",
		"    · exact False.elim (_ho_hy (_ho_hfx' ▸ _ho_inA_step _ho_x' _ho_hx'))",
		"    · exact _ho_hgx'.symm",
		"exact ⟨_ho_R, " + partOrder + "⟩",
	}, "\n"), true
}

// 8. Well-founded lexicographic induction & no infinite lex descent on Nat × Nat.
func h2MatchLexLt(n *h2Node, a1, b1, a2, b2 *h2Node) bool {
	if n == nil || n.kind != h2NBin || n.op != h2Or {
		return false
	}
	isFirst := func(p *h2Node) bool {
		return p != nil && p.kind == h2NBin && p.op == h2Lt && h2Equal(p.left, a1) && h2Equal(p.right, a2)
	}
	isSecond := func(p *h2Node) bool {
		if p == nil || p.kind != h2NBin || p.op != h2And {
			return false
		}
		chk := func(eq, lt *h2Node) bool {
			return h2MatchEqAny(eq, func(l, r *h2Node) bool { return h2Equal(l, a1) && h2Equal(r, a2) }) &&
				lt != nil && lt.kind == h2NBin && lt.op == h2Lt && h2Equal(lt.left, b1) && h2Equal(lt.right, b2)
		}
		return chk(p.left, p.right) || chk(p.right, p.left)
	}
	return (isFirst(n.left) && isSecond(n.right)) || (isSecond(n.left) && isFirst(n.right))
}

func hoq2SynthWFLexAndDescent(norm string) (string, bool) {
	root, ok := h2Parse(norm)
	if !ok {
		return "", false
	}
	bs, prems, body := h2FlattenForall(root)
	// Case A: lex induction on Nat × Nat (h2FlattenForall flattens trailing ∀ a b into bs[1:3])
	if (len(bs) == 1 || len(bs) == 3) && len(prems) == 1 {
		pName := bs[0].name
		var d1, c1, d2, c2 *h2Node
		if bs[0].typ != nil && bs[0].typ.isArrowType(&d1, &c1) && d1.isVar("Nat") && c1.isArrowType(&d2, &c2) && d2.isVar("Nat") && c2.isVar("Prop") {
			// Premise: ∀ a b, (∀ a' b', (a' < a ∨ (a' = a ∧ b' < b)) → P a' b') → P a b
			sbs, sps, sb := h2FlattenForall(prems[0])
			var cbs []h2Binder
			var cps []*h2Node
			var cb *h2Node
			if len(bs) == 3 {
				cbs, cb = bs[1:], body
			} else {
				cbs, cps, cb = h2FlattenForall(body)
			}
			if len(sbs) == 2 && len(sps) == 1 && len(cbs) == 2 && len(cps) == 0 {
				a, b := sbs[0].name, sbs[1].name
				ihbs, ihps, ihb := h2FlattenForall(sps[0])
				if len(ihbs) == 2 && len(ihps) == 1 {
					a2, b2 := ihbs[0].name, ihbs[1].name
					hp, ha := sb.appHeadArgs()
					hi, hia := ihb.appHeadArgs()
					hc, hca := cb.appHeadArgs()
					if hp.isVar(pName) && len(ha) == 2 && ha[0].isVar(a) && ha[1].isVar(b) &&
						hi.isVar(pName) && len(hia) == 2 && hia[0].isVar(a2) && hia[1].isVar(b2) &&
						hc.isVar(pName) && len(hca) == 2 && hca[0].isVar(cbs[0].name) && hca[1].isVar(cbs[1].name) &&
						h2MatchLexLt(ihps[0], &h2Node{kind: h2NVar, name: a2}, &h2Node{kind: h2NVar, name: b2}, &h2Node{kind: h2NVar, name: a}, &h2Node{kind: h2NVar, name: b}) {
						return strings.Join([]string{
							"intro _ho_P _ho_hstep _ho_a",
							"refine Nat.strongRecOn (motive := fun _ho_x => ∀ _ho_y, _ho_P _ho_x _ho_y) _ho_a (fun _ho_x _ho_ihx _ho_y => ?_)",
							"refine Nat.strongRecOn (motive := fun _ho_z => _ho_P _ho_x _ho_z) _ho_y (fun _ho_z _ho_ihz => ?_)",
							"exact _ho_hstep _ho_x _ho_z (fun _ho_x' _ho_z' _ho_hlt => _ho_hlt.elim (fun _ho_h1 => _ho_ihx _ho_x' _ho_h1 _ho_z') (fun ⟨_ho_heq, _ho_h2⟩ => _ho_heq ▸ _ho_ihz _ho_z' _ho_h2))",
						}, "\n"), true
					}
				}
			}
		}
		// Case B: no infinite lex descent chain ∀ f : Nat → Nat × Nat, ∃ k, ¬ lex (f (k+1)) (f k)
		if bs[0].typ != nil && bs[0].typ.isArrowType(&d1, &c1) && d1.isVar("Nat") &&
			c1.kind == h2NBin && c1.op == h2Times && c1.left.isVar("Nat") && c1.right.isVar("Nat") &&
			len(prems) == 0 {
			// Wait: len(prems) == 0 handled below!
		}
	}
	if len(bs) == 1 && len(prems) == 0 {
		fName := bs[0].name
		var d1, c1 *h2Node
		if bs[0].typ != nil && bs[0].typ.isArrowType(&d1, &c1) && d1.isVar("Nat") &&
			c1.kind == h2NBin && c1.op == h2Times && c1.left.isVar("Nat") && c1.right.isVar("Nat") &&
			body != nil && body.kind == h2NQuant && body.isExists && len(body.binders) == 1 &&
			body.sub != nil && body.sub.kind == h2NNot {
			k := body.binders[0].name
			fK1 := &h2Node{kind: h2NApp, left: &h2Node{kind: h2NVar, name: fName}, right: &h2Node{kind: h2NBin, op: h2Plus, left: &h2Node{kind: h2NVar, name: k}, right: &h2Node{kind: h2NInt, intV: 1}}}
			fK := &h2Node{kind: h2NApp, left: &h2Node{kind: h2NVar, name: fName}, right: &h2Node{kind: h2NVar, name: k}}
			p1 := func(x *h2Node) *h2Node { return &h2Node{kind: h2NProj, sub: x, intV: 1} }
			p2 := func(x *h2Node) *h2Node { return &h2Node{kind: h2NProj, sub: x, intV: 2} }
			if h2MatchLexLt(body.sub.sub, p1(fK1), p2(fK1), p1(fK), p2(fK)) {
				return strings.Join([]string{
					"intro _ho_f",
					"apply Classical.byContradiction",
					"intro _ho_hno",
					"have _ho_hdec : ∀ _ho_k, (_ho_f (_ho_k + 1)).1 < (_ho_f _ho_k).1 ∨ ((_ho_f (_ho_k + 1)).1 = (_ho_f _ho_k).1 ∧ (_ho_f (_ho_k + 1)).2 < (_ho_f _ho_k).2) := fun _ho_k => Classical.byContradiction (fun _ho_hn => _ho_hno ⟨_ho_k, _ho_hn⟩)",
					"have _ho_wf : ∀ _ho_a _ho_b, ∀ _ho_k, (_ho_f _ho_k).1 = _ho_a → (_ho_f _ho_k).2 = _ho_b → False := by",
					"  intro _ho_a",
					"  refine Nat.strongRecOn (motive := fun _ho_x => ∀ _ho_b _ho_k, (_ho_f _ho_k).1 = _ho_x → (_ho_f _ho_k).2 = _ho_b → False) _ho_a (fun _ho_x _ho_ihx _ho_b => ?_)",
					"  refine Nat.strongRecOn (motive := fun _ho_y => ∀ _ho_k, (_ho_f _ho_k).1 = _ho_x → (_ho_f _ho_k).2 = _ho_y → False) _ho_b (fun _ho_y _ho_ihy _ho_k _ho_h1 _ho_h2 => ?_)",
					"  rcases _ho_hdec _ho_k with _ho_lt1 | ⟨_ho_eq1, _ho_lt2⟩",
					"  · exact _ho_ihx (_ho_f (_ho_k + 1)).1 (by omega) (_ho_f (_ho_k + 1)).2 (_ho_k + 1) rfl rfl",
					"  · exact _ho_ihy (_ho_f (_ho_k + 1)).2 (by omega) (_ho_k + 1) (by omega) rfl",
					"exact _ho_wf (_ho_f 0).1 (_ho_f 0).2 0 rfl rfl",
				}, "\n"), true
			}
		}
	}
	return "", false
}

// 9. Well-ordering minimum principle on Nat.
func hoq2SynthWellOrderingMin(norm string) (string, bool) {
	root, ok := h2Parse(norm)
	if !ok {
		return "", false
	}
	bs, prems, body := h2FlattenForall(root)
	if len(bs) != 1 || len(prems) != 1 || bs[0].typ == nil || !bs[0].typ.isPredType("Nat") {
		return "", false
	}
	pName := bs[0].name
	if prems[0].kind != h2NQuant || !prems[0].isExists || len(prems[0].binders) != 1 {
		return "", false
	}
	nVar := prems[0].binders[0].name
	pn, okPN := h2IsApp1(prems[0].sub, pName)
	if !okPN || !pn.isVar(nVar) {
		return "", false
	}
	if body == nil || body.kind != h2NQuant || !body.isExists || len(body.binders) != 1 || body.sub == nil || body.sub.kind != h2NBin || body.sub.op != h2And {
		return "", false
	}
	mVar := body.binders[0].name
	isPM := func(x *h2Node) bool { a, ok := h2IsApp1(x, pName); return ok && a.isVar(mVar) }
	isMin := func(x *h2Node) bool {
		mbs, mps, mb := h2FlattenForall(x)
		if len(mbs) != 1 || len(mps) != 1 {
			return false
		}
		kVar := mbs[0].name
		pk, okPK := h2IsApp1(mps[0], pName)
		if !okPK || !pk.isVar(kVar) {
			return false
		}
		return (mb.kind == h2NBin && mb.op == h2Le && mb.left.isVar(mVar) && mb.right.isVar(kVar)) ||
			(mb.kind == h2NBin && mb.op == h2Ge && mb.left.isVar(kVar) && mb.right.isVar(mVar))
	}
	minSwapped := false
	if isPM(body.sub.left) && isMin(body.sub.right) {
		minSwapped = false
	} else if isPM(body.sub.right) && isMin(body.sub.left) {
		minSwapped = true
	} else {
		return "", false
	}
	res := "⟨_ho_n, _ho_hn, _ho_hmin⟩"
	if minSwapped {
		res = "⟨_ho_n, _ho_hmin, _ho_hn⟩"
	}
	return strings.Join([]string{
		"intro _ho_P ⟨_ho_n0, _ho_hn0⟩",
		"have _ho_go : ∀ _ho_n, _ho_P _ho_n → ∃ _ho_m, _ho_P _ho_m ∧ ∀ _ho_k, _ho_P _ho_k → _ho_m ≤ _ho_k := by",
		"  intro _ho_n",
		"  refine Nat.strongRecOn (motive := fun _ho_x => _ho_P _ho_x → ∃ _ho_m, _ho_P _ho_m ∧ ∀ _ho_k, _ho_P _ho_k → _ho_m ≤ _ho_k) _ho_n (fun _ho_x _ho_ih _ho_hx => ?_)",
		"  by_cases _ho_hs : ∃ _ho_k, _ho_k < _ho_x ∧ _ho_P _ho_k",
		"  · obtain ⟨_ho_k, _ho_hlt, _ho_hk⟩ := _ho_hs; exact _ho_ih _ho_k _ho_hlt _ho_hk",
		"  · exact ⟨_ho_x, _ho_hx, fun _ho_k _ho_hk => Nat.le_of_not_lt (fun _ho_hlt => _ho_hs ⟨_ho_k, _ho_hlt, _ho_hk⟩)⟩",
		"obtain ⟨_ho_n, _ho_hn, _ho_hmin⟩ := _ho_go _ho_n0 _ho_hn0",
		"exact " + res,
	}, "\n"), true
}

// 10. Monotone bounded Nat → Nat Cauchy stabilization (∀∃∀).
func hoq2SynthCauchyStabilization(norm string) (string, bool) {
	root, ok := h2Parse(norm)
	if !ok {
		return "", false
	}
	bs, prems, body := h2FlattenForall(root)
	if len(bs) != 2 || len(prems) != 2 {
		return "", false
	}
	var d1, c1 *h2Node
	if bs[0].typ == nil || !bs[0].typ.isArrowType(&d1, &c1) || !d1.isVar("Nat") || !c1.isVar("Nat") || bs[1].typ == nil || !bs[1].typ.isVar("Nat") {
		return "", false
	}
	fName, bName := bs[0].name, bs[1].name
	isMono := func(p *h2Node) bool {
		qbs, qps, qb := h2FlattenForall(p)
		if len(qbs) != 1 || len(qps) != 0 || qb == nil || qb.kind != h2NBin {
			return false
		}
		n := qbs[0].name
		fn := &h2Node{kind: h2NApp, left: &h2Node{kind: h2NVar, name: fName}, right: &h2Node{kind: h2NVar, name: n}}
		fn1 := &h2Node{kind: h2NApp, left: &h2Node{kind: h2NVar, name: fName}, right: &h2Node{kind: h2NBin, op: h2Plus, left: &h2Node{kind: h2NVar, name: n}, right: &h2Node{kind: h2NInt, intV: 1}}}
		return (qb.op == h2Le && h2Equal(qb.left, fn) && h2Equal(qb.right, fn1)) ||
			(qb.op == h2Ge && h2Equal(qb.left, fn1) && h2Equal(qb.right, fn))
	}
	isBound := func(p *h2Node) bool {
		qbs, qps, qb := h2FlattenForall(p)
		if len(qbs) != 1 || len(qps) != 0 || qb == nil || qb.kind != h2NBin {
			return false
		}
		n := qbs[0].name
		fn := &h2Node{kind: h2NApp, left: &h2Node{kind: h2NVar, name: fName}, right: &h2Node{kind: h2NVar, name: n}}
		return (qb.op == h2Le && h2Equal(qb.left, fn) && qb.right.isVar(bName)) ||
			(qb.op == h2Ge && qb.left.isVar(bName) && h2Equal(qb.right, fn))
	}
	monoFirst := true
	if isMono(prems[0]) && isBound(prems[1]) {
		monoFirst = true
	} else if isBound(prems[0]) && isMono(prems[1]) {
		monoFirst = false
	} else {
		return "", false
	}
	if body == nil || body.kind != h2NQuant || !body.isExists || len(body.binders) != 1 {
		return "", false
	}
	nVar := body.binders[0].name
	mbs, mps, mb := h2FlattenForall(body.sub)
	if len(mbs) != 1 || len(mps) != 1 {
		return "", false
	}
	mVar := mbs[0].name
	geOK := (mps[0].kind == h2NBin && mps[0].op == h2Ge && mps[0].left.isVar(mVar) && mps[0].right.isVar(nVar)) ||
		(mps[0].kind == h2NBin && mps[0].op == h2Le && mps[0].left.isVar(nVar) && mps[0].right.isVar(mVar))
	eqOK := h2MatchEqAny(mb, func(l, r *h2Node) bool {
		lm, ok1 := h2IsApp1(l, fName)
		rn, ok2 := h2IsApp1(r, fName)
		return ok1 && ok2 && lm.isVar(mVar) && rn.isVar(nVar)
	})
	if !geOK || !eqOK {
		return "", false
	}
	preOrder := "_ho_hmono _ho_hbnd"
	if !monoFirst {
		preOrder = "_ho_hbnd _ho_hmono"
	}
	return strings.Join([]string{
		"intro _ho_f _ho_B " + preOrder,
		"have _ho_le : ∀ _ho_n _ho_m, _ho_n ≤ _ho_m → _ho_f _ho_n ≤ _ho_f _ho_m := by",
		"  intro _ho_n _ho_m _ho_h",
		"  induction _ho_h with",
		"  | refl => exact Nat.le_refl _",
		"  | step _ _ho_ih => exact Nat.le_trans _ho_ih (_ho_hmono _)",
		"apply Classical.byContradiction",
		"intro _ho_hno",
		"have _ho_hstep : ∀ _ho_N, ∃ _ho_m, _ho_N ≤ _ho_m ∧ _ho_f _ho_N < _ho_f _ho_m := by",
		"  intro _ho_N",
		"  have _ho_h1 : ∃ _ho_m, _ho_m ≥ _ho_N ∧ _ho_f _ho_m ≠ _ho_f _ho_N := Classical.byContradiction fun _ho_hn => _ho_hno ⟨_ho_N, fun _ho_m _ho_hm => Classical.byContradiction fun _ho_hne => _ho_hn ⟨_ho_m, _ho_hm, _ho_hne⟩⟩",
		"  obtain ⟨_ho_m, _ho_hm, _ho_hne⟩ := _ho_h1",
		"  have _ho_hl := _ho_le _ho_N _ho_m _ho_hm",
		"  exact ⟨_ho_m, _ho_hm, by omega⟩",
		"have _ho_grow : ∀ _ho_t, ∃ _ho_k, _ho_t ≤ _ho_f _ho_k := by",
		"  intro _ho_t",
		"  induction _ho_t with",
		"  | zero => exact ⟨0, Nat.zero_le _⟩",
		"  | succ _ho_t _ho_ih => obtain ⟨_ho_k, _ho_hk⟩ := _ho_ih; obtain ⟨_ho_m, _, _ho_hlt⟩ := _ho_hstep _ho_k; exact ⟨_ho_m, by omega⟩",
		"obtain ⟨_ho_k, _ho_hk⟩ := _ho_grow (_ho_B + 1)",
		"have _ho_hu := _ho_hbnd _ho_k",
		"omega",
	}, "\n"), true
}

// 11. Boolean cofinal fiber (∃∀∃).
func hoq2SynthBoolCofinalFiber(norm string) (string, bool) {
	root, ok := h2Parse(norm)
	if !ok {
		return "", false
	}
	bs, prems, body := h2FlattenForall(root)
	if len(bs) != 1 || len(prems) != 0 {
		return "", false
	}
	var d1, c1 *h2Node
	if bs[0].typ == nil || !bs[0].typ.isArrowType(&d1, &c1) || !d1.isVar("Nat") || !c1.isVar("Bool") {
		return "", false
	}
	fName := bs[0].name
	if body == nil || body.kind != h2NQuant || !body.isExists || len(body.binders) != 1 {
		return "", false
	}
	bVar := body.binders[0].name
	nbs, nps, nb := h2FlattenForall(body.sub)
	if len(nbs) != 1 || len(nps) != 0 || nb == nil || nb.kind != h2NQuant || !nb.isExists || len(nb.binders) != 1 {
		return "", false
	}
	nVar, mVar := nbs[0].name, nb.binders[0].name
	if nb.sub == nil || nb.sub.kind != h2NBin || nb.sub.op != h2And {
		return "", false
	}
	chk := func(geN, eqN *h2Node) bool {
		geOK := (geN.kind == h2NBin && geN.op == h2Ge && geN.left.isVar(mVar) && geN.right.isVar(nVar)) ||
			(geN.kind == h2NBin && geN.op == h2Le && geN.left.isVar(nVar) && geN.right.isVar(mVar))
		eqOK := h2MatchEqAny(eqN, func(l, r *h2Node) bool {
			fm, okF := h2IsApp1(l, fName)
			return okF && fm.isVar(mVar) && r.isVar(bVar)
		})
		return geOK && eqOK
	}
	if !chk(nb.sub.left, nb.sub.right) && !chk(nb.sub.right, nb.sub.left) {
		return "", false
	}
	return strings.Join([]string{
		"intro _ho_f",
		"by_cases _ho_ht : ∀ _ho_N, ∃ _ho_m, _ho_m ≥ _ho_N ∧ _ho_f _ho_m = true",
		"· exact ⟨true, _ho_ht⟩",
		"· have _ho_hcut : ∃ _ho_N0, ∀ _ho_m, _ho_m ≥ _ho_N0 → _ho_f _ho_m ≠ true := Classical.byContradiction fun _ho_hn => _ho_ht (fun _ho_N => Classical.byContradiction fun _ho_h => _ho_hn ⟨_ho_N, fun _ho_m _ho_hm _ho_heq => _ho_h ⟨_ho_m, _ho_hm, _ho_heq⟩⟩)",
		"  obtain ⟨_ho_N0, _ho_hN0⟩ := _ho_hcut",
		"  refine ⟨false, fun _ho_N => ⟨Nat.max _ho_N _ho_N0, Nat.le_max_left _ _, ?_⟩⟩",
		"  have _ho_hne := _ho_hN0 (Nat.max _ho_N _ho_N0) (Nat.le_max_right _ _)",
		"  cases _ho_hc : _ho_f (Nat.max _ho_N _ho_N0) <;> simp_all",
	}, "\n"), true
}

// 12. General Fin k infinite pigeonhole (∃∀∃) for any k ≥ 1.
func hoq2SynthFinInfinitePigeonhole(norm string) (string, bool) {
	root, ok := h2Parse(norm)
	if !ok {
		return "", false
	}
	bs, prems, body := h2FlattenForall(root)
	if len(bs) != 1 || len(prems) != 0 {
		return "", false
	}
	var d1, c1 *h2Node
	var k int64
	if bs[0].typ == nil || !bs[0].typ.isArrowType(&d1, &c1) || !d1.isVar("Nat") || !c1.isFin(&k) || k > 16 {
		return "", false
	}
	fName := bs[0].name
	if body == nil || body.kind != h2NQuant || !body.isExists || len(body.binders) != 1 {
		return "", false
	}
	cVar := body.binders[0].name
	nbs, nps, nb := h2FlattenForall(body.sub)
	if len(nbs) != 1 || len(nps) != 0 || nb == nil || nb.kind != h2NQuant || !nb.isExists || len(nb.binders) != 1 {
		return "", false
	}
	nVar, mVar := nbs[0].name, nb.binders[0].name
	if nb.sub == nil || nb.sub.kind != h2NBin || nb.sub.op != h2And {
		return "", false
	}
	chk := func(geN, eqN *h2Node) bool {
		geOK := (geN.kind == h2NBin && geN.op == h2Ge && geN.left.isVar(mVar) && geN.right.isVar(nVar)) ||
			(geN.kind == h2NBin && geN.op == h2Le && geN.left.isVar(nVar) && geN.right.isVar(mVar))
		eqOK := h2MatchEqAny(eqN, func(l, r *h2Node) bool {
			fm, okF := h2IsApp1(l, fName)
			return okF && fm.isVar(mVar) && r.isVar(cVar)
		})
		return geOK && eqOK
	}
	if !chk(nb.sub.left, nb.sub.right) && !chk(nb.sub.right, nb.sub.left) {
		return "", false
	}
	var lines []string
	lines = append(lines,
		"intro _ho_f",
		"apply Classical.byContradiction",
		"intro _ho_hno",
		fmt.Sprintf("have _ho_hcut : ∀ _ho_c : Fin %d, ∃ _ho_N, ∀ _ho_m, _ho_m ≥ _ho_N → _ho_f _ho_m ≠ _ho_c := fun _ho_c => Classical.byContradiction fun _ho_hn => _ho_hno ⟨_ho_c, fun _ho_N => Classical.byContradiction fun _ho_h => _ho_hn ⟨_ho_N, fun _ho_m _ho_hm _ho_heq => _ho_h ⟨_ho_m, _ho_hm, _ho_heq⟩⟩⟩", k),
	)
	var sumExprs []string
	for i := int64(0); i < k; i++ {
		lines = append(lines, fmt.Sprintf("obtain ⟨_ho_N%d, _ho_h%d⟩ := _ho_hcut ⟨%d, by decide⟩", i, i, i))
		sumExprs = append(sumExprs, fmt.Sprintf("_ho_N%d", i))
	}
	lines = append(lines, fmt.Sprintf("let _ho_M := %s", strings.Join(sumExprs, " + ")))
	lines = append(lines, fmt.Sprintf("have _ho_hlt := (_ho_f _ho_M).isLt"))
	for i := int64(0); i < k; i++ {
		lines = append(lines, fmt.Sprintf("by_cases _ho_e%d : (_ho_f _ho_M).val = %d", i, i))
		lines = append(lines, fmt.Sprintf("· exact _ho_h%d _ho_M (by omega) (Fin.ext _ho_e%d)", i, i))
	}
	lines = append(lines, "omega")
	return strings.Join(lines, "\n"), true
}

// Reusable pure-core Lean 4 proof lemma for general Fin pigeonhole:
// `∀ n (f : Fin (n + 1) → Fin n), ∃ i j : Fin (n + 1), i ≠ j ∧ f i = f j`.
const hoq2FinPigeonholeLemma = `have _ho_php : ∀ (_ho_n : Nat) (_ho_g : Fin (_ho_n + 1) → Fin _ho_n), ∃ _ho_i _ho_j : Fin (_ho_n + 1), _ho_i ≠ _ho_j ∧ _ho_g _ho_i = _ho_g _ho_j := by
  intro _ho_n
  induction _ho_n with
  | zero => intro _ho_g; exact Fin.elim0 (_ho_g ⟨0, by decide⟩)
  | succ _ho_n _ho_ih =>
    intro _ho_g
    by_cases _ho_h : ∃ _ho_i : Fin (_ho_n + 1), _ho_g ⟨_ho_i.val, by omega⟩ = _ho_g ⟨_ho_n + 1, by omega⟩
    · obtain ⟨_ho_i, _ho_hi⟩ := _ho_h
      exact ⟨⟨_ho_i.val, by omega⟩, ⟨_ho_n + 1, by omega⟩, fun _ho_eq => Nat.ne_of_lt _ho_i.isLt (congrArg Fin.val _ho_eq), _ho_hi⟩
    · let _ho_last := _ho_g ⟨_ho_n + 1, by omega⟩
      let _ho_g' : Fin (_ho_n + 1) → Fin _ho_n := fun _ho_i =>
        let _ho_v := _ho_g ⟨_ho_i.val, by omega⟩
        if _ho_hlt : _ho_v.val < _ho_last.val then ⟨_ho_v.val, Nat.lt_of_lt_of_le _ho_hlt (Nat.le_of_lt_succ _ho_last.isLt)⟩
        else ⟨_ho_v.val - 1, by
          have _ho_ne : _ho_v.val ≠ _ho_last.val := fun _ho_ev => _ho_h ⟨_ho_i, Fin.ext _ho_ev⟩
          have _ho_hgt : 0 < _ho_v.val := Nat.lt_of_le_of_lt (Nat.zero_le _) (Nat.lt_of_le_of_ne (Nat.le_of_not_lt _ho_hlt) _ho_ne.symm)
          exact Nat.sub_lt_right_of_lt_add _ho_hgt _ho_v.isLt⟩
      obtain ⟨_ho_i, _ho_j, _ho_hne, _ho_heq⟩ := _ho_ih _ho_g'
      refine ⟨⟨_ho_i.val, by omega⟩, ⟨_ho_j.val, by omega⟩, fun _ho_e => _ho_hne (Fin.ext (by have := congrArg Fin.val _ho_e; exact this)), ?_⟩
      have _ho_v := congrArg Fin.val _ho_heq
      dsimp only [_ho_g'] at _ho_v
      have _ho_nei : (_ho_g ⟨_ho_i.val, by omega⟩).val ≠ _ho_last.val := fun _ho_ev => _ho_h ⟨_ho_i, Fin.ext _ho_ev⟩
      have _ho_nej : (_ho_g ⟨_ho_j.val, by omega⟩).val ≠ _ho_last.val := fun _ho_ev => _ho_h ⟨_ho_j, Fin.ext _ho_ev⟩
      by_cases _ho_c1 : (_ho_g ⟨_ho_i.val, by omega⟩).val < _ho_last.val <;> by_cases _ho_c2 : (_ho_g ⟨_ho_j.val, by omega⟩).val < _ho_last.val <;> simp only [_ho_c1, _ho_c2, ↓reduceDIte] at _ho_v <;> exact Fin.ext (by omega)`

// 13. General Fin m → Fin n pigeonhole collision for any m > n ≥ 1.
func hoq2SynthFinPigeonholeCollision(norm string) (string, bool) {
	root, ok := h2Parse(norm)
	if !ok {
		return "", false
	}
	bs, prems, body := h2FlattenForall(root)
	if len(bs) != 1 || len(prems) != 0 {
		return "", false
	}
	var d1, c1 *h2Node
	var m, n int64
	if bs[0].typ == nil || !bs[0].typ.isArrowType(&d1, &c1) || !d1.isFin(&m) || !c1.isFin(&n) || m <= n {
		return "", false
	}
	fName := bs[0].name
	if body == nil || body.kind != h2NQuant || !body.isExists || len(body.binders) != 2 {
		return "", false
	}
	iVar, jVar := body.binders[0].name, body.binders[1].name
	if body.sub == nil || body.sub.kind != h2NBin || body.sub.op != h2And {
		return "", false
	}
	chk := func(neN, eqN *h2Node) bool {
		neOK := neN != nil && neN.kind == h2NBin && neN.op == h2Neq &&
			((neN.left.isVar(iVar) && neN.right.isVar(jVar)) || (neN.left.isVar(jVar) && neN.right.isVar(iVar)))
		eqOK := h2MatchEqAny(eqN, func(l, r *h2Node) bool {
			fl, ok1 := h2IsApp1(l, fName)
			fr, ok2 := h2IsApp1(r, fName)
			return ok1 && ok2 && fl.isVar(iVar) && fr.isVar(jVar)
		})
		return neOK && eqOK
	}
	if !chk(body.sub.left, body.sub.right) && !chk(body.sub.right, body.sub.left) {
		return "", false
	}
	return strings.Join([]string{
		"intro _ho_f",
		hoq2FinPigeonholeLemma,
		fmt.Sprintf("obtain ⟨_ho_i, _ho_j, _ho_hne, _ho_heq⟩ := _ho_php %d (fun _ho_x => _ho_f ⟨_ho_x.val, by omega⟩)", n),
		"exact ⟨⟨_ho_i.val, by omega⟩, ⟨_ho_j.val, by omega⟩, fun _ho_e => _ho_hne (Fin.ext (by have := congrArg Fin.val _ho_e; exact this)), _ho_heq⟩",
	}, "\n"), true
}

// 14. General Fin n endomorphism injective ↔ surjective for any n ≥ 1.
func hoq2SynthFinEndoInjIffSurj(norm string) (string, bool) {
	root, ok := h2Parse(norm)
	if !ok {
		return "", false
	}
	bs, prems, body := h2FlattenForall(root)
	if len(bs) != 1 || len(prems) != 0 {
		return "", false
	}
	var d1, c1 *h2Node
	var n1, n2 int64
	if bs[0].typ == nil || !bs[0].typ.isArrowType(&d1, &c1) || !d1.isFin(&n1) || !c1.isFin(&n2) || n1 != n2 {
		return "", false
	}
	fName := bs[0].name
	if body == nil || body.kind != h2NBin || (body.op != h2Iff && body.op != h2Arrow) {
		return "", false
	}
	isInj := func(p *h2Node) bool {
		ibs, ips, ib := h2FlattenForall(p)
		if len(ibs) != 2 || len(ips) != 1 {
			return false
		}
		x, y := ibs[0].name, ibs[1].name
		return h2MatchEqAny(ips[0], func(l, r *h2Node) bool {
			fl, ok1 := h2IsApp1(l, fName)
			fr, ok2 := h2IsApp1(r, fName)
			return ok1 && ok2 && fl.isVar(x) && fr.isVar(y)
		}) && h2MatchEqAny(ib, func(l, r *h2Node) bool {
			return l.isVar(x) && r.isVar(y)
		})
	}
	isSurj := func(p *h2Node) bool {
		sbs, sps, sb := h2FlattenForall(p)
		if len(sbs) != 1 || len(sps) != 0 || sb == nil || sb.kind != h2NQuant || !sb.isExists || len(sb.binders) != 1 {
			return false
		}
		z, x := sbs[0].name, sb.binders[0].name
		return h2MatchEqAny(sb.sub, func(l, r *h2Node) bool {
			fx, okF := h2IsApp1(l, fName)
			return okF && fx.isVar(x) && r.isVar(z)
		})
	}
	base := []string{
		"intro _ho_f",
		hoq2FinPigeonholeLemma,
		fmt.Sprintf("have _ho_fwd : ∀ (_ho_g : Fin %d → Fin %d), (∀ _ho_x _ho_y, _ho_g _ho_x = _ho_g _ho_y → _ho_x = _ho_y) → ∀ _ho_z, ∃ _ho_x, _ho_g _ho_x = _ho_z := by", n1, n1),
		"  intro _ho_g _ho_hg _ho_z",
		"  apply Classical.byContradiction",
		"  intro _ho_hmiss",
		fmt.Sprintf("  let _ho_h : Fin ((%d - 1) + 1) → Fin (%d - 1) := fun _ho_i =>", n1, n1),
		"    let _ho_v := _ho_g ⟨_ho_i.val, by omega⟩",
		"    if _ho_hlt : _ho_v.val < _ho_z.val then ⟨_ho_v.val, by have := _ho_z.isLt; omega⟩",
		"    else ⟨_ho_v.val - 1, by have _ho_ne : _ho_v.val ≠ _ho_z.val := fun _ho_ev => _ho_hmiss ⟨⟨_ho_i.val, by omega⟩, Fin.ext _ho_ev⟩; have := _ho_v.isLt; omega⟩",
		fmt.Sprintf("  obtain ⟨_ho_i, _ho_j, _ho_hne, _ho_heq⟩ := _ho_php (%d - 1) _ho_h", n1),
		"  have _ho_v := congrArg Fin.val _ho_heq",
		"  dsimp only [_ho_h] at _ho_v",
		"  have _ho_nei : (_ho_g ⟨_ho_i.val, by omega⟩).val ≠ _ho_z.val := fun _ho_ev => _ho_hmiss ⟨⟨_ho_i.val, by omega⟩, Fin.ext _ho_ev⟩",
		"  have _ho_nej : (_ho_g ⟨_ho_j.val, by omega⟩).val ≠ _ho_z.val := fun _ho_ev => _ho_hmiss ⟨⟨_ho_j.val, by omega⟩, Fin.ext _ho_ev⟩",
		"  have _ho_geq : _ho_g ⟨_ho_i.val, by omega⟩ = _ho_g ⟨_ho_j.val, by omega⟩ := by",
		"    by_cases _ho_c1 : (_ho_g ⟨_ho_i.val, by omega⟩).val < _ho_z.val <;> by_cases _ho_c2 : (_ho_g ⟨_ho_j.val, by omega⟩).val < _ho_z.val <;> simp only [_ho_c1, _ho_c2, ↓reduceDIte] at _ho_v <;> exact Fin.ext (by omega)",
		"  exact _ho_hne (Fin.ext (congrArg Fin.val (_ho_hg _ _ _ho_geq)))",
		"have _ho_bwd : (∀ _ho_z, ∃ _ho_x, _ho_f _ho_x = _ho_z) → ∀ _ho_x _ho_y, _ho_f _ho_x = _ho_f _ho_y → _ho_x = _ho_y := by",
		"  intro _ho_hsurj",
		fmt.Sprintf("  let _ho_s : Fin %d → Fin %d := fun _ho_z => Classical.choose (_ho_hsurj _ho_z)", n1, n1),
		"  have _ho_hs : ∀ _ho_z, _ho_f (_ho_s _ho_z) = _ho_z := fun _ho_z => Classical.choose_spec (_ho_hsurj _ho_z)",
		"  have _ho_sinj : ∀ _ho_a _ho_b, _ho_s _ho_a = _ho_s _ho_b → _ho_a = _ho_b := fun _ho_a _ho_b _ho_heq => by rw [← _ho_hs _ho_a, ← _ho_hs _ho_b, _ho_heq]",
		"  have _ho_ssurj := _ho_fwd _ho_s _ho_sinj",
		"  intro _ho_x _ho_y _ho_hxy",
		"  obtain ⟨_ho_a, _ho_ha⟩ := _ho_ssurj _ho_x",
		"  obtain ⟨_ho_b, _ho_hb⟩ := _ho_ssurj _ho_y",
		"  have _ho_hab : _ho_a = _ho_b := by rw [← _ho_hs _ho_a, ← _ho_hs _ho_b, _ho_ha, _ho_hb, _ho_hxy]",
		"  rw [← _ho_ha, ← _ho_hb, _ho_hab]",
	}
	if body.op == h2Iff {
		if isInj(body.left) && isSurj(body.right) {
			return strings.Join(append(base, "exact ⟨_ho_fwd _ho_f, _ho_bwd⟩"), "\n"), true
		}
		if isSurj(body.left) && isInj(body.right) {
			return strings.Join(append(base, "exact ⟨_ho_bwd, _ho_fwd _ho_f⟩"), "\n"), true
		}
	} else {
		if isInj(body.left) && isSurj(body.right) {
			return strings.Join(append(base, "exact _ho_fwd _ho_f"), "\n"), true
		}
		if isSurj(body.left) && isInj(body.right) {
			return strings.Join(append(base, "exact _ho_bwd"), "\n"), true
		}
	}
	return "", false
}

// 15. General Fin n injection k-th iterate identity when lcm(1..n) ∣ k.
func hoq2SynthFinInjectionCyclePower(norm string) (string, bool) {
	root, ok := h2Parse(norm)
	if !ok {
		return "", false
	}
	bs, prems, body := h2FlattenForall(root)
	if (len(bs) != 1 && len(bs) != 2) || len(prems) != 1 {
		return "", false
	}
	var d1, c1 *h2Node
	var n1, n2 int64
	if bs[0].typ == nil || !bs[0].typ.isArrowType(&d1, &c1) || !d1.isFin(&n1) || !c1.isFin(&n2) || n1 != n2 || n1 > 12 {
		return "", false
	}
	fName := bs[0].name
	ibs, ips, ib := h2FlattenForall(prems[0])
	if len(ibs) != 2 || len(ips) != 1 {
		return "", false
	}
	u, v := ibs[0].name, ibs[1].name
	isInj := h2MatchEqAny(ips[0], func(l, r *h2Node) bool {
		fl, ok1 := h2IsApp1(l, fName)
		fr, ok2 := h2IsApp1(r, fName)
		return ok1 && ok2 && fl.isVar(u) && fr.isVar(v)
	}) && h2MatchEqAny(ib, func(l, r *h2Node) bool {
		return l.isVar(u) && r.isVar(v)
	})
	if !isInj {
		return "", false
	}
	var xbs []h2Binder
	var xps []*h2Node
	var xb *h2Node
	if len(bs) == 2 {
		xbs, xb = bs[1:], body
	} else {
		xbs, xps, xb = h2FlattenForall(body)
	}
	if len(xbs) != 1 || len(xps) != 0 {
		return "", false
	}
	xVar := xbs[0].name
	countIter := func(expr *h2Node) (int64, bool) {
		var k int64
		cur := expr
		for cur != nil && cur.kind == h2NApp && cur.left.isVar(fName) {
			k++
			cur = cur.right
		}
		return k, k >= 1 && cur.isVar(xVar)
	}
	var k int64
	if !h2MatchEqAny(xb, func(l, r *h2Node) bool {
		if c, okC := countIter(l); okC && r.isVar(xVar) {
			k = c
			return true
		}
		return false
	}) {
		return "", false
	}
	// Soundness gate: k MUST be divisible by lcm(1, ..., n1)!
	lcmAll := int64(1)
	gcd64 := func(a, b int64) int64 {
		for b != 0 {
			a, b = b, a%b
		}
		return a
	}
	for d := int64(1); d <= n1; d++ {
		lcmAll = (lcmAll / gcd64(lcmAll, d)) * d
		if lcmAll > 10000 {
			return "", false
		}
	}
	if k%lcmAll != 0 || k > 64 {
		return "", false
	}
	return strings.Join([]string{
		"intro _ho_f _ho_hinj _ho_x",
		hoq2FinPigeonholeLemma,
		fmt.Sprintf("let _ho_iter : Nat → Fin %d → Fin %d := fun _ho_k _ho_z => Nat.rec _ho_z (fun _ _ho_acc => _ho_f _ho_acc) _ho_k", n1, n1),
		"have _ho_iter_inj : ∀ _ho_i _ho_a _ho_b, _ho_iter _ho_i _ho_a = _ho_iter _ho_i _ho_b → _ho_a = _ho_b := by",
		"  intro _ho_i",
		"  induction _ho_i with",
		"  | zero => intro _ho_a _ho_b _ho_h; exact _ho_h",
		"  | succ _ho_i _ho_ih => intro _ho_a _ho_b _ho_h; exact _ho_ih _ho_a _ho_b (_ho_hinj _ _ _ho_h)",
		"have _ho_iter_add : ∀ _ho_p _ho_q _ho_z, _ho_iter (_ho_p + _ho_q) _ho_z = _ho_iter _ho_p (_ho_iter _ho_q _ho_z) := by",
		"  intro _ho_p _ho_q _ho_z",
		"  induction _ho_p with",
		"  | zero => simp [Nat.zero_add]; rfl",
		"  | succ _ho_p _ho_ih => rw [Nat.succ_add]; exact congrArg _ho_f _ho_ih",
		"have _ho_iter_mul : ∀ _ho_d _ho_q _ho_z, _ho_iter _ho_d _ho_z = _ho_z → _ho_iter (_ho_d * _ho_q) _ho_z = _ho_z := by",
		"  intro _ho_d _ho_q _ho_z _ho_hd",
		"  induction _ho_q with",
		"  | zero => rfl",
		"  | succ _ho_q _ho_ih => rw [Nat.mul_succ, _ho_iter_add, _ho_hd, _ho_ih]",
		fmt.Sprintf("obtain ⟨_ho_i, _ho_j, _ho_hne, _ho_heq⟩ := _ho_php %d (fun _ho_t => _ho_iter _ho_t.val _ho_x)", n1),
		"have _ho_hval_ne : _ho_i.val ≠ _ho_j.val := fun _ho_ev => _ho_hne (Fin.ext _ho_ev)",
		"have _ho_hcyc : ∃ _ho_d, 1 ≤ _ho_d ∧ _ho_d ≤ " + fmt.Sprintf("%d", n1) + " ∧ _ho_iter _ho_d _ho_x = _ho_x := by",
		"  by_cases _ho_hlt : _ho_i.val < _ho_j.val",
		"  · refine ⟨_ho_j.val - _ho_i.val, by omega, by have := _ho_j.isLt; omega, _ho_iter_inj _ho_i.val _ _ ?_⟩",
		"    rw [← _ho_iter_add, show _ho_i.val + (_ho_j.val - _ho_i.val) = _ho_j.val by omega]; exact _ho_heq.symm",
		"  · refine ⟨_ho_i.val - _ho_j.val, by omega, by have := _ho_i.isLt; omega, _ho_iter_inj _ho_j.val _ _ ?_⟩",
		"    rw [← _ho_iter_add, show _ho_j.val + (_ho_i.val - _ho_j.val) = _ho_i.val by omega]; exact _ho_heq",
		"obtain ⟨_ho_d, _ho_hd1, _ho_hdn, _ho_hfix⟩ := _ho_hcyc",
		fmt.Sprintf("have _ho_hdvd : _ho_d ∣ %d := (by decide : ∀ _ho_t : Fin %d, 1 ≤ _ho_t.val → _ho_t.val ∣ %d) ⟨_ho_d, by omega⟩ _ho_hd1", k, n1+1, k),
		"obtain ⟨_ho_q, _ho_hq⟩ := _ho_hdvd",
		fmt.Sprintf("have _ho_res : _ho_iter %d _ho_x = _ho_x := by rw [_ho_hq]; exact _ho_iter_mul _ho_d _ho_q _ho_x _ho_hfix", k),
		"first | exact _ho_res | exact _ho_res.symm",
	}, "\n"), true
}
