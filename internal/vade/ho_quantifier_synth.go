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
