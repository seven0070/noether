package vade

import (
	"fmt"
	"math/big"
	"sort"
	"strings"
	"unicode"
	"unicode/utf8"
)

// ComposedProof records a zero-AI, zero-Mathlib pure core Lean 4 proof built
// by composing sub-proofs synthesized by Noether's atomic symbolic engines.
type ComposedProof struct {
	Tactic    string
	SubLemmas []string
	Engines   []string
}

const composeMaxDepth = 2

// composeAtomicProbe is the single isolated gateway from the multi-step
// composer to the 7 atomic symbolic engines (avoiding direct engine duplication
// and making Stage-2 wiring recursion-free).
func composeAtomicProbe(stmt string) (SymbolicEngineHit, bool) {
	return SynthesizeAtomicSymbolicProof(stmt)
}

// SynthesizeComposedProof attempts to synthesize a self-contained pure core
// Lean 4 tactic proof body (no leading `by`) for multi-step cross-engine
// theorems by applying general symbolic composition combinators and proving
// synthesized sub-lemmas through composeAtomicProbe.
func SynthesizeComposedProof(stmt string) (ComposedProof, bool) {
	res, ok := synthesizeComposedDepth(stmt, 0)
	if !ok {
		return ComposedProof{}, false
	}
	if len(res.SubLemmas) == 0 || len(res.Engines) == 0 {
		return ComposedProof{}, false
	}
	if err := VerifyCandidateProofBody(res.Tactic); err != nil {
		return ComposedProof{}, false
	}
	return res, true
}

func synthesizeComposedDepth(stmt string, depth int) (ComposedProof, bool) {
	if depth > composeMaxDepth {
		return ComposedProof{}, false
	}
	if err := ValidateLeanStatement(stmt); err != nil {
		return ComposedProof{}, false
	}
	parsed, ok := cmParseStatement(stmt)
	if !ok {
		return ComposedProof{}, false
	}
	flat := cmFlatten(parsed)
	if len(flat.Binders) == 0 && len(flat.Hyps) == 0 {
		return ComposedProof{}, false
	}

	// Combinator 1: Cross-Engine Conjunction Decomposition.
	if res, ok := cmSynthConjunction(flat, stmt, depth); ok {
		return res, true
	}
	// Combinator 2: Zero-Forcing Descent Propagation.
	if res, ok := cmSynthZeroDescent(flat, stmt, depth); ok {
		return res, true
	}
	// Combinator 3: Divisibility Sum / Product / Factor / Prime-Divides-Both Lifting.
	if res, ok := cmSynthDivisibility(flat, stmt, depth); ok {
		return res, true
	}
	// Combinator 5: Fibonacci-GCD-Divisibility & Recurrence Bridge Chaining.
	if res, ok := cmSynthFibGCDBridge(flat, stmt, depth); ok {
		return res, true
	}
	// Combinator 4a: Linear Sum-Combination / Additive Equalities.
	if res, ok := cmSynthAdditiveEq(flat, stmt, depth); ok {
		return res, true
	}
	// Combinator 4b: Cross-Engine Additive Inequalities.
	if res, ok := cmSynthAdditiveIneq(flat, stmt, depth); ok {
		return res, true
	}

	return ComposedProof{}, false
}

// ============================================================================
// Self-Contained Lean 4 Lexer, AST, Parser & Renderer (`cm`-prefixed)
// ============================================================================

type cmTokKind int

const (
	cmTokEOF cmTokKind = iota
	cmTokIdent
	cmTokInt
	cmTokLParen
	cmTokRParen
	cmTokColon
	cmTokComma
	cmTokForall
	cmTokExists
	cmTokFun
	cmTokFatArrow // => or ↦
	cmTokArrow    // → or ->
	cmTokIff      // ↔ or <->
	cmTokAnd      // ∧ or /\
	cmTokOr       // ∨ or \/
	cmTokNot      // ¬
	cmTokBang     // !
	cmTokEq
	cmTokNeq
	cmTokLt
	cmTokLe
	cmTokGt
	cmTokGe
	cmTokDvd
	cmTokPlus
	cmTokMinus
	cmTokStar
	cmTokSlash
	cmTokPercent
	cmTokCaret
	cmTokUpArrow // ↑
	cmTokIf
	cmTokThen
	cmTokElse
)

type cmTok struct {
	kind cmTokKind
	text string
}

func cmLex(src string) ([]cmTok, bool) {
	var toks []cmTok
	for i := 0; i < len(src); {
		r, w := utf8.DecodeRuneInString(src[i:])
		if unicode.IsSpace(r) {
			i += w
			continue
		}
		switch r {
		case '∀':
			toks = append(toks, cmTok{cmTokForall, "∀"})
			i += w
			continue
		case '∃':
			toks = append(toks, cmTok{cmTokExists, "∃"})
			i += w
			continue
		case '→':
			toks = append(toks, cmTok{cmTokArrow, "→"})
			i += w
			continue
		case '↔':
			toks = append(toks, cmTok{cmTokIff, "↔"})
			i += w
			continue
		case '↦':
			toks = append(toks, cmTok{cmTokFatArrow, "↦"})
			i += w
			continue
		case '∧':
			toks = append(toks, cmTok{cmTokAnd, "∧"})
			i += w
			continue
		case '∨':
			toks = append(toks, cmTok{cmTokOr, "∨"})
			i += w
			continue
		case '¬':
			toks = append(toks, cmTok{cmTokNot, "¬"})
			i += w
			continue
		case '≠':
			toks = append(toks, cmTok{cmTokNeq, "≠"})
			i += w
			continue
		case '≤':
			toks = append(toks, cmTok{cmTokLe, "≤"})
			i += w
			continue
		case '≥':
			toks = append(toks, cmTok{cmTokGe, "≥"})
			i += w
			continue
		case '∣':
			toks = append(toks, cmTok{cmTokDvd, "∣"})
			i += w
			continue
		case '↑':
			toks = append(toks, cmTok{cmTokUpArrow, "↑"})
			i += w
			continue
		}

		// Multi-character ASCII operators.
		if strings.HasPrefix(src[i:], "<->") {
			toks = append(toks, cmTok{cmTokIff, "<->"})
			i += 3
			continue
		}
		if strings.HasPrefix(src[i:], "->") {
			toks = append(toks, cmTok{cmTokArrow, "->"})
			i += 2
			continue
		}
		if strings.HasPrefix(src[i:], "=>") {
			toks = append(toks, cmTok{cmTokFatArrow, "=>"})
			i += 2
			continue
		}
		if strings.HasPrefix(src[i:], `/\`) {
			toks = append(toks, cmTok{cmTokAnd, `/\`})
			i += 2
			continue
		}
		if strings.HasPrefix(src[i:], `\/`) {
			toks = append(toks, cmTok{cmTokOr, `\/`})
			i += 2
			continue
		}
		if strings.HasPrefix(src[i:], "<=") {
			toks = append(toks, cmTok{cmTokLe, "<="})
			i += 2
			continue
		}
		if strings.HasPrefix(src[i:], ">=") {
			toks = append(toks, cmTok{cmTokGe, ">="})
			i += 2
			continue
		}
		if strings.HasPrefix(src[i:], "!=") {
			toks = append(toks, cmTok{cmTokNeq, "!="})
			i += 2
			continue
		}

		switch src[i] {
		case '(':
			toks = append(toks, cmTok{cmTokLParen, "("})
			i++
			continue
		case ')':
			toks = append(toks, cmTok{cmTokRParen, ")"})
			i++
			continue
		case ':':
			toks = append(toks, cmTok{cmTokColon, ":"})
			i++
			continue
		case ',':
			toks = append(toks, cmTok{cmTokComma, ","})
			i++
			continue
		case '!':
			toks = append(toks, cmTok{cmTokBang, "!"})
			i++
			continue
		case '=':
			toks = append(toks, cmTok{cmTokEq, "="})
			i++
			continue
		case '<':
			toks = append(toks, cmTok{cmTokLt, "<"})
			i++
			continue
		case '>':
			toks = append(toks, cmTok{cmTokGt, ">"})
			i++
			continue
		case '+':
			toks = append(toks, cmTok{cmTokPlus, "+"})
			i++
			continue
		case '-':
			toks = append(toks, cmTok{cmTokMinus, "-"})
			i++
			continue
		case '*':
			toks = append(toks, cmTok{cmTokStar, "*"})
			i++
			continue
		case '/':
			toks = append(toks, cmTok{cmTokSlash, "/"})
			i++
			continue
		case '%':
			toks = append(toks, cmTok{cmTokPercent, "%"})
			i++
			continue
		case '^':
			toks = append(toks, cmTok{cmTokCaret, "^"})
			i++
			continue
		}

		if src[i] >= '0' && src[i] <= '9' {
			start := i
			for i < len(src) && src[i] >= '0' && src[i] <= '9' {
				i++
			}
			toks = append(toks, cmTok{cmTokInt, src[start:i]})
			continue
		}

		if isCMIdentStart(src[i]) {
			start := i
			for i < len(src) && (isCMIdentPart(src[i]) || (src[i] == '.' && i+1 < len(src) && isCMIdentStart(src[i+1]))) {
				i++
			}
			word := src[start:i]
			switch word {
			case "forall":
				toks = append(toks, cmTok{cmTokForall, word})
			case "exists":
				toks = append(toks, cmTok{cmTokExists, word})
			case "fun":
				toks = append(toks, cmTok{cmTokFun, word})
			case "Not":
				toks = append(toks, cmTok{cmTokNot, word})
			case "if":
				toks = append(toks, cmTok{cmTokIf, word})
			case "then":
				toks = append(toks, cmTok{cmTokThen, word})
			case "else":
				toks = append(toks, cmTok{cmTokElse, word})
			default:
				toks = append(toks, cmTok{cmTokIdent, word})
			}
			continue
		}

		return nil, false
	}
	toks = append(toks, cmTok{cmTokEOF, ""})
	return toks, true
}

func isCMIdentStart(b byte) bool {
	return (b >= 'a' && b <= 'z') || (b >= 'A' && b <= 'Z') || b == '_'
}

func isCMIdentPart(b byte) bool {
	return isCMIdentStart(b) || (b >= '0' && b <= '9') || b == '\''
}

type cmBinder struct {
	Name string
	Type string // canonical Lean type e.g. "Nat", "Int", "Bool", "Nat → Nat → Bool", ""
}

type cmProp interface {
	cmPropNode()
}

type cmForall struct {
	Binders []cmBinder
	Body    cmProp
}

type cmExists struct {
	Binders []cmBinder
	Body    cmProp
}

type cmImp struct {
	Hyp  cmProp
	Body cmProp
}

type cmIff struct {
	Left  cmProp
	Right cmProp
}

type cmAnd struct {
	Left  cmProp
	Right cmProp
}

type cmOr struct {
	Left  cmProp
	Right cmProp
}

type cmNot struct {
	Sub cmProp
}

type cmCmp struct {
	Op    string // "=", "≠", "<", "≤", ">", "≥", "∣"
	Left  cmExpr
	Right cmExpr
}

type cmPred struct {
	Name string
	Args []cmExpr
}

func (cmForall) cmPropNode() {}
func (cmExists) cmPropNode() {}
func (cmImp) cmPropNode()    {}
func (cmIff) cmPropNode()    {}
func (cmAnd) cmPropNode()    {}
func (cmOr) cmPropNode()     {}
func (cmNot) cmPropNode()    {}
func (cmCmp) cmPropNode()    {}
func (cmPred) cmPropNode()   {}

type cmExpr interface {
	cmExprNode()
}

type cmIntLit struct {
	Val *big.Int
}

type cmBoolLit struct {
	Val bool
}

type cmVar struct {
	Name string
}

type cmNeg struct {
	Sub cmExpr
}

type cmBoolNot struct {
	Sub cmExpr
}

type cmCast struct {
	Sub  cmExpr
	Type string // "Int", "Nat", or "" for ↑
}

type cmBin struct {
	Op    string // "+", "-", "*", "/", "%", "^"
	Left  cmExpr
	Right cmExpr
}

type cmCall struct {
	Fn   string
	Args []cmExpr
}

type cmLam struct {
	Params []cmBinder
	Body   cmExpr
}

type cmIfExpr struct {
	CondProp cmProp // optional prop condition if parsed as comparison, else CondExpr
	CondExpr cmExpr
	ThenExpr cmExpr
	ElseExpr cmExpr
}

func (cmIntLit) cmExprNode()  {}
func (cmBoolLit) cmExprNode() {}
func (cmVar) cmExprNode()     {}
func (cmNeg) cmExprNode()     {}
func (cmBoolNot) cmExprNode() {}
func (cmCast) cmExprNode()    {}
func (cmBin) cmExprNode()     {}
func (cmCall) cmExprNode()    {}
func (cmLam) cmExprNode()     {}
func (cmIfExpr) cmExprNode()  {}

type cmParser struct {
	toks []cmTok
	pos  int
}

func (p *cmParser) peek() cmTok {
	if p.pos >= len(p.toks) {
		return cmTok{cmTokEOF, ""}
	}
	return p.toks[p.pos]
}

func (p *cmParser) next() cmTok {
	t := p.peek()
	if p.pos < len(p.toks) {
		p.pos++
	}
	return t
}

func cmParseStatement(src string) (cmProp, bool) {
	toks, ok := cmLex(src)
	if !ok {
		return nil, false
	}
	p := &cmParser{toks: toks}
	prop, ok := p.parseProp()
	if !ok || p.peek().kind != cmTokEOF {
		return nil, false
	}
	return prop, true
}

func (p *cmParser) parseType() (string, bool) {
	var parts []string
	for {
		var atom string
		if p.peek().kind == cmTokLParen {
			p.next()
			inner, ok := p.parseType()
			if !ok || p.peek().kind != cmTokRParen {
				return "", false
			}
			p.next()
			atom = "(" + inner + ")"
		} else if p.peek().kind == cmTokIdent {
			atom = p.next().text
		} else {
			return "", false
		}
		parts = append(parts, atom)
		if p.peek().kind == cmTokArrow {
			p.next()
			continue
		}
		break
	}
	return strings.Join(parts, " → "), true
}

func (p *cmParser) parseBinderList() ([]cmBinder, bool) {
	var out []cmBinder
	if p.peek().kind == cmTokLParen {
		for p.peek().kind == cmTokLParen {
			p.next()
			var names []string
			for p.peek().kind == cmTokIdent {
				names = append(names, p.next().text)
			}
			if len(names) == 0 {
				return nil, false
			}
			typ := ""
			if p.peek().kind == cmTokColon {
				p.next()
				t, ok := p.parseType()
				if !ok {
					return nil, false
				}
				typ = t
			}
			if p.peek().kind != cmTokRParen {
				return nil, false
			}
			p.next()
			for _, n := range names {
				out = append(out, cmBinder{Name: n, Type: typ})
			}
		}
		if p.peek().kind != cmTokComma {
			return nil, false
		}
		p.next()
		return out, len(out) > 0
	}
	var names []string
	for p.peek().kind == cmTokIdent {
		names = append(names, p.next().text)
	}
	if len(names) == 0 {
		return nil, false
	}
	typ := ""
	if p.peek().kind == cmTokColon {
		p.next()
		t, ok := p.parseType()
		if !ok {
			return nil, false
		}
		typ = t
	}
	if p.peek().kind != cmTokComma {
		return nil, false
	}
	p.next()
	for _, n := range names {
		out = append(out, cmBinder{Name: n, Type: typ})
	}
	return out, true
}

func (p *cmParser) parseProp() (cmProp, bool) {
	return p.parseIff()
}

func (p *cmParser) parseIff() (cmProp, bool) {
	left, ok := p.parseImp()
	if !ok {
		return nil, false
	}
	if p.peek().kind == cmTokIff {
		p.next()
		right, ok := p.parseIff()
		if !ok {
			return nil, false
		}
		return cmIff{Left: left, Right: right}, true
	}
	return left, true
}

func (p *cmParser) parseImp() (cmProp, bool) {
	if p.peek().kind == cmTokForall {
		p.next()
		binders, ok := p.parseBinderList()
		if !ok {
			return nil, false
		}
		body, ok := p.parseProp()
		if !ok {
			return nil, false
		}
		return cmForall{Binders: binders, Body: body}, true
	}
	if p.peek().kind == cmTokExists {
		p.next()
		binders, ok := p.parseBinderList()
		if !ok {
			return nil, false
		}
		body, ok := p.parseProp()
		if !ok {
			return nil, false
		}
		return cmExists{Binders: binders, Body: body}, true
	}
	left, ok := p.parseOr()
	if !ok {
		return nil, false
	}
	if p.peek().kind == cmTokArrow {
		p.next()
		right, ok := p.parseImp()
		if !ok {
			return nil, false
		}
		return cmImp{Hyp: left, Body: right}, true
	}
	return left, true
}

func (p *cmParser) parseOr() (cmProp, bool) {
	left, ok := p.parseAnd()
	if !ok {
		return nil, false
	}
	if p.peek().kind == cmTokOr {
		p.next()
		right, ok := p.parseOr()
		if !ok {
			return nil, false
		}
		return cmOr{Left: left, Right: right}, true
	}
	return left, true
}

func (p *cmParser) parseAnd() (cmProp, bool) {
	left, ok := p.parseNot()
	if !ok {
		return nil, false
	}
	if p.peek().kind == cmTokAnd {
		p.next()
		right, ok := p.parseAnd()
		if !ok {
			return nil, false
		}
		return cmAnd{Left: left, Right: right}, true
	}
	return left, true
}

func (p *cmParser) parseNot() (cmProp, bool) {
	if p.peek().kind == cmTokNot {
		p.next()
		sub, ok := p.parseNot()
		if !ok {
			return nil, false
		}
		return cmNot{Sub: sub}, true
	}
	return p.parseAtomProp()
}

func (p *cmParser) parseAtomProp() (cmProp, bool) {
	if p.peek().kind == cmTokForall || p.peek().kind == cmTokExists {
		return p.parseImp()
	}

	// Speculatively try parenthesized proposition ONLY when it parses cleanly
	// and is NOT immediately followed by an arithmetic/comparison operator.
	if p.peek().kind == cmTokLParen {
		saved := p.pos
		p.next()
		inner, ok := p.parseProp()
		if ok && p.peek().kind == cmTokRParen {
			p.next()
			nxt := p.peek().kind
			if !cmIsArithOrCmpContinuation(nxt) {
				return inner, true
			}
		}
		p.pos = saved
	}

	// Try expression + comparison operator (or predicate application).
	saved := p.pos
	lhs, ok := p.parseExpr()
	if !ok {
		p.pos = saved
		return nil, false
	}
	if op, isCmp := cmCmpOp(p.peek().kind); isCmp {
		p.next()
		rhs, ok := p.parseExpr()
		if !ok {
			return nil, false
		}
		return cmCmp{Op: op, Left: lhs, Right: rhs}, true
	}

	// Predicate application such as `NoetherPrime p`.
	if call, ok := lhs.(cmCall); ok {
		return cmPred{Name: call.Fn, Args: call.Args}, true
	}
	if v, ok := lhs.(cmVar); ok {
		return cmPred{Name: v.Name}, true
	}

	p.pos = saved
	return nil, false
}

func cmIsArithOrCmpContinuation(k cmTokKind) bool {
	switch k {
	case cmTokPlus, cmTokMinus, cmTokStar, cmTokSlash, cmTokPercent, cmTokCaret,
		cmTokEq, cmTokNeq, cmTokLt, cmTokLe, cmTokGt, cmTokGe, cmTokDvd:
		return true
	}
	return false
}

func cmCmpOp(k cmTokKind) (string, bool) {
	switch k {
	case cmTokEq:
		return "=", true
	case cmTokNeq:
		return "≠", true
	case cmTokLt:
		return "<", true
	case cmTokLe:
		return "≤", true
	case cmTokGt:
		return ">", true
	case cmTokGe:
		return "≥", true
	case cmTokDvd:
		return "∣", true
	}
	return "", false
}

func (p *cmParser) parseExpr() (cmExpr, bool) {
	return p.parseAdd()
}

func (p *cmParser) parseAdd() (cmExpr, bool) {
	left, ok := p.parseMul()
	if !ok {
		return nil, false
	}
	for p.peek().kind == cmTokPlus || p.peek().kind == cmTokMinus {
		op := "+"
		if p.next().kind == cmTokMinus {
			op = "-"
		}
		right, ok := p.parseMul()
		if !ok {
			return nil, false
		}
		left = cmBin{Op: op, Left: left, Right: right}
	}
	return left, true
}

func (p *cmParser) parseMul() (cmExpr, bool) {
	left, ok := p.parseUnary()
	if !ok {
		return nil, false
	}
	for p.peek().kind == cmTokStar || p.peek().kind == cmTokSlash || p.peek().kind == cmTokPercent {
		var op string
		switch p.next().kind {
		case cmTokStar:
			op = "*"
		case cmTokSlash:
			op = "/"
		case cmTokPercent:
			op = "%"
		}
		right, ok := p.parseUnary()
		if !ok {
			return nil, false
		}
		left = cmBin{Op: op, Left: left, Right: right}
	}
	return left, true
}

func (p *cmParser) parseUnary() (cmExpr, bool) {
	if p.peek().kind == cmTokMinus {
		p.next()
		sub, ok := p.parseUnary()
		if !ok {
			return nil, false
		}
		return cmNeg{Sub: sub}, true
	}
	if p.peek().kind == cmTokBang {
		p.next()
		sub, ok := p.parseUnary()
		if !ok {
			return nil, false
		}
		return cmBoolNot{Sub: sub}, true
	}
	if p.peek().kind == cmTokUpArrow {
		p.next()
		sub, ok := p.parsePow()
		if !ok {
			return nil, false
		}
		return cmCast{Sub: sub, Type: ""}, true
	}
	return p.parsePow()
}

func (p *cmParser) parsePow() (cmExpr, bool) {
	base, ok := p.parseApp()
	if !ok {
		return nil, false
	}
	if p.peek().kind == cmTokCaret {
		p.next()
		exp, ok := p.parseUnary()
		if !ok {
			return nil, false
		}
		return cmBin{Op: "^", Left: base, Right: exp}, true
	}
	return base, true
}

func (p *cmParser) parseApp() (cmExpr, bool) {
	if p.peek().kind == cmTokFun {
		return p.parseLam()
	}
	if p.peek().kind == cmTokIf {
		return p.parseIfExpr()
	}
	head, ok := p.parseAtomExpr()
	if !ok {
		return nil, false
	}
	v, isIdent := head.(cmVar)
	if !isIdent {
		return head, true
	}
	var args []cmExpr
	for cmCanStartArg(p.peek().kind) {
		arg, ok := p.parseAtomExpr()
		if !ok {
			return nil, false
		}
		args = append(args, arg)
	}
	if len(args) == 0 {
		return head, true
	}
	return cmCall{Fn: v.Name, Args: args}, true
}

func cmCanStartArg(k cmTokKind) bool {
	return k == cmTokIdent || k == cmTokInt || k == cmTokLParen || k == cmTokUpArrow
}

func (p *cmParser) parseLam() (cmExpr, bool) {
	p.next() // fun
	var params []cmBinder
	for {
		if p.peek().kind == cmTokLParen {
			p.next()
			var names []string
			for p.peek().kind == cmTokIdent {
				names = append(names, p.next().text)
			}
			if len(names) == 0 {
				return nil, false
			}
			typ := ""
			if p.peek().kind == cmTokColon {
				p.next()
				t, ok := p.parseType()
				if !ok {
					return nil, false
				}
				typ = t
			}
			if p.peek().kind != cmTokRParen {
				return nil, false
			}
			p.next()
			for _, n := range names {
				params = append(params, cmBinder{Name: n, Type: typ})
			}
		} else if p.peek().kind == cmTokIdent {
			params = append(params, cmBinder{Name: p.next().text})
		} else {
			break
		}
	}
	if len(params) == 0 || p.peek().kind != cmTokFatArrow {
		return nil, false
	}
	p.next() // => or ↦
	body, ok := p.parseExpr()
	if !ok {
		return nil, false
	}
	return cmLam{Params: params, Body: body}, true
}

func (p *cmParser) parseIfExpr() (cmExpr, bool) {
	p.next() // if
	saved := p.pos
	var condProp cmProp
	var condExpr cmExpr
	if ce, ok := p.parseExpr(); ok && p.peek().kind == cmTokThen {
		condExpr = ce
	} else {
		p.pos = saved
		cp, ok := p.parseProp()
		if !ok || p.peek().kind != cmTokThen {
			return nil, false
		}
		condProp = cp
	}
	p.next() // then
	th, ok := p.parseExpr()
	if !ok || p.peek().kind != cmTokElse {
		return nil, false
	}
	p.next() // else
	el, ok := p.parseExpr()
	if !ok {
		return nil, false
	}
	return cmIfExpr{CondProp: condProp, CondExpr: condExpr, ThenExpr: th, ElseExpr: el}, true
}

func (p *cmParser) parseAtomExpr() (cmExpr, bool) {
	t := p.peek()
	switch t.kind {
	case cmTokInt:
		p.next()
		val, ok := new(big.Int).SetString(t.text, 10)
		if !ok {
			return nil, false
		}
		return cmIntLit{Val: val}, true
	case cmTokIdent:
		p.next()
		if t.text == "true" {
			return cmBoolLit{Val: true}, true
		}
		if t.text == "false" {
			return cmBoolLit{Val: false}, true
		}
		return cmVar{Name: t.text}, true
	case cmTokUpArrow:
		p.next()
		sub, ok := p.parseAtomExpr()
		if !ok {
			return nil, false
		}
		return cmCast{Sub: sub, Type: ""}, true
	case cmTokLParen:
		p.next()
		inner, ok := p.parseExpr()
		if !ok {
			return nil, false
		}
		if p.peek().kind == cmTokColon {
			p.next()
			typ, ok := p.parseType()
			if !ok || p.peek().kind != cmTokRParen {
				return nil, false
			}
			p.next()
			return cmCast{Sub: inner, Type: typ}, true
		}
		if p.peek().kind != cmTokRParen {
			return nil, false
		}
		p.next()
		return inner, true
	}
	return nil, false
}

// ============================================================================
// Prenex Flattening, Free Variables, Equality & Rendering
// ============================================================================

type cmFlatStmt struct {
	Binders []cmBinder
	Hyps    []cmProp
	Goal    cmProp
}

func cmFlatten(p cmProp) cmFlatStmt {
	var flat cmFlatStmt
	cur := p
	for {
		fa, ok := cur.(cmForall)
		if !ok {
			break
		}
		flat.Binders = append(flat.Binders, fa.Binders...)
		cur = fa.Body
	}
	for {
		imp, ok := cur.(cmImp)
		if !ok {
			break
		}
		flat.Hyps = append(flat.Hyps, imp.Hyp)
		cur = imp.Body
	}
	flat.Goal = cur
	return flat
}

func cmBinderTypeMap(binders []cmBinder) map[string]string {
	m := make(map[string]string, len(binders))
	for _, b := range binders {
		m[b.Name] = cmStripOuterParens(b.Type)
	}
	return m
}

func cmFreeVarsExpr(e cmExpr, bound map[string]bool, out map[string]bool) {
	if e == nil {
		return
	}
	switch n := e.(type) {
	case cmIntLit, cmBoolLit:
		return
	case cmVar:
		if !bound[n.Name] {
			out[n.Name] = true
		}
	case cmNeg:
		cmFreeVarsExpr(n.Sub, bound, out)
	case cmBoolNot:
		cmFreeVarsExpr(n.Sub, bound, out)
	case cmCast:
		cmFreeVarsExpr(n.Sub, bound, out)
	case cmBin:
		cmFreeVarsExpr(n.Left, bound, out)
		cmFreeVarsExpr(n.Right, bound, out)
	case cmCall:
		if !bound[n.Fn] {
			out[n.Fn] = true
		}
		for _, a := range n.Args {
			cmFreeVarsExpr(a, bound, out)
		}
	case cmLam:
		nb := make(map[string]bool, len(bound)+len(n.Params))
		for k, v := range bound {
			nb[k] = v
		}
		for _, p := range n.Params {
			nb[p.Name] = true
		}
		cmFreeVarsExpr(n.Body, nb, out)
	case cmIfExpr:
		if n.CondProp != nil {
			cmFreeVarsProp(n.CondProp, bound, out)
		}
		if n.CondExpr != nil {
			cmFreeVarsExpr(n.CondExpr, bound, out)
		}
		cmFreeVarsExpr(n.ThenExpr, bound, out)
		cmFreeVarsExpr(n.ElseExpr, bound, out)
	}
}

func cmFreeVarsProp(p cmProp, bound map[string]bool, out map[string]bool) {
	if p == nil {
		return
	}
	switch n := p.(type) {
	case cmForall:
		nb := make(map[string]bool, len(bound)+len(n.Binders))
		for k, v := range bound {
			nb[k] = v
		}
		for _, b := range n.Binders {
			nb[b.Name] = true
		}
		cmFreeVarsProp(n.Body, nb, out)
	case cmExists:
		nb := make(map[string]bool, len(bound)+len(n.Binders))
		for k, v := range bound {
			nb[k] = v
		}
		for _, b := range n.Binders {
			nb[b.Name] = true
		}
		cmFreeVarsProp(n.Body, nb, out)
	case cmImp:
		cmFreeVarsProp(n.Hyp, bound, out)
		cmFreeVarsProp(n.Body, bound, out)
	case cmIff:
		cmFreeVarsProp(n.Left, bound, out)
		cmFreeVarsProp(n.Right, bound, out)
	case cmAnd:
		cmFreeVarsProp(n.Left, bound, out)
		cmFreeVarsProp(n.Right, bound, out)
	case cmOr:
		cmFreeVarsProp(n.Left, bound, out)
		cmFreeVarsProp(n.Right, bound, out)
	case cmNot:
		cmFreeVarsProp(n.Sub, bound, out)
	case cmCmp:
		cmFreeVarsExpr(n.Left, bound, out)
		cmFreeVarsExpr(n.Right, bound, out)
	case cmPred:
		if !bound[n.Name] {
			out[n.Name] = true
		}
		for _, a := range n.Args {
			cmFreeVarsExpr(a, bound, out)
		}
	}
}

func cmPropBinderVars(p cmProp, binderSet map[string]bool) map[string]bool {
	raw := make(map[string]bool)
	cmFreeVarsProp(p, nil, raw)
	out := make(map[string]bool)
	for v := range raw {
		if binderSet[v] {
			out[v] = true
		}
	}
	return out
}

func cmExprBinderVars(e cmExpr, binderSet map[string]bool) map[string]bool {
	raw := make(map[string]bool)
	cmFreeVarsExpr(e, nil, raw)
	out := make(map[string]bool)
	for v := range raw {
		if binderSet[v] {
			out[v] = true
		}
	}
	return out
}

func cmExprEqual(a, b cmExpr) bool {
	if a == nil || b == nil {
		return a == b
	}
	switch x := a.(type) {
	case cmIntLit:
		y, ok := b.(cmIntLit)
		return ok && x.Val.Cmp(y.Val) == 0
	case cmBoolLit:
		y, ok := b.(cmBoolLit)
		return ok && x.Val == y.Val
	case cmVar:
		y, ok := b.(cmVar)
		return ok && x.Name == y.Name
	case cmNeg:
		y, ok := b.(cmNeg)
		return ok && cmExprEqual(x.Sub, y.Sub)
	case cmBoolNot:
		y, ok := b.(cmBoolNot)
		return ok && cmExprEqual(x.Sub, y.Sub)
	case cmCast:
		y, ok := b.(cmCast)
		return ok && x.Type == y.Type && cmExprEqual(x.Sub, y.Sub)
	case cmBin:
		y, ok := b.(cmBin)
		return ok && x.Op == y.Op && cmExprEqual(x.Left, y.Left) && cmExprEqual(x.Right, y.Right)
	case cmCall:
		y, ok := b.(cmCall)
		if !ok || x.Fn != y.Fn || len(x.Args) != len(y.Args) {
			return false
		}
		for i := range x.Args {
			if !cmExprEqual(x.Args[i], y.Args[i]) {
				return false
			}
		}
		return true
	case cmLam:
		y, ok := b.(cmLam)
		if !ok || len(x.Params) != len(y.Params) {
			return false
		}
		for i := range x.Params {
			if x.Params[i] != y.Params[i] {
				return false
			}
		}
		return cmExprEqual(x.Body, y.Body)
	case cmIfExpr:
		y, ok := b.(cmIfExpr)
		if !ok {
			return false
		}
		if (x.CondProp == nil) != (y.CondProp == nil) {
			return false
		}
		if x.CondProp != nil && cmRenderProp(x.CondProp, nil) != cmRenderProp(y.CondProp, nil) {
			return false
		}
		return cmExprEqual(x.CondExpr, y.CondExpr) &&
			cmExprEqual(x.ThenExpr, y.ThenExpr) &&
			cmExprEqual(x.ElseExpr, y.ElseExpr)
	}
	return false
}

func cmStripOuterParens(s string) string {
	s = strings.TrimSpace(s)
	for len(s) >= 2 && s[0] == '(' && s[len(s)-1] == ')' {
		depth := 0
		wrapsWhole := true
		for i := 0; i < len(s); i++ {
			switch s[i] {
			case '(':
				depth++
			case ')':
				depth--
				if depth == 0 && i < len(s)-1 {
					wrapsWhole = false
				}
			}
			if !wrapsWhole {
				break
			}
		}
		if !wrapsWhole || depth != 0 {
			break
		}
		s = strings.TrimSpace(s[1 : len(s)-1])
	}
	return s
}

func cmSplitArrowType(typ string) []string {
	typ = cmStripOuterParens(typ)
	if typ == "" {
		return nil
	}
	var parts []string
	depth := 0
	start := 0
	for i := 0; i < len(typ); {
		switch typ[i] {
		case '(', '[', '{':
			depth++
			i++
		case ')', ']', '}':
			if depth > 0 {
				depth--
			}
			i++
		default:
			if depth == 0 && strings.HasPrefix(typ[i:], "→") {
				parts = append(parts, cmStripOuterParens(typ[start:i]))
				i += len("→")
				start = i
			} else if depth == 0 && strings.HasPrefix(typ[i:], "->") {
				parts = append(parts, cmStripOuterParens(typ[start:i]))
				i += 2
				start = i
			} else {
				i++
			}
		}
	}
	tail := cmStripOuterParens(typ[start:])
	if len(parts) > 0 && tail != "" {
		// Right-associativity of `→`: flatten parenthesized codomains like `Nat → (Int → Nat)`.
		if tailParts := cmSplitArrowType(tail); len(tailParts) > 1 {
			return append(parts, tailParts...)
		}
	}
	parts = append(parts, tail)
	return parts
}

func cmTypeReturnType(typ string, numArgs int) string {
	parts := cmSplitArrowType(typ)
	if numArgs < 0 || numArgs >= len(parts) {
		return ""
	}
	if numArgs == len(parts)-1 {
		return cmStripOuterParens(parts[numArgs])
	}
	return strings.Join(parts[numArgs:], " → ")
}

func cmTypeArgType(typ string, argIdx int) string {
	parts := cmSplitArrowType(typ)
	if argIdx < 0 || argIdx >= len(parts)-1 {
		return ""
	}
	return cmStripOuterParens(parts[argIdx])
}

type cmFnSig struct {
	Params []string // exact arg domains: "Nat", "Int", or "" (higher-order/other)
	Ret    string   // exact return type: "Nat", "Int", or ""
}

// cmKnownFnSigs is an explicit parameter & return-type allowlist for Noether
// core definitions and Lean 4 core Nat/Int functions (replacing blanket prefix
// heuristics that can misclassify Nat-taking or Nat-returning Int.* functions).
var cmKnownFnSigs = map[string]cmFnSig{
	"noetherFib":    {Params: []string{"Nat"}, Ret: "Nat"},
	"noetherFact":   {Params: []string{"Nat"}, Ret: "Nat"},
	"noetherChoose": {Params: []string{"Nat", "Nat"}, Ret: "Nat"},
	"noetherSum":    {Params: []string{"", "Nat"}, Ret: "Nat"},
	"noetherDeg":    {Params: []string{"", "Nat", "Nat"}, Ret: "Nat"},
	"noetherDegSum": {Params: []string{"", "Nat"}, Ret: "Nat"},

	"Nat.gcd":  {Params: []string{"Nat", "Nat"}, Ret: "Nat"},
	"Nat.lcm":  {Params: []string{"Nat", "Nat"}, Ret: "Nat"},
	"Nat.succ": {Params: []string{"Nat"}, Ret: "Nat"},
	"Nat.pred": {Params: []string{"Nat"}, Ret: "Nat"},
	"Nat.add":  {Params: []string{"Nat", "Nat"}, Ret: "Nat"},
	"Nat.sub":  {Params: []string{"Nat", "Nat"}, Ret: "Nat"},
	"Nat.mul":  {Params: []string{"Nat", "Nat"}, Ret: "Nat"},
	"Nat.div":  {Params: []string{"Nat", "Nat"}, Ret: "Nat"},
	"Nat.mod":  {Params: []string{"Nat", "Nat"}, Ret: "Nat"},
	"Nat.pow":  {Params: []string{"Nat", "Nat"}, Ret: "Nat"},
	"Nat.min":  {Params: []string{"Nat", "Nat"}, Ret: "Nat"},
	"Nat.max":  {Params: []string{"Nat", "Nat"}, Ret: "Nat"},

	"Int.ofNat":     {Params: []string{"Nat"}, Ret: "Int"},
	"Int.negSucc":   {Params: []string{"Nat"}, Ret: "Int"},
	"Int.subNatNat": {Params: []string{"Nat", "Nat"}, Ret: "Int"},
	"Int.natAbs":    {Params: []string{"Int"}, Ret: "Nat"},
	"Int.toNat":     {Params: []string{"Int"}, Ret: "Nat"},
	"Int.gcd":       {Params: []string{"Int", "Int"}, Ret: "Nat"},
	"Int.neg":       {Params: []string{"Int"}, Ret: "Int"},
	"Int.abs":       {Params: []string{"Int"}, Ret: "Int"},
	"Int.add":       {Params: []string{"Int", "Int"}, Ret: "Int"},
	"Int.sub":       {Params: []string{"Int", "Int"}, Ret: "Int"},
	"Int.mul":       {Params: []string{"Int", "Int"}, Ret: "Int"},
	"Int.ediv":      {Params: []string{"Int", "Int"}, Ret: "Int"},
	"Int.emod":      {Params: []string{"Int", "Int"}, Ret: "Int"},
	"Int.tdiv":      {Params: []string{"Int", "Int"}, Ret: "Int"},
	"Int.tmod":      {Params: []string{"Int", "Int"}, Ret: "Int"},
	"Int.pow":       {Params: []string{"Int", "Nat"}, Ret: "Int"},
	"Int.min":       {Params: []string{"Int", "Int"}, Ret: "Int"},
	"Int.max":       {Params: []string{"Int", "Int"}, Ret: "Int"},
}

// cmIsPureNumeralExpr reports whether e is a nonnegative literal numeral (or
// sum/product of literals with no subtraction, casts, variables, or calls).
func cmIsPureNumeralExpr(e cmExpr) bool {
	switch n := e.(type) {
	case cmIntLit:
		return n.Val != nil && n.Val.Sign() >= 0
	case cmBin:
		if n.Op == "+" || n.Op == "*" {
			return cmIsPureNumeralExpr(n.Left) && cmIsPureNumeralExpr(n.Right)
		}
	}
	return false
}

// cmIsPureNatGroundExpr reports whether e is a closed ground expression using
// exclusively integer literals, Nat casts, arithmetic operators, and Noether's
// ground-evaluable Nat functions (no variables, Int casts, unary `-`, or unknown calls).
func cmIsPureNatGroundExpr(e cmExpr) bool {
	return cmIsPureNatGroundExprBound(e, nil)
}

func cmIsPureNatGroundExprBound(e cmExpr, bound map[string]bool) bool {
	switch n := e.(type) {
	case cmIntLit:
		return n.Val != nil && n.Val.Sign() >= 0
	case cmVar:
		return bound[n.Name]
	case cmCast:
		return cmStripOuterParens(n.Type) == "Nat" && cmIsPureNatGroundExprBound(n.Sub, bound)
	case cmBin:
		return cmIsPureNatGroundExprBound(n.Left, bound) && cmIsPureNatGroundExprBound(n.Right, bound)
	case cmCall:
		switch n.Fn {
		case "noetherFib", "noetherFact":
			return len(n.Args) == 1 && cmIsPureNatGroundExprBound(n.Args[0], bound)
		case "noetherChoose", "Nat.gcd":
			return len(n.Args) == 2 && cmIsPureNatGroundExprBound(n.Args[0], bound) && cmIsPureNatGroundExprBound(n.Args[1], bound)
		case "noetherSum":
			if len(n.Args) != 2 || !cmIsPureNatGroundExprBound(n.Args[1], bound) {
				return false
			}
			lam, ok := n.Args[0].(cmLam)
			if !ok || len(lam.Params) != 1 {
				return false
			}
			nb := cmCloneBoolMap(bound)
			nb[lam.Params[0].Name] = true
			return cmIsPureNatGroundExprBound(lam.Body, nb)
		}
	}
	return false
}

// cmInferExprType returns the inferred Lean type ("Nat", "Int", "Bool", or ""
// when polymorphic/unknown) of expression e under binder types btypes.
func cmInferExprType(e cmExpr, btypes map[string]string) string {
	if e == nil {
		return ""
	}
	switch n := e.(type) {
	case cmIntLit:
		return ""
	case cmBoolLit, cmBoolNot:
		return "Bool"
	case cmVar:
		if btypes != nil {
			return cmStripOuterParens(btypes[n.Name])
		}
		return ""
	case cmNeg:
		return "Int"
	case cmCast:
		if n.Type == "" {
			return "Int"
		}
		return cmStripOuterParens(n.Type)
	case cmBin:
		lt := cmInferExprType(n.Left, btypes)
		if n.Op == "^" {
			if lt == "Int" || lt == "Nat" {
				return lt
			}
			return ""
		}
		rt := cmInferExprType(n.Right, btypes)
		if lt == "Int" || rt == "Int" {
			return "Int"
		}
		if lt == "Nat" && rt == "Nat" {
			return "Nat"
		}
		if (lt == "Nat" && cmIsPureNumeralExpr(n.Right)) || (rt == "Nat" && cmIsPureNumeralExpr(n.Left)) {
			return "Nat"
		}
		return ""
	case cmCall:
		if sig, ok := cmKnownFnSigs[n.Fn]; ok {
			if len(n.Args) == len(sig.Params) {
				return sig.Ret
			}
			return ""
		}
		if btypes != nil {
			if bt, ok := btypes[n.Fn]; ok {
				return cmTypeReturnType(bt, len(n.Args))
			}
		}
		return ""
	case cmLam:
		return cmInferExprType(n.Body, btypes)
	case cmIfExpr:
		tt := cmInferExprType(n.ThenExpr, btypes)
		et := cmInferExprType(n.ElseExpr, btypes)
		if tt == "Int" || et == "Int" {
			return "Int"
		}
		if tt == "Nat" && et == "Nat" {
			return "Nat"
		}
		if (tt == "Nat" && cmIsPureNumeralExpr(n.ElseExpr)) || (et == "Nat" && cmIsPureNumeralExpr(n.ThenExpr)) {
			return "Nat"
		}
		return ""
	}
	return ""
}

func cmInferExprIsInt(e cmExpr, btypes map[string]string) bool {
	return cmInferExprType(e, btypes) == "Int"
}

// cmCallArgDomain returns the 3-valued expected numeric domain ("Nat", "Int",
// or "" when unknown) of argument argIdx in a call to fn.
func cmCallArgDomain(fn string, argIdx int, btypes map[string]string) string {
	if sig, ok := cmKnownFnSigs[fn]; ok {
		if argIdx >= 0 && argIdx < len(sig.Params) {
			pt := sig.Params[argIdx]
			if pt == "Nat" || pt == "Int" {
				return pt
			}
		}
		return ""
	}
	if btypes != nil {
		if bt, ok := btypes[fn]; ok {
			pt := cmTypeArgType(bt, argIdx)
			if pt == "Nat" || pt == "Int" {
				return pt
			}
		}
	}
	return ""
}

// cmInferCmpDomain returns the 3-valued numeric domain ("Nat", "Int", or ""
// when unknown/ambiguous) shared by both sides of a comparison `l op r`.
func cmInferCmpDomain(l, r cmExpr, btypes map[string]string) string {
	lt := cmInferExprType(l, btypes)
	rt := cmInferExprType(r, btypes)
	if lt == "Int" || rt == "Int" {
		return "Int"
	}
	if lt == "Nat" && rt == "Nat" {
		return "Nat"
	}
	if (lt == "Nat" && cmIsPureNumeralExpr(r)) || (rt == "Nat" && cmIsPureNumeralExpr(l)) {
		return "Nat"
	}
	if cmIsPureNatGroundExpr(l) && cmIsPureNatGroundExpr(r) {
		return "Nat"
	}
	return ""
}

func cmExprPrec(e cmExpr) int {
	switch n := e.(type) {
	case cmIntLit, cmBoolLit, cmVar, cmCast:
		return 100
	case cmCall:
		return 80
	case cmBin:
		switch n.Op {
		case "^":
			return 70
		case "*", "/", "%":
			return 50
		case "+", "-":
			return 40
		}
	case cmNeg, cmBoolNot:
		return 60
	case cmLam, cmIfExpr:
		return 10
	}
	return 0
}

func cmRenderExpr(e cmExpr, varMap map[string]string) string {
	return cmRenderExprPrec(e, 0, varMap, nil)
}

func cmRenderExprPrec(e cmExpr, minPrec int, varMap map[string]string, shadowed map[string]bool) string {
	if e == nil {
		return ""
	}
	var s string
	prec := cmExprPrec(e)
	switch n := e.(type) {
	case cmIntLit:
		s = n.Val.String()
	case cmBoolLit:
		if n.Val {
			s = "true"
		} else {
			s = "false"
		}
	case cmVar:
		if !shadowed[n.Name] && varMap != nil {
			if mapped, ok := varMap[n.Name]; ok {
				s = mapped
			} else {
				s = n.Name
			}
		} else {
			s = n.Name
		}
	case cmNeg:
		sub := cmRenderExprPrec(n.Sub, 65, varMap, shadowed)
		s = "-" + sub
	case cmBoolNot:
		sub := cmRenderExprPrec(n.Sub, 85, varMap, shadowed)
		s = "!" + sub
	case cmCast:
		if n.Type == "" {
			s = "↑" + cmRenderExprPrec(n.Sub, 85, varMap, shadowed)
		} else {
			s = fmt.Sprintf("(%s : %s)", cmRenderExprPrec(n.Sub, 0, varMap, shadowed), n.Type)
		}
	case cmBin:
		switch n.Op {
		case "^":
			l := cmRenderExprPrec(n.Left, 71, varMap, shadowed)
			r := cmRenderExprPrec(n.Right, 70, varMap, shadowed)
			s = l + " ^ " + r
		case "*", "/", "%":
			l := cmRenderExprPrec(n.Left, 50, varMap, shadowed)
			r := cmRenderExprPrec(n.Right, 51, varMap, shadowed)
			s = fmt.Sprintf("%s %s %s", l, n.Op, r)
		case "+":
			l := cmRenderExprPrec(n.Left, 40, varMap, shadowed)
			rPrec := 40
			if rb, ok := n.Right.(cmBin); ok && rb.Op == "-" {
				rPrec = 41
			}
			r := cmRenderExprPrec(n.Right, rPrec, varMap, shadowed)
			s = l + " + " + r
		case "-":
			l := cmRenderExprPrec(n.Left, 40, varMap, shadowed)
			r := cmRenderExprPrec(n.Right, 41, varMap, shadowed)
			s = l + " - " + r
		}
	case cmCall:
		fn := n.Fn
		if !shadowed[fn] && varMap != nil {
			if mapped, ok := varMap[fn]; ok {
				fn = mapped
			}
		}
		var sb strings.Builder
		sb.WriteString(fn)
		for _, a := range n.Args {
			sb.WriteByte(' ')
			sb.WriteString(cmRenderExprPrec(a, 85, varMap, shadowed))
		}
		s = sb.String()
	case cmLam:
		ns := cmCloneBoolMap(shadowed)
		var parts []string
		for _, p := range n.Params {
			ns[p.Name] = true
			if p.Type != "" {
				parts = append(parts, fmt.Sprintf("(%s : %s)", p.Name, p.Type))
			} else {
				parts = append(parts, p.Name)
			}
		}
		s = fmt.Sprintf("fun %s => %s", strings.Join(parts, " "), cmRenderExprPrec(n.Body, 0, varMap, ns))
	case cmIfExpr:
		var cond string
		if n.CondProp != nil {
			cond = cmRenderPropCtx(n.CondProp, 0, varMap, shadowed)
		} else {
			cond = cmRenderExprPrec(n.CondExpr, 0, varMap, shadowed)
		}
		s = fmt.Sprintf("if %s then %s else %s", cond,
			cmRenderExprPrec(n.ThenExpr, 0, varMap, shadowed),
			cmRenderExprPrec(n.ElseExpr, 0, varMap, shadowed))
	}
	if prec < minPrec {
		return "(" + s + ")"
	}
	return s
}

func cmPropPrec(p cmProp) int {
	switch p.(type) {
	case cmForall, cmExists:
		return 10
	case cmIff:
		return 20
	case cmImp:
		return 25
	case cmOr:
		return 30
	case cmAnd:
		return 35
	case cmNot:
		return 40
	case cmCmp, cmPred:
		return 50
	}
	return 0
}

func cmRenderProp(p cmProp, varMap map[string]string) string {
	return cmRenderPropCtx(p, 0, varMap, nil)
}

func cmRenderPropCtx(p cmProp, minPrec int, varMap map[string]string, shadowed map[string]bool) string {
	if p == nil {
		return ""
	}
	prec := cmPropPrec(p)
	var s string
	switch n := p.(type) {
	case cmForall:
		ns := cmCloneBoolMap(shadowed)
		for _, b := range n.Binders {
			ns[b.Name] = true
		}
		s = cmRenderBinders("∀", n.Binders) + ", " + cmRenderPropCtx(n.Body, 0, varMap, ns)
	case cmExists:
		ns := cmCloneBoolMap(shadowed)
		for _, b := range n.Binders {
			ns[b.Name] = true
		}
		s = cmRenderBinders("∃", n.Binders) + ", " + cmRenderPropCtx(n.Body, 0, varMap, ns)
	case cmIff:
		l := cmRenderPropCtx(n.Left, 21, varMap, shadowed)
		r := cmRenderPropCtx(n.Right, 20, varMap, shadowed)
		s = l + " ↔ " + r
	case cmImp:
		l := cmRenderPropCtx(n.Hyp, 26, varMap, shadowed)
		r := cmRenderPropCtx(n.Body, 25, varMap, shadowed)
		s = l + " → " + r
	case cmOr:
		l := cmRenderPropCtx(n.Left, 31, varMap, shadowed)
		r := cmRenderPropCtx(n.Right, 30, varMap, shadowed)
		s = l + " ∨ " + r
	case cmAnd:
		l := cmRenderPropCtx(n.Left, 36, varMap, shadowed)
		r := cmRenderPropCtx(n.Right, 35, varMap, shadowed)
		s = l + " ∧ " + r
	case cmNot:
		sub := cmRenderPropCtx(n.Sub, 45, varMap, shadowed)
		s = "¬" + sub
	case cmCmp:
		lMin, rMin := 0, 0
		if n.Op == "∣" {
			// Parenthesize compound LHS/RHS on divisibility for unambiguous Lean parsing.
			if _, isBin := n.Left.(cmBin); isBin {
				lMin = 60
			} else if _, isNeg := n.Left.(cmNeg); isNeg {
				lMin = 61
			}
			if _, isBin := n.Right.(cmBin); isBin {
				rMin = 60
			}
		}
		l := cmRenderExprPrec(n.Left, lMin, varMap, shadowed)
		r := cmRenderExprPrec(n.Right, rMin, varMap, shadowed)
		s = fmt.Sprintf("%s %s %s", l, n.Op, r)
	case cmPred:
		predName := n.Name
		if !shadowed[predName] && varMap != nil {
			if mapped, ok := varMap[predName]; ok {
				predName = mapped
			}
		}
		if len(n.Args) == 0 {
			s = predName
		} else {
			var sb strings.Builder
			sb.WriteString(predName)
			for _, a := range n.Args {
				sb.WriteByte(' ')
				sb.WriteString(cmRenderExprPrec(a, 85, varMap, shadowed))
			}
			s = sb.String()
		}
	}
	if prec < minPrec {
		return "(" + s + ")"
	}
	return s
}

func cmRenderBinders(quant string, binders []cmBinder) string {
	if len(binders) == 0 {
		return ""
	}
	// If all binders share one simple atomic type (no arrows), use compact `∀ a b : Nat`.
	firstType := binders[0].Type
	allSameSimple := firstType != "" && !strings.Contains(firstType, "→") && !strings.Contains(firstType, " ")
	if allSameSimple {
		for _, b := range binders[1:] {
			if b.Type != firstType {
				allSameSimple = false
				break
			}
		}
	}
	if allSameSimple {
		names := make([]string, len(binders))
		for i, b := range binders {
			names[i] = b.Name
		}
		return fmt.Sprintf("%s %s : %s", quant, strings.Join(names, " "), firstType)
	}

	// If all binders have empty types, use `∀ u v`.
	allUntyped := true
	for _, b := range binders {
		if b.Type != "" {
			allUntyped = false
			break
		}
	}
	if allUntyped {
		names := make([]string, len(binders))
		for i, b := range binders {
			names[i] = b.Name
		}
		return fmt.Sprintf("%s %s", quant, strings.Join(names, " "))
	}

	// Otherwise group consecutive binders with identical types in parentheses.
	var groups []string
	for i := 0; i < len(binders); {
		j := i + 1
		for j < len(binders) && binders[j].Type == binders[i].Type {
			j++
		}
		names := make([]string, j-i)
		for k := i; k < j; k++ {
			names[k-i] = binders[k].Name
		}
		if binders[i].Type != "" {
			groups = append(groups, fmt.Sprintf("(%s : %s)", strings.Join(names, " "), binders[i].Type))
		} else {
			groups = append(groups, strings.Join(names, " "))
		}
		i = j
	}
	return quant + " " + strings.Join(groups, " ")
}

func cmRenderFlatStmt(binders []cmBinder, hyps []cmProp, goal cmProp) string {
	var sb strings.Builder
	if len(binders) > 0 {
		sb.WriteString(cmRenderBinders("∀", binders))
		sb.WriteString(", ")
	}
	for _, h := range hyps {
		sb.WriteString(cmRenderPropCtx(h, 26, nil, nil))
		sb.WriteString(" → ")
	}
	sb.WriteString(cmRenderPropCtx(goal, 0, nil, nil))
	return sb.String()
}

func cmCloneBoolMap(m map[string]bool) map[string]bool {
	out := make(map[string]bool, len(m))
	for k, v := range m {
		out[k] = v
	}
	return out
}

// ============================================================================
// Sub-Goal Projection, Probing, Variable Hygiene & Proof Assembly
// ============================================================================

type cmSolvedSub struct {
	Stmt       string
	Tactic     string
	SubLemmas  []string
	Engines    []string
	BinderIdxs []int
	HypIdxs    []int
}

func cmProjectSubStmt(binders []cmBinder, hyps []cmProp, hypMask []bool, subGoal cmProp) (string, []int, []int) {
	binderSet := make(map[string]bool, len(binders))
	for _, b := range binders {
		binderSet[b.Name] = true
	}
	usedVars := cmPropBinderVars(subGoal, binderSet)
	var keptHyps []cmProp
	var usedHypIdxs []int
	for i, h := range hyps {
		if i < len(hypMask) && hypMask[i] {
			keptHyps = append(keptHyps, h)
			usedHypIdxs = append(usedHypIdxs, i)
			for v := range cmPropBinderVars(h, binderSet) {
				usedVars[v] = true
			}
		}
	}
	var keptBinders []cmBinder
	var usedBinderIdxs []int
	for i, b := range binders {
		if usedVars[b.Name] {
			keptBinders = append(keptBinders, b)
			usedBinderIdxs = append(usedBinderIdxs, i)
		}
	}
	return cmRenderFlatStmt(keptBinders, keptHyps, subGoal), usedBinderIdxs, usedHypIdxs
}

func cmBuildCandidateHypMasks(binders []cmBinder, hyps []cmProp, subGoal cmProp) [][]bool {
	n := len(hyps)
	if n == 0 {
		return [][]bool{{}}
	}
	binderSet := make(map[string]bool, len(binders))
	for _, b := range binders {
		binderSet[b.Name] = true
	}
	goalVars := cmPropBinderVars(subGoal, binderSet)
	hypVars := make([]map[string]bool, n)
	for i, h := range hyps {
		hypVars[i] = cmPropBinderVars(h, binderSet)
	}

	var masks [][]bool
	seen := make(map[string]bool)
	addMask := func(m []bool) {
		var key strings.Builder
		for _, b := range m {
			if b {
				key.WriteByte('1')
			} else {
				key.WriteByte('0')
			}
		}
		k := key.String()
		if !seen[k] {
			seen[k] = true
			cp := make([]bool, len(m))
			copy(cp, m)
			masks = append(masks, cp)
		}
	}

	// 1. Subset mask: all hyps whose free binder vars are a subset of goalVars (and intersect goalVars).
	subMask := make([]bool, n)
	for i := 0; i < n; i++ {
		if len(hypVars[i]) == 0 {
			continue
		}
		allIn := true
		for v := range hypVars[i] {
			if !goalVars[v] {
				allIn = false
				break
			}
		}
		if allIn {
			subMask[i] = true
		}
	}
	addMask(subMask)

	// 2. Transitive closure mask: hyps sharing a variable transitively with goalVars.
	transVars := cmCloneBoolMap(goalVars)
	transMask := make([]bool, n)
	changed := true
	for changed {
		changed = false
		for i := 0; i < n; i++ {
			if transMask[i] {
				continue
			}
			shares := false
			for v := range hypVars[i] {
				if transVars[v] {
					shares = true
					break
				}
			}
			if shares {
				transMask[i] = true
				for v := range hypVars[i] {
					if !transVars[v] {
						transVars[v] = true
						changed = true
					}
				}
			}
		}
	}
	addMask(transMask)

	// 3. Empty mask (strongest possible sub-lemma — zero hypotheses).
	addMask(make([]bool, n))

	// Collect all transitively relevant hyp indices for structured subset search.
	var transIdxs []int
	for i := 0; i < n; i++ {
		if transMask[i] {
			transIdxs = append(transIdxs, i)
		}
	}

	// 4. Drop-1 from subMask and transMask.
	for _, base := range [][]bool{subMask, transMask} {
		for i := 0; i < n; i++ {
			if base[i] {
				m := make([]bool, n)
				copy(m, base)
				m[i] = false
				addMask(m)
			}
		}
	}

	// 5. Singletons from transIdxs.
	for _, i := range transIdxs {
		m := make([]bool, n)
		m[i] = true
		addMask(m)
	}

	// 6. Pairs from transIdxs (when bounded).
	if len(transIdxs) <= 8 {
		for a := 0; a < len(transIdxs); a++ {
			for b := a + 1; b < len(transIdxs); b++ {
				m := make([]bool, n)
				m[transIdxs[a]] = true
				m[transIdxs[b]] = true
				addMask(m)
			}
		}
	}

	// 7. Remaining subsets when len(transIdxs) <= 5.
	if len(transIdxs) <= 5 && len(transIdxs) >= 3 {
		total := 1 << len(transIdxs)
		for bit := total - 1; bit >= 1; bit-- {
			m := make([]bool, n)
			for j, idx := range transIdxs {
				if (bit>>j)&1 == 1 {
					m[idx] = true
				}
			}
			addMask(m)
		}
	}
	return masks
}

func cmSolveProjectedSubgoal(binders []cmBinder, hyps []cmProp, subGoal cmProp, depth int, allowRecursive bool) (cmSolvedSub, bool) {
	masks := cmBuildCandidateHypMasks(binders, hyps, subGoal)

	// Pass 1: Atomic probes across candidate hypothesis projections.
	for _, mask := range masks {
		subStmt, bIdxs, hIdxs := cmProjectSubStmt(binders, hyps, mask, subGoal)
		if ValidateLeanStatement(subStmt) != nil {
			continue
		}
		if hit, ok := composeAtomicProbe(subStmt); ok {
			return cmSolvedSub{
				Stmt:       subStmt,
				Tactic:     hit.Tactic,
				SubLemmas:  []string{subStmt},
				Engines:    []string{hit.Engine},
				BinderIdxs: bIdxs,
				HypIdxs:    hIdxs,
			}, true
		}
	}

	// Pass 2: Recursive composition (strictly bounded by composeMaxDepth).
	if allowRecursive && depth < composeMaxDepth {
		// Limit recursive masks to top 3 structured masks (subset, transitive, empty).
		limit := len(masks)
		if limit > 3 {
			limit = 3
		}
		for _, mask := range masks[:limit] {
			subStmt, bIdxs, hIdxs := cmProjectSubStmt(binders, hyps, mask, subGoal)
			if ValidateLeanStatement(subStmt) != nil {
				continue
			}
			if comp, ok := synthesizeComposedDepth(subStmt, depth+1); ok {
				return cmSolvedSub{
					Stmt:       subStmt,
					Tactic:     comp.Tactic,
					SubLemmas:  comp.SubLemmas,
					Engines:    comp.Engines,
					BinderIdxs: bIdxs,
					HypIdxs:    hIdxs,
				}, true
			}
		}
	}

	return cmSolvedSub{}, false
}

// cmFreshLocalNames allocates collision-free, underscore-prefixed intro names
// (silencing Lean 4 unusedVariables linter warnings cleanly) for all outer
// binders and hypotheses, plus a collision-free prefix for local helper names.
type cmLocalEnv struct {
	VarNames   []string
	HypNames   []string
	VarMap     map[string]string
	SubPrefix  string
	AuxPrefix  string
	IntroNames []string
}

func cmMakeLocalEnv(flat cmFlatStmt, stmt string) cmLocalEnv {
	used := make(map[string]bool)
	for _, tok := range reWordToken.FindAllString(stmt, -1) {
		used[tok] = true
	}
	pickPrefix := func(base string) string {
		p := base
		for {
			conflict := false
			for tok := range used {
				if strings.HasPrefix(tok, p) {
					conflict = true
					break
				}
			}
			if !conflict {
				used[p] = true
				return p
			}
			p += "x"
		}
	}
	vPref := pickPrefix("_cv")
	hPref := pickPrefix("_ch")
	subPref := pickPrefix("_csub")
	auxPref := pickPrefix("_caux")

	env := cmLocalEnv{
		VarNames:  make([]string, len(flat.Binders)),
		HypNames:  make([]string, len(flat.Hyps)),
		VarMap:    make(map[string]string, len(flat.Binders)),
		SubPrefix: subPref,
		AuxPrefix: auxPref,
	}
	for i, b := range flat.Binders {
		name := fmt.Sprintf("%s%d", vPref, i)
		env.VarNames[i] = name
		env.VarMap[b.Name] = name
		env.IntroNames = append(env.IntroNames, name)
	}
	for i := range flat.Hyps {
		name := fmt.Sprintf("%s%d", hPref, i)
		env.HypNames[i] = name
		env.IntroNames = append(env.IntroNames, name)
	}
	return env
}

func cmIndentTactic(tac string, spaces int) string {
	pad := strings.Repeat(" ", spaces)
	norm := strings.ReplaceAll(strings.TrimSpace(tac), "\r\n", "\n")
	lines := strings.Split(norm, "\n")
	var sb strings.Builder
	for i, line := range lines {
		if i > 0 {
			sb.WriteByte('\n')
		}
		if strings.TrimSpace(line) == "" {
			continue
		}
		sb.WriteString(pad)
		sb.WriteString(strings.TrimRight(line, " \t"))
	}
	return sb.String()
}

func cmEmitSubLemmasHeader(env cmLocalEnv, subs []cmSolvedSub) (string, []string) {
	var sb strings.Builder
	names := make([]string, len(subs))
	for i, sub := range subs {
		name := fmt.Sprintf("%s%d", env.SubPrefix, i)
		names[i] = name
		fmt.Fprintf(&sb, "have %s : %s := by\n", name, sub.Stmt)
		if i > 0 {
			fmt.Fprintf(&sb, "  clear %s\n", strings.Join(names[:i], " "))
		}
		sb.WriteString(cmIndentTactic(sub.Tactic, 2))
		sb.WriteByte('\n')
	}
	return sb.String(), names
}

func cmApplySub(subName string, sub cmSolvedSub, env cmLocalEnv) string {
	var parts []string
	parts = append(parts, subName)
	for _, bi := range sub.BinderIdxs {
		parts = append(parts, env.VarNames[bi])
	}
	for _, hi := range sub.HypIdxs {
		parts = append(parts, env.HypNames[hi])
	}
	return strings.Join(parts, " ")
}

func cmAppendUnique(dst []string, items ...string) []string {
	seen := make(map[string]bool, len(dst))
	for _, s := range dst {
		seen[s] = true
	}
	for _, it := range items {
		if it != "" && !seen[it] {
			seen[it] = true
			dst = append(dst, it)
		}
	}
	return dst
}

// ============================================================================
// Combinator 1: Cross-Engine Conjunction Decomposition
// ============================================================================

func cmSynthConjunction(flat cmFlatStmt, stmt string, depth int) (ComposedProof, bool) {
	if _, isAnd := flat.Goal.(cmAnd); !isAnd {
		return ComposedProof{}, false
	}

	// Collect leaves in deterministic left-to-right order.
	var leaves []cmProp
	var collect func(p cmProp)
	collect = func(p cmProp) {
		if a, ok := p.(cmAnd); ok {
			collect(a.Left)
			collect(a.Right)
			return
		}
		leaves = append(leaves, p)
	}
	collect(flat.Goal)
	if len(leaves) < 2 || len(leaves) > 8 {
		return ComposedProof{}, false
	}

	solved := make([]cmSolvedSub, len(leaves))
	var allSubs []string
	var allEngines []string
	for i, leaf := range leaves {
		sub, ok := cmSolveProjectedSubgoal(flat.Binders, flat.Hyps, leaf, depth, true)
		if !ok {
			return ComposedProof{}, false
		}
		solved[i] = sub
		allSubs = cmAppendUnique(allSubs, sub.SubLemmas...)
		allEngines = cmAppendUnique(allEngines, sub.Engines...)
	}
	if len(allEngines) == 0 {
		return ComposedProof{}, false
	}

	env := cmMakeLocalEnv(flat, stmt)
	header, subNames := cmEmitSubLemmasHeader(env, solved)

	var sb strings.Builder
	sb.WriteString(header)
	if len(env.IntroNames) > 0 {
		fmt.Fprintf(&sb, "intro %s\n", strings.Join(env.IntroNames, " "))
	}

	leafIdx := 0
	var emitTree func(p cmProp, indent int)
	emitTree = func(p cmProp, indent int) {
		pad := strings.Repeat(" ", indent)
		if a, ok := p.(cmAnd); ok {
			fmt.Fprintf(&sb, "%srefine ⟨?_, ?_⟩\n", pad)
			fmt.Fprintf(&sb, "%s· ", pad)
			if _, lAnd := a.Left.(cmAnd); lAnd {
				sb.WriteByte('\n')
				emitTree(a.Left, indent+2)
			} else {
				idx := leafIdx
				leafIdx++
				fmt.Fprintf(&sb, "exact %s\n", cmApplySub(subNames[idx], solved[idx], env))
			}
			fmt.Fprintf(&sb, "%s· ", pad)
			if _, rAnd := a.Right.(cmAnd); rAnd {
				sb.WriteByte('\n')
				emitTree(a.Right, indent+2)
			} else {
				idx := leafIdx
				leafIdx++
				fmt.Fprintf(&sb, "exact %s\n", cmApplySub(subNames[idx], solved[idx], env))
			}
			return
		}
		idx := leafIdx
		leafIdx++
		fmt.Fprintf(&sb, "%sexact %s\n", pad, cmApplySub(subNames[idx], solved[idx], env))
	}
	emitTree(flat.Goal, 0)

	return ComposedProof{
		Tactic:    strings.TrimRight(sb.String(), "\n"),
		SubLemmas: allSubs,
		Engines:   allEngines,
	}, true
}

// ============================================================================
// Combinator 2: Zero-Forcing Descent Propagation
// ============================================================================

func cmSynthZeroDescent(flat cmFlatStmt, stmt string, depth int) (ComposedProof, bool) {
	if len(flat.Hyps) == 0 {
		return ComposedProof{}, false
	}
	// Do not re-wrap atomic zero-conjunction descent theorems themselves (`a = 0 ∧ b = 0`).
	if cmIsZeroConjProp(flat.Goal) {
		return ComposedProof{}, false
	}

	btypes := cmBinderTypeMap(flat.Binders)
	binderSet := make(map[string]bool, len(flat.Binders))
	for _, b := range flat.Binders {
		binderSet[b.Name] = true
	}

	// Identify variables constrained to be positive / prime by hypotheses.
	nonZeroVars := make(map[string]bool)
	for _, h := range flat.Hyps {
		if pred, ok := h.(cmPred); ok && pred.Name == "NoetherPrime" && len(pred.Args) == 1 {
			if v, ok := pred.Args[0].(cmVar); ok {
				nonZeroVars[v.Name] = true
			}
		}
		if cmp, ok := h.(cmCmp); ok {
			if v, ok := cmPositiveBoundedVar(cmp); ok {
				nonZeroVars[v] = true
			}
		}
	}

	for hi, h := range flat.Hyps {
		cmp, ok := h.(cmCmp)
		if !ok || cmp.Op != "=" {
			continue
		}
		if cmInferExprIsInt(cmp.Left, btypes) || cmInferExprIsInt(cmp.Right, btypes) {
			continue
		}
		eqVars := cmPropBinderVars(h, binderSet)
		var zeroVars []string
		for _, b := range flat.Binders {
			if eqVars[b.Name] && b.Type == "Nat" && !nonZeroVars[b.Name] {
				zeroVars = append(zeroVars, b.Name)
			}
		}
		if len(zeroVars) < 2 || len(zeroVars) > 5 {
			continue
		}

		// Build right-associative zero-forcing target: `v_0 = 0 ∧ v_1 = 0 ∧ ...`.
		zeroGoal := cmBuildZeroConj(zeroVars)

		// Include this equality hypothesis + any NoetherPrime / bound hyps on eqVars.
		mask := make([]bool, len(flat.Hyps))
		mask[hi] = true
		for j, hj := range flat.Hyps {
			if j == hi {
				continue
			}
			hvs := cmPropBinderVars(hj, binderSet)
			if len(hvs) == 0 {
				continue
			}
			allInEq := true
			for v := range hvs {
				if !eqVars[v] {
					allInEq = false
					break
				}
			}
			if allInEq {
				mask[j] = true
			}
		}

		subStmt, bIdxs, hIdxs := cmProjectSubStmt(flat.Binders, flat.Hyps, mask, zeroGoal)
		if ValidateLeanStatement(subStmt) != nil {
			continue
		}
		hit, ok := composeAtomicProbe(subStmt)
		if !ok {
			continue
		}

		// Soundness verification in Go: substitute zeroVars := 0 into flat.Goal
		// and verify the reduced proposition is unconditionally true!
		zeroSet := make(map[string]bool, len(zeroVars))
		for _, v := range zeroVars {
			zeroSet[v] = true
		}
		reducedGoal := cmSubstZerosProp(flat.Goal, zeroSet, btypes)
		evalStatus, reducedCoreDefs := cmVerifyReducedPropTrue(reducedGoal, flat.Binders, zeroSet, btypes)
		if evalStatus == cmReducedFalse {
			continue
		}

		env := cmMakeLocalEnv(flat, stmt)
		solved := cmSolvedSub{
			Stmt:       subStmt,
			Tactic:     hit.Tactic,
			SubLemmas:  []string{subStmt},
			Engines:    []string{hit.Engine},
			BinderIdxs: bIdxs,
			HypIdxs:    hIdxs,
		}
		header, subNames := cmEmitSubLemmasHeader(env, []cmSolvedSub{solved})

		goalVars := cmPropBinderVars(flat.Goal, binderSet)
		hzNames := make([]string, len(zeroVars))
		var usedHz []string
		for i, v := range zeroVars {
			hzNames[i] = fmt.Sprintf("%s_z%d", env.AuxPrefix, i)
			if goalVars[v] {
				usedHz = append(usedHz, hzNames[i])
			}
		}

		var sb strings.Builder
		sb.WriteString(header)
		if len(env.IntroNames) > 0 {
			fmt.Fprintf(&sb, "intro %s\n", strings.Join(env.IntroNames, " "))
		}
		hZero := env.AuxPrefix + "_zero"
		fmt.Fprintf(&sb, "have %s := %s\n", hZero, cmApplySub(subNames[0], solved, env))
		fmt.Fprintf(&sb, "rcases %s with %s\n", hZero, cmBuildRightAssocRcases(hzNames))

		closeTac := ""
		switch evalStatus {
		case cmReducedGroundTrue:
			closeTac = "decide"
		case cmReducedSymTrue:
			if len(reducedCoreDefs) > 0 {
				defs := strings.Join(reducedCoreDefs, ", ")
				closeTac = fmt.Sprintf("first | (simp; done) | (simp [%s]; done) | (simp [%s]; omega) | (simp [%s]; grind) | omega | grind", defs, defs, defs)
			} else {
				closeTac = "first | (simp; done) | omega | grind"
			}
		}

		if len(usedHz) > 0 {
			fmt.Fprintf(&sb, "rw [%s] <;> %s\n", strings.Join(usedHz, ", "), closeTac)
		} else {
			fmt.Fprintf(&sb, "%s\n", closeTac)
		}

		return ComposedProof{
			Tactic:    strings.TrimRight(sb.String(), "\n"),
			SubLemmas: []string{subStmt},
			Engines:   []string{hit.Engine},
		}, true
	}

	return ComposedProof{}, false
}

func cmIsZeroConjProp(p cmProp) bool {
	isSingleZero := func(q cmProp) bool {
		c, ok := q.(cmCmp)
		if !ok || c.Op != "=" {
			return false
		}
		if _, okV := c.Left.(cmVar); okV {
			if lit, okL := c.Right.(cmIntLit); okL && lit.Val.Sign() == 0 {
				return true
			}
		}
		if _, okV := c.Right.(cmVar); okV {
			if lit, okL := c.Left.(cmIntLit); okL && lit.Val.Sign() == 0 {
				return true
			}
		}
		return false
	}
	if a, ok := p.(cmAnd); ok {
		return cmIsZeroConjProp(a.Left) && cmIsZeroConjProp(a.Right)
	}
	return isSingleZero(p)
}

func cmPositiveBoundedVar(cmp cmCmp) (string, bool) {
	switch cmp.Op {
	case "<":
		if l, ok := cmp.Left.(cmIntLit); ok && l.Val.Sign() >= 0 {
			if v, ok := cmp.Right.(cmVar); ok {
				return v.Name, true
			}
		}
	case "≤":
		if l, ok := cmp.Left.(cmIntLit); ok && l.Val.Sign() > 0 {
			if v, ok := cmp.Right.(cmVar); ok {
				return v.Name, true
			}
		}
	case ">":
		if r, ok := cmp.Right.(cmIntLit); ok && r.Val.Sign() >= 0 {
			if v, ok := cmp.Left.(cmVar); ok {
				return v.Name, true
			}
		}
	case "≥":
		if r, ok := cmp.Right.(cmIntLit); ok && r.Val.Sign() > 0 {
			if v, ok := cmp.Left.(cmVar); ok {
				return v.Name, true
			}
		}
	case "≠":
		if v, ok := cmp.Left.(cmVar); ok {
			if r, ok := cmp.Right.(cmIntLit); ok && r.Val.Sign() == 0 {
				return v.Name, true
			}
		}
		if v, ok := cmp.Right.(cmVar); ok {
			if l, ok := cmp.Left.(cmIntLit); ok && l.Val.Sign() == 0 {
				return v.Name, true
			}
		}
	}
	return "", false
}

func cmBuildZeroConj(vars []string) cmProp {
	makeEq := func(v string) cmProp {
		return cmCmp{Op: "=", Left: cmVar{Name: v}, Right: cmIntLit{Val: big.NewInt(0)}}
	}
	cur := makeEq(vars[len(vars)-1])
	for i := len(vars) - 2; i >= 0; i-- {
		cur = cmAnd{Left: makeEq(vars[i]), Right: cur}
	}
	return cur
}

func cmBuildRightAssocRcases(names []string) string {
	if len(names) == 1 {
		return names[0]
	}
	return fmt.Sprintf("⟨%s, %s⟩", names[0], cmBuildRightAssocRcases(names[1:]))
}

func cmSubstZerosExpr(e cmExpr, zeroSet map[string]bool) cmExpr {
	if e == nil {
		return nil
	}
	switch n := e.(type) {
	case cmIntLit, cmBoolLit:
		return n
	case cmVar:
		if zeroSet[n.Name] {
			return cmIntLit{Val: big.NewInt(0)}
		}
		return n
	case cmNeg:
		return cmNeg{Sub: cmSubstZerosExpr(n.Sub, zeroSet)}
	case cmBoolNot:
		return cmBoolNot{Sub: cmSubstZerosExpr(n.Sub, zeroSet)}
	case cmCast:
		return cmCast{Sub: cmSubstZerosExpr(n.Sub, zeroSet), Type: n.Type}
	case cmBin:
		return cmBin{Op: n.Op, Left: cmSubstZerosExpr(n.Left, zeroSet), Right: cmSubstZerosExpr(n.Right, zeroSet)}
	case cmCall:
		args := make([]cmExpr, len(n.Args))
		for i, a := range n.Args {
			args[i] = cmSubstZerosExpr(a, zeroSet)
		}
		return cmCall{Fn: n.Fn, Args: args}
	case cmLam:
		nz := cmCloneBoolMap(zeroSet)
		for _, p := range n.Params {
			delete(nz, p.Name)
		}
		return cmLam{Params: n.Params, Body: cmSubstZerosExpr(n.Body, nz)}
	case cmIfExpr:
		return cmIfExpr{
			CondProp: cmSubstZerosProp(n.CondProp, zeroSet, nil),
			CondExpr: cmSubstZerosExpr(n.CondExpr, zeroSet),
			ThenExpr: cmSubstZerosExpr(n.ThenExpr, zeroSet),
			ElseExpr: cmSubstZerosExpr(n.ElseExpr, zeroSet),
		}
	}
	return e
}

func cmSubstZerosProp(p cmProp, zeroSet map[string]bool, btypes map[string]string) cmProp {
	if p == nil {
		return nil
	}
	switch n := p.(type) {
	case cmForall:
		nz := cmCloneBoolMap(zeroSet)
		for _, b := range n.Binders {
			delete(nz, b.Name)
		}
		return cmForall{Binders: n.Binders, Body: cmSubstZerosProp(n.Body, nz, btypes)}
	case cmExists:
		nz := cmCloneBoolMap(zeroSet)
		for _, b := range n.Binders {
			delete(nz, b.Name)
		}
		return cmExists{Binders: n.Binders, Body: cmSubstZerosProp(n.Body, nz, btypes)}
	case cmImp:
		return cmImp{Hyp: cmSubstZerosProp(n.Hyp, zeroSet, btypes), Body: cmSubstZerosProp(n.Body, zeroSet, btypes)}
	case cmIff:
		return cmIff{Left: cmSubstZerosProp(n.Left, zeroSet, btypes), Right: cmSubstZerosProp(n.Right, zeroSet, btypes)}
	case cmAnd:
		return cmAnd{Left: cmSubstZerosProp(n.Left, zeroSet, btypes), Right: cmSubstZerosProp(n.Right, zeroSet, btypes)}
	case cmOr:
		return cmOr{Left: cmSubstZerosProp(n.Left, zeroSet, btypes), Right: cmSubstZerosProp(n.Right, zeroSet, btypes)}
	case cmNot:
		return cmNot{Sub: cmSubstZerosProp(n.Sub, zeroSet, btypes)}
	case cmCmp:
		return cmCmp{Op: n.Op, Left: cmSubstZerosExpr(n.Left, zeroSet), Right: cmSubstZerosExpr(n.Right, zeroSet)}
	case cmPred:
		args := make([]cmExpr, len(n.Args))
		for i, a := range n.Args {
			args[i] = cmSubstZerosExpr(a, zeroSet)
		}
		return cmPred{Name: n.Name, Args: args}
	}
	return p
}

type cmReducedVerdict int

const (
	cmReducedFalse cmReducedVerdict = iota
	cmReducedGroundTrue
	cmReducedSymTrue
)

func cmVerifyReducedPropTrue(p cmProp, binders []cmBinder, zeroSet map[string]bool, btypes map[string]string) (cmReducedVerdict, []string) {
	binderSet := make(map[string]bool, len(binders))
	for _, b := range binders {
		if !zeroSet[b.Name] {
			binderSet[b.Name] = true
		}
	}
	usedCore := make(map[string]bool)

	// Case 1: Ground proposition — evaluate exactly with big.Int.
	if len(cmPropBinderVars(p, binderSet)) == 0 {
		val, ok := cmEvalGroundProp(p, btypes, usedCore)
		if ok && val {
			return cmReducedGroundTrue, cmSortedKeys(usedCore)
		}
		return cmReducedFalse, nil
	}

	// Case 2: Non-ground proposition — simplify symbolically and verify universal truth.
	cmp, ok := p.(cmCmp)
	if !ok {
		return cmReducedFalse, nil
	}
	dom := cmInferCmpDomain(cmp.Left, cmp.Right, btypes)
	sl := cmSimplifyExpr(cmp.Left, dom, btypes, usedCore)
	sr := cmSimplifyExpr(cmp.Right, dom, btypes, usedCore)
	defs := cmSortedKeys(usedCore)

	allVarsNat := func(vars []string) bool {
		for _, v := range vars {
			if btypes[v] != "Nat" {
				return false
			}
		}
		return true
	}

	switch cmp.Op {
	case "=":
		if cmExprEqual(sl, sr) {
			return cmReducedSymTrue, defs
		}
		// Exact multivariate polynomial identity check (only when numeric domain is known).
		if dom == "Nat" || dom == "Int" {
			vars := cmSortedVarsFromExprs(sl, sr)
			if len(vars) > 0 && len(vars) <= 8 {
				pl, okL := cmExprToPoly(sl, vars, dom == "Int", btypes)
				pr, okR := cmExprToPoly(sr, vars, dom == "Int", btypes)
				if okL && okR && pl.sub(pr).isZero() {
					return cmReducedSymTrue, defs
				}
			}
		}
	case "≤":
		if dom == "Nat" && cmInferExprType(sr, btypes) == "Nat" {
			if lit, ok := sl.(cmIntLit); ok && lit.Val.Sign() == 0 {
				return cmReducedSymTrue, defs
			}
		}
		if cmExprEqual(sl, sr) {
			return cmReducedSymTrue, defs
		}
		if dom == "Nat" {
			vars := cmSortedVarsFromExprs(sl, sr)
			if len(vars) > 0 && len(vars) <= 8 && allVarsNat(vars) {
				pl, okL := cmExprToPoly(sl, vars, false, btypes)
				pr, okR := cmExprToPoly(sr, vars, false, btypes)
				if okL && okR && pr.sub(pl).allNonNeg() {
					return cmReducedSymTrue, defs
				}
			}
		}
	case "≥":
		if dom == "Nat" && cmInferExprType(sl, btypes) == "Nat" {
			if lit, ok := sr.(cmIntLit); ok && lit.Val.Sign() == 0 {
				return cmReducedSymTrue, defs
			}
		}
		if cmExprEqual(sl, sr) {
			return cmReducedSymTrue, defs
		}
	case "∣":
		if lit, ok := sr.(cmIntLit); ok && lit.Val.Sign() == 0 {
			return cmReducedSymTrue, defs
		}
		if cmExprEqual(sl, sr) {
			return cmReducedSymTrue, defs
		}
	}

	return cmReducedFalse, nil
}

func cmEvalGroundProp(p cmProp, btypes map[string]string, usedCore map[string]bool) (bool, bool) {
	switch n := p.(type) {
	case cmAnd:
		l, okL := cmEvalGroundProp(n.Left, btypes, usedCore)
		r, okR := cmEvalGroundProp(n.Right, btypes, usedCore)
		return l && r, okL && okR
	case cmOr:
		l, okL := cmEvalGroundProp(n.Left, btypes, usedCore)
		r, okR := cmEvalGroundProp(n.Right, btypes, usedCore)
		return l || r, okL && okR
	case cmNot:
		v, ok := cmEvalGroundProp(n.Sub, btypes, usedCore)
		return !v, ok
	case cmImp:
		l, okL := cmEvalGroundProp(n.Hyp, btypes, usedCore)
		r, okR := cmEvalGroundProp(n.Body, btypes, usedCore)
		return (!l) || r, okL && okR
	case cmCmp:
		dom := cmInferCmpDomain(n.Left, n.Right, btypes)
		lv, okL := cmEvalGroundExpr(n.Left, dom, btypes, nil, usedCore)
		rv, okR := cmEvalGroundExpr(n.Right, dom, btypes, nil, usedCore)
		if !okL || !okR {
			return false, false
		}
		cmp := lv.Cmp(rv)
		switch n.Op {
		case "=":
			return cmp == 0, true
		case "≠":
			return cmp != 0, true
		case "<":
			return cmp < 0, true
		case "≤":
			return cmp <= 0, true
		case ">":
			return cmp > 0, true
		case "≥":
			return cmp >= 0, true
		case "∣":
			if lv.Sign() == 0 {
				return rv.Sign() == 0, true
			}
			rem := new(big.Int).Rem(rv, lv)
			return rem.Sign() == 0, true
		}
	}
	return false, false
}

func cmEvalGroundExpr(e cmExpr, dom string, btypes map[string]string, env map[string]*big.Int, usedCore map[string]bool) (*big.Int, bool) {
	switch n := e.(type) {
	case cmIntLit:
		return new(big.Int).Set(n.Val), true
	case cmVar:
		if env != nil {
			if val, ok := env[n.Name]; ok {
				return new(big.Int).Set(val), true
			}
		}
		return nil, false
	case cmNeg:
		v, ok := cmEvalGroundExpr(n.Sub, "Int", btypes, env, usedCore)
		if !ok {
			return nil, false
		}
		return new(big.Int).Neg(v), true
	case cmCast:
		castType := cmStripOuterParens(n.Type)
		subDom := ""
		switch castType {
		case "Nat":
			subDom = "Nat"
		case "", "Int":
			// Guard against Nat truncating subtraction leaking Int semantics inside `↑(...)` or `(... : Int)`.
			subTyp := cmInferExprType(n.Sub, btypes)
			if cmExprHasBinOp(n.Sub, "-") && subTyp != "Int" {
				return nil, false
			}
			if subTyp == "Int" {
				subDom = "Int"
			} else if subTyp == "Nat" || cmIsPureNatGroundExpr(n.Sub) {
				subDom = "Nat"
			}
		default:
			return nil, false
		}
		return cmEvalGroundExpr(n.Sub, subDom, btypes, env, usedCore)
	case cmBin:
		rightDom := dom
		if n.Op == "^" {
			// Lean 4 core HPow (Nat ^ Nat and Int ^ Nat) always evaluates the exponent in Nat.
			rightDom = "Nat"
		}
		lv, okL := cmEvalGroundExpr(n.Left, dom, btypes, env, usedCore)
		rv, okR := cmEvalGroundExpr(n.Right, rightDom, btypes, env, usedCore)
		if !okL || !okR {
			return nil, false
		}
		switch n.Op {
		case "+":
			return new(big.Int).Add(lv, rv), true
		case "-":
			if dom != "Nat" && dom != "Int" {
				return nil, false
			}
			res := new(big.Int).Sub(lv, rv)
			if dom == "Nat" && res.Sign() < 0 {
				return big.NewInt(0), true
			}
			return res, true
		case "*":
			return new(big.Int).Mul(lv, rv), true
		case "/":
			if dom != "Nat" && dom != "Int" {
				return nil, false
			}
			if rv.Sign() == 0 {
				return big.NewInt(0), true
			}
			if dom == "Nat" {
				if lv.Sign() < 0 || rv.Sign() < 0 {
					return nil, false
				}
				return new(big.Int).Quo(lv, rv), true
			}
			// Lean 4 Int ediv (Euclidean division).
			q, r := new(big.Int).QuoRem(lv, rv, new(big.Int))
			if r.Sign() < 0 {
				if rv.Sign() > 0 {
					q.Sub(q, big.NewInt(1))
				} else {
					q.Add(q, big.NewInt(1))
				}
			}
			return q, true
		case "%":
			if dom != "Nat" && dom != "Int" {
				return nil, false
			}
			if rv.Sign() == 0 {
				return new(big.Int).Set(lv), true
			}
			if dom == "Nat" {
				if lv.Sign() < 0 || rv.Sign() < 0 {
					return nil, false
				}
				return new(big.Int).Rem(lv, rv), true
			}
			_, r := new(big.Int).QuoRem(lv, rv, new(big.Int))
			if r.Sign() < 0 {
				absR := new(big.Int).Abs(rv)
				r.Add(r, absR)
			}
			return r, true
		case "^":
			if rv.Sign() < 0 || rv.Cmp(big.NewInt(30)) > 0 {
				return nil, false
			}
			return new(big.Int).Exp(lv, rv, nil), true
		}
	case cmCall:
		switch n.Fn {
		case "noetherFib":
			if len(n.Args) != 1 {
				return nil, false
			}
			v, ok := cmEvalGroundExpr(n.Args[0], "Nat", btypes, env, usedCore)
			if !ok || v.Sign() < 0 || v.Cmp(big.NewInt(40)) > 0 {
				return nil, false
			}
			if usedCore != nil {
				usedCore["noetherFib"] = true
			}
			return cmEvalFib(int(v.Int64())), true
		case "noetherFact":
			if len(n.Args) != 1 {
				return nil, false
			}
			v, ok := cmEvalGroundExpr(n.Args[0], "Nat", btypes, env, usedCore)
			if !ok || v.Sign() < 0 || v.Cmp(big.NewInt(20)) > 0 {
				return nil, false
			}
			if usedCore != nil {
				usedCore["noetherFact"] = true
			}
			return cmEvalFact(int(v.Int64())), true
		case "noetherChoose":
			if len(n.Args) != 2 {
				return nil, false
			}
			nv, ok1 := cmEvalGroundExpr(n.Args[0], "Nat", btypes, env, usedCore)
			kv, ok2 := cmEvalGroundExpr(n.Args[1], "Nat", btypes, env, usedCore)
			if !ok1 || !ok2 || nv.Sign() < 0 || kv.Sign() < 0 || nv.Cmp(big.NewInt(20)) > 0 || kv.Cmp(big.NewInt(20)) > 0 {
				return nil, false
			}
			if usedCore != nil {
				usedCore["noetherChoose"] = true
			}
			return cmEvalChoose(int(nv.Int64()), int(kv.Int64())), true
		case "Nat.gcd":
			if len(n.Args) != 2 {
				return nil, false
			}
			av, ok1 := cmEvalGroundExpr(n.Args[0], "Nat", btypes, env, usedCore)
			bv, ok2 := cmEvalGroundExpr(n.Args[1], "Nat", btypes, env, usedCore)
			if !ok1 || !ok2 || av.Sign() < 0 || bv.Sign() < 0 {
				return nil, false
			}
			return new(big.Int).GCD(nil, nil, av, bv), true
		case "noetherSum":
			if len(n.Args) != 2 {
				return nil, false
			}
			nv, okN := cmEvalGroundExpr(n.Args[1], "Nat", btypes, env, usedCore)
			if !okN || nv.Sign() < 0 || nv.Cmp(big.NewInt(20)) > 0 {
				return nil, false
			}
			if usedCore != nil {
				usedCore["noetherSum"] = true
			}
			limit := int(nv.Int64())
			if limit == 0 {
				return big.NewInt(0), true
			}
			lam, okLam := n.Args[0].(cmLam)
			if !okLam || len(lam.Params) != 1 {
				return nil, false
			}
			sum := big.NewInt(0)
			for i := 0; i < limit; i++ {
				subEnv := make(map[string]*big.Int, len(env)+1)
				for k, val := range env {
					subEnv[k] = val
				}
				subEnv[lam.Params[0].Name] = big.NewInt(int64(i))
				term, okT := cmEvalGroundExpr(lam.Body, "Nat", btypes, subEnv, usedCore)
				if !okT {
					return nil, false
				}
				sum.Add(sum, term)
			}
			return sum, true
		}
	}
	return nil, false
}

func cmEvalFib(n int) *big.Int {
	a, b := big.NewInt(0), big.NewInt(1)
	for i := 0; i < n; i++ {
		next := new(big.Int).Add(a, b)
		a, b = b, next
	}
	return a
}

func cmEvalFact(n int) *big.Int {
	res := big.NewInt(1)
	for i := 2; i <= n; i++ {
		res.Mul(res, big.NewInt(int64(i)))
	}
	return res
}

func cmEvalChoose(n, k int) *big.Int {
	if k == 0 {
		return big.NewInt(1)
	}
	if k > n {
		return big.NewInt(0)
	}
	return new(big.Int).Binomial(int64(n), int64(k))
}

func cmSimplifyExpr(e cmExpr, dom string, btypes map[string]string, usedCore map[string]bool) cmExpr {
	if v, ok := cmEvalGroundExpr(e, dom, btypes, nil, usedCore); ok {
		return cmIntLit{Val: v}
	}
	switch n := e.(type) {
	case cmBin:
		rightDom := dom
		if n.Op == "^" {
			// Lean 4 core HPow always evaluates the exponent in Nat.
			rightDom = "Nat"
		}
		l := cmSimplifyExpr(n.Left, dom, btypes, usedCore)
		r := cmSimplifyExpr(n.Right, rightDom, btypes, usedCore)
		ll, okL := l.(cmIntLit)
		rl, okR := r.(cmIntLit)
		switch n.Op {
		case "+":
			if okL && ll.Val.Sign() == 0 {
				return r
			}
			if okR && rl.Val.Sign() == 0 {
				return l
			}
		case "-":
			if okR && rl.Val.Sign() == 0 {
				return l
			}
			// Only apply Nat truncating `0 - r = 0` when both domain and expression are affirmatively Nat.
			if dom == "Nat" && cmInferExprType(n, btypes) == "Nat" && okL && ll.Val.Sign() == 0 {
				return cmIntLit{Val: big.NewInt(0)}
			}
		case "*":
			if (okL && ll.Val.Sign() == 0) || (okR && rl.Val.Sign() == 0) {
				return cmIntLit{Val: big.NewInt(0)}
			}
			if okL && ll.Val.Cmp(big.NewInt(1)) == 0 {
				return r
			}
			if okR && rl.Val.Cmp(big.NewInt(1)) == 0 {
				return l
			}
		case "^":
			if okR && rl.Val.Sign() == 0 {
				return cmIntLit{Val: big.NewInt(1)}
			}
			if okR && rl.Val.Cmp(big.NewInt(1)) == 0 {
				return l
			}
			if okL && ll.Val.Sign() == 0 && okR && rl.Val.Sign() > 0 {
				return cmIntLit{Val: big.NewInt(0)}
			}
		}
		return cmBin{Op: n.Op, Left: l, Right: r}
	case cmNeg:
		sub := cmSimplifyExpr(n.Sub, "Int", btypes, usedCore)
		if lit, ok := sub.(cmIntLit); ok {
			return cmIntLit{Val: new(big.Int).Neg(lit.Val)}
		}
		return cmNeg{Sub: sub}
	case cmCast:
		castType := cmStripOuterParens(n.Type)
		subDom := ""
		switch castType {
		case "Nat":
			subDom = "Nat"
		case "", "Int":
			subTyp := cmInferExprType(n.Sub, btypes)
			if cmExprHasBinOp(n.Sub, "-") && subTyp != "Int" {
				return n
			}
			if subTyp == "Int" {
				subDom = "Int"
			} else if subTyp == "Nat" || cmIsPureNatGroundExpr(n.Sub) {
				subDom = "Nat"
			}
		default:
			return n
		}
		sub := cmSimplifyExpr(n.Sub, subDom, btypes, usedCore)
		return cmCast{Sub: sub, Type: n.Type}
	case cmCall:
		args := make([]cmExpr, len(n.Args))
		for i, a := range n.Args {
			argDom := cmCallArgDomain(n.Fn, i, btypes)
			args[i] = cmSimplifyExpr(a, argDom, btypes, usedCore)
		}
		return cmCall{Fn: n.Fn, Args: args}
	}
	return e
}

func cmSortedKeys(m map[string]bool) []string {
	out := make([]string, 0, len(m))
	for k := range m {
		out = append(out, k)
	}
	sort.Strings(out)
	return out
}

func cmSortedVarsFromExprs(exprs ...cmExpr) []string {
	m := make(map[string]bool)
	for _, e := range exprs {
		cmFreeVarsExpr(e, nil, m)
	}
	return cmSortedKeys(m)
}

// ============================================================================
// Exact Multivariate Integer Polynomials (`cmPoly`) for Soundness Checks
// ============================================================================

type cmPoly struct {
	vars  []string
	terms map[string]*big.Int // key: comma-separated exponents
}

func newCMPoly(vars []string) *cmPoly {
	return &cmPoly{vars: vars, terms: make(map[string]*big.Int)}
}

func cmPolyKey(exps []int) string {
	var sb strings.Builder
	for i, e := range exps {
		if i > 0 {
			sb.WriteByte(',')
		}
		fmt.Fprintf(&sb, "%d", e)
	}
	return sb.String()
}

func cmParsePolyKey(key string, n int) []int {
	exps := make([]int, n)
	if key == "" {
		return exps
	}
	parts := strings.Split(key, ",")
	for i := 0; i < len(parts) && i < n; i++ {
		var v int
		fmt.Sscanf(parts[i], "%d", &v)
		exps[i] = v
	}
	return exps
}

func (p *cmPoly) addTerm(exps []int, coeff *big.Int) {
	if coeff.Sign() == 0 {
		return
	}
	k := cmPolyKey(exps)
	if cur, ok := p.terms[k]; ok {
		cur.Add(cur, coeff)
		if cur.Sign() == 0 {
			delete(p.terms, k)
		}
	} else {
		p.terms[k] = new(big.Int).Set(coeff)
	}
}

func (p *cmPoly) add(q *cmPoly) *cmPoly {
	out := newCMPoly(p.vars)
	for k, c := range p.terms {
		out.terms[k] = new(big.Int).Set(c)
	}
	for k, c := range q.terms {
		out.addTerm(cmParsePolyKey(k, len(p.vars)), c)
	}
	return out
}

func (p *cmPoly) sub(q *cmPoly) *cmPoly {
	out := newCMPoly(p.vars)
	for k, c := range p.terms {
		out.terms[k] = new(big.Int).Set(c)
	}
	for k, c := range q.terms {
		out.addTerm(cmParsePolyKey(k, len(p.vars)), new(big.Int).Neg(c))
	}
	return out
}

func (p *cmPoly) mul(q *cmPoly) *cmPoly {
	out := newCMPoly(p.vars)
	n := len(p.vars)
	for k1, c1 := range p.terms {
		e1 := cmParsePolyKey(k1, n)
		for k2, c2 := range q.terms {
			e2 := cmParsePolyKey(k2, n)
			e := make([]int, n)
			for i := 0; i < n; i++ {
				e[i] = e1[i] + e2[i]
			}
			out.addTerm(e, new(big.Int).Mul(c1, c2))
		}
	}
	return out
}

func (p *cmPoly) pow(exp int) (*cmPoly, bool) {
	if exp < 0 || exp > 12 {
		return nil, false
	}
	out := newCMPoly(p.vars)
	out.addTerm(make([]int, len(p.vars)), big.NewInt(1))
	base := p
	for e := exp; e > 0; e >>= 1 {
		if e&1 == 1 {
			out = out.mul(base)
			if len(out.terms) > 256 {
				return nil, false
			}
		}
		if e > 1 {
			base = base.mul(base)
			if len(base.terms) > 256 {
				return nil, false
			}
		}
	}
	return out, true
}

func (p *cmPoly) isZero() bool {
	return len(p.terms) == 0
}

func (p *cmPoly) allNonNeg() bool {
	for _, c := range p.terms {
		if c.Sign() < 0 {
			return false
		}
	}
	return true
}

func cmExprToPoly(e cmExpr, vars []string, allowSub bool, btypes map[string]string) (*cmPoly, bool) {
	vIdx := make(map[string]int, len(vars))
	for i, v := range vars {
		vIdx[v] = i
	}
	var conv func(x cmExpr, subOK bool) (*cmPoly, bool)
	conv = func(x cmExpr, subOK bool) (*cmPoly, bool) {
		switch n := x.(type) {
		case cmIntLit:
			out := newCMPoly(vars)
			out.addTerm(make([]int, len(vars)), n.Val)
			return out, true
		case cmVar:
			idx, ok := vIdx[n.Name]
			if !ok {
				return nil, false
			}
			out := newCMPoly(vars)
			exps := make([]int, len(vars))
			exps[idx] = 1
			out.addTerm(exps, big.NewInt(1))
			return out, true
		case cmCast:
			// Never treat Nat truncating subtraction inside `↑(...)`, `(... : Int)`,
			// or `(... : Nat)` as exact ring subtraction.
			switch cmStripOuterParens(n.Type) {
			case "Nat":
				return conv(n.Sub, false)
			case "", "Int":
				childSubOK := subOK && cmInferExprType(n.Sub, btypes) == "Int"
				return conv(n.Sub, childSubOK)
			default:
				return nil, false
			}
		case cmNeg:
			if !subOK {
				return nil, false
			}
			sub, ok := conv(n.Sub, true)
			if !ok {
				return nil, false
			}
			return newCMPoly(vars).sub(sub), true
		case cmBin:
			switch n.Op {
			case "+":
				l, okL := conv(n.Left, subOK)
				r, okR := conv(n.Right, subOK)
				if !okL || !okR {
					return nil, false
				}
				return l.add(r), true
			case "-":
				if !subOK {
					return nil, false
				}
				l, okL := conv(n.Left, subOK)
				r, okR := conv(n.Right, subOK)
				if !okL || !okR {
					return nil, false
				}
				return l.sub(r), true
			case "*":
				l, okL := conv(n.Left, subOK)
				r, okR := conv(n.Right, subOK)
				if !okL || !okR {
					return nil, false
				}
				return l.mul(r), true
			case "^":
				base, okB := conv(n.Left, subOK)
				lit, okE := n.Right.(cmIntLit)
				if !okB || !okE || !lit.Val.IsInt64() {
					return nil, false
				}
				return base.pow(int(lit.Val.Int64()))
			}
		}
		return nil, false
	}
	return conv(e, allowSub)
}

func cmRenderPolyTerm(coeff *big.Int, exps []int, varExprs []string, isInt bool) string {
	var factors []string
	absC := new(big.Int).Abs(coeff)
	hasVar := false
	for _, e := range exps {
		if e > 0 {
			hasVar = true
			break
		}
	}
	if !hasVar || absC.Cmp(big.NewInt(1)) != 0 {
		if isInt && !hasVar {
			factors = append(factors, fmt.Sprintf("(%s : Int)", absC.String()))
		} else {
			factors = append(factors, absC.String())
		}
	}
	for i, e := range exps {
		if e <= 0 {
			continue
		}
		if e == 1 {
			factors = append(factors, varExprs[i])
		} else {
			factors = append(factors, fmt.Sprintf("%s ^ %d", varExprs[i], e))
		}
	}
	return strings.Join(factors, " * ")
}

func cmRenderPolyExpr(p *cmPoly, varExprs []string, isInt bool) string {
	if p.isZero() {
		if isInt {
			return "(0 : Int)"
		}
		return "0"
	}
	keys := make([]string, 0, len(p.terms))
	for k := range p.terms {
		keys = append(keys, k)
	}
	sort.Strings(keys)

	var sb strings.Builder
	for i, k := range keys {
		c := p.terms[k]
		exps := cmParsePolyKey(k, len(p.vars))
		term := cmRenderPolyTerm(c, exps, varExprs, isInt)
		if i == 0 {
			if c.Sign() < 0 {
				sb.WriteString("-" + term)
			} else {
				sb.WriteString(term)
			}
		} else {
			if c.Sign() < 0 {
				sb.WriteString(" - " + term)
			} else {
				sb.WriteString(" + " + term)
			}
		}
	}
	return sb.String()
}

// ============================================================================
// Combinator 3: Divisibility Sum / Product / Factor / Prime-Divides-Both Lifting
// ============================================================================

type cmDvdClosure struct {
	Sub       *cmSolvedSub // non-nil when backed by a synthesized sub-lemma
	LeafExpr  func(env cmLocalEnv) string
	SubLemmas []string
	Engines   []string
}

func cmSynthDivisibility(flat cmFlatStmt, stmt string, depth int) (ComposedProof, bool) {
	cmp, ok := flat.Goal.(cmCmp)
	if !ok || cmp.Op != "∣" {
		return ComposedProof{}, false
	}
	btypes := cmBinderTypeMap(flat.Binders)
	isInt := cmInferExprIsInt(cmp.Left, btypes) || cmInferExprIsInt(cmp.Right, btypes)

	// 3A: Divisibility Sum / Difference (`D ∣ A + B` or `D ∣ A - B`).
	if bin, ok := cmp.Right.(cmBin); ok && (bin.Op == "+" || bin.Op == "-") {
		if res, ok := cmSynthDvdAddSub(flat, stmt, cmp.Left, bin.Left, bin.Right, bin.Op, isInt, depth); ok {
			return res, true
		}
	}

	// 3B: Divisibility Product (`D ∣ A * B`, and `D1 * D2 ∣ A * B`).
	if bin, ok := cmp.Right.(cmBin); ok && bin.Op == "*" {
		if res, ok := cmSynthDvdMul(flat, stmt, cmp.Left, bin.Left, bin.Right, isInt, depth); ok {
			return res, true
		}
	}

	// 3C: Even-Power Difference Factoring (`D ∣ X ^ (2*k) - Y ^ (2*k)` over Int, k ≥ 2).
	if isInt {
		if res, ok := cmSynthDvdEvenPowFactor(flat, stmt, cmp.Left, cmp.Right, depth); ok {
			return res, true
		}
	}

	// 3D: Prime-Divides-Both Lifting (`p ^ r ∣ P(a, b)`).
	if res, ok := cmSynthDvdPrimeBothLift(flat, stmt, cmp.Left, cmp.Right, isInt, depth); ok {
		return res, true
	}

	return ComposedProof{}, false
}

func cmDirectDvdLeaf(flat cmFlatStmt, D, E cmExpr, isInt bool) (cmDvdClosure, bool) {
	// Direct hypothesis match `D ∣ E`.
	for hi, h := range flat.Hyps {
		if hc, ok := h.(cmCmp); ok && hc.Op == "∣" && cmExprEqual(hc.Left, D) && cmExprEqual(hc.Right, E) {
			idx := hi
			return cmDvdClosure{
				LeafExpr: func(env cmLocalEnv) string { return env.HypNames[idx] },
			}, true
		}
	}
	// Reflexive: `D ∣ D`.
	if cmExprEqual(D, E) {
		return cmDvdClosure{
			LeafExpr: func(env cmLocalEnv) string {
				if isInt {
					return fmt.Sprintf("Int.dvd_refl (%s)", cmRenderExpr(D, env.VarMap))
				}
				return fmt.Sprintf("Nat.dvd_refl (%s)", cmRenderExpr(D, env.VarMap))
			},
		}, true
	}
	// Zero: `D ∣ 0`.
	if lit, ok := cmUnwrapCast(E).(cmIntLit); ok && lit.Val.Sign() == 0 {
		return cmDvdClosure{
			LeafExpr: func(env cmLocalEnv) string {
				if isInt {
					return fmt.Sprintf("Int.dvd_zero (%s)", cmRenderExpr(D, env.VarMap))
				}
				return fmt.Sprintf("Nat.dvd_zero (%s)", cmRenderExpr(D, env.VarMap))
			},
		}, true
	}
	// Direct product with D: `D ∣ D * B` or `D ∣ A * D`.
	if bin, ok := E.(cmBin); ok && bin.Op == "*" {
		if cmExprEqual(D, bin.Left) {
			return cmDvdClosure{
				LeafExpr: func(env cmLocalEnv) string {
					if isInt {
						return fmt.Sprintf("Int.dvd_mul_right (%s) (%s)", cmRenderExpr(bin.Left, env.VarMap), cmRenderExpr(bin.Right, env.VarMap))
					}
					return fmt.Sprintf("Nat.dvd_mul_right (%s) (%s)", cmRenderExpr(bin.Left, env.VarMap), cmRenderExpr(bin.Right, env.VarMap))
				},
			}, true
		}
		if cmExprEqual(D, bin.Right) {
			return cmDvdClosure{
				LeafExpr: func(env cmLocalEnv) string {
					if isInt {
						return fmt.Sprintf("Int.dvd_mul_left (%s) (%s)", cmRenderExpr(bin.Left, env.VarMap), cmRenderExpr(bin.Right, env.VarMap))
					}
					return fmt.Sprintf("Nat.dvd_mul_left (%s) (%s)", cmRenderExpr(bin.Right, env.VarMap), cmRenderExpr(bin.Left, env.VarMap))
				},
			}, true
		}
	}
	return cmDvdClosure{}, false
}

func cmSolveDvdBranch(flat cmFlatStmt, D, E cmExpr, isInt bool, depth int) (cmDvdClosure, bool) {
	if leaf, ok := cmDirectDvdLeaf(flat, D, E, isInt); ok {
		return leaf, true
	}
	goal := cmCmp{Op: "∣", Left: D, Right: E}
	sub, ok := cmSolveProjectedSubgoal(flat.Binders, flat.Hyps, goal, depth, true)
	if !ok {
		return cmDvdClosure{}, false
	}
	subCopy := sub
	return cmDvdClosure{
		Sub:       &subCopy,
		SubLemmas: sub.SubLemmas,
		Engines:   sub.Engines,
	}, true
}

func cmSynthDvdAddSub(flat cmFlatStmt, stmt string, D, A, B cmExpr, op string, isInt bool, depth int) (ComposedProof, bool) {
	clA, okA := cmSolveDvdBranch(flat, D, A, isInt, depth)
	if !okA {
		return ComposedProof{}, false
	}
	clB, okB := cmSolveDvdBranch(flat, D, B, isInt, depth)
	if !okB {
		return ComposedProof{}, false
	}

	var allSubs, allEngines []string
	allSubs = cmAppendUnique(allSubs, clA.SubLemmas...)
	allSubs = cmAppendUnique(allSubs, clB.SubLemmas...)
	allEngines = cmAppendUnique(allEngines, clA.Engines...)
	allEngines = cmAppendUnique(allEngines, clB.Engines...)
	if depth == 0 && len(allEngines) == 0 {
		return ComposedProof{}, false
	}

	var subs []cmSolvedSub
	idxA, idxB := -1, -1
	if clA.Sub != nil {
		idxA = len(subs)
		subs = append(subs, *clA.Sub)
	}
	if clB.Sub != nil {
		idxB = len(subs)
		subs = append(subs, *clB.Sub)
	}

	env := cmMakeLocalEnv(flat, stmt)
	header, subNames := cmEmitSubLemmasHeader(env, subs)

	var termA, termB string
	if idxA >= 0 {
		termA = cmApplySub(subNames[idxA], subs[idxA], env)
	} else {
		termA = clA.LeafExpr(env)
	}
	if idxB >= 0 {
		termB = cmApplySub(subNames[idxB], subs[idxB], env)
	} else {
		termB = clB.LeafExpr(env)
	}

	lemma := "Nat.dvd_add"
	if isInt && op == "+" {
		lemma = "Int.dvd_add"
	} else if !isInt && op == "-" {
		lemma = "Nat.dvd_sub"
	} else if isInt && op == "-" {
		lemma = "Int.dvd_sub"
	}

	var sb strings.Builder
	sb.WriteString(header)
	if len(env.IntroNames) > 0 {
		fmt.Fprintf(&sb, "intro %s\n", strings.Join(env.IntroNames, " "))
	}
	fmt.Fprintf(&sb, "exact %s (%s) (%s)", lemma, termA, termB)

	return ComposedProof{
		Tactic:    sb.String(),
		SubLemmas: allSubs,
		Engines:   allEngines,
	}, true
}

func cmSynthDvdMul(flat cmFlatStmt, stmt string, D, A, B cmExpr, isInt bool, depth int) (ComposedProof, bool) {
	// Try `D ∣ A` -> dvd_mul_right / dvd_mul_of_dvd_left.
	if clA, ok := cmSolveDvdBranch(flat, D, A, isInt, depth); ok {
		if depth > 0 || len(clA.Engines) > 0 {
			var subs []cmSolvedSub
			if clA.Sub != nil {
				subs = append(subs, *clA.Sub)
			}
			env := cmMakeLocalEnv(flat, stmt)
			header, subNames := cmEmitSubLemmasHeader(env, subs)
			var termA string
			if clA.Sub != nil {
				termA = cmApplySub(subNames[0], subs[0], env)
			} else {
				termA = clA.LeafExpr(env)
			}
			var sb strings.Builder
			sb.WriteString(header)
			if len(env.IntroNames) > 0 {
				fmt.Fprintf(&sb, "intro %s\n", strings.Join(env.IntroNames, " "))
			}
			if isInt {
				fmt.Fprintf(&sb, "exact Int.dvd_mul_of_dvd_left (%s)", termA)
			} else {
				fmt.Fprintf(&sb, "exact Nat.dvd_mul_right_of_dvd (%s) (%s)", termA, cmRenderExpr(B, env.VarMap))
			}
			return ComposedProof{
				Tactic:    sb.String(),
				SubLemmas: clA.SubLemmas,
				Engines:   clA.Engines,
			}, true
		}
	}

	// Try `D ∣ B` -> dvd_mul_left / dvd_mul_of_dvd_right.
	if clB, ok := cmSolveDvdBranch(flat, D, B, isInt, depth); ok {
		if depth > 0 || len(clB.Engines) > 0 {
			var subs []cmSolvedSub
			if clB.Sub != nil {
				subs = append(subs, *clB.Sub)
			}
			env := cmMakeLocalEnv(flat, stmt)
			header, subNames := cmEmitSubLemmasHeader(env, subs)
			var termB string
			if clB.Sub != nil {
				termB = cmApplySub(subNames[0], subs[0], env)
			} else {
				termB = clB.LeafExpr(env)
			}
			var sb strings.Builder
			sb.WriteString(header)
			if len(env.IntroNames) > 0 {
				fmt.Fprintf(&sb, "intro %s\n", strings.Join(env.IntroNames, " "))
			}
			if isInt {
				fmt.Fprintf(&sb, "exact Int.dvd_mul_of_dvd_right (%s)", termB)
			} else {
				fmt.Fprintf(&sb, "exact Nat.dvd_mul_left_of_dvd (%s) (%s)", termB, cmRenderExpr(A, env.VarMap))
			}
			return ComposedProof{
				Tactic:    sb.String(),
				SubLemmas: clB.SubLemmas,
				Engines:   clB.Engines,
			}, true
		}
	}

	// Try `D1 * D2 ∣ A * B` -> Nat.mul_dvd_mul / Int.mul_dvd_mul.
	if dBin, ok := D.(cmBin); ok && dBin.Op == "*" {
		tryPair := func(d1, d2, x1, x2 cmExpr) (ComposedProof, bool) {
			cl1, ok1 := cmSolveDvdBranch(flat, d1, x1, isInt, depth)
			if !ok1 {
				return ComposedProof{}, false
			}
			cl2, ok2 := cmSolveDvdBranch(flat, d2, x2, isInt, depth)
			if !ok2 {
				return ComposedProof{}, false
			}
			allSubs := cmAppendUnique(nil, cl1.SubLemmas...)
			allSubs = cmAppendUnique(allSubs, cl2.SubLemmas...)
			allEngines := cmAppendUnique(nil, cl1.Engines...)
			allEngines = cmAppendUnique(allEngines, cl2.Engines...)
			if depth == 0 && len(allEngines) == 0 {
				return ComposedProof{}, false
			}
			var subs []cmSolvedSub
			i1, i2 := -1, -1
			if cl1.Sub != nil {
				i1 = len(subs)
				subs = append(subs, *cl1.Sub)
			}
			if cl2.Sub != nil {
				i2 = len(subs)
				subs = append(subs, *cl2.Sub)
			}
			env := cmMakeLocalEnv(flat, stmt)
			header, subNames := cmEmitSubLemmasHeader(env, subs)
			t1 := ""
			if i1 >= 0 {
				t1 = cmApplySub(subNames[i1], subs[i1], env)
			} else {
				t1 = cl1.LeafExpr(env)
			}
			t2 := ""
			if i2 >= 0 {
				t2 = cmApplySub(subNames[i2], subs[i2], env)
			} else {
				t2 = cl2.LeafExpr(env)
			}
			lemma := "Nat.mul_dvd_mul"
			if isInt {
				lemma = "Int.mul_dvd_mul"
			}
			var sb strings.Builder
			sb.WriteString(header)
			if len(env.IntroNames) > 0 {
				fmt.Fprintf(&sb, "intro %s\n", strings.Join(env.IntroNames, " "))
			}
			fmt.Fprintf(&sb, "exact %s (%s) (%s)", lemma, t1, t2)
			return ComposedProof{
				Tactic:    sb.String(),
				SubLemmas: allSubs,
				Engines:   allEngines,
			}, true
		}
		if res, ok := tryPair(dBin.Left, dBin.Right, A, B); ok {
			return res, true
		}
	}

	return ComposedProof{}, false
}

func cmExprHasBinOp(e cmExpr, op string) bool {
	if e == nil {
		return false
	}
	switch n := e.(type) {
	case cmBin:
		if n.Op == op {
			return true
		}
		return cmExprHasBinOp(n.Left, op) || cmExprHasBinOp(n.Right, op)
	case cmNeg:
		return cmExprHasBinOp(n.Sub, op)
	case cmCast:
		return cmExprHasBinOp(n.Sub, op)
	case cmCall:
		for _, a := range n.Args {
			if cmExprHasBinOp(a, op) {
				return true
			}
		}
	}
	return false
}

func cmPowOrOne(base cmExpr, exp int) cmExpr {
	if lit, ok := cmUnwrapCast(base).(cmIntLit); ok && lit.Val.Cmp(big.NewInt(1)) == 0 {
		return base
	}
	if exp == 1 {
		return base
	}
	return cmBin{Op: "^", Left: base, Right: cmIntLit{Val: big.NewInt(int64(exp))}}
}

func cmSynthDvdEvenPowFactor(flat cmFlatStmt, stmt string, D, E cmExpr, depth int) (ComposedProof, bool) {
	sub, ok := E.(cmBin)
	if !ok || sub.Op != "-" {
		return ComposedProof{}, false
	}
	lp, okL := sub.Left.(cmBin)
	if !okL || lp.Op != "^" {
		return ComposedProof{}, false
	}
	eLitL, okEL := lp.Right.(cmIntLit)
	if !okEL || !eLitL.Val.IsInt64() {
		return ComposedProof{}, false
	}
	exp := int(eLitL.Val.Int64())
	if exp < 4 || exp > 16 || (exp%2 != 0 && exp%3 != 0) {
		return ComposedProof{}, false
	}

	var xBase, yBase cmExpr
	xBase = lp.Left
	if rp, okR := sub.Right.(cmBin); okR && rp.Op == "^" {
		eLitR, okER := rp.Right.(cmIntLit)
		if !okER || !eLitR.Val.IsInt64() || int(eLitR.Val.Int64()) != exp {
			return ComposedProof{}, false
		}
		yBase = rp.Left
	} else if litR, okLit := cmUnwrapCast(sub.Right).(cmIntLit); okLit && litR.Val.Cmp(big.NewInt(1)) == 0 {
		yBase = sub.Right
	} else {
		return ComposedProof{}, false
	}

	type factorCand struct {
		leftFactor  cmExpr
		rightFactor cmExpr
		probeLeft   bool
	}
	var cands []factorCand

	// Even-power difference: X^(2k) - Y^(2k) = (X^k - Y^k) * (X^k + Y^k).
	if exp%2 == 0 && exp >= 4 {
		half := exp / 2
		xHalf := cmPowOrOne(xBase, half)
		yHalf := cmPowOrOne(yBase, half)
		diff := cmBin{Op: "-", Left: xHalf, Right: yHalf}
		sum := cmBin{Op: "+", Left: xHalf, Right: yHalf}
		cands = append(cands,
			factorCand{leftFactor: diff, rightFactor: sum, probeLeft: true},
			factorCand{leftFactor: diff, rightFactor: sum, probeLeft: false},
		)
	}

	// Cubic-power difference: X^(3m) - Y^(3m) = (X^m - Y^m) * (X^(2m) + X^m * Y^m + Y^(2m)).
	if exp%3 == 0 && exp >= 6 {
		third := exp / 3
		xM := cmPowOrOne(xBase, third)
		yM := cmPowOrOne(yBase, third)
		x2M := cmPowOrOne(xBase, 2*third)
		y2M := cmPowOrOne(yBase, 2*third)
		diff := cmBin{Op: "-", Left: xM, Right: yM}
		cof := cmBin{
			Op:    "+",
			Left:  cmBin{Op: "+", Left: x2M, Right: cmBin{Op: "*", Left: xM, Right: yM}},
			Right: y2M,
		}
		cands = append(cands, factorCand{leftFactor: diff, rightFactor: cof, probeLeft: true})
	}

	for _, cand := range cands {
		target := cand.leftFactor
		if !cand.probeLeft {
			target = cand.rightFactor
		}
		goal := cmCmp{Op: "∣", Left: D, Right: target}
		solved, ok := cmSolveProjectedSubgoal(flat.Binders, flat.Hyps, goal, depth, true)
		if !ok {
			continue
		}
		env := cmMakeLocalEnv(flat, stmt)
		header, subNames := cmEmitSubLemmasHeader(env, []cmSolvedSub{solved})
		var sb strings.Builder
		sb.WriteString(header)
		if len(env.IntroNames) > 0 {
			fmt.Fprintf(&sb, "intro %s\n", strings.Join(env.IntroNames, " "))
		}
		hfName := env.AuxPrefix + "_fac"
		fmt.Fprintf(&sb, "have %s : %s = (%s) * (%s) := by\n  grind\n",
			hfName,
			cmRenderExpr(E, env.VarMap),
			cmRenderExpr(cand.leftFactor, env.VarMap),
			cmRenderExpr(cand.rightFactor, env.VarMap))
		fmt.Fprintf(&sb, "rw [%s]\n", hfName)
		if cand.probeLeft {
			fmt.Fprintf(&sb, "exact Int.dvd_mul_of_dvd_left (%s)", cmApplySub(subNames[0], solved, env))
		} else {
			fmt.Fprintf(&sb, "exact Int.dvd_mul_of_dvd_right (%s)", cmApplySub(subNames[0], solved, env))
		}
		return ComposedProof{
			Tactic:    sb.String(),
			SubLemmas: solved.SubLemmas,
			Engines:   solved.Engines,
		}, true
	}

	return ComposedProof{}, false
}

func cmExtractVarPower(e cmExpr) (varName string, power int, isIntCast bool, ok bool) {
	if bin, isBin := e.(cmBin); isBin && bin.Op == "^" {
		lit, okL := bin.Right.(cmIntLit)
		if !okL || !lit.Val.IsInt64() {
			return "", 0, false, false
		}
		pw := int(lit.Val.Int64())
		if pw < 2 || pw > 10 {
			return "", 0, false, false
		}
		inner := bin.Left
		cast := false
		if c, isC := inner.(cmCast); isC && c.Type == "Int" {
			inner = c.Sub
			cast = true
		}
		if v, isV := inner.(cmVar); isV {
			return v.Name, pw, cast, true
		}
		return "", 0, false, false
	}
	if bin, isBin := e.(cmBin); isBin && bin.Op == "*" {
		// Handle `p * p` or `p * p * p`.
		var factors []cmExpr
		var collect func(x cmExpr)
		collect = func(x cmExpr) {
			if b, ok := x.(cmBin); ok && b.Op == "*" {
				collect(b.Left)
				collect(b.Right)
				return
			}
			factors = append(factors, x)
		}
		collect(e)
		if len(factors) < 2 {
			return "", 0, false, false
		}
		first := factors[0]
		cast := false
		if c, isC := first.(cmCast); isC && c.Type == "Int" {
			first = c.Sub
			cast = true
		}
		v, okV := first.(cmVar)
		if !okV {
			return "", 0, false, false
		}
		for _, f := range factors[1:] {
			cur := f
			cCast := false
			if c, isC := cur.(cmCast); isC && c.Type == "Int" {
				cur = c.Sub
				cCast = true
			}
			fv, okF := cur.(cmVar)
			if !okF || fv.Name != v.Name || cCast != cast {
				return "", 0, false, false
			}
		}
		return v.Name, len(factors), cast, true
	}
	return "", 0, false, false
}

func cmUnwrapCast(e cmExpr) cmExpr {
	if c, ok := e.(cmCast); ok {
		return c.Sub
	}
	return e
}

func cmSynthDvdPrimeBothLift(flat cmFlatStmt, stmt string, D, E cmExpr, isInt bool, depth int) (ComposedProof, bool) {
	pVar, rPow, pCast, ok := cmExtractVarPower(D)
	if !ok || rPow < 2 {
		return ComposedProof{}, false
	}
	btypes := cmBinderTypeMap(flat.Binders)
	binderSet := make(map[string]bool, len(flat.Binders))
	for _, b := range flat.Binders {
		binderSet[b.Name] = true
	}

	// Collect polynomial variables appearing in E.
	eVarsSet := cmExprBinderVars(E, binderSet)
	var polyVars []string
	var candVars []string
	for _, b := range flat.Binders {
		if eVarsSet[b.Name] || b.Name == pVar {
			polyVars = append(polyVars, b.Name)
		}
		if b.Name != pVar && eVarsSet[b.Name] && (b.Type == "Nat" || b.Type == "Int") {
			candVars = append(candVars, b.Name)
		}
	}
	if len(candVars) < 2 || len(candVars) > 6 {
		return ComposedProof{}, false
	}

	// Expand E into an exact multivariate polynomial.
	poly, okPoly := cmExprToPoly(E, polyVars, isInt, btypes)
	if !okPoly || poly.isZero() {
		return ComposedProof{}, false
	}
	if !isInt && !poly.allNonNeg() {
		return ComposedProof{}, false
	}

	pIdx := -1
	vIdx := make(map[string]int, len(polyVars))
	for i, v := range polyVars {
		vIdx[v] = i
		if v == pVar {
			pIdx = i
		}
	}

	// Try candidate variable pairs (a, b) where `p ∣ a ∧ p ∣ b` is provable by an atomic engine.
	for i := 0; i < len(candVars); i++ {
		for j := i + 1; j < len(candVars); j++ {
			aVar, bVar := candVars[i], candVars[j]
			if btypes[aVar] != btypes[bVar] {
				continue
			}
			pairIsInt := btypes[aVar] == "Int"
			if pairIsInt != isInt {
				continue
			}

			// Verify symbolically in Go that EVERY nonzero monomial in E has
			// exp(p) + exp(a) + exp(b) >= rPow.
			aIdx, bIdx := vIdx[aVar], vIdx[bVar]
			divisible := true
			for k := range poly.terms {
				exps := cmParsePolyKey(k, len(polyVars))
				deg := exps[aIdx] + exps[bIdx]
				if pIdx >= 0 {
					deg += exps[pIdx]
				}
				if deg < rPow {
					divisible = false
					break
				}
			}
			if !divisible {
				continue
			}

			// Synthesize helper lemma `p ∣ a ∧ p ∣ b` (with Int cast if needed).
			var pExpr cmExpr = cmVar{Name: pVar}
			if pCast || pairIsInt {
				if btypes[pVar] == "Nat" {
					pExpr = cmCast{Sub: cmVar{Name: pVar}, Type: "Int"}
				}
			}
			bothGoal := cmAnd{
				Left:  cmCmp{Op: "∣", Left: pExpr, Right: cmVar{Name: aVar}},
				Right: cmCmp{Op: "∣", Left: pExpr, Right: cmVar{Name: bVar}},
			}
			solved, ok := cmSolveProjectedSubgoal(flat.Binders, flat.Hyps, bothGoal, depth, false)
			if !ok {
				continue
			}

			// Build exact factored quotient polynomial Q(p, _qa, _qb, other...).
			env := cmMakeLocalEnv(flat, stmt)
			qaName := env.AuxPrefix + "_qa"
			qbName := env.AuxPrefix + "_qb"
			hqaName := env.AuxPrefix + "_hqa"
			hqbName := env.AuxPrefix + "_hqb"

			qPoly := newCMPoly(polyVars)
			for k, c := range poly.terms {
				exps := cmParsePolyKey(k, len(polyVars))
				deg := exps[aIdx] + exps[bIdx]
				if pIdx >= 0 {
					deg += exps[pIdx]
				}
				newExps := make([]int, len(polyVars))
				copy(newExps, exps)
				if pIdx >= 0 {
					newExps[pIdx] = deg - rPow
				}
				qPoly.addTerm(newExps, c)
			}

			varExprs := make([]string, len(polyVars))
			for idx, v := range polyVars {
				switch v {
				case aVar:
					varExprs[idx] = qaName
				case bVar:
					varExprs[idx] = qbName
				case pVar:
					if isInt && btypes[pVar] == "Nat" {
						varExprs[idx] = fmt.Sprintf("(%s : Int)", env.VarMap[pVar])
					} else {
						varExprs[idx] = env.VarMap[pVar]
					}
				default:
					if isInt && btypes[v] == "Nat" {
						varExprs[idx] = fmt.Sprintf("(%s : Int)", env.VarMap[v])
					} else {
						varExprs[idx] = env.VarMap[v]
					}
				}
			}
			qExprStr := cmRenderPolyExpr(qPoly, varExprs, isInt)

			header, subNames := cmEmitSubLemmasHeader(env, []cmSolvedSub{solved})
			var sb strings.Builder
			sb.WriteString(header)
			if len(env.IntroNames) > 0 {
				fmt.Fprintf(&sb, "intro %s\n", strings.Join(env.IntroNames, " "))
			}
			hDiv := env.AuxPrefix + "_div"
			fmt.Fprintf(&sb, "have %s := %s\n", hDiv, cmApplySub(subNames[0], solved, env))
			fmt.Fprintf(&sb, "rcases %s with ⟨⟨%s, %s⟩, ⟨%s, %s⟩⟩\n", hDiv, qaName, hqaName, qbName, hqbName)
			fmt.Fprintf(&sb, "refine ⟨%s, ?_⟩\n", qExprStr)

			var rwRules []string
			if eVarsSet[aVar] {
				rwRules = append(rwRules, hqaName)
			}
			if eVarsSet[bVar] {
				rwRules = append(rwRules, hqbName)
			}
			if len(rwRules) > 0 {
				fmt.Fprintf(&sb, "rw [%s] <;> grind", strings.Join(rwRules, ", "))
			} else {
				sb.WriteString("grind")
			}

			return ComposedProof{
				Tactic:    sb.String(),
				SubLemmas: solved.SubLemmas,
				Engines:   solved.Engines,
			}, true
		}
	}

	return ComposedProof{}, false
}

// ============================================================================
// Combinator 5: Fibonacci-GCD-Divisibility & Recurrence Bridge Chaining
// ============================================================================

func cmSynthFibGCDBridge(flat cmFlatStmt, stmt string, depth int) (ComposedProof, bool) {
	cmp, ok := flat.Goal.(cmCmp)
	if !ok || cmp.Op != "∣" {
		return ComposedProof{}, false
	}
	btypes := cmBinderTypeMap(flat.Binders)
	if cmInferExprIsInt(cmp.Left, btypes) || cmInferExprIsInt(cmp.Right, btypes) {
		return ComposedProof{}, false
	}

	// 5A: `Nat.gcd (noetherFib A) (noetherFib B) ∣ noetherFib C`.
	if res, ok := cmSynthFibGCDDvdFib(flat, stmt, cmp.Left, cmp.Right, depth); ok {
		return res, true
	}

	// 5B: `noetherFib A ∣ noetherFib C` when `A ∣ C` is provable linearly / from hyps.
	if res, ok := cmSynthFibMonotoneDvd(flat, stmt, cmp.Left, cmp.Right, depth); ok {
		return res, true
	}

	// 5C: `(c ^ A - 1) ∣ (c ^ C - 1)` when `A ∣ C` is provable linearly / from hyps.
	if res, ok := cmSynthMersenneMonotoneDvd(flat, stmt, cmp.Left, cmp.Right, depth); ok {
		return res, true
	}

	return ComposedProof{}, false
}

func cmSynthFibGCDDvdFib(flat cmFlatStmt, stmt string, D, E cmExpr, depth int) (ComposedProof, bool) {
	gCall, okG := D.(cmCall)
	if !okG || gCall.Fn != "Nat.gcd" || len(gCall.Args) != 2 {
		return ComposedProof{}, false
	}
	fA, okFA := gCall.Args[0].(cmCall)
	fB, okFB := gCall.Args[1].(cmCall)
	fC, okFC := E.(cmCall)
	if !okFA || !okFB || !okFC || fA.Fn != "noetherFib" || fB.Fn != "noetherFib" || fC.Fn != "noetherFib" {
		return ComposedProof{}, false
	}
	if len(fA.Args) != 1 || len(fB.Args) != 1 || len(fC.Args) != 1 {
		return ComposedProof{}, false
	}
	A, B, C := fA.Args[0], fB.Args[0], fC.Args[0]

	// Symbolically verify in Go that `Nat.gcd A B ∣ C` (rejects `m + n + 1`, etc.!).
	env := cmMakeLocalEnv(flat, stmt)
	gcdDvdTerm, okLin := cmBuildNatGCDDvdTerm(C, A, B, env.VarMap)
	if !okLin {
		return ComposedProof{}, false
	}

	// Sub-lemma 1: `∀ a b : Nat, Nat.gcd (noetherFib a) (noetherFib b) = noetherFib (Nat.gcd a b)` via Engine #5.
	sub1Stmt := "∀ a b : Nat, Nat.gcd (noetherFib a) (noetherFib b) = noetherFib (Nat.gcd a b)"
	hit1, ok1 := composeAtomicProbe(sub1Stmt)
	if !ok1 {
		return ComposedProof{}, false
	}

	// Sub-lemma 2 (optional Engine #3 hit for `Nat.gcd A B ∣ C` when A, B are plain vars).
	gcdGoal := cmCmp{Op: "∣", Left: cmCall{Fn: "Nat.gcd", Args: []cmExpr{A, B}}, Right: C}
	sub2, hasSub2 := cmSolveProjectedSubgoal(flat.Binders, flat.Hyps, gcdGoal, depth, false)

	// Sub-lemma 3: `∀ d k : Nat, d ∣ k → noetherFib d ∣ noetherFib k` (or fallback `noetherFib d ∣ noetherFib (d * q)`) via Engine #5.
	sub3Stmt := "∀ d k : Nat, d ∣ k → noetherFib d ∣ noetherFib k"
	hit3, ok3 := composeAtomicProbe(sub3Stmt)
	useMulForm := false
	if !ok3 {
		sub3Stmt = "∀ d q : Nat, noetherFib d ∣ noetherFib (d * q)"
		hit3, ok3 = composeAtomicProbe(sub3Stmt)
		if !ok3 {
			return ComposedProof{}, false
		}
		useMulForm = true
	}

	var subs []cmSolvedSub
	var allSubStmts []string
	var allEngines []string

	subs = append(subs, cmSolvedSub{Stmt: sub1Stmt, Tactic: hit1.Tactic})
	allSubStmts = cmAppendUnique(allSubStmts, sub1Stmt)
	allEngines = cmAppendUnique(allEngines, hit1.Engine)

	sub2Idx := -1
	if hasSub2 {
		sub2Idx = len(subs)
		subs = append(subs, sub2)
		allSubStmts = cmAppendUnique(allSubStmts, sub2.SubLemmas...)
		allEngines = cmAppendUnique(allEngines, sub2.Engines...)
	}

	sub3Idx := len(subs)
	subs = append(subs, cmSolvedSub{Stmt: sub3Stmt, Tactic: hit3.Tactic})
	allSubStmts = cmAppendUnique(allSubStmts, sub3Stmt)
	allEngines = cmAppendUnique(allEngines, hit3.Engine)

	header, subNames := cmEmitSubLemmasHeader(env, subs)
	aStr := cmRenderExprPrec(A, 85, env.VarMap, nil)
	bStr := cmRenderExprPrec(B, 85, env.VarMap, nil)
	cStr := cmRenderExprPrec(C, 85, env.VarMap, nil)

	var sb strings.Builder
	sb.WriteString(header)
	if len(env.IntroNames) > 0 {
		fmt.Fprintf(&sb, "intro %s\n", strings.Join(env.IntroNames, " "))
	}
	fmt.Fprintf(&sb, "rw [%s %s %s]\n", subNames[0], aStr, bStr)

	hdvdName := env.AuxPrefix + "_gdvd"
	if sub2Idx >= 0 {
		fmt.Fprintf(&sb, "have %s := %s\n", hdvdName, cmApplySub(subNames[sub2Idx], sub2, env))
	} else {
		fmt.Fprintf(&sb, "have %s : Nat.gcd %s %s ∣ %s := %s\n", hdvdName, aStr, bStr, cStr, gcdDvdTerm)
	}

	if !useMulForm {
		fmt.Fprintf(&sb, "exact %s (Nat.gcd %s %s) %s %s", subNames[sub3Idx], aStr, bStr, cStr, hdvdName)
	} else {
		qName := env.AuxPrefix + "_q"
		hqName := env.AuxPrefix + "_hq"
		hresName := env.AuxPrefix + "_res"
		fmt.Fprintf(&sb, "rcases %s with ⟨%s, %s⟩\n", hdvdName, qName, hqName)
		fmt.Fprintf(&sb, "have %s := %s (Nat.gcd %s %s) %s\n", hresName, subNames[sub3Idx], aStr, bStr, qName)
		fmt.Fprintf(&sb, "rw [← %s] at %s\n", hqName, hresName)
		fmt.Fprintf(&sb, "exact %s", hresName)
	}

	return ComposedProof{
		Tactic:    sb.String(),
		SubLemmas: allSubStmts,
		Engines:   allEngines,
	}, true
}

func cmBuildNatGCDDvdTerm(expr, A, B cmExpr, varMap map[string]string) (string, bool) {
	aArg := cmRenderExprPrec(A, 85, varMap, nil)
	bArg := cmRenderExprPrec(B, 85, varMap, nil)
	var build func(e cmExpr) (string, bool)
	build = func(e cmExpr) (string, bool) {
		if cmExprEqual(e, A) {
			return fmt.Sprintf("Nat.gcd_dvd_left %s %s", aArg, bArg), true
		}
		if cmExprEqual(e, B) {
			return fmt.Sprintf("Nat.gcd_dvd_right %s %s", aArg, bArg), true
		}
		if lit, ok := e.(cmIntLit); ok && lit.Val.Sign() == 0 {
			return fmt.Sprintf("Nat.dvd_zero (Nat.gcd %s %s)", aArg, bArg), true
		}
		if bin, ok := e.(cmBin); ok {
			switch bin.Op {
			case "+":
				tl, okL := build(bin.Left)
				tr, okR := build(bin.Right)
				if okL && okR {
					return fmt.Sprintf("Nat.dvd_add (%s) (%s)", tl, tr), true
				}
			case "-":
				tl, okL := build(bin.Left)
				tr, okR := build(bin.Right)
				if okL && okR {
					return fmt.Sprintf("Nat.dvd_sub (%s) (%s)", tl, tr), true
				}
			case "*":
				if tl, okL := build(bin.Left); okL {
					return fmt.Sprintf("Nat.dvd_mul_right_of_dvd (%s) (%s)", tl, cmRenderExpr(bin.Right, varMap)), true
				}
				if tr, okR := build(bin.Right); okR {
					return fmt.Sprintf("Nat.dvd_mul_left_of_dvd (%s) (%s)", tr, cmRenderExpr(bin.Left, varMap)), true
				}
			}
		}
		return "", false
	}
	return build(expr)
}

func cmBuildNatExprDvdTerm(expr, D cmExpr, flat cmFlatStmt, env cmLocalEnv) (string, bool) {
	var build func(e cmExpr) (string, bool)
	build = func(e cmExpr) (string, bool) {
		if cmExprEqual(e, D) {
			return fmt.Sprintf("Nat.dvd_refl (%s)", cmRenderExpr(D, env.VarMap)), true
		}
		for hi, h := range flat.Hyps {
			if hc, ok := h.(cmCmp); ok && hc.Op == "∣" && cmExprEqual(hc.Left, D) && cmExprEqual(hc.Right, e) {
				return env.HypNames[hi], true
			}
		}
		if lit, ok := e.(cmIntLit); ok && lit.Val.Sign() == 0 {
			return fmt.Sprintf("Nat.dvd_zero (%s)", cmRenderExpr(D, env.VarMap)), true
		}
		if bin, ok := e.(cmBin); ok {
			switch bin.Op {
			case "+":
				tl, okL := build(bin.Left)
				tr, okR := build(bin.Right)
				if okL && okR {
					return fmt.Sprintf("Nat.dvd_add (%s) (%s)", tl, tr), true
				}
			case "-":
				tl, okL := build(bin.Left)
				tr, okR := build(bin.Right)
				if okL && okR {
					return fmt.Sprintf("Nat.dvd_sub (%s) (%s)", tl, tr), true
				}
			case "*":
				if tl, okL := build(bin.Left); okL {
					return fmt.Sprintf("Nat.dvd_mul_right_of_dvd (%s) (%s)", tl, cmRenderExpr(bin.Right, env.VarMap)), true
				}
				if tr, okR := build(bin.Right); okR {
					return fmt.Sprintf("Nat.dvd_mul_left_of_dvd (%s) (%s)", tr, cmRenderExpr(bin.Left, env.VarMap)), true
				}
			}
		}
		return "", false
	}
	return build(expr)
}

func cmSynthFibMonotoneDvd(flat cmFlatStmt, stmt string, D, E cmExpr, _ int) (ComposedProof, bool) {
	fA, okA := D.(cmCall)
	fC, okC := E.(cmCall)
	if !okA || !okC || fA.Fn != "noetherFib" || fC.Fn != "noetherFib" || len(fA.Args) != 1 || len(fC.Args) != 1 {
		return ComposedProof{}, false
	}
	A, C := fA.Args[0], fC.Args[0]
	// Skip trivial reflexive `noetherFib A ∣ noetherFib A`.
	if cmExprEqual(A, C) {
		return ComposedProof{}, false
	}
	env := cmMakeLocalEnv(flat, stmt)
	dvdTerm, ok := cmBuildNatExprDvdTerm(C, A, flat, env)
	if !ok {
		return ComposedProof{}, false
	}

	subStmt := "∀ d k : Nat, d ∣ k → noetherFib d ∣ noetherFib k"
	hit, okH := composeAtomicProbe(subStmt)
	if !okH {
		return ComposedProof{}, false
	}

	header, subNames := cmEmitSubLemmasHeader(env, []cmSolvedSub{{Stmt: subStmt, Tactic: hit.Tactic}})
	aStr := cmRenderExprPrec(A, 85, env.VarMap, nil)
	cStr := cmRenderExprPrec(C, 85, env.VarMap, nil)

	var sb strings.Builder
	sb.WriteString(header)
	if len(env.IntroNames) > 0 {
		fmt.Fprintf(&sb, "intro %s\n", strings.Join(env.IntroNames, " "))
	}
	fmt.Fprintf(&sb, "exact %s %s %s (%s)", subNames[0], aStr, cStr, dvdTerm)

	return ComposedProof{
		Tactic:    sb.String(),
		SubLemmas: []string{subStmt},
		Engines:   []string{hit.Engine},
	}, true
}

func cmMatchMersenneExpr(e cmExpr) (base *big.Int, exp cmExpr, ok bool) {
	sub, okS := e.(cmBin)
	if !okS || sub.Op != "-" {
		return nil, nil, false
	}
	one, okOne := sub.Right.(cmIntLit)
	if !okOne || one.Val.Cmp(big.NewInt(1)) != 0 {
		return nil, nil, false
	}
	pw, okP := sub.Left.(cmBin)
	if !okP || pw.Op != "^" {
		return nil, nil, false
	}
	bLit, okB := pw.Left.(cmIntLit)
	if !okB || bLit.Val.Cmp(big.NewInt(2)) < 0 {
		return nil, nil, false
	}
	return bLit.Val, pw.Right, true
}

func cmSynthMersenneMonotoneDvd(flat cmFlatStmt, stmt string, D, E cmExpr, _ int) (ComposedProof, bool) {
	b1, A, ok1 := cmMatchMersenneExpr(D)
	b2, C, ok2 := cmMatchMersenneExpr(E)
	if !ok1 || !ok2 || b1.Cmp(b2) != 0 || cmExprEqual(A, C) {
		return ComposedProof{}, false
	}
	env := cmMakeLocalEnv(flat, stmt)
	dvdTerm, ok := cmBuildNatExprDvdTerm(C, A, flat, env)
	if !ok {
		return ComposedProof{}, false
	}

	subStmt := fmt.Sprintf("∀ a q : Nat, (%s ^ a - 1) ∣ (%s ^ (a * q) - 1)", b1.String(), b1.String())
	hit, okH := composeAtomicProbe(subStmt)
	if !okH {
		return ComposedProof{}, false
	}

	header, subNames := cmEmitSubLemmasHeader(env, []cmSolvedSub{{Stmt: subStmt, Tactic: hit.Tactic}})
	aStr := cmRenderExprPrec(A, 85, env.VarMap, nil)
	cStr := cmRenderExprPrec(C, 85, env.VarMap, nil)
	hdvd := env.AuxPrefix + "_mdvd"
	qName := env.AuxPrefix + "_mq"
	hqName := env.AuxPrefix + "_mhq"
	hresName := env.AuxPrefix + "_mres"

	var sb strings.Builder
	sb.WriteString(header)
	if len(env.IntroNames) > 0 {
		fmt.Fprintf(&sb, "intro %s\n", strings.Join(env.IntroNames, " "))
	}
	fmt.Fprintf(&sb, "have %s : %s ∣ %s := %s\n", hdvd, aStr, cStr, dvdTerm)
	fmt.Fprintf(&sb, "rcases %s with ⟨%s, %s⟩\n", hdvd, qName, hqName)
	fmt.Fprintf(&sb, "have %s := %s %s %s\n", hresName, subNames[0], aStr, qName)
	fmt.Fprintf(&sb, "rw [← %s] at %s\n", hqName, hresName)
	fmt.Fprintf(&sb, "exact %s", hresName)

	return ComposedProof{
		Tactic:    sb.String(),
		SubLemmas: []string{subStmt},
		Engines:   []string{hit.Engine},
	}, true
}

// ============================================================================
// Combinator 4a: Linear Sum-Combination / Additive Equalities
// ============================================================================

func cmFlattenAdd(e cmExpr) []cmExpr {
	if bin, ok := e.(cmBin); ok && bin.Op == "+" {
		return append(cmFlattenAdd(bin.Left), cmFlattenAdd(bin.Right)...)
	}
	return []cmExpr{e}
}

func cmBuildAddSum(terms []cmExpr) cmExpr {
	cur := terms[0]
	for _, t := range terms[1:] {
		cur = cmBin{Op: "+", Left: cur, Right: t}
	}
	return cur
}

func cmMulSimp(a, b cmExpr) cmExpr {
	al, okA := a.(cmIntLit)
	bl, okB := b.(cmIntLit)
	if okA && okB {
		return cmIntLit{Val: new(big.Int).Mul(al.Val, bl.Val)}
	}
	if okA && al.Val.Cmp(big.NewInt(1)) == 0 {
		return b
	}
	if okB && bl.Val.Cmp(big.NewInt(1)) == 0 {
		return a
	}
	if (okA && al.Val.Sign() == 0) || (okB && bl.Val.Sign() == 0) {
		return cmIntLit{Val: big.NewInt(0)}
	}
	return cmBin{Op: "*", Left: a, Right: b}
}

// cmExpandAdditive algebraically expands top-level sums and products over sums
// (e.g. `(n + 1) * 2 ^ n` -> `[n * 2 ^ n, 2 ^ n]`) without entering function
// call arguments or variable exponents.
func cmExpandAdditive(e cmExpr) []cmExpr {
	const maxExpanded = 10
	var expand func(x cmExpr) []cmExpr
	expand = func(x cmExpr) []cmExpr {
		switch n := x.(type) {
		case cmBin:
			switch n.Op {
			case "+":
				l := expand(n.Left)
				r := expand(n.Right)
				if len(l)+len(r) <= maxExpanded {
					return append(l, r...)
				}
			case "*":
				l := expand(n.Left)
				r := expand(n.Right)
				if (len(l) > 1 || len(r) > 1) && len(l)*len(r) <= maxExpanded {
					var out []cmExpr
					for _, a := range l {
						for _, b := range r {
							out = append(out, cmMulSimp(a, b))
						}
					}
					return out
				}
			case "^":
				if lit, ok := n.Right.(cmIntLit); ok && lit.Val.Cmp(big.NewInt(2)) == 0 {
					base := expand(n.Left)
					if len(base) > 1 && len(base)*len(base) <= maxExpanded {
						var out []cmExpr
						for _, a := range base {
							for _, b := range base {
								out = append(out, cmMulSimp(a, b))
							}
						}
						return out
					}
				}
			}
		}
		return []cmExpr{x}
	}
	return expand(e)
}

func cmStripConstFactor(e cmExpr) (int64, cmExpr, bool) {
	if bin, ok := e.(cmBin); ok && bin.Op == "*" {
		if lit, okL := bin.Left.(cmIntLit); okL && lit.Val.IsInt64() && lit.Val.Int64() >= 2 {
			return lit.Val.Int64(), bin.Right, true
		}
		if lit, okR := bin.Right.(cmIntLit); okR && lit.Val.IsInt64() && lit.Val.Int64() >= 2 {
			return lit.Val.Int64(), bin.Left, true
		}
	}
	return 0, nil, false
}

func cmSynthAdditiveEq(flat cmFlatStmt, stmt string, depth int) (ComposedProof, bool) {
	cmp, ok := flat.Goal.(cmCmp)
	if !ok || cmp.Op != "=" {
		return ComposedProof{}, false
	}

	if res, ok := cmTryAdditiveEqDir(flat, stmt, cmp.Left, cmp.Right, depth); ok {
		return res, true
	}
	if res, ok := cmTryAdditiveEqDir(flat, stmt, cmp.Right, cmp.Left, depth); ok {
		return res, true
	}
	return ComposedProof{}, false
}

func cmTryAdditiveEqDir(flat cmFlatStmt, stmt string, lhs, rhs cmExpr, depth int) (ComposedProof, bool) {
	lhsTerms := cmFlattenAdd(lhs)
	k := len(lhsTerms)
	if k < 2 || k > 4 {
		return ComposedProof{}, false
	}

	// Generate candidate expanded RHS term lists:
	// 1. Direct distributive expansion of RHS.
	// 2. If fewer terms than k and RHS has a small constant multiple `c * X`,
	//    also split `c * X` into `c1 * X + c2 * X` (`c1 + c2 = c`).
	baseRHS := cmExpandAdditive(rhs)
	rhsCandidates := [][]cmExpr{}
	if len(baseRHS) >= k && len(baseRHS) <= 8 {
		rhsCandidates = append(rhsCandidates, baseRHS)
	}
	if len(baseRHS) == k-1 {
		for idx, term := range baseRHS {
			c, inner, ok := cmStripConstFactor(term)
			if !ok || c < 2 || c > 6 {
				continue
			}
			for c1 := int64(1); c1 <= c/2; c1++ {
				c2 := c - c1
				var split []cmExpr
				split = append(split, baseRHS[:idx]...)
				split = append(split, cmMulSimp(cmIntLit{Val: big.NewInt(c1)}, inner))
				split = append(split, cmMulSimp(cmIntLit{Val: big.NewInt(c2)}, inner))
				split = append(split, baseRHS[idx+1:]...)
				rhsCandidates = append(rhsCandidates, split)
			}
		}
	}
	if len(rhsCandidates) == 0 {
		return ComposedProof{}, false
	}

	binderSet := make(map[string]bool, len(flat.Binders))
	for _, b := range flat.Binders {
		binderSet[b.Name] = true
	}
	lhsVars := make([]map[string]bool, k)
	for i, lt := range lhsTerms {
		lhsVars[i] = cmExprBinderVars(lt, binderSet)
	}

	type eqProbeRes struct {
		solved cmSolvedSub
		ok     bool
	}
	memo := make(map[string]eqProbeRes)
	probePair := func(l, r cmExpr) (cmSolvedSub, bool) {
		key := cmRenderExpr(l, nil) + " == " + cmRenderExpr(r, nil)
		if cached, hit := memo[key]; hit {
			return cached.solved, cached.ok
		}
		goal := cmCmp{Op: "=", Left: l, Right: r}
		if sub, ok := cmSolveProjectedSubgoal(flat.Binders, flat.Hyps, goal, depth, false); ok {
			memo[key] = eqProbeRes{solved: sub, ok: true}
			return sub, true
		}
		// Try common constant factor stripping: `c * S = c * T` -> `S = T`.
		if cl, sl, okL := cmStripConstFactor(l); okL {
			if cr, sr, okR := cmStripConstFactor(r); okR && cl == cr {
				stripped := cmCmp{Op: "=", Left: sl, Right: sr}
				if sub, ok := cmSolveProjectedSubgoal(flat.Binders, flat.Hyps, stripped, depth, false); ok {
					memo[key] = eqProbeRes{solved: sub, ok: true}
					return sub, true
				}
			}
		}
		memo[key] = eqProbeRes{ok: false}
		return cmSolvedSub{}, false
	}

	for _, rhsTerms := range rhsCandidates {
		m := len(rhsTerms)
		// Generate ordered partitions of rhsTerms into k non-empty groups.
		// Prioritize assignments where freeVars(B_i) ⊆ freeVars(L_i).
		assignments := cmOrderedPartitions(m, k)
		for _, strictVarSubset := range []bool{true, false} {
			for _, part := range assignments {
				var bExprs []cmExpr
				varOK := true
				for i := 0; i < k; i++ {
					var grp []cmExpr
					for j := 0; j < m; j++ {
						if part[j] == i {
							grp = append(grp, rhsTerms[j])
						}
					}
					bExpr := cmBuildAddSum(grp)
					if strictVarSubset {
						bv := cmExprBinderVars(bExpr, binderSet)
						for v := range bv {
							if !lhsVars[i][v] {
								varOK = false
								break
							}
						}
					}
					if !varOK {
						break
					}
					bExprs = append(bExprs, bExpr)
				}
				if !varOK {
					continue
				}

				solved := make([]cmSolvedSub, k)
				var allSubs, allEngines []string
				allOK := true
				for i := 0; i < k; i++ {
					sub, ok := probePair(lhsTerms[i], bExprs[i])
					if !ok {
						allOK = false
						break
					}
					solved[i] = sub
					allSubs = cmAppendUnique(allSubs, sub.SubLemmas...)
					allEngines = cmAppendUnique(allEngines, sub.Engines...)
				}
				if !allOK || len(allEngines) == 0 {
					continue
				}

				env := cmMakeLocalEnv(flat, stmt)
				header, subNames := cmEmitSubLemmasHeader(env, solved)
				var sb strings.Builder
				sb.WriteString(header)
				if len(env.IntroNames) > 0 {
					fmt.Fprintf(&sb, "intro %s\n", strings.Join(env.IntroNames, " "))
				}
				for i := range solved {
					fmt.Fprintf(&sb, "have %s_e%d := %s\n", env.AuxPrefix, i, cmApplySub(subNames[i], solved[i], env))
				}
				fmt.Fprintf(&sb, "clear %s\n", strings.Join(subNames, " "))
				sb.WriteString("grind")

				return ComposedProof{
					Tactic:    sb.String(),
					SubLemmas: allSubs,
					Engines:   allEngines,
				}, true
			}
		}
	}

	return ComposedProof{}, false
}

// cmOrderedPartitions enumerates surjective assignments of m items into k
// labeled buckets (0..k-1) for small m <= 8, k <= 4.
func cmOrderedPartitions(m, k int) [][]int {
	if m < k || k <= 0 || m > 8 || k > 4 {
		return nil
	}
	var out [][]int
	cur := make([]int, m)
	counts := make([]int, k)
	var dfs func(pos, empty int)
	dfs = func(pos, empty int) {
		if len(out) >= 256 {
			return
		}
		rem := m - pos
		if rem < empty {
			return
		}
		if pos == m {
			cp := make([]int, m)
			copy(cp, cur)
			out = append(out, cp)
			return
		}
		for b := 0; b < k; b++ {
			cur[pos] = b
			wasEmpty := counts[b] == 0
			counts[b]++
			nextEmpty := empty
			if wasEmpty {
				nextEmpty--
			}
			dfs(pos+1, nextEmpty)
			counts[b]--
		}
	}
	dfs(0, k)
	return out
}

// ============================================================================
// Combinator 4b: Cross-Engine Additive Inequalities
// ============================================================================

func cmSynthAdditiveIneq(flat cmFlatStmt, stmt string, depth int) (ComposedProof, bool) {
	cmp, ok := flat.Goal.(cmCmp)
	if !ok {
		return ComposedProof{}, false
	}
	var lhs, rhs cmExpr
	var strict bool
	switch cmp.Op {
	case "≤":
		lhs, rhs, strict = cmp.Left, cmp.Right, false
	case "<":
		lhs, rhs, strict = cmp.Left, cmp.Right, true
	case "≥":
		lhs, rhs, strict = cmp.Right, cmp.Left, false
	case ">":
		lhs, rhs, strict = cmp.Right, cmp.Left, true
	default:
		return ComposedProof{}, false
	}

	lhsTerms := cmFlattenAdd(lhs)
	rhsTerms := cmFlattenAdd(rhs)
	if len(lhsTerms) < 2 || len(rhsTerms) < 2 || len(lhsTerms) > 10 || len(rhsTerms) > 10 {
		return ComposedProof{}, false
	}

	binderSet := make(map[string]bool, len(flat.Binders))
	for _, b := range flat.Binders {
		binderSet[b.Name] = true
	}

	type ineqProbeKey struct {
		l, op, r string
	}
	type ineqProbeVal struct {
		solved cmSolvedSub
		ok     bool
	}
	memo := make(map[ineqProbeKey]ineqProbeVal)
	probeIneq := func(l, r cmExpr, op string) (cmSolvedSub, bool) {
		k := ineqProbeKey{cmRenderExpr(l, nil), op, cmRenderExpr(r, nil)}
		if v, hit := memo[k]; hit {
			return v.solved, v.ok
		}
		goal := cmCmp{Op: op, Left: l, Right: r}
		sub, ok := cmSolveProjectedSubgoal(flat.Binders, flat.Hyps, goal, depth, false)
		memo[k] = ineqProbeVal{solved: sub, ok: ok}
		return sub, ok
	}

	// Helper to solve k groups (L_i, R_i) for either strict `<` or weak `≤` sum.
	solveGroups := func(lGroups, rGroups [][]cmExpr) (ComposedProof, bool) {
		k := len(lGroups)
		solved := make([]cmSolvedSub, k)
		strictCount := 0
		var allSubs, allEngines []string

		for i := 0; i < k; i++ {
			if len(lGroups[i]) == 0 || len(rGroups[i]) == 0 {
				return ComposedProof{}, false
			}
			subL := cmBuildAddSum(lGroups[i])
			subR := cmBuildAddSum(rGroups[i])
			if strict {
				if sub, ok := probeIneq(subL, subR, "<"); ok {
					solved[i] = sub
					strictCount++
					allSubs = cmAppendUnique(allSubs, sub.SubLemmas...)
					allEngines = cmAppendUnique(allEngines, sub.Engines...)
					continue
				}
				if sub, ok := probeIneq(subL, subR, "≤"); ok {
					solved[i] = sub
					allSubs = cmAppendUnique(allSubs, sub.SubLemmas...)
					allEngines = cmAppendUnique(allEngines, sub.Engines...)
					continue
				}
				return ComposedProof{}, false
			}
			if sub, ok := probeIneq(subL, subR, "≤"); ok {
				solved[i] = sub
				allSubs = cmAppendUnique(allSubs, sub.SubLemmas...)
				allEngines = cmAppendUnique(allEngines, sub.Engines...)
				continue
			}
			if sub, ok := probeIneq(subL, subR, "<"); ok {
				solved[i] = sub
				allSubs = cmAppendUnique(allSubs, sub.SubLemmas...)
				allEngines = cmAppendUnique(allEngines, sub.Engines...)
				continue
			}
			return ComposedProof{}, false
		}
		if strict && strictCount == 0 {
			return ComposedProof{}, false
		}
		if len(allEngines) == 0 {
			return ComposedProof{}, false
		}

		env := cmMakeLocalEnv(flat, stmt)
		header, subNames := cmEmitSubLemmasHeader(env, solved)
		var sb strings.Builder
		sb.WriteString(header)
		if len(env.IntroNames) > 0 {
			fmt.Fprintf(&sb, "intro %s\n", strings.Join(env.IntroNames, " "))
		}
		for i := range solved {
			fmt.Fprintf(&sb, "have %s_i%d := %s\n", env.AuxPrefix, i, cmApplySub(subNames[i], solved[i], env))
		}
		fmt.Fprintf(&sb, "clear %s\n", strings.Join(subNames, " "))
		sb.WriteString("omega")

		return ComposedProof{
			Tactic:    sb.String(),
			SubLemmas: allSubs,
			Engines:   allEngines,
		}, true
	}

	// Strategy A: Disjoint Variable Connected Components (2..4 components).
	if res, ok := cmAdditiveIneqByComponents(lhsTerms, rhsTerms, binderSet, solveGroups); ok {
		return res, true
	}

	// Strategy B: Shared-Variable Construct-Signature 2-Split.
	if res, ok := cmAdditiveIneqByTwoSplit(lhsTerms, rhsTerms, binderSet, solveGroups); ok {
		return res, true
	}

	return ComposedProof{}, false
}

func cmExprHasExpOrFact(e cmExpr, binderSet map[string]bool) bool {
	if e == nil {
		return false
	}
	switch n := e.(type) {
	case cmBin:
		if n.Op == "^" && len(cmExprBinderVars(n.Right, binderSet)) > 0 {
			return true
		}
		return cmExprHasExpOrFact(n.Left, binderSet) || cmExprHasExpOrFact(n.Right, binderSet)
	case cmCall:
		if n.Fn == "noetherFact" {
			return true
		}
		for _, a := range n.Args {
			if cmExprHasExpOrFact(a, binderSet) {
				return true
			}
		}
	case cmNeg:
		return cmExprHasExpOrFact(n.Sub, binderSet)
	case cmCast:
		return cmExprHasExpOrFact(n.Sub, binderSet)
	}
	return false
}

func cmAdditiveIneqByComponents(
	lhsTerms, rhsTerms []cmExpr,
	binderSet map[string]bool,
	solveGroups func(lGroups, rGroups [][]cmExpr) (ComposedProof, bool),
) (ComposedProof, bool) {
	// Union-find over binder variables co-occurring inside any single additive term.
	parent := make(map[string]string)
	var find func(string) string
	find = func(x string) string {
		if parent[x] != x {
			parent[x] = find(parent[x])
		}
		return parent[x]
	}
	union := func(a, b string) {
		ra, rb := find(a), find(b)
		if ra != rb {
			if ra < rb {
				parent[rb] = ra
			} else {
				parent[ra] = rb
			}
		}
	}

	registerTerm := func(e cmExpr) map[string]bool {
		vs := cmExprBinderVars(e, binderSet)
		var first string
		for v := range vs {
			if _, ok := parent[v]; !ok {
				parent[v] = v
			}
			if first == "" {
				first = v
			} else {
				union(first, v)
			}
		}
		return vs
	}

	lhsVars := make([]map[string]bool, len(lhsTerms))
	for i, t := range lhsTerms {
		lhsVars[i] = registerTerm(t)
	}
	rhsVars := make([]map[string]bool, len(rhsTerms))
	for i, t := range rhsTerms {
		rhsVars[i] = registerTerm(t)
	}

	rootToComp := make(map[string]int)
	var compRoots []string
	for v := range parent {
		r := find(v)
		if _, ok := rootToComp[r]; !ok {
			rootToComp[r] = len(compRoots)
			compRoots = append(compRoots, r)
		}
	}
	numComps := len(compRoots)
	if numComps < 2 || numComps > 4 {
		return ComposedProof{}, false
	}

	// Deterministic component ordering.
	sort.Strings(compRoots)
	for i, r := range compRoots {
		rootToComp[r] = i
	}

	baseL := make([][]cmExpr, numComps)
	baseR := make([][]cmExpr, numComps)
	type constItem struct {
		isRHS bool
		idx   int
		expr  cmExpr
	}
	var consts []constItem

	for i, t := range lhsTerms {
		if len(lhsVars[i]) == 0 {
			consts = append(consts, constItem{isRHS: false, idx: i, expr: t})
			continue
		}
		for v := range lhsVars[i] {
			c := rootToComp[find(v)]
			baseL[c] = append(baseL[c], t)
			break
		}
	}
	for i, t := range rhsTerms {
		if len(rhsVars[i]) == 0 {
			consts = append(consts, constItem{isRHS: true, idx: i, expr: t})
			continue
		}
		for v := range rhsVars[i] {
			c := rootToComp[find(v)]
			baseR[c] = append(baseR[c], t)
			break
		}
	}

	if len(consts) > 3 {
		return ComposedProof{}, false
	}

	// Prefer assigning constants to components that contain variable-exponent / factorial terms first.
	compOrder := make([]int, numComps)
	for i := 0; i < numComps; i++ {
		compOrder[i] = i
	}
	sort.SliceStable(compOrder, func(i, j int) bool {
		hi := false
		for _, e := range baseR[compOrder[i]] {
			if cmExprHasExpOrFact(e, binderSet) {
				hi = true
			}
		}
		hj := false
		for _, e := range baseR[compOrder[j]] {
			if cmExprHasExpOrFact(e, binderSet) {
				hj = true
			}
		}
		return hi && !hj
	})

	// Enumerate assignments of constant terms while preserving original relative term order.
	assign := make([]int, len(consts))
	var search func(pos int) (ComposedProof, bool)
	search = func(pos int) (ComposedProof, bool) {
		if pos == len(consts) {
			lGroups := make([][]cmExpr, numComps)
			rGroups := make([][]cmExpr, numComps)
			lConstComp := make(map[int]int)
			rConstComp := make(map[int]int)
			for ci, it := range consts {
				if it.isRHS {
					rConstComp[it.idx] = assign[ci]
				} else {
					lConstComp[it.idx] = assign[ci]
				}
			}
			for i, t := range lhsTerms {
				if c, ok := lConstComp[i]; ok {
					lGroups[c] = append(lGroups[c], t)
				} else {
					for v := range lhsVars[i] {
						c := rootToComp[find(v)]
						lGroups[c] = append(lGroups[c], t)
						break
					}
				}
			}
			for i, t := range rhsTerms {
				if c, ok := rConstComp[i]; ok {
					rGroups[c] = append(rGroups[c], t)
				} else {
					for v := range rhsVars[i] {
						c := rootToComp[find(v)]
						rGroups[c] = append(rGroups[c], t)
						break
					}
				}
			}
			return solveGroups(lGroups, rGroups)
		}
		for _, c := range compOrder {
			assign[pos] = c
			if res, ok := search(pos + 1); ok {
				return res, true
			}
		}
		return ComposedProof{}, false
	}

	return search(0)
}

func cmAdditiveIneqByTwoSplit(
	lhsTerms, rhsTerms []cmExpr,
	binderSet map[string]bool,
	solveGroups func(lGroups, rGroups [][]cmExpr) (ComposedProof, bool),
) (ComposedProof, bool) {
	q := len(rhsTerms)
	p := len(lhsTerms)
	if q > 6 || p > 8 {
		return ComposedProof{}, false
	}

	rhsVars := make([]map[string]bool, q)
	for i, t := range rhsTerms {
		rhsVars[i] = cmExprBinderVars(t, binderSet)
	}
	lhsVars := make([]map[string]bool, p)
	for i, t := range lhsTerms {
		lhsVars[i] = cmExprBinderVars(t, binderSet)
	}

	// Canonical unordered 2-partitions of rhsTerms: bit 0 is always in group A (0).
	type rhsSplit struct {
		mask  int
		score int
	}
	var splits []rhsSplit
	limit := 1 << (q - 1)
	for m := 1; m < limit; m++ {
		// m represents items 1..q-1 placed in group B (bit=1) vs group A (bit=0).
		expA, expB := false, false
		if cmExprHasExpOrFact(rhsTerms[0], binderSet) {
			expA = true
		}
		for i := 1; i < q; i++ {
			if (m>>(i-1))&1 == 1 {
				if cmExprHasExpOrFact(rhsTerms[i], binderSet) {
					expB = true
				}
			} else {
				if cmExprHasExpOrFact(rhsTerms[i], binderSet) {
					expA = true
				}
			}
		}
		score := 0
		if expA && expB {
			score += 10
		}
		splits = append(splits, rhsSplit{mask: m, score: score})
	}
	sort.SliceStable(splits, func(i, j int) bool { return splits[i].score > splits[j].score })

	for _, sp := range splits {
		var rA, rB []cmExpr
		varsA := make(map[string]bool)
		varsB := make(map[string]bool)
		rA = append(rA, rhsTerms[0])
		for v := range rhsVars[0] {
			varsA[v] = true
		}
		for i := 1; i < q; i++ {
			if (sp.mask>>(i-1))&1 == 1 {
				rB = append(rB, rhsTerms[i])
				for v := range rhsVars[i] {
					varsB[v] = true
				}
			} else {
				rA = append(rA, rhsTerms[i])
				for v := range rhsVars[i] {
					varsA[v] = true
				}
			}
		}

		// Partition lhsTerms with variable-subset compatibility pruning.
		// -1 = undecided, 0 = forced A, 1 = forced B.
		forced := make([]int, p)
		var flex []int
		possible := true
		for i := 0; i < p; i++ {
			inA := cmIsSubset(lhsVars[i], varsA)
			inB := cmIsSubset(lhsVars[i], varsB)
			switch {
			case inA && !inB:
				forced[i] = 0
			case !inA && inB:
				forced[i] = 1
			case inA && inB:
				forced[i] = -1
				flex = append(flex, i)
			default:
				possible = false
			}
			if !possible {
				break
			}
		}
		if !possible || len(flex) > 5 {
			continue
		}

		fLimit := 1 << len(flex)
		for fm := 0; fm < fLimit; fm++ {
			var lA, lB []cmExpr
			flexIdx := 0
			for i := 0; i < p; i++ {
				side := forced[i]
				if side == -1 {
					side = (fm >> flexIdx) & 1
					flexIdx++
				}
				if side == 0 {
					lA = append(lA, lhsTerms[i])
				} else {
					lB = append(lB, lhsTerms[i])
				}
			}
			if len(lA) == 0 || len(lB) == 0 {
				continue
			}
			if res, ok := solveGroups([][]cmExpr{lA, lB}, [][]cmExpr{rA, rB}); ok {
				return res, true
			}
		}
	}

	return ComposedProof{}, false
}

func cmIsSubset(sub, sup map[string]bool) bool {
	for k := range sub {
		if !sup[k] {
			return false
		}
	}
	return true
}
