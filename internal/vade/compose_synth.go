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

// cmValidateStatement validates stmt while tolerating multi-line `\n` whitespace
// (checking control chars, comments, balanced delimiters, and forbidden tokens).
func cmValidateStatement(stmt string) error {
	norm := strings.ReplaceAll(stmt, "\r\n", "\n")
	for i := 0; i < len(norm); i++ {
		b := norm[i]
		if b == '\r' || b == '\v' || b == '\f' || b == 0 {
			return fmt.Errorf("forbidden control character 0x%02x in statement", b)
		}
	}
	flat := strings.ReplaceAll(norm, "\n", " ")
	return ValidateLeanStatement(flat)
}

func synthesizeComposedDepth(stmt string, depth int) (ComposedProof, bool) {
	if depth > composeMaxDepth {
		return ComposedProof{}, false
	}
	if err := cmValidateStatement(stmt); err != nil {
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

	// Combinator 9 (pre-conjunction for shared even-division rewrite):
	// Power-of-b Even-Product Division & Exponential Floor.
	if res, ok := cmSynthPowEvenDiv(flat, stmt, depth); ok {
		return res, true
	}
	// Combinator 9b: Pythagorean triple divisibility + AM-GM minimal hypotenuse bound.
	if res, ok := cmSynthPythagoreanBridge(flat, stmt); ok {
		return res, true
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
	// Combinator 6: Modular Obstruction, Congruent/Parity Gap & Divisibility Substitution.
	if res, ok := cmSynthModObstructionGap(flat, stmt, depth); ok {
		return res, true
	}
	// Combinator 7: Parity Tightening, Multiplicative Cancellation & Monotone Bound Composition.
	if res, ok := cmSynthParityAndCancel(flat, stmt, depth); ok {
		return res, true
	}
	// Combinator 8: Euclidean Div-Mod Substitution (`Nat.div_add_mod`).
	if res, ok := cmSynthEuclidDivMod(flat, stmt, depth); ok {
		return res, true
	}
	// Combinator 10: Small-Case Pell / Quadratic Diophantine Threshold Elimination.
	if res, ok := cmSynthPellThreshold(flat, stmt, depth); ok {
		return res, true
	}
	// Combinator 11: Non-trivial Polynomial Substitution Identity, Exact Poly Divisibility & Shifted Cone.
	if res, ok := cmSynthNonTrivialPolyLeaf(flat, stmt, depth); ok {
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
	hasSolved := make([]bool, len(leaves))
	nonTrivialCount := 0
	var allSubs []string
	var allEngines []string
	for i, leaf := range leaves {
		if sub, ok := cmSolveProjectedSubgoal(flat.Binders, flat.Hyps, leaf, depth, true); ok {
			solved[i] = sub
			hasSolved[i] = true
			nonTrivialCount++
			allSubs = cmAppendUnique(allSubs, sub.SubLemmas...)
			allEngines = cmAppendUnique(allEngines, sub.Engines...)
		}
	}
	if nonTrivialCount == 0 {
		return ComposedProof{}, false
	}
	// Pass 2: Safe Go-verified elementary linear (`omega`) leaf fallback for
	// mixed conjunctions where at least one branch is already deeply symbolic.
	for i, leaf := range leaves {
		if hasSolved[i] {
			continue
		}
		sub, ok := cmSolveVerifiedLinearLeaf(flat.Binders, flat.Hyps, leaf)
		if !ok {
			return ComposedProof{}, false
		}
		solved[i] = sub
		hasSolved[i] = true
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

// ============================================================================
// Stair 35 Shared Polynomial, Bound-Propagation & Soundness Helpers
// ============================================================================

func cmPolyTotalDeg(p *cmPoly) int {
	maxDeg := 0
	nv := len(p.vars)
	for k := range p.terms {
		d := 0
		for _, e := range cmParsePolyKey(k, nv) {
			d += e
		}
		if d > maxDeg {
			maxDeg = d
		}
	}
	return maxDeg
}

func cmPolyMakeVar(vars []string, name string) *cmPoly {
	p := newCMPoly(vars)
	exps := make([]int, len(vars))
	for i, v := range vars {
		if v == name {
			exps[i] = 1
		}
	}
	p.addTerm(exps, big.NewInt(1))
	return p
}

func cmPolyMakeConst(vars []string, val int64) *cmPoly {
	p := newCMPoly(vars)
	p.addTerm(make([]int, len(vars)), big.NewInt(val))
	return p
}

func cmPolyScale(p *cmPoly, factor *big.Int) *cmPoly {
	out := newCMPoly(p.vars)
	if factor.Sign() == 0 {
		return out
	}
	for k, c := range p.terms {
		out.terms[k] = new(big.Int).Mul(c, factor)
	}
	return out
}

func cmPolySubst(p *cmPoly, targetVars []string, subst map[string]*cmPoly) (*cmPoly, bool) {
	out := newCMPoly(targetVars)
	n := len(p.vars)
	for k, c := range p.terms {
		exps := cmParsePolyKey(k, n)
		term := newCMPoly(targetVars)
		term.addTerm(make([]int, len(targetVars)), c)
		for i, e := range exps {
			if e == 0 {
				continue
			}
			rep, ok := subst[p.vars[i]]
			if !ok {
				return nil, false
			}
			pw, okP := rep.pow(e)
			if !okP {
				return nil, false
			}
			term = term.mul(pw)
			if len(term.terms) > 256 {
				return nil, false
			}
		}
		out = out.add(term)
		if len(out.terms) > 256 {
			return nil, false
		}
	}
	return out, true
}

func cmLexCmpExps(a, b []int) int {
	for i := 0; i < len(a) && i < len(b); i++ {
		if a[i] != b[i] {
			if a[i] > b[i] {
				return 1
			}
			return -1
		}
	}
	return 0
}

func cmPolyLeadTerm(p *cmPoly) (exps []int, coeff *big.Int, ok bool) {
	if p.isZero() {
		return nil, nil, false
	}
	nv := len(p.vars)
	var bestExps []int
	var bestCoeff *big.Int
	for k, c := range p.terms {
		e := cmParsePolyKey(k, nv)
		if bestExps == nil || cmLexCmpExps(e, bestExps) > 0 {
			bestExps = e
			bestCoeff = c
		}
	}
	return bestExps, new(big.Int).Set(bestCoeff), true
}

func cmBigIntSqrtExact(n *big.Int) (*big.Int, bool) {
	if n.Sign() < 0 {
		return nil, false
	}
	r := new(big.Int).Sqrt(n)
	if new(big.Int).Mul(r, r).Cmp(n) != 0 {
		return nil, false
	}
	return r, true
}

// cmPolyExactSqrt returns Q such that Q * Q == p over Z[vars], if such a polynomial exists.
func cmPolyExactSqrt(p *cmPoly) (*cmPoly, bool) {
	if p.isZero() {
		return newCMPoly(p.vars), true
	}
	nv := len(p.vars)
	leadE, leadC, ok := cmPolyLeadTerm(p)
	if !ok || leadC.Sign() <= 0 {
		return nil, false
	}
	rLeadC, okSq := cmBigIntSqrtExact(leadC)
	if !okSq {
		return nil, false
	}
	rLeadE := make([]int, nv)
	for i, e := range leadE {
		if e%2 != 0 {
			return nil, false
		}
		rLeadE[i] = e / 2
	}

	q := newCMPoly(p.vars)
	q.addTerm(rLeadE, rLeadC)
	twoLeadC := new(big.Int).Mul(big.NewInt(2), rLeadC)

	for step := 0; step < 24; step++ {
		rem := p.sub(q.mul(q))
		if rem.isZero() {
			return q, true
		}
		re, rc, okR := cmPolyLeadTerm(rem)
		if !okR {
			return nil, false
		}
		tCoeff, mod := new(big.Int).QuoRem(rc, twoLeadC, new(big.Int))
		if mod.Sign() != 0 || tCoeff.Sign() == 0 {
			return nil, false
		}
		tExps := make([]int, nv)
		for i := 0; i < nv; i++ {
			if re[i] < rLeadE[i] {
				return nil, false
			}
			tExps[i] = re[i] - rLeadE[i]
		}
		if cmLexCmpExps(tExps, rLeadE) >= 0 {
			return nil, false
		}
		q.addTerm(tExps, tCoeff)
	}
	if p.sub(q.mul(q)).isZero() {
		return q, true
	}
	return nil, false
}

// cmPolyExactDiv checks whether `div` divides `num` in Z[vars] (for monomial
// `div` or univariate `div`), returning Q with `div * Q == num`.
func cmPolyExactDiv(num, div *cmPoly) (*cmPoly, bool) {
	if div.isZero() {
		return nil, false
	}
	if num.isZero() {
		return newCMPoly(num.vars), true
	}
	nv := len(num.vars)

	// Case 1: Monomial divisor (1 term).
	if len(div.terms) == 1 {
		dE, dC, _ := cmPolyLeadTerm(div)
		q := newCMPoly(num.vars)
		for k, c := range num.terms {
			e := cmParsePolyKey(k, nv)
			qc, rem := new(big.Int).QuoRem(c, dC, new(big.Int))
			if rem.Sign() != 0 {
				return nil, false
			}
			ne := make([]int, nv)
			for i := 0; i < nv; i++ {
				if e[i] < dE[i] {
					return nil, false
				}
				ne[i] = e[i] - dE[i]
			}
			q.addTerm(ne, qc)
		}
		if num.sub(div.mul(q)).isZero() {
			return q, true
		}
		return nil, false
	}

	// Case 2: Multivariate lex polynomial long division (exact for univariate & linear/binomial divisors).
	dLeadE, dLeadC, okD := cmPolyLeadTerm(div)
	if !okD || dLeadC.Sign() == 0 {
		return nil, false
	}
	rem := newCMPoly(num.vars)
	for k, c := range num.terms {
		rem.terms[k] = new(big.Int).Set(c)
	}
	q := newCMPoly(num.vars)
	for step := 0; step < 48 && !rem.isZero(); step++ {
		rE, rC, okR := cmPolyLeadTerm(rem)
		if !okR {
			return nil, false
		}
		qc, md := new(big.Int).QuoRem(rC, dLeadC, new(big.Int))
		if md.Sign() != 0 {
			return nil, false
		}
		tE := make([]int, nv)
		for i := 0; i < nv; i++ {
			if rE[i] < dLeadE[i] {
				return nil, false
			}
			tE[i] = rE[i] - dLeadE[i]
		}
		tPoly := newCMPoly(num.vars)
		tPoly.addTerm(tE, qc)
		q.addTerm(tE, qc)
		rem = rem.sub(div.mul(tPoly))
		if len(rem.terms) > 256 {
			return nil, false
		}
	}
	if rem.isZero() && num.sub(div.mul(q)).isZero() {
		return q, true
	}
	return nil, false
}

func cmEvalSignedConst(e cmExpr) (int64, bool) {
	switch n := e.(type) {
	case cmIntLit:
		if n.Val != nil && n.Val.IsInt64() {
			return n.Val.Int64(), true
		}
	case cmNeg:
		v, ok := cmEvalSignedConst(n.Sub)
		if ok {
			return -v, true
		}
	case cmCast:
		return cmEvalSignedConst(n.Sub)
	}
	return 0, false
}

type cmVarBounds struct {
	lo    map[string]int64
	hasLo map[string]bool
	hi    map[string]int64
	hasHi map[string]bool
}

func cmExtractLinearBounds(binders []cmBinder, hyps []cmProp) cmVarBounds {
	vb := cmVarBounds{
		lo:    make(map[string]int64),
		hasLo: make(map[string]bool),
		hi:    make(map[string]int64),
		hasHi: make(map[string]bool),
	}
	btypes := cmBinderTypeMap(binders)
	setLo := func(v string, val int64) bool {
		if !vb.hasLo[v] || val > vb.lo[v] {
			vb.lo[v] = val
			vb.hasLo[v] = true
			return true
		}
		return false
	}
	setHi := func(v string, val int64) bool {
		if !vb.hasHi[v] || val < vb.hi[v] {
			vb.hi[v] = val
			vb.hasHi[v] = true
			return true
		}
		return false
	}

	for _, b := range binders {
		if btypes[b.Name] == "Nat" {
			setLo(b.Name, 0)
		}
	}

	// Flatten conjunctive hypotheses locally.
	var flat []cmProp
	var rec func(p cmProp)
	rec = func(p cmProp) {
		if a, ok := p.(cmAnd); ok {
			rec(a.Left)
			rec(a.Right)
			return
		}
		flat = append(flat, p)
	}
	for _, h := range hyps {
		rec(h)
	}

	// Fixed-point propagation of unary and 2-var order bounds.
	changed := true
	for iter := 0; changed && iter < 16; iter++ {
		changed = false
		for _, h := range flat {
			cmp, ok := h.(cmCmp)
			if !ok {
				continue
			}
			vl, okVL := cmp.Left.(cmVar)
			vr, okVR := cmp.Right.(cmVar)
			cl, okCL := cmEvalSignedConst(cmp.Left)
			cr, okCR := cmEvalSignedConst(cmp.Right)

			if okVL && okCR {
				switch cmp.Op {
				case "≥":
					if setLo(vl.Name, cr) {
						changed = true
					}
				case ">":
					if setLo(vl.Name, cr+1) {
						changed = true
					}
				case "≤":
					if setHi(vl.Name, cr) {
						changed = true
					}
				case "<":
					if setHi(vl.Name, cr-1) {
						changed = true
					}
				case "=":
					if setLo(vl.Name, cr) {
						changed = true
					}
					if setHi(vl.Name, cr) {
						changed = true
					}
				case "≠":
					if cr == 0 && btypes[vl.Name] == "Nat" {
						if setLo(vl.Name, 1) {
							changed = true
						}
					}
				}
			} else if okCL && okVR {
				switch cmp.Op {
				case "≤":
					if setLo(vr.Name, cl) {
						changed = true
					}
				case "<":
					if setLo(vr.Name, cl+1) {
						changed = true
					}
				case "≥":
					if setHi(vr.Name, cl) {
						changed = true
					}
				case ">":
					if setHi(vr.Name, cl-1) {
						changed = true
					}
				case "=":
					if setLo(vr.Name, cl) {
						changed = true
					}
					if setHi(vr.Name, cl) {
						changed = true
					}
				case "≠":
					if cl == 0 && btypes[vr.Name] == "Nat" {
						if setLo(vr.Name, 1) {
							changed = true
						}
					}
				}
			} else if okVL && okVR {
				switch cmp.Op {
				case ">":
					if vb.hasLo[vr.Name] && setLo(vl.Name, vb.lo[vr.Name]+1) {
						changed = true
					}
					if vb.hasHi[vl.Name] && setHi(vr.Name, vb.hi[vl.Name]-1) {
						changed = true
					}
				case "≥":
					if vb.hasLo[vr.Name] && setLo(vl.Name, vb.lo[vr.Name]) {
						changed = true
					}
					if vb.hasHi[vl.Name] && setHi(vr.Name, vb.hi[vl.Name]) {
						changed = true
					}
				case "<":
					if vb.hasLo[vl.Name] && setLo(vr.Name, vb.lo[vl.Name]+1) {
						changed = true
					}
					if vb.hasHi[vr.Name] && setHi(vl.Name, vb.hi[vr.Name]-1) {
						changed = true
					}
				case "≤":
					if vb.hasLo[vl.Name] && setLo(vr.Name, vb.lo[vl.Name]) {
						changed = true
					}
					if vb.hasHi[vr.Name] && setHi(vl.Name, vb.hi[vr.Name]) {
						changed = true
					}
				case "=":
					if vb.hasLo[vl.Name] && setLo(vr.Name, vb.lo[vl.Name]) {
						changed = true
					}
					if vb.hasLo[vr.Name] && setLo(vl.Name, vb.lo[vr.Name]) {
						changed = true
					}
					if vb.hasHi[vl.Name] && setHi(vr.Name, vb.hi[vl.Name]) {
						changed = true
					}
					if vb.hasHi[vr.Name] && setHi(vl.Name, vb.hi[vr.Name]) {
						changed = true
					}
				}
			}
		}
	}
	return vb
}

func cmSubstExprVars(e cmExpr, repl map[string]cmExpr) cmExpr {
	if e == nil {
		return nil
	}
	switch n := e.(type) {
	case cmVar:
		if r, ok := repl[n.Name]; ok {
			return r
		}
		return n
	case cmNeg:
		return cmNeg{Sub: cmSubstExprVars(n.Sub, repl)}
	case cmCast:
		return cmCast{Sub: cmSubstExprVars(n.Sub, repl), Type: n.Type}
	case cmBin:
		return cmBin{Op: n.Op, Left: cmSubstExprVars(n.Left, repl), Right: cmSubstExprVars(n.Right, repl)}
	case cmCall:
		args := make([]cmExpr, len(n.Args))
		for i, a := range n.Args {
			args[i] = cmSubstExprVars(a, repl)
		}
		return cmCall{Fn: n.Fn, Args: args}
	default:
		return e
	}
}

func cmAllBindersOfType(binders []cmBinder, want string) ([]string, bool) {
	if len(binders) == 0 || len(binders) > 8 {
		return nil, false
	}
	out := make([]string, len(binders))
	for i, b := range binders {
		if cmStripOuterParens(b.Type) != want {
			return nil, false
		}
		out[i] = b.Name
	}
	return out, true
}

func cmNormalizeIneqCmp(cmp cmCmp) (lo, hi cmExpr, strict bool, ok bool) {
	switch cmp.Op {
	case "≤":
		return cmp.Left, cmp.Right, false, true
	case "≥":
		return cmp.Right, cmp.Left, false, true
	case "<":
		return cmp.Left, cmp.Right, true, true
	case ">":
		return cmp.Right, cmp.Left, true, true
	}
	return nil, nil, false, false
}

// cmSolveVerifiedLinearLeaf proves an elementary linear comparison subgoal via
// `omega` ONLY after verifying its soundness via exact interval bound
// propagation in Go. Used strictly as Pass-2 fallback inside cmSynthConjunction
// when at least one sibling branch is already deeply symbolic.
func cmSolveVerifiedLinearLeaf(binders []cmBinder, hyps []cmProp, subGoal cmProp) (cmSolvedSub, bool) {
	cmp, ok := subGoal.(cmCmp)
	if !ok {
		return cmSolvedSub{}, false
	}
	btypes := cmBinderTypeMap(binders)
	dom := cmInferCmpDomain(cmp.Left, cmp.Right, btypes)
	if dom != "Nat" && dom != "Int" {
		return cmSolvedSub{}, false
	}
	loExpr, hiExpr, strict, isIneq := cmNormalizeIneqCmp(cmp)
	if !isIneq && cmp.Op != "=" {
		return cmSolvedSub{}, false
	}

	// Build projection with the richest structured mask (transitive closure if distinct from subset).
	masks := cmBuildCandidateHypMasks(binders, hyps, subGoal)
	if len(masks) == 0 {
		return cmSolvedSub{}, false
	}
	mask := masks[0]
	countTrue := func(m []bool) int {
		c := 0
		for _, b := range m {
			if b {
				c++
			}
		}
		return c
	}
	for i := 1; i < len(masks) && i < 3; i++ {
		if countTrue(masks[i]) > countTrue(mask) {
			mask = masks[i]
		}
	}
	subStmt, bIdxs, hIdxs := cmProjectSubStmt(binders, hyps, mask, subGoal)
	if cmValidateStatement(subStmt) != nil {
		return cmSolvedSub{}, false
	}
	var keptBinders []cmBinder
	for _, bi := range bIdxs {
		keptBinders = append(keptBinders, binders[bi])
	}
	var keptHyps []cmProp
	for _, hi := range hIdxs {
		keptHyps = append(keptHyps, hyps[hi])
	}

	// Direct hypothesis match.
	for _, h := range keptHyps {
		if cmRenderProp(h, nil) == cmRenderProp(subGoal, nil) {
			var intros []string
			for i := range keptBinders {
				intros = append(intros, fmt.Sprintf("_lv%d", i))
			}
			for i := range keptHyps {
				intros = append(intros, fmt.Sprintf("_lh%d", i))
			}
			tac := fmt.Sprintf("intro %s\nomega", strings.Join(intros, " "))
			return cmSolvedSub{
				Stmt:       subStmt,
				Tactic:     tac,
				SubLemmas:  []string{subStmt},
				Engines:    []string{SymbolicEngineMultiStepComposer},
				BinderIdxs: bIdxs,
				HypIdxs:    hIdxs,
			}, true
		}
	}

	vars := make([]string, len(keptBinders))
	for i, b := range keptBinders {
		if cmStripOuterParens(b.Type) != dom {
			return cmSolvedSub{}, false
		}
		vars[i] = b.Name
	}

	// Substitute acyclic linear variable definitions `v = E` before interval check.
	repl := make(map[string]cmExpr)
	for _, h := range keptHyps {
		hc, okH := h.(cmCmp)
		if !okH || hc.Op != "=" {
			continue
		}
		if v, okV := hc.Left.(cmVar); okV {
			rhsVars := cmExprBinderVars(hc.Right, map[string]bool{v.Name: true})
			if !rhsVars[v.Name] {
				if _, dup := repl[v.Name]; !dup {
					repl[v.Name] = hc.Right
				}
			}
		} else if v, okV := hc.Right.(cmVar); okV {
			lhsVars := cmExprBinderVars(hc.Left, map[string]bool{v.Name: true})
			if !lhsVars[v.Name] {
				if _, dup := repl[v.Name]; !dup {
					repl[v.Name] = hc.Left
				}
			}
		}
	}

	allowSub := dom == "Int"
	if cmp.Op == "=" {
		pl, okL := cmExprToPoly(cmSubstExprVars(cmp.Left, repl), vars, allowSub, btypes)
		pr, okR := cmExprToPoly(cmSubstExprVars(cmp.Right, repl), vars, allowSub, btypes)
		if !okL || !okR || cmPolyTotalDeg(pl) > 1 || cmPolyTotalDeg(pr) > 1 || !pl.sub(pr).isZero() {
			return cmSolvedSub{}, false
		}
	} else {
		pLo, okL := cmExprToPoly(cmSubstExprVars(loExpr, repl), vars, allowSub, btypes)
		pHi, okH := cmExprToPoly(cmSubstExprVars(hiExpr, repl), vars, allowSub, btypes)
		if !okL || !okH || cmPolyTotalDeg(pLo) > 1 || cmPolyTotalDeg(pHi) > 1 {
			return cmSolvedSub{}, false
		}
		diff := pHi.sub(pLo)
		if strict {
			diff = diff.sub(cmPolyMakeConst(vars, 1))
		}
		vb := cmExtractLinearBounds(keptBinders, keptHyps)
		// Compute guaranteed lower bound on `diff = c0 + ∑ c_i * v_i`.
		minVal := big.NewInt(0)
		for k, c := range diff.terms {
			exps := cmParsePolyKey(k, len(vars))
			vIdx := -1
			for i, e := range exps {
				if e > 0 {
					vIdx = i
					break
				}
			}
			if vIdx < 0 {
				minVal.Add(minVal, c)
				continue
			}
			vn := vars[vIdx]
			if c.Sign() > 0 {
				if !vb.hasLo[vn] {
					return cmSolvedSub{}, false
				}
				minVal.Add(minVal, new(big.Int).Mul(c, big.NewInt(vb.lo[vn])))
			} else {
				if !vb.hasHi[vn] {
					return cmSolvedSub{}, false
				}
				minVal.Add(minVal, new(big.Int).Mul(c, big.NewInt(vb.hi[vn])))
			}
		}
		if minVal.Sign() < 0 {
			return cmSolvedSub{}, false
		}
	}

	var intros []string
	for i := range keptBinders {
		intros = append(intros, fmt.Sprintf("_lv%d", i))
	}
	for i := range keptHyps {
		intros = append(intros, fmt.Sprintf("_lh%d", i))
	}
	tac := fmt.Sprintf("intro %s\nomega", strings.Join(intros, " "))
	return cmSolvedSub{
		Stmt:       subStmt,
		Tactic:     tac,
		SubLemmas:  []string{subStmt},
		Engines:    []string{SymbolicEngineMultiStepComposer},
		BinderIdxs: bIdxs,
		HypIdxs:    hIdxs,
	}, true
}

// ============================================================================
// Combinator 6: Modular Obstruction, Congruent/Parity Gap & Divisibility Subst
// ============================================================================

func cmSynthModObstructionGap(flat cmFlatStmt, stmt string, depth int) (ComposedProof, bool) {
	// 6A: Direct Mod-Obstruction -> Squared Distance (`P(vars)^2 ≥ 1`).
	if res, ok := cmSynthModObsSqDistance(flat, stmt); ok {
		return res, true
	}
	// 6B: Congruent / Divisible / Parity-Forced Linear Gap over Int.
	if res, ok := cmSynthCongruentOrParityGap(flat, stmt); ok {
		return res, true
	}
	// 6B-ext: Distinct-parity / distinct-var even-power gap (`u % m ≠ v % m → u^(2k) + v^(2k) ≥ 2*u^k*v^k + 1`).
	if res, ok := cmSynthDistinctParityPowerGap(flat, stmt); ok {
		return res, true
	}
	// 6C: Divisibility-Forcing Variable Substitution (`m ∣ H → m ∣ x_i` -> Diagonal SOS Gap).
	if res, ok := cmSynthDivForcingSubstGap(flat, stmt, depth); ok {
		return res, true
	}
	return ComposedProof{}, false
}

// cmExtractSqGe1 matches `P ^ 2 ≥ 1`, `1 ≤ P ^ 2`, `P * P ≥ 1`, `1 ≤ P * P`,
// `P ^ 2 > 0`, `0 < P ^ 2`, `P * P > 0`, `0 < P * P`.
func cmExtractSqGe1(goal cmProp) (cmExpr, bool) {
	cmp, ok := goal.(cmCmp)
	if !ok {
		return nil, false
	}
	lo, hi, strict, okI := cmNormalizeIneqCmp(cmp)
	if !okI {
		return nil, false
	}
	c, okC := cmEvalSignedConst(lo)
	if !okC {
		return nil, false
	}
	if (!strict && c != 1) || (strict && c != 0) {
		return nil, false
	}
	if bin, okB := hi.(cmBin); okB {
		if bin.Op == "^" {
			if el, okE := bin.Right.(cmIntLit); okE && el.Val.Cmp(big.NewInt(2)) == 0 {
				return bin.Left, true
			}
		}
		if bin.Op == "*" && cmExprEqual(bin.Left, bin.Right) {
			return bin.Left, true
		}
	}
	return nil, false
}

func cmSynthModObsSqDistance(flat cmFlatStmt, stmt string) (ComposedProof, bool) {
	if len(flat.Hyps) != 0 {
		return ComposedProof{}, false
	}
	vars, okInt := cmAllBindersOfType(flat.Binders, "Int")
	if !okInt {
		return ComposedProof{}, false
	}
	baseP, okSq := cmExtractSqGe1(flat.Goal)
	if !okSq {
		return ComposedProof{}, false
	}
	btypes := cmBinderTypeMap(flat.Binders)
	if _, okP := cmExprToPoly(baseP, vars, true, btypes); !okP {
		return ComposedProof{}, false
	}

	// Build candidate `≠` obstruction statements to probe atomic engines (`quotient_ring`).
	var candProps []cmProp
	candProps = append(candProps, cmCmp{Op: "≠", Left: baseP, Right: cmIntLit{Val: big.NewInt(0)}})
	if bin, ok := baseP.(cmBin); ok && bin.Op == "-" {
		candProps = append(candProps, cmCmp{Op: "≠", Left: bin.Left, Right: bin.Right})
	}

	for _, obsProp := range candProps {
		obsStmt := cmRenderFlatStmt(flat.Binders, nil, obsProp)
		if cmValidateStatement(obsStmt) != nil {
			continue
		}
		hit, okH := composeAtomicProbe(obsStmt)
		if !okH {
			continue
		}

		env := cmMakeLocalEnv(flat, stmt)
		solved := cmSolvedSub{
			Stmt:       obsStmt,
			Tactic:     hit.Tactic,
			SubLemmas:  []string{obsStmt},
			Engines:    []string{hit.Engine},
			BinderIdxs: make([]int, len(flat.Binders)),
		}
		for i := range flat.Binders {
			solved.BinderIdxs[i] = i
		}
		header, subNames := cmEmitSubLemmasHeader(env, []cmSolvedSub{solved})
		pStr := cmRenderExpr(baseP, env.VarMap)

		hobs := env.AuxPrefix + "_obs"
		hne := env.AuxPrefix + "_ne"
		hsp := env.AuxPrefix + "_sp"
		hp := env.AuxPrefix + "_pos"
		hn := env.AuxPrefix + "_neg"
		hnn := env.AuxPrefix + "_nn"
		hid := env.AuxPrefix + "_id"

		var sb strings.Builder
		sb.WriteString(header)
		fmt.Fprintf(&sb, "intro %s\n", strings.Join(env.IntroNames, " "))
		fmt.Fprintf(&sb, "have %s := %s\n", hobs, cmApplySub(subNames[0], solved, env))
		fmt.Fprintf(&sb, "have %s : (%s) ≠ 0 := by omega\n", hne, pStr)
		fmt.Fprintf(&sb, "have %s : (%s) ≥ 1 ∨ (%s) ≤ -1 := by omega\n", hsp, pStr, pStr)
		fmt.Fprintf(&sb, "rcases %s with %s | %s\n", hsp, hp, hn)
		fmt.Fprintf(&sb, "· have %s : 0 ≤ ((%s) - 1) * ((%s) + 1) := Int.mul_nonneg (by omega) (by omega)\n", hnn, pStr, pStr)
		fmt.Fprintf(&sb, "  have %s : (%s) ^ 2 - 1 = ((%s) - 1) * ((%s) + 1) := by grind\n", hid, pStr, pStr, pStr)
		fmt.Fprintf(&sb, "  have _hsqeq : (%s) * (%s) = (%s) ^ 2 := by grind\n", pStr, pStr, pStr)
		sb.WriteString("  omega\n")
		fmt.Fprintf(&sb, "· have %s : 0 ≤ (-(%s) - 1) * (-(%s) + 1) := Int.mul_nonneg (by omega) (by omega)\n", hnn, pStr, pStr)
		fmt.Fprintf(&sb, "  have %s : (%s) ^ 2 - 1 = (-(%s) - 1) * (-(%s) + 1) := by grind\n", hid, pStr, pStr, pStr)
		fmt.Fprintf(&sb, "  have _hsqeq : (%s) * (%s) = (%s) ^ 2 := by grind\n", pStr, pStr, pStr)
		sb.WriteString("  omega")

		return ComposedProof{
			Tactic:    sb.String(),
			SubLemmas: []string{obsStmt},
			Engines:   []string{hit.Engine},
		}, true
	}
	return ComposedProof{}, false
}

// cmSynthCongruentOrParityGap handles Int inequalities strengthened by:
//   - `a % m = b % m` and (`a ≠ b` | `a > b` | `b > a`)
//   - `m ∣ (a - b)` (or `m ∣ (b - a)`) and (`a ≠ b` | `a > b` | `b > a`)
//   - `(a + b) % 2 = 1` / `(a - b) % 2 = 1` / `2 ∣ (a + b + 1)` / `a % 2 ≠ b % 2`
func cmSynthCongruentOrParityGap(flat cmFlatStmt, stmt string) (ComposedProof, bool) {
	if len(flat.Hyps) == 0 {
		return ComposedProof{}, false
	}
	vars, okInt := cmAllBindersOfType(flat.Binders, "Int")
	if !okInt || len(vars) < 2 || len(vars) > 5 {
		return ComposedProof{}, false
	}
	cmpGoal, okG := flat.Goal.(cmCmp)
	if !okG {
		return ComposedProof{}, false
	}
	loExpr, hiExpr, strict, okI := cmNormalizeIneqCmp(cmpGoal)
	if !okI {
		return ComposedProof{}, false
	}
	btypes := cmBinderTypeMap(flat.Binders)
	pLo, okL := cmExprToPoly(loExpr, vars, true, btypes)
	pHi, okH := cmExprToPoly(hiExpr, vars, true, btypes)
	if !okL || !okH {
		return ComposedProof{}, false
	}
	gapPoly := pHi.sub(pLo)
	if strict {
		gapPoly = gapPoly.sub(cmPolyMakeConst(vars, 1))
	}
	if cmPolyTotalDeg(gapPoly) < 2 {
		return ComposedProof{}, false
	}

	vb := cmExtractLinearBounds(flat.Binders, flat.Hyps)

	// Extract pairwise order/distinctness relations on Int variables.
	type pairRel struct {
		ne bool
		gt bool // a > b
		lt bool // a < b
	}
	rels := make(map[[2]string]pairRel)
	addRel := func(a, b string, fn func(*pairRel)) {
		r := rels[[2]string{a, b}]
		fn(&r)
		rels[[2]string{a, b}] = r
	}
	for _, h := range flat.Hyps {
		if hc, ok := h.(cmCmp); ok {
			va, okA := hc.Left.(cmVar)
			vbv, okB := hc.Right.(cmVar)
			if okA && okB && va.Name != vbv.Name {
				switch hc.Op {
				case "≠":
					addRel(va.Name, vbv.Name, func(r *pairRel) { r.ne = true })
					addRel(vbv.Name, va.Name, func(r *pairRel) { r.ne = true })
				case ">":
					addRel(va.Name, vbv.Name, func(r *pairRel) { r.gt = true; r.ne = true })
					addRel(vbv.Name, va.Name, func(r *pairRel) { r.lt = true; r.ne = true })
				case "<":
					addRel(va.Name, vbv.Name, func(r *pairRel) { r.lt = true; r.ne = true })
					addRel(vbv.Name, va.Name, func(r *pairRel) { r.gt = true; r.ne = true })
				}
			}
		} else if np, okN := h.(cmNot); okN {
			if hc, ok := np.Sub.(cmCmp); ok && hc.Op == "=" {
				va, okA := hc.Left.(cmVar)
				vbv, okB := hc.Right.(cmVar)
				if okA && okB && va.Name != vbv.Name {
					addRel(va.Name, vbv.Name, func(r *pairRel) { r.ne = true })
					addRel(vbv.Name, va.Name, func(r *pairRel) { r.ne = true })
				}
			}
		}
	}

	type gapDriver struct {
		aVar   string
		bVar   string
		mod    int64
		kind   string // "mod_eq", "dvd", "odd_parity"
		hypIdx int
		dvdRev bool // true if hyp is `m ∣ (b - a)` instead of `m ∣ (a - b)`
	}
	var drivers []gapDriver

	for hi, h := range flat.Hyps {
		hc, ok := h.(cmCmp)
		if !ok {
			continue
		}
		// Pattern 1: `a % m = b % m`
		if hc.Op == "=" {
			bl, okBL := hc.Left.(cmBin)
			br, okBR := hc.Right.(cmBin)
			if okBL && okBR && bl.Op == "%" && br.Op == "%" {
				va, okVA := bl.Left.(cmVar)
				vbv, okVB := br.Left.(cmVar)
				ml, okML := cmEvalSignedConst(bl.Right)
				mr, okMR := cmEvalSignedConst(br.Right)
				if okVA && okVB && okML && okMR && va.Name != vbv.Name && ml == mr && ml >= 2 && ml <= 64 {
					drivers = append(drivers, gapDriver{aVar: va.Name, bVar: vbv.Name, mod: ml, kind: "mod_eq", hypIdx: hi})
				}
			}
			// Pattern 3a: `(a + b) % 2 = 1` or `(a - b) % 2 = 1` (and flipped `1 = ...`)
			checkOddMod := func(modSide, oneSide cmExpr) {
				ov, okO := cmEvalSignedConst(oneSide)
				if !okO || ov != 1 {
					return
				}
				mb, okM := modSide.(cmBin)
				if !okM || mb.Op != "%" {
					return
				}
				mv, okMV := cmEvalSignedConst(mb.Right)
				if !okMV || mv != 2 {
					return
				}
				ab, okAB := mb.Left.(cmBin)
				if !okAB || (ab.Op != "+" && ab.Op != "-") {
					return
				}
				va, okVA := ab.Left.(cmVar)
				vbv, okVB := ab.Right.(cmVar)
				if okVA && okVB && va.Name != vbv.Name {
					drivers = append(drivers, gapDriver{aVar: va.Name, bVar: vbv.Name, mod: 1, kind: "odd_parity", hypIdx: hi})
				}
			}
			checkOddMod(hc.Left, hc.Right)
			checkOddMod(hc.Right, hc.Left)
		}
		// Pattern 2: `m ∣ (a - b)` or `2 ∣ (a + b + 1)`
		if hc.Op == "∣" {
			mv, okM := cmEvalSignedConst(hc.Left)
			if okM && mv >= 2 && mv <= 64 {
				if sub, okS := hc.Right.(cmBin); okS && sub.Op == "-" {
					va, okVA := sub.Left.(cmVar)
					vbv, okVB := sub.Right.(cmVar)
					if okVA && okVB && va.Name != vbv.Name {
						drivers = append(drivers, gapDriver{aVar: va.Name, bVar: vbv.Name, mod: mv, kind: "dvd", hypIdx: hi})
					}
				}
				if mv == 2 {
					if p2, okP2 := cmExprToPoly(hc.Right, vars, true, btypes); okP2 && cmPolyTotalDeg(p2) == 1 {
						// Check `2 ∣ (a + b + 1)` (two vars with odd coeffs and odd constant).
						var oddVars []string
						constVal := int64(0)
						valid := true
						for k, c := range p2.terms {
							exps := cmParsePolyKey(k, len(vars))
							vIdx := -1
							for idx, e := range exps {
								if e > 0 {
									vIdx = idx
									break
								}
							}
							if vIdx < 0 {
								constVal = c.Int64()
							} else if c.Int64()%2 != 0 {
								oddVars = append(oddVars, vars[vIdx])
							}
						}
						if valid && len(oddVars) == 2 && constVal%2 != 0 {
							drivers = append(drivers, gapDriver{aVar: oddVars[0], bVar: oddVars[1], mod: 1, kind: "odd_parity", hypIdx: hi})
						}
					}
				}
			}
		}
		// Pattern 3b: `a % 2 ≠ b % 2`
		if hc.Op == "≠" {
			bl, okBL := hc.Left.(cmBin)
			br, okBR := hc.Right.(cmBin)
			if okBL && okBR && bl.Op == "%" && br.Op == "%" {
				va, okVA := bl.Left.(cmVar)
				vbv, okVB := br.Left.(cmVar)
				ml, okML := cmEvalSignedConst(bl.Right)
				mr, okMR := cmEvalSignedConst(br.Right)
				if okVA && okVB && okML && okMR && va.Name != vbv.Name && ml == 2 && mr == 2 {
					drivers = append(drivers, gapDriver{aVar: va.Name, bVar: vbv.Name, mod: 1, kind: "odd_parity", hypIdx: hi})
				}
			}
		}
	}

	for _, dr := range drivers {
		rel := rels[[2]string{dr.aVar, dr.bVar}]
		if dr.kind == "odd_parity" {
			rel.ne = true
		}
		if !rel.ne && !rel.gt && !rel.lt {
			continue
		}

		// Orient so that if strict order exists, aVar > bVar.
		aVar, bVar := dr.aVar, dr.bVar
		dvdRev := false
		if rel.lt && !rel.gt {
			aVar, bVar = bVar, aVar
			dvdRev = true
			rel.gt = true
			rel.lt = false
		}

		// Closure (i): Ordered positive gap (`a > b`, `b ≥ bMin`, `a = b + m * q`, `q ≥ 1`).
		if rel.gt && vb.hasLo[bVar] {
			bMin := vb.lo[bVar]
			// Verify all other variables in gapPoly also have lower bounds.
			var otherVars []string
			allBounded := true
			for _, v := range vars {
				if v != aVar && v != bVar {
					if !vb.hasLo[v] {
						allBounded = false
						break
					}
					otherVars = append(otherVars, v)
				}
			}
			if allBounded {
				sVar, tVar := "_s_chk", "_t_chk"
				bVars := []string{sVar, tVar}
				for i := range otherVars {
					bVars = append(bVars, fmt.Sprintf("_o_chk%d", i))
				}
				sub := make(map[string]*cmPoly, len(vars))
				pb := cmPolyMakeConst(bVars, bMin).add(cmPolyMakeVar(bVars, sVar))
				pq := cmPolyMakeConst(bVars, 1).add(cmPolyMakeVar(bVars, tVar))
				sub[bVar] = pb
				sub[aVar] = pb.add(cmPolyScale(pq, big.NewInt(dr.mod)))
				for i, v := range otherVars {
					sub[v] = cmPolyMakeConst(bVars, vb.lo[v]).add(cmPolyMakeVar(bVars, bVars[2+i]))
				}
				if shifted, okS := cmPolySubst(gapPoly, bVars, sub); okS && shifted.allNonNeg() {
					env := cmMakeLocalEnv(flat, stmt)
					aName, bName := env.VarMap[aVar], env.VarMap[bVar]
					qName := env.AuxPrefix + "_q"
					hqName := env.AuxPrefix + "_hq"
					sName := env.AuxPrefix + "_s"
					hsName := env.AuxPrefix + "_hs"
					tName := env.AuxPrefix + "_t"
					htName := env.AuxPrefix + "_ht"
					haName := env.AuxPrefix + "_ha"

					var sb strings.Builder
					fmt.Fprintf(&sb, "intro %s\n", strings.Join(env.IntroNames, " "))
					switch dr.kind {
					case "mod_eq":
						fmt.Fprintf(&sb, "have %s_m : (%s - %s) %% %d = 0 := by omega\n", env.AuxPrefix, aName, bName, dr.mod)
						fmt.Fprintf(&sb, "obtain ⟨%s, %s⟩ : (%d : Int) ∣ (%s - %s) := Int.dvd_iff_emod_eq_zero.mpr %s_m\n", qName, hqName, dr.mod, aName, bName, env.AuxPrefix)
						fmt.Fprintf(&sb, "have %s : %s = %s + %d * %s := by omega\n", haName, aName, bName, dr.mod, qName)
					case "dvd":
						if dvdRev {
							fmt.Fprintf(&sb, "rcases %s with ⟨%s_r, %s_hr⟩\n", env.HypNames[dr.hypIdx], qName, hqName)
							fmt.Fprintf(&sb, "have %s : %s = %s + %d * (-%s_r) := by omega\n", haName, aName, bName, dr.mod, qName)
							fmt.Fprintf(&sb, "obtain ⟨%s, %s⟩ : ∃ %s : Int, %s = -%s_r := ⟨-%s_r, rfl⟩\n", qName, hqName, qName, qName, qName, qName)
							fmt.Fprintf(&sb, "rw [← %s] at %s\n", hqName, haName)
						} else {
							fmt.Fprintf(&sb, "rcases %s with ⟨%s, %s⟩\n", env.HypNames[dr.hypIdx], qName, hqName)
							fmt.Fprintf(&sb, "have %s : %s = %s + %d * %s := by omega\n", haName, aName, bName, dr.mod, qName)
						}
					case "odd_parity":
						fmt.Fprintf(&sb, "obtain ⟨%s, %s⟩ : ∃ %s : Int, %s = %s - %s := ⟨%s - %s, rfl⟩\n", qName, hqName, qName, qName, aName, bName, aName, bName)
						fmt.Fprintf(&sb, "have %s : %s = %s + 1 * %s := by omega\n", haName, aName, bName, qName)
					}
					fmt.Fprintf(&sb, "have %s_qge : %s ≥ 1 := by omega\n", env.AuxPrefix, qName)
					fmt.Fprintf(&sb, "obtain ⟨%s, %s⟩ : ∃ %s : Nat, %s = (%d : Int) + (%s : Int) := ⟨(%s - (%d : Int)).toNat, by omega⟩\n",
						sName, hsName, sName, bName, bMin, sName, bName, bMin)
					fmt.Fprintf(&sb, "obtain ⟨%s, %s⟩ : ∃ %s : Nat, %s = (1 : Int) + (%s : Int) := ⟨(%s - 1).toNat, by omega⟩\n",
						tName, htName, tName, qName, tName, qName)

					rws := []string{haName, hsName, htName}
					renderVars := []string{sName, tName}
					for i, ov := range otherVars {
						on := fmt.Sprintf("%s_o%d", env.AuxPrefix, i)
						hon := fmt.Sprintf("%s_ho%d", env.AuxPrefix, i)
						fmt.Fprintf(&sb, "obtain ⟨%s, %s⟩ : ∃ %s : Nat, %s = (%d : Int) + (%s : Int) := ⟨(%s - (%d : Int)).toNat, by omega⟩\n",
							on, hon, on, env.VarMap[ov], vb.lo[ov], on, env.VarMap[ov], vb.lo[ov])
						rws = append(rws, hon)
						renderVars = append(renderVars, on)
					}
					remNatStr := cmRenderPolyExpr(shifted, renderVars, false)
					hiStr := cmRenderExpr(hiExpr, env.VarMap)
					loStr := cmRenderExpr(loExpr, env.VarMap)
					if strict {
						fmt.Fprintf(&sb, "have %s_gap : (%s) - (%s) - 1 = (((%s : Nat) : Int)) := by rw [%s]; grind\n",
							env.AuxPrefix, hiStr, loStr, remNatStr, strings.Join(rws, ", "))
					} else {
						fmt.Fprintf(&sb, "have %s_gap : (%s) - (%s) = (((%s : Nat) : Int)) := by rw [%s]; grind\n",
							env.AuxPrefix, hiStr, loStr, remNatStr, strings.Join(rws, ", "))
					}
					sb.WriteString("omega")

					subDesc := fmt.Sprintf("∀ %s %s : Int, (%s - %s) = %d * q ∧ q ≥ 1", aVar, bVar, aVar, bVar, dr.mod)
					return ComposedProof{
						Tactic:    sb.String(),
						SubLemmas: []string{subDesc},
						Engines:   []string{SymbolicEngineMultiStepComposer},
					}, true
				}
			}
		}

		// Closure (ii): Unordered nonzero gap (`a = b + m * q`, `q ≠ 0` => `q = 1 + t` or `q = -(1 + t)`).
		if rel.ne {
			qVar := "_q_chk"
			otherVars := []string{}
			for _, v := range vars {
				if v != aVar {
					otherVars = append(otherVars, v)
				}
			}
			qVars := append([]string{qVar}, otherVars...)
			subQ := make(map[string]*cmPoly, len(vars))
			for _, v := range otherVars {
				subQ[v] = cmPolyMakeVar(qVars, v)
			}
			subQ[aVar] = cmPolyMakeVar(qVars, bVar).add(cmPolyScale(cmPolyMakeVar(qVars, qVar), big.NewInt(dr.mod)))
			qGap, okQ := cmPolySubst(gapPoly, qVars, subQ)
			if !okQ {
				continue
			}

			// Check if `qGap` depends ONLY on `qVar` (all other vars cancelled!) OR is `P(q) + ∑ c_i * v_i^2`.
			pureQ := true
			for k := range qGap.terms {
				exps := cmParsePolyKey(k, len(qVars))
				for i := 1; i < len(qVars); i++ {
					if exps[i] > 0 {
						pureQ = false
						break
					}
				}
				if !pureQ {
					break
				}
			}
			if !pureQ {
				continue
			}

			tVar := "_t_chk"
			tVars := []string{tVar}
			subPos := map[string]*cmPoly{qVar: cmPolyMakeConst(tVars, 1).add(cmPolyMakeVar(tVars, tVar))}
			subNeg := map[string]*cmPoly{qVar: cmPolyMakeConst(tVars, -1).sub(cmPolyMakeVar(tVars, tVar))}
			for _, v := range otherVars {
				subPos[v] = cmPolyMakeConst(tVars, 0)
				subNeg[v] = cmPolyMakeConst(tVars, 0)
			}
			pPos, okPos := cmPolySubst(qGap, tVars, subPos)
			pNeg, okNeg := cmPolySubst(qGap, tVars, subNeg)
			if !okPos || !okNeg || !pPos.allNonNeg() || !pNeg.allNonNeg() {
				continue
			}

			env := cmMakeLocalEnv(flat, stmt)
			aName, bName := env.VarMap[aVar], env.VarMap[bVar]
			qName := env.AuxPrefix + "_q"
			hqName := env.AuxPrefix + "_hq"
			haName := env.AuxPrefix + "_ha"
			tName := env.AuxPrefix + "_t"
			htName := env.AuxPrefix + "_ht"
			hiStr := cmRenderExpr(hiExpr, env.VarMap)
			loStr := cmRenderExpr(loExpr, env.VarMap)

			var sb strings.Builder
			fmt.Fprintf(&sb, "intro %s\n", strings.Join(env.IntroNames, " "))
			switch dr.kind {
			case "mod_eq":
				fmt.Fprintf(&sb, "have %s_m : (%s - %s) %% %d = 0 := by omega\n", env.AuxPrefix, aName, bName, dr.mod)
				fmt.Fprintf(&sb, "obtain ⟨%s, %s⟩ : (%d : Int) ∣ (%s - %s) := Int.dvd_iff_emod_eq_zero.mpr %s_m\n", qName, hqName, dr.mod, aName, bName, env.AuxPrefix)
				fmt.Fprintf(&sb, "have %s : %s = %s + %d * %s := by omega\n", haName, aName, bName, dr.mod, qName)
			case "dvd":
				fmt.Fprintf(&sb, "rcases %s with ⟨%s, %s⟩\n", env.HypNames[dr.hypIdx], qName, hqName)
				fmt.Fprintf(&sb, "have %s : %s = %s + %d * %s := by omega\n", haName, aName, bName, dr.mod, qName)
			case "odd_parity":
				fmt.Fprintf(&sb, "obtain ⟨%s, %s⟩ : ∃ %s : Int, %s = %s - %s := ⟨%s - %s, rfl⟩\n", qName, hqName, qName, qName, aName, bName, aName, bName)
				fmt.Fprintf(&sb, "have %s : %s = %s + 1 * %s := by omega\n", haName, aName, bName, qName)
				// Ensure `q ≠ 0` is in context via omega from parity hyp.
				if hc, ok := flat.Hyps[dr.hypIdx].(cmCmp); ok && hc.Op == "∣" {
					fmt.Fprintf(&sb, "rcases %s with ⟨%s_p, %s_hp⟩\n", env.HypNames[dr.hypIdx], env.AuxPrefix, env.AuxPrefix)
				}
			}
			fmt.Fprintf(&sb, "have %s_sp : %s ≥ 1 ∨ %s ≤ -1 := by omega\n", env.AuxPrefix, qName, qName)
			fmt.Fprintf(&sb, "rcases %s_sp with %s_pos | %s_neg\n", env.AuxPrefix, env.AuxPrefix, env.AuxPrefix)
			posStr := cmRenderPolyExpr(pPos, []string{tName}, false)
			negStr := cmRenderPolyExpr(pNeg, []string{tName}, false)
			if strict {
				fmt.Fprintf(&sb, "· obtain ⟨%s, %s⟩ : ∃ %s : Nat, %s = (1 : Int) + (%s : Int) := ⟨(%s - 1).toNat, by omega⟩\n", tName, htName, tName, qName, tName, qName)
				fmt.Fprintf(&sb, "  have %s_gap : (%s) - (%s) - 1 = (((%s : Nat) : Int)) := by rw [%s, %s]; grind\n", env.AuxPrefix, hiStr, loStr, posStr, haName, htName)
				sb.WriteString("  omega\n")
				fmt.Fprintf(&sb, "· obtain ⟨%s, %s⟩ : ∃ %s : Nat, %s = -(1 : Int) - (%s : Int) := ⟨(-1 - %s).toNat, by omega⟩\n", tName, htName, tName, qName, tName, qName)
				fmt.Fprintf(&sb, "  have %s_gap : (%s) - (%s) - 1 = (((%s : Nat) : Int)) := by rw [%s, %s]; grind\n", env.AuxPrefix, hiStr, loStr, negStr, haName, htName)
				sb.WriteString("  omega")
			} else {
				fmt.Fprintf(&sb, "· obtain ⟨%s, %s⟩ : ∃ %s : Nat, %s = (1 : Int) + (%s : Int) := ⟨(%s - 1).toNat, by omega⟩\n", tName, htName, tName, qName, tName, qName)
				fmt.Fprintf(&sb, "  have %s_gap : (%s) - (%s) = (((%s : Nat) : Int)) := by rw [%s, %s]; grind\n", env.AuxPrefix, hiStr, loStr, posStr, haName, htName)
				sb.WriteString("  omega\n")
				fmt.Fprintf(&sb, "· obtain ⟨%s, %s⟩ : ∃ %s : Nat, %s = -(1 : Int) - (%s : Int) := ⟨(-1 - %s).toNat, by omega⟩\n", tName, htName, tName, qName, tName, qName)
				fmt.Fprintf(&sb, "  have %s_gap : (%s) - (%s) = (((%s : Nat) : Int)) := by rw [%s, %s]; grind\n", env.AuxPrefix, hiStr, loStr, negStr, haName, htName)
				sb.WriteString("  omega")
			}

			subDesc := fmt.Sprintf("∀ %s %s : Int, (%s - %s) ^ 2 ≥ %d", aVar, bVar, aVar, bVar, dr.mod*dr.mod)
			return ComposedProof{
				Tactic:    sb.String(),
				SubLemmas: []string{subDesc},
				Engines:   []string{SymbolicEngineMultiStepComposer},
			}, true
		}
	}

	return ComposedProof{}, false
}

// cmSynthDivForcingSubstGap handles Int inequalities where a divisibility
// hypothesis `m ∣ H(x_1, ..., x_k)` forces `m ∣ x_1 ∧ ... ∧ m ∣ x_k` (via
// `quotient_ring`) and a non-triviality disjunction `(x_1 ≠ 0 ∨ ... ∨ x_k ≠ 0)`
// then forces a positive lower bound on a diagonal sum of squares.
func cmSynthDivForcingSubstGap(flat cmFlatStmt, stmt string, depth int) (ComposedProof, bool) {
	if len(flat.Hyps) < 2 {
		return ComposedProof{}, false
	}
	vars, okInt := cmAllBindersOfType(flat.Binders, "Int")
	if !okInt || len(vars) < 1 || len(vars) > 3 {
		return ComposedProof{}, false
	}
	cmpGoal, okG := flat.Goal.(cmCmp)
	if !okG {
		return ComposedProof{}, false
	}
	loExpr, hiExpr, strict, okI := cmNormalizeIneqCmp(cmpGoal)
	if !okI {
		return ComposedProof{}, false
	}
	btypes := cmBinderTypeMap(flat.Binders)
	pLo, okL := cmExprToPoly(loExpr, vars, true, btypes)
	pHi, okH := cmExprToPoly(hiExpr, vars, true, btypes)
	if !okL || !okH {
		return ComposedProof{}, false
	}
	gapPoly := pHi.sub(pLo)
	if strict {
		gapPoly = gapPoly.sub(cmPolyMakeConst(vars, 1))
	}

	// Check if gapPoly is a diagonal quadratic `∑ c_i * v_i^2 - K` with `c_i ≥ 0` and `K > 0`.
	nv := len(vars)
	sqCoeffs := make([]*big.Int, nv)
	for i := range sqCoeffs {
		sqCoeffs[i] = big.NewInt(0)
	}
	constVal := big.NewInt(0)
	for k, c := range gapPoly.terms {
		exps := cmParsePolyKey(k, nv)
		tot := 0
		idx := -1
		for i, e := range exps {
			tot += e
			if e > 0 {
				idx = i
			}
		}
		if tot == 0 {
			constVal.Add(constVal, c)
		} else if tot == 2 && idx >= 0 && exps[idx] == 2 && c.Sign() >= 0 {
			sqCoeffs[idx].Add(sqCoeffs[idx], c)
		} else {
			return ComposedProof{}, false
		}
	}
	if constVal.Sign() >= 0 {
		return ComposedProof{}, false // Already trivially nonnegative without divisibility!
	}
	K := new(big.Int).Neg(constVal) // Need `∑ c_i * v_i^2 ≥ K`.

	// Locate non-triviality hypothesis: `x_{j_1} ≠ 0 ∨ ... ∨ x_{j_r} ≠ 0` (or single `x_j ≠ 0`).
	extractNonZeroVar := func(p cmProp) (string, bool) {
		if c, ok := p.(cmCmp); ok && c.Op == "≠" {
			if v, okV := c.Left.(cmVar); okV {
				if z, okZ := cmEvalSignedConst(c.Right); okZ && z == 0 {
					return v.Name, true
				}
			}
			if v, okV := c.Right.(cmVar); okV {
				if z, okZ := cmEvalSignedConst(c.Left); okZ && z == 0 {
					return v.Name, true
				}
			}
		}
		if np, ok := p.(cmNot); ok {
			if c, okC := np.Sub.(cmCmp); okC && c.Op == "=" {
				if v, okV := c.Left.(cmVar); okV {
					if z, okZ := cmEvalSignedConst(c.Right); okZ && z == 0 {
						return v.Name, true
					}
				}
				if v, okV := c.Right.(cmVar); okV {
					if z, okZ := cmEvalSignedConst(c.Left); okZ && z == 0 {
						return v.Name, true
					}
				}
			}
		}
		return "", false
	}

	nzHypIdx := -1
	var nzVars []string
	for hi, h := range flat.Hyps {
		var curVars []string
		okDisj := true
		var collectOr func(p cmProp)
		collectOr = func(p cmProp) {
			if o, ok := p.(cmOr); ok {
				collectOr(o.Left)
				collectOr(o.Right)
				return
			}
			if vn, okV := extractNonZeroVar(p); okV {
				curVars = append(curVars, vn)
			} else {
				okDisj = false
			}
		}
		collectOr(h)
		if okDisj && len(curVars) > 0 {
			nzHypIdx = hi
			nzVars = curVars
			break
		}
	}
	if nzHypIdx < 0 {
		return ComposedProof{}, false
	}

	// Find divisibility hypothesis `m ∣ H(vars)` that forces `m ∣ v` for all `v` in `nzVars`.
	for hi, h := range flat.Hyps {
		if hi == nzHypIdx {
			continue
		}
		hc, ok := h.(cmCmp)
		if !ok || hc.Op != "∣" {
			continue
		}
		mVal, okM := cmEvalSignedConst(hc.Left)
		if !okM || mVal < 2 || mVal > 29 {
			continue
		}
		mSq := new(big.Int).Mul(big.NewInt(mVal), big.NewInt(mVal))

		// Verify in Go that after `v_i = m * u_i`, every branch `u_j ≠ 0` implies `c_j * m^2 ≥ K`!
		vIdx := make(map[string]int, nv)
		for i, v := range vars {
			vIdx[v] = i
		}
		enough := true
		for _, v := range nzVars {
			idx, okV := vIdx[v]
			if !okV {
				enough = false
				break
			}
			if new(big.Int).Mul(sqCoeffs[idx], mSq).Cmp(K) < 0 {
				enough = false
				break
			}
		}
		if !enough {
			continue
		}

		// Build forcing sub-lemma `m ∣ H → m ∣ v_0 ∧ m ∣ v_1 ∧ ...` for all vars in nzVars.
		uniqNZ := cmAppendUnique(nil, nzVars...)
		var dvdGoal cmProp
		for i := len(uniqNZ) - 1; i >= 0; i-- {
			atom := cmCmp{Op: "∣", Left: cmIntLit{Val: big.NewInt(mVal)}, Right: cmVar{Name: uniqNZ[i]}}
			if dvdGoal == nil {
				dvdGoal = atom
			} else {
				dvdGoal = cmAnd{Left: atom, Right: dvdGoal}
			}
		}
		mask := make([]bool, len(flat.Hyps))
		mask[hi] = true
		subStmt, bIdxs, hIdxs := cmProjectSubStmt(flat.Binders, flat.Hyps, mask, dvdGoal)
		if cmValidateStatement(subStmt) != nil {
			continue
		}
		hit, okH := composeAtomicProbe(subStmt)
		if !okH {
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

		var sb strings.Builder
		sb.WriteString(header)
		fmt.Fprintf(&sb, "intro %s\n", strings.Join(env.IntroNames, " "))
		fmt.Fprintf(&sb, "have %s_sqnn : ∀ _z : Int, (0 : Int) ≤ _z * _z := by\n", env.AuxPrefix)
		sb.WriteString("  intro _z; rcases Int.le_total 0 _z with _h | _h\n")
		sb.WriteString("  · exact Int.mul_nonneg _h _h\n")
		sb.WriteString("  · exact Int.mul_nonneg_of_nonpos_of_nonpos _h _h\n")
		fmt.Fprintf(&sb, "have %s_sq1 : ∀ _z : Int, _z ≠ 0 → (1 : Int) ≤ _z * _z := by\n", env.AuxPrefix)
		sb.WriteString("  intro _z _hne\n")
		sb.WriteString("  have _hs : _z ≥ 1 ∨ _z ≤ -1 := by omega\n")
		sb.WriteString("  rcases _hs with _hp | _hn\n")
		sb.WriteString("  · have _hnn : 0 ≤ (_z - 1) * (_z + 1) := Int.mul_nonneg (by omega) (by omega)\n")
		sb.WriteString("    have _hid : _z * _z - 1 = (_z - 1) * (_z + 1) := by grind\n")
		sb.WriteString("    omega\n")
		sb.WriteString("  · have _hnn : 0 ≤ (-_z - 1) * (-_z + 1) := Int.mul_nonneg (by omega) (by omega)\n")
		sb.WriteString("    have _hid : _z * _z - 1 = (-_z - 1) * (-_z + 1) := by grind\n")
		sb.WriteString("    omega\n")

		hDiv := env.AuxPrefix + "_div"
		fmt.Fprintf(&sb, "have %s := %s\n", hDiv, cmApplySub(subNames[0], solved, env))
		uNames := make(map[string]string, len(uniqNZ))
		huNames := make(map[string]string, len(uniqNZ))
		rcParts := make([]string, len(uniqNZ))
		for i, v := range uniqNZ {
			un := fmt.Sprintf("%s_u%d", env.AuxPrefix, i)
			hun := fmt.Sprintf("%s_hu%d", env.AuxPrefix, i)
			uNames[v] = un
			huNames[v] = hun
			rcParts[i] = fmt.Sprintf("⟨%s, %s⟩", un, hun)
		}
		fmt.Fprintf(&sb, "rcases %s with %s\n", hDiv, cmBuildRightAssocRcases(rcParts))

		// Build diagonal identity in terms of u_i (or v_i if not substituted).
		var sumTerms []string
		for i, v := range vars {
			if sqCoeffs[i].Sign() == 0 {
				continue
			}
			if un, okU := uNames[v]; okU {
				scaled := new(big.Int).Mul(sqCoeffs[i], mSq)
				sumTerms = append(sumTerms, fmt.Sprintf("(%s : Int) * (%s * %s)", scaled.String(), un, un))
				fmt.Fprintf(&sb, "have %s_nn%d := %s_sqnn %s\n", env.AuxPrefix, i, env.AuxPrefix, un)
			} else {
				vn := env.VarMap[v]
				sumTerms = append(sumTerms, fmt.Sprintf("(%s : Int) * (%s * %s)", sqCoeffs[i].String(), vn, vn))
				fmt.Fprintf(&sb, "have %s_nn%d := %s_sqnn %s\n", env.AuxPrefix, i, env.AuxPrefix, vn)
			}
		}
		var rwH []string
		for _, v := range uniqNZ {
			rwH = append(rwH, huNames[v])
		}
		hiStr := cmRenderExpr(hiExpr, env.VarMap)
		loStr := cmRenderExpr(loExpr, env.VarMap)
		sumStr := strings.Join(sumTerms, " + ")
		if strict {
			fmt.Fprintf(&sb, "have %s_diag : (%s) - (%s) - 1 = (%s) - (%s : Int) := by rw [%s]; grind\n",
				env.AuxPrefix, hiStr, loStr, sumStr, K.String(), strings.Join(rwH, ", "))
		} else {
			fmt.Fprintf(&sb, "have %s_diag : (%s) - (%s) = (%s) - (%s : Int) := by rw [%s]; grind\n",
				env.AuxPrefix, hiStr, loStr, sumStr, K.String(), strings.Join(rwH, ", "))
		}

		// Split the non-triviality disjunction and close every branch cleanly.
		nzHypName := env.HypNames[nzHypIdx]
		if len(nzVars) == 1 {
			un := uNames[nzVars[0]]
			fmt.Fprintf(&sb, "have %s_une : %s ≠ 0 := by rw [%s] at %s; omega\n", env.AuxPrefix, un, huNames[nzVars[0]], nzHypName)
			fmt.Fprintf(&sb, "have %s_u1 := %s_sq1 %s %s_une\n", env.AuxPrefix, env.AuxPrefix, un, env.AuxPrefix)
			sb.WriteString("omega")
		} else {
			brNames := make([]string, len(nzVars))
			for i := range nzVars {
				brNames[i] = fmt.Sprintf("%s_br%d", env.AuxPrefix, i)
			}
			fmt.Fprintf(&sb, "rcases %s with %s\n", nzHypName, strings.Join(brNames, " | "))
			for i, v := range nzVars {
				un := uNames[v]
				fmt.Fprintf(&sb, "· have %s_une : %s ≠ 0 := by rw [%s] at %s; omega\n", env.AuxPrefix, un, huNames[v], brNames[i])
				fmt.Fprintf(&sb, "  have %s_u1 := %s_sq1 %s %s_une\n", env.AuxPrefix, env.AuxPrefix, un, env.AuxPrefix)
				sb.WriteString("  omega\n")
			}
		}

		return ComposedProof{
			Tactic:    strings.TrimRight(sb.String(), "\n"),
			SubLemmas: []string{subStmt},
			Engines:   []string{hit.Engine},
		}, true
	}

	return ComposedProof{}, false
}

// ============================================================================
// Combinator 7: Parity Tightening, Multiplicative Cancellation & Monotone Bound
// ============================================================================

func cmSynthParityAndCancel(flat cmFlatStmt, stmt string, depth int) (ComposedProof, bool) {
	if len(flat.Hyps) == 0 {
		return ComposedProof{}, false
	}
	if res, ok := cmSynthOddRegularCap(flat, stmt); ok {
		return res, true
	}
	if res, ok := cmSynthModRegularQuadCap(flat, stmt); ok {
		return res, true
	}
	if res, ok := cmSynthOddSumDegProd(flat, stmt); ok {
		return res, true
	}
	if res, ok := cmSynthMulCancelAndMonotone(flat, stmt); ok {
		return res, true
	}
	return ComposedProof{}, false
}

func cmMatchVarMod2Eq1(p cmProp) (string, bool) {
	cmp, ok := p.(cmCmp)
	if !ok || cmp.Op != "=" {
		return "", false
	}
	check := func(modSide, oneSide cmExpr) (string, bool) {
		ov, okO := cmEvalSignedConst(oneSide)
		if !okO || ov != 1 {
			return "", false
		}
		mb, okM := modSide.(cmBin)
		if !okM || mb.Op != "%" {
			return "", false
		}
		mv, okMV := cmEvalSignedConst(mb.Right)
		v, okV := mb.Left.(cmVar)
		if okMV && mv == 2 && okV {
			return v.Name, true
		}
		return "", false
	}
	if v, ok := check(cmp.Left, cmp.Right); ok {
		return v, true
	}
	return check(cmp.Right, cmp.Left)
}

func cmMatchEvenMulEqProd(p cmProp) (evenConst int64, eVar, nVar, kVar string, eqFlipped bool, ok bool) {
	cmp, isC := p.(cmCmp)
	if !isC || cmp.Op != "=" {
		return 0, "", "", "", false, false
	}
	check := func(lhs, rhs cmExpr, flipped bool) (int64, string, string, string, bool, bool) {
		bl, okL := lhs.(cmBin)
		br, okR := rhs.(cmBin)
		if !okL || !okR || bl.Op != "*" || br.Op != "*" {
			return 0, "", "", "", false, false
		}
		var cVal int64
		var eV string
		if cl, okCL := cmEvalSignedConst(bl.Left); okCL && cl >= 2 && cl%2 == 0 {
			if ev, okEV := bl.Right.(cmVar); okEV {
				cVal, eV = cl, ev.Name
			}
		} else if cr, okCR := cmEvalSignedConst(bl.Right); okCR && cr >= 2 && cr%2 == 0 {
			if ev, okEV := bl.Left.(cmVar); okEV {
				cVal, eV = cr, ev.Name
			}
		}
		if eV == "" {
			return 0, "", "", "", false, false
		}
		v1, ok1 := br.Left.(cmVar)
		v2, ok2 := br.Right.(cmVar)
		if !ok1 || !ok2 || v1.Name == v2.Name {
			return 0, "", "", "", false, false
		}
		return cVal, eV, v1.Name, v2.Name, flipped, true
	}
	if c, e, n, k, fl, ok := check(cmp.Left, cmp.Right, false); ok {
		return c, e, n, k, fl, true
	}
	return check(cmp.Right, cmp.Left, true)
}

// cmSynthOddRegularCap handles parity-tightened regular-graph caps like
// `n ≥ 3 → n % 2 = 1 → 2 * e = n * k → k < n - 1 → 2 * e ≤ n * (n - 3)`.
func cmSynthOddRegularCap(flat cmFlatStmt, stmt string) (ComposedProof, bool) {
	if _, okNat := cmAllBindersOfType(flat.Binders, "Nat"); !okNat {
		return ComposedProof{}, false
	}
	cmpGoal, okG := flat.Goal.(cmCmp)
	if !okG {
		return ComposedProof{}, false
	}
	loExpr, hiExpr, strict, okI := cmNormalizeIneqCmp(cmpGoal)
	if !okI || strict {
		return ComposedProof{}, false
	}

	oddIdx := make(map[string]int)
	for hi, h := range flat.Hyps {
		if vn, ok := cmMatchVarMod2Eq1(h); ok {
			oddIdx[vn] = hi
		}
	}
	if len(oddIdx) == 0 {
		return ComposedProof{}, false
	}

	vb := cmExtractLinearBounds(flat.Binders, flat.Hyps)

	for eqIdx, h := range flat.Hyps {
		cVal, eVar, v1, v2, eqFlipped, ok := cmMatchEvenMulEqProd(h)
		if !ok {
			continue
		}
		// Identify which of (v1, v2) is odd (`nVar`) and which becomes even (`kVar`).
		type orient struct {
			nVar, kVar string
			nOddIdx    int
			kOnRight   bool
		}
		var orients []orient
		if idx, ok1 := oddIdx[v1]; ok1 {
			orients = append(orients, orient{v1, v2, idx, true})
		}
		if idx, ok2 := oddIdx[v2]; ok2 {
			orients = append(orients, orient{v2, v1, idx, false})
		}

		for _, or := range orients {
			// Check if goal is `cVal * eVar ≤ nVar * (nVar - targetShift)` (or `nVar * kVar ≤ ...`).
			matchLo := false
			loIsCE := false
			if bl, okL := loExpr.(cmBin); okL && bl.Op == "*" {
				if cv, okC := cmEvalSignedConst(bl.Left); okC && cv == cVal {
					if ev, okE := bl.Right.(cmVar); okE && ev.Name == eVar {
						matchLo, loIsCE = true, true
					}
				} else if cv, okC := cmEvalSignedConst(bl.Right); okC && cv == cVal {
					if ev, okE := bl.Left.(cmVar); okE && ev.Name == eVar {
						matchLo, loIsCE = true, true
					}
				} else if lv, okLV := bl.Left.(cmVar); okLV {
					if rv, okRV := bl.Right.(cmVar); okRV {
						if (lv.Name == or.nVar && rv.Name == or.kVar) || (lv.Name == or.kVar && rv.Name == or.nVar) {
							matchLo = true
						}
					}
				}
			}
			if !matchLo {
				continue
			}

			// Match hiExpr as `nVar * R` (or `R * nVar`) where `R` is `nVar - targetShift`.
			bh, okH := hiExpr.(cmBin)
			if !okH || bh.Op != "*" {
				continue
			}
			var rExpr cmExpr
			nOnLeftHi := true
			if lv, okLV := bh.Left.(cmVar); okLV && lv.Name == or.nVar {
				rExpr, nOnLeftHi = bh.Right, true
			} else if rv, okRV := bh.Right.(cmVar); okRV && rv.Name == or.nVar {
				rExpr, nOnLeftHi = bh.Left, false
			} else {
				continue
			}
			targetShift := int64(0)
			if rv, okRV := rExpr.(cmVar); okRV && rv.Name == or.nVar {
				targetShift = 0
			} else if sb, okSB := rExpr.(cmBin); okSB && sb.Op == "-" {
				lv, okLV := sb.Left.(cmVar)
				cv, okCV := cmEvalSignedConst(sb.Right)
				if !okLV || lv.Name != or.nVar || !okCV || cv < 1 {
					continue
				}
				targetShift = cv
			} else {
				continue
			}

			// Find tightest upper bound `k ≤ n - boundShift` from hypotheses.
			bestShift := int64(-1)
			for _, kh := range flat.Hyps {
				kc, okK := kh.(cmCmp)
				if !okK {
					continue
				}
				kLo, kHi, kStrict, okKI := cmNormalizeIneqCmp(kc)
				if !okKI {
					continue
				}
				kv, okKV := kLo.(cmVar)
				if !okKV || kv.Name != or.kVar {
					continue
				}
				sh := int64(-1)
				if nv, okNV := kHi.(cmVar); okNV && nv.Name == or.nVar {
					sh = 0
				} else if sb, okSB := kHi.(cmBin); okSB && sb.Op == "-" {
					nv, okNV := sb.Left.(cmVar)
					cv, okCV := cmEvalSignedConst(sb.Right)
					if okNV && nv.Name == or.nVar && okCV && cv >= 0 {
						sh = cv
					}
				}
				if sh < 0 {
					continue
				}
				if kStrict {
					sh++
				}
				if sh > bestShift {
					bestShift = sh
				}
			}
			if bestShift < 0 {
				continue
			}
			// Parity tightening: `n` odd & `k` even => `n - k` is odd, so even `bestShift` tightens by +1!
			tightShift := bestShift
			if tightShift%2 == 0 {
				tightShift++
			}
			nMin := vb.lo[or.nVar]
			// Soundness check: tightShift >= targetShift, and verify no Nat underflow falsifies the claim.
			if tightShift < targetShift {
				continue
			}
			if nMin < targetShift {
				// If n < targetShift can satisfy k < n - (bestShift - 1), check concrete small odd n!
				safeSmall := true
				for nTest := int64(1); nTest < targetShift; nTest += 2 {
					if nTest < nMin {
						continue
					}
					// Can k = 0 satisfy all k-bounds? If nTest - bestShift >= 0, k = 0 gives 0 <= n*0 which holds!
					// If k = 2 satisfies k <= nTest - bestShift, then 2 <= 0 is false!
					if nTest-bestShift >= 2 {
						safeSmall = false
						break
					}
				}
				if !safeSmall {
					continue
				}
			}

			env := cmMakeLocalEnv(flat, stmt)
			nName, kName := env.VarMap[or.nVar], env.VarMap[or.kVar]
			rStr := cmRenderExpr(rExpr, env.VarMap)
			var sb strings.Builder
			fmt.Fprintf(&sb, "intro %s\n", strings.Join(env.IntroNames, " "))
			if eqFlipped {
				fmt.Fprintf(&sb, "have %s_m : (%s * %s) %% 2 = 0 := by rw [%s]; omega\n", env.AuxPrefix, env.VarMap[v1], env.VarMap[v2], env.HypNames[eqIdx])
			} else {
				fmt.Fprintf(&sb, "have %s_m : (%s * %s) %% 2 = 0 := by rw [← %s]; omega\n", env.AuxPrefix, env.VarMap[v1], env.VarMap[v2], env.HypNames[eqIdx])
			}
			fmt.Fprintf(&sb, "have %s_keven : %s %% 2 = 0 := by rw [Nat.mul_mod, %s] at %s_m; omega\n", env.AuxPrefix, kName, env.HypNames[or.nOddIdx], env.AuxPrefix)
			fmt.Fprintf(&sb, "have %s_kle : %s ≤ %s := by omega\n", env.AuxPrefix, kName, rStr)
			if loIsCE {
				if eqFlipped {
					fmt.Fprintf(&sb, "rw [← %s]\n", env.HypNames[eqIdx])
				} else {
					fmt.Fprintf(&sb, "rw [%s]\n", env.HypNames[eqIdx])
				}
			}
			fmt.Fprintf(&sb, "have %s_mul := Nat.mul_le_mul_left %s %s_kle\n", env.AuxPrefix, nName, env.AuxPrefix)
			if !or.kOnRight || !nOnLeftHi {
				fmt.Fprintf(&sb, "have %s_eq1 : %s = %s * %s := by apply Int.ofNat.inj; grind\n", env.AuxPrefix, cmRenderExpr(loExpr, env.VarMap), nName, kName)
				fmt.Fprintf(&sb, "have %s_eq2 : %s = %s * (%s) := by apply Int.ofNat.inj; grind\n", env.AuxPrefix, cmRenderExpr(hiExpr, env.VarMap), nName, rStr)
				sb.WriteString("omega")
			} else {
				fmt.Fprintf(&sb, "exact %s_mul", env.AuxPrefix)
			}

			subDesc := fmt.Sprintf("∀ %s %s : Nat, %s %% 2 = 1 → %s %% 2 = 0 → %s ≤ %s", or.nVar, or.kVar, or.nVar, or.kVar, or.kVar, cmRenderExpr(rExpr, nil))
			return ComposedProof{
				Tactic:    sb.String(),
				SubLemmas: []string{subDesc},
				Engines:   []string{SymbolicEngineMultiStepComposer},
			}, true
		}
	}
	return ComposedProof{}, false
}

// cmSynthOddSumDegProd handles odd-order sharpened AM-GM / degree-product bounds:
// `n % 2 = 1 → u + v ≤ n → 4 * u * v ≤ n * n - 1` (and general polynomial variants
// verified across the 3 Nat trichotomy branches u = v, u < v, v < u).
func cmSynthOddSumDegProd(flat cmFlatStmt, stmt string) (ComposedProof, bool) {
	vars, okNat := cmAllBindersOfType(flat.Binders, "Nat")
	if !okNat || len(vars) < 3 || len(vars) > 5 {
		return ComposedProof{}, false
	}
	cmpGoal, okG := flat.Goal.(cmCmp)
	if !okG {
		return ComposedProof{}, false
	}
	loExpr, hiExpr, strict, okI := cmNormalizeIneqCmp(cmpGoal)
	if !okI {
		return ComposedProof{}, false
	}

	// Support `hiExpr = hiBase - C` (Nat subtraction by positive constant C) or pure poly.
	hiBase := hiExpr
	subC := int64(0)
	if sb, okS := hiExpr.(cmBin); okS && sb.Op == "-" {
		if cv, okC := cmEvalSignedConst(sb.Right); okC && cv >= 1 {
			hiBase = sb.Left
			subC = cv
		}
	}
	btypes := cmBinderTypeMap(flat.Binders)
	pLo, okL := cmExprToPoly(loExpr, vars, false, btypes)
	pHi, okH := cmExprToPoly(hiBase, vars, false, btypes)
	if !okL || !okH {
		return ComposedProof{}, false
	}
	offset := subC
	if strict {
		offset++
	}
	gapPoly := pHi.sub(pLo).sub(cmPolyMakeConst(vars, offset))

	oddVars := make(map[string]bool)
	for _, h := range flat.Hyps {
		if vn, ok := cmMatchVarMod2Eq1(h); ok {
			oddVars[vn] = true
		}
	}
	if len(oddVars) == 0 {
		return ComposedProof{}, false
	}

	// Find `u + v ≤ n` or `u + v = n` where `n` is odd.
	type sumBound struct {
		uVar, vVar, nVar string
		isEq             bool
	}
	var cands []sumBound
	for _, h := range flat.Hyps {
		hc, ok := h.(cmCmp)
		if !ok {
			continue
		}
		tryMatch := func(sumSide, nSide cmExpr, isEq bool) {
			nv, okN := nSide.(cmVar)
			if !okN || !oddVars[nv.Name] {
				return
			}
			sb, okS := sumSide.(cmBin)
			if !okS || sb.Op != "+" {
				return
			}
			uv, okU := sb.Left.(cmVar)
			vv, okV := sb.Right.(cmVar)
			if okU && okV && uv.Name != vv.Name && uv.Name != nv.Name && vv.Name != nv.Name {
				cands = append(cands, sumBound{uv.Name, vv.Name, nv.Name, isEq})
			}
		}
		switch hc.Op {
		case "≤":
			tryMatch(hc.Left, hc.Right, false)
		case "≥":
			tryMatch(hc.Right, hc.Left, false)
		case "=":
			tryMatch(hc.Left, hc.Right, true)
			tryMatch(hc.Right, hc.Left, true)
		}
	}

	for _, cd := range cands {
		var otherVars []string
		for _, v := range vars {
			if v != cd.uVar && v != cd.vVar && v != cd.nVar {
				otherVars = append(otherVars, v)
			}
		}

		// Branch 1: u = v, n = 2 * u + 1 + r (valid since n is odd and 2*u ≤ n!).
		// If isEq (`u + v = n`), Branch 1 is vacuously impossible (`omega`)!
		rVar, tVar := "_r_chk", "_t_chk"
		var b1Poly *cmPoly
		if !cd.isEq {
			b1Vars := append(append([]string{}, otherVars...), cd.uVar, rVar)
			sub1 := make(map[string]*cmPoly, len(vars))
			for _, v := range otherVars {
				sub1[v] = cmPolyMakeVar(b1Vars, v)
			}
			pu := cmPolyMakeVar(b1Vars, cd.uVar)
			sub1[cd.uVar] = pu
			sub1[cd.vVar] = pu
			sub1[cd.nVar] = cmPolyScale(pu, big.NewInt(2)).add(cmPolyMakeConst(b1Vars, 1)).add(cmPolyMakeVar(b1Vars, rVar))
			var ok1 bool
			b1Poly, ok1 = cmPolySubst(gapPoly, b1Vars, sub1)
			if !ok1 || !b1Poly.allNonNeg() {
				continue
			}
		}

		// Branch 2: u < v => v = u + 1 + t, n = 2*u + 1 + t + r (r = 0 if isEq).
		b2Vars := append(append([]string{}, otherVars...), cd.uVar, tVar, rVar)
		sub2 := make(map[string]*cmPoly, len(vars))
		for _, v := range otherVars {
			sub2[v] = cmPolyMakeVar(b2Vars, v)
		}
		pu2 := cmPolyMakeVar(b2Vars, cd.uVar)
		pv2 := pu2.add(cmPolyMakeConst(b2Vars, 1)).add(cmPolyMakeVar(b2Vars, tVar))
		sub2[cd.uVar] = pu2
		sub2[cd.vVar] = pv2
		pn2 := pu2.add(pv2)
		if !cd.isEq {
			pn2 = pn2.add(cmPolyMakeVar(b2Vars, rVar))
		}
		sub2[cd.nVar] = pn2
		b2Poly, ok2 := cmPolySubst(gapPoly, b2Vars, sub2)
		if !ok2 || !b2Poly.allNonNeg() {
			continue
		}

		// Branch 3: v < u => u = v + 1 + t, n = 2*v + 1 + t + r.
		b3Vars := append(append([]string{}, otherVars...), cd.vVar, tVar, rVar)
		sub3 := make(map[string]*cmPoly, len(vars))
		for _, v := range otherVars {
			sub3[v] = cmPolyMakeVar(b3Vars, v)
		}
		pv3 := cmPolyMakeVar(b3Vars, cd.vVar)
		pu3 := pv3.add(cmPolyMakeConst(b3Vars, 1)).add(cmPolyMakeVar(b3Vars, tVar))
		sub3[cd.vVar] = pv3
		sub3[cd.uVar] = pu3
		pn3 := pu3.add(pv3)
		if !cd.isEq {
			pn3 = pn3.add(cmPolyMakeVar(b3Vars, rVar))
		}
		sub3[cd.nVar] = pn3
		b3Poly, ok3 := cmPolySubst(gapPoly, b3Vars, sub3)
		if !ok3 || !b3Poly.allNonNeg() {
			continue
		}

		// Also verify `hiBase ≥ subC` when Nat subtraction is present: since `hiBase = lo + offset + rem`, `hiBase ≥ offset ≥ subC` holds automatically!
		env := cmMakeLocalEnv(flat, stmt)
		uN, vN, nN := env.VarMap[cd.uVar], env.VarMap[cd.vVar], env.VarMap[cd.nVar]
		rN := env.AuxPrefix + "_r"
		hrN := env.AuxPrefix + "_hr"
		tN := env.AuxPrefix + "_t"
		htN := env.AuxPrefix + "_ht"
		loStr := cmRenderExpr(loExpr, env.VarMap)
		hiBaseStr := cmRenderExpr(hiBase, env.VarMap)

		mapRenderVars := func(bVars []string) []string {
			out := make([]string, len(bVars))
			for i, v := range bVars {
				switch v {
				case rVar:
					out[i] = rN
				case tVar:
					out[i] = tN
				default:
					out[i] = env.VarMap[v]
				}
			}
			return out
		}

		var sb strings.Builder
		fmt.Fprintf(&sb, "intro %s\n", strings.Join(env.IntroNames, " "))
		fmt.Fprintf(&sb, "have %s_ord : %s = %s ∨ %s < %s ∨ %s < %s := by omega\n", env.AuxPrefix, uN, vN, uN, vN, vN, uN)
		fmt.Fprintf(&sb, "rcases %s_ord with %s_eq | %s_lt | %s_gt\n", env.AuxPrefix, env.AuxPrefix, env.AuxPrefix, env.AuxPrefix)

		// Branch 1
		if cd.isEq {
			sb.WriteString("· omega\n")
		} else {
			rem1 := cmRenderPolyExpr(b1Poly, mapRenderVars(b1Poly.vars), false)
			fmt.Fprintf(&sb, "· obtain ⟨%s, %s⟩ : ∃ %s : Nat, %s = 2 * %s + 1 + %s := ⟨%s - 2 * %s - 1, by omega⟩\n", rN, hrN, rN, nN, uN, rN, nN, uN)
			fmt.Fprintf(&sb, "  have %s_g : (%s) = (%s) + %d + (%s) := by rw [%s_eq, %s]; apply Int.ofNat.inj; grind\n", env.AuxPrefix, hiBaseStr, loStr, offset, rem1, env.AuxPrefix, hrN)
			sb.WriteString("  omega\n")
		}
		// Branch 2
		rem2 := cmRenderPolyExpr(b2Poly, mapRenderVars(b2Poly.vars), false)
		fmt.Fprintf(&sb, "· obtain ⟨%s, %s⟩ : ∃ %s : Nat, %s = %s + 1 + %s := ⟨%s - %s - 1, by omega⟩\n", tN, htN, tN, vN, uN, tN, vN, uN)
		if cd.isEq {
			fmt.Fprintf(&sb, "  have %s_g : (%s) = (%s) + %d + (%s) := by rw [← %s, %s]; apply Int.ofNat.inj; grind\n", env.AuxPrefix, hiBaseStr, loStr, offset, rem2, env.AuxPrefix+"_eq", htN)
		} else {
			fmt.Fprintf(&sb, "  obtain ⟨%s, %s⟩ : ∃ %s : Nat, %s = %s + %s + %s := ⟨%s - %s - %s, by omega⟩\n", rN, hrN, rN, nN, uN, vN, rN, nN, uN, vN)
			fmt.Fprintf(&sb, "  have %s_g : (%s) = (%s) + %d + (%s) := by rw [%s, %s]; apply Int.ofNat.inj; grind\n", env.AuxPrefix, hiBaseStr, loStr, offset, rem2, hrN, htN)
		}
		sb.WriteString("  omega\n")
		// Branch 3
		rem3 := cmRenderPolyExpr(b3Poly, mapRenderVars(b3Poly.vars), false)
		fmt.Fprintf(&sb, "· obtain ⟨%s, %s⟩ : ∃ %s : Nat, %s = %s + 1 + %s := ⟨%s - %s - 1, by omega⟩\n", tN, htN, tN, uN, vN, tN, uN, vN)
		if cd.isEq {
			fmt.Fprintf(&sb, "  have %s_g : (%s) = (%s) + %d + (%s) := by rw [%s]; apply Int.ofNat.inj; grind\n", env.AuxPrefix, hiBaseStr, loStr, offset, rem3, htN)
		} else {
			fmt.Fprintf(&sb, "  obtain ⟨%s, %s⟩ : ∃ %s : Nat, %s = %s + %s + %s := ⟨%s - %s - %s, by omega⟩\n", rN, hrN, rN, nN, uN, vN, rN, nN, uN, vN)
			fmt.Fprintf(&sb, "  have %s_g : (%s) = (%s) + %d + (%s) := by rw [%s, %s]; apply Int.ofNat.inj; grind\n", env.AuxPrefix, hiBaseStr, loStr, offset, rem3, hrN, htN)
		}
		sb.WriteString("  omega")

		// Wait: if cd.isEq, substitute n = u + v directly via eq hyp index rather than unused _eq!
		if cd.isEq {
			// Find exact hyp index for `u + v = n` or `n = u + v`.
			eqHyp := ""
			for hi, h := range flat.Hyps {
				if hc, ok := h.(cmCmp); ok && hc.Op == "=" {
					if cmExprEqual(hc.Left, cmVar{Name: cd.nVar}) || cmExprEqual(hc.Right, cmVar{Name: cd.nVar}) {
						eqHyp = env.HypNames[hi]
						break
					}
				}
			}
			if eqHyp == "" {
				continue
			}
			sb.Reset()
			fmt.Fprintf(&sb, "intro %s\n", strings.Join(env.IntroNames, " "))
			fmt.Fprintf(&sb, "have %s_ord : %s = %s ∨ %s < %s ∨ %s < %s := by omega\n", env.AuxPrefix, uN, vN, uN, vN, vN, uN)
			fmt.Fprintf(&sb, "rcases %s_ord with %s_eq | %s_lt | %s_gt\n", env.AuxPrefix, env.AuxPrefix, env.AuxPrefix, env.AuxPrefix)
			sb.WriteString("· omega\n")
			fmt.Fprintf(&sb, "· obtain ⟨%s, %s⟩ : ∃ %s : Nat, %s = %s + 1 + %s := ⟨%s - %s - 1, by omega⟩\n", tN, htN, tN, vN, uN, tN, vN, uN)
			fmt.Fprintf(&sb, "  have %s_g : (%s) = (%s) + %d + (%s) := by have _hn : %s = %s + %s := by omega\n    rw [_hn, %s]; apply Int.ofNat.inj; grind\n", env.AuxPrefix, hiBaseStr, loStr, offset, rem2, nN, uN, vN, htN)
			sb.WriteString("  omega\n")
			fmt.Fprintf(&sb, "· obtain ⟨%s, %s⟩ : ∃ %s : Nat, %s = %s + 1 + %s := ⟨%s - %s - 1, by omega⟩\n", tN, htN, tN, uN, vN, tN, uN, vN)
			fmt.Fprintf(&sb, "  have %s_g : (%s) = (%s) + %d + (%s) := by have _hn : %s = %s + %s := by omega\n    rw [_hn, %s]; apply Int.ofNat.inj; grind\n", env.AuxPrefix, hiBaseStr, loStr, offset, rem3, nN, uN, vN, htN)
			sb.WriteString("  omega")
		}

		subDesc := fmt.Sprintf("∀ %s %s %s : Nat, %s %% 2 = 1 → %s + %s ≤ %s → %s", cd.nVar, cd.uVar, cd.vVar, cd.nVar, cd.uVar, cd.vVar, cd.nVar, cmRenderProp(flat.Goal, nil))
		return ComposedProof{
			Tactic:    sb.String(),
			SubLemmas: []string{subDesc},
			Engines:   []string{SymbolicEngineMultiStepComposer},
		}, true
	}
	return ComposedProof{}, false
}

// cmSynthMulCancelAndMonotone handles:
//  1. Multiplicative cancellation (`e = a * k`, `e ≤ a * b`, `a > 0` => `k ≤ b`,
//     and direct `a * k ≤ a * b` => `k ≤ b`), and
//  2. Equality substitution (`n = a + b`) + monotone upper-bound replacement
//     (`4 * e ≤ 4 * (a * b) ≤ (a + b)^2` or `4 * a * k ≤ 4 * a * b ≤ (a + b)^2 - 1`).
func cmSynthMulCancelAndMonotone(flat cmFlatStmt, stmt string) (ComposedProof, bool) {
	vars, okNat := cmAllBindersOfType(flat.Binders, "Nat")
	if !okNat || len(vars) < 2 || len(vars) > 6 {
		return ComposedProof{}, false
	}
	cmpGoal, okG := flat.Goal.(cmCmp)
	if !okG {
		return ComposedProof{}, false
	}
	loExpr, hiExpr, strict, okI := cmNormalizeIneqCmp(cmpGoal)
	if !okI {
		return ComposedProof{}, false
	}

	vb := cmExtractLinearBounds(flat.Binders, flat.Hyps)
	btypes := cmBinderTypeMap(flat.Binders)

	// Extract variable definitions `v = E` (with `v` not in `E`), keeping hyp index.
	type varDef struct {
		varName string
		rhs     cmExpr
		hypIdx  int
		flipped bool
	}
	var defs []varDef
	defMap := make(map[string]varDef)
	for hi, h := range flat.Hyps {
		hc, ok := h.(cmCmp)
		if !ok || hc.Op != "=" {
			continue
		}
		if v, okV := hc.Left.(cmVar); okV {
			rv := cmExprBinderVars(hc.Right, map[string]bool{v.Name: true})
			if !rv[v.Name] {
				if _, exists := defMap[v.Name]; !exists {
					d := varDef{v.Name, hc.Right, hi, false}
					defs = append(defs, d)
					defMap[v.Name] = d
				}
			}
		} else if v, okV := hc.Right.(cmVar); okV {
			lv := cmExprBinderVars(hc.Left, map[string]bool{v.Name: true})
			if !lv[v.Name] {
				if _, exists := defMap[v.Name]; !exists {
					d := varDef{v.Name, hc.Left, hi, true}
					defs = append(defs, d)
					defMap[v.Name] = d
				}
			}
		}
	}

	// Derive multiplicative cancellations `uVar ≤ bVar` (or `<`) from `(e = a * u ∧ e ≤ a * b)` or `a * u ≤ a * b` with `a ≥ 1`.
	type derivedUpper struct {
		uVar      string
		boundExpr cmExpr
		strict    bool
		directIdx int    // >= 0 if directly from hyp `u ≤ boundExpr`
		cancelA   string // non-empty if derived by cancelling positive factor `cancelA`
		cancelEq  int    // >= 0 if rewritten via `e = a * u`
		cancelLe  int    // hyp index of `e ≤ a * b` or `a * u ≤ a * b`
	}
	var uppers []derivedUpper

	matchProd := func(e cmExpr) (string, cmExpr, bool) {
		b, ok := e.(cmBin)
		if !ok || b.Op != "*" {
			return "", nil, false
		}
		if v, okV := b.Left.(cmVar); okV {
			return v.Name, b.Right, true
		}
		if v, okV := b.Right.(cmVar); okV {
			return v.Name, b.Left, true
		}
		return "", nil, false
	}

	for hi, h := range flat.Hyps {
		hc, ok := h.(cmCmp)
		if !ok {
			continue
		}
		hLo, hHi, hStrict, okHI := cmNormalizeIneqCmp(hc)
		if !okHI {
			continue
		}
		// Direct upper bound `u ≤ E` (e.g. `e ≤ a * b`).
		if uv, okU := hLo.(cmVar); okU {
			uppers = append(uppers, derivedUpper{uVar: uv.Name, boundExpr: hHi, strict: hStrict, directIdx: hi})
			// If `u` also has definition `u = a * k` and `hHi = a * B` with `a > 0`: cancel `a`!
			if def, hasDef := defMap[uv.Name]; hasDef {
				if a1, rhs1, ok1 := matchProd(def.rhs); ok1 {
					if a2, rhs2, ok2 := matchProd(hHi); ok2 && a1 == a2 && vb.hasLo[a1] && vb.lo[a1] >= 1 {
						if kv, okK := rhs1.(cmVar); okK {
							uppers = append(uppers, derivedUpper{
								uVar: kv.Name, boundExpr: rhs2, strict: hStrict,
								directIdx: -1, cancelA: a1, cancelEq: def.hypIdx, cancelLe: hi,
							})
						}
					}
					// Also check reversed factor order in def.rhs (`k * a`).
					if bDef, okB := def.rhs.(cmBin); okB && bDef.Op == "*" {
						if a1r, okA := bDef.Right.(cmVar); okA && vb.hasLo[a1r.Name] && vb.lo[a1r.Name] >= 1 {
							if kv, okK := bDef.Left.(cmVar); okK {
								if a2, rhs2, ok2 := matchProd(hHi); ok2 && a2 == a1r.Name {
									uppers = append(uppers, derivedUpper{
										uVar: kv.Name, boundExpr: rhs2, strict: hStrict,
										directIdx: -1, cancelA: a1r.Name, cancelEq: def.hypIdx, cancelLe: hi,
									})
								}
							}
						}
					}
				}
			}
		}
		// Direct product cancellation `a * k ≤ a * B` with `a > 0`.
		if a1, rhs1, ok1 := matchProd(hLo); ok1 && vb.hasLo[a1] && vb.lo[a1] >= 1 {
			if kv, okK := rhs1.(cmVar); okK {
				if a2, rhs2, ok2 := matchProd(hHi); ok2 && a1 == a2 {
					uppers = append(uppers, derivedUpper{
						uVar: kv.Name, boundExpr: rhs2, strict: hStrict,
						directIdx: -1, cancelA: a1, cancelEq: -1, cancelLe: hi,
					})
				}
			}
		}
	}

	// Subcase 1: Goal itself IS a derived multiplicative cancellation (`k ≤ b` or `k < b`)!
	for _, up := range uppers {
		if up.cancelA == "" {
			continue
		}
		if lv, okL := loExpr.(cmVar); okL && lv.Name == up.uVar && cmExprEqual(hiExpr, up.boundExpr) {
			if strict && !up.strict {
				continue
			}
			env := cmMakeLocalEnv(flat, stmt)
			aN := env.VarMap[up.cancelA]
			uN := env.VarMap[up.uVar]
			bStr := cmRenderExpr(up.boundExpr, env.VarMap)
			var sb strings.Builder
			fmt.Fprintf(&sb, "intro %s\n", strings.Join(env.IntroNames, " "))
			fmt.Fprintf(&sb, "have %s_apos : 0 < %s := by omega\n", env.AuxPrefix, aN)
			if up.strict {
				fmt.Fprintf(&sb, "have %s_hm : %s * %s < %s * (%s) := by\n", env.AuxPrefix, aN, uN, aN, bStr)
			} else {
				fmt.Fprintf(&sb, "have %s_hm : %s * %s ≤ %s * (%s) := by\n", env.AuxPrefix, aN, uN, aN, bStr)
			}
			if up.cancelEq >= 0 {
				fmt.Fprintf(&sb, "  have _h1 := %s\n  have _h2 := %s\n  have _h3 : %s * %s = %s := by rw [← _h1]; apply Int.ofNat.inj; grind\n",
					env.HypNames[up.cancelEq], env.HypNames[up.cancelLe], aN, uN, cmRenderExpr(flat.Hyps[up.cancelEq].(cmCmp).Left, env.VarMap))
				// Handle both `e = a * k` and `a * k = e` cleanly via `grind` on equality!
				sb.Reset()
				fmt.Fprintf(&sb, "intro %s\n", strings.Join(env.IntroNames, " "))
				fmt.Fprintf(&sb, "have %s_apos : 0 < %s := by omega\n", env.AuxPrefix, aN)
				if up.strict {
					fmt.Fprintf(&sb, "have %s_hm : %s * %s < %s * (%s) := by\n", env.AuxPrefix, aN, uN, aN, bStr)
				} else {
					fmt.Fprintf(&sb, "have %s_hm : %s * %s ≤ %s * (%s) := by\n", env.AuxPrefix, aN, uN, aN, bStr)
				}
				fmt.Fprintf(&sb, "  have _hl : %s * %s = %s := by apply Int.ofNat.inj; have _he := congrArg Int.ofNat %s; grind\n",
					aN, uN, cmRenderExpr(flat.Hyps[up.cancelLe].(cmCmp).Left, env.VarMap), env.HypNames[up.cancelEq])
				fmt.Fprintf(&sb, "  have _hr : %s * (%s) = %s := by apply Int.ofNat.inj; grind\n",
					aN, bStr, cmRenderExpr(flat.Hyps[up.cancelLe].(cmCmp).Right, env.VarMap))
				fmt.Fprintf(&sb, "  rw [_hl, _hr]; exact %s\n", env.HypNames[up.cancelLe])
			} else {
				fmt.Fprintf(&sb, "  have _hl : %s * %s = %s := by apply Int.ofNat.inj; grind\n", aN, uN, cmRenderExpr(flat.Hyps[up.cancelLe].(cmCmp).Left, env.VarMap))
				fmt.Fprintf(&sb, "  have _hr : %s * (%s) = %s := by apply Int.ofNat.inj; grind\n", aN, bStr, cmRenderExpr(flat.Hyps[up.cancelLe].(cmCmp).Right, env.VarMap))
				fmt.Fprintf(&sb, "  rw [_hl, _hr]; exact %s\n", env.HypNames[up.cancelLe])
			}
			if up.strict {
				fmt.Fprintf(&sb, "have %s_res := Nat.lt_of_mul_lt_mul_left %s_hm\nomega", env.AuxPrefix, env.AuxPrefix)
			} else {
				fmt.Fprintf(&sb, "exact Nat.le_of_mul_le_mul_left %s_hm %s_apos", env.AuxPrefix, env.AuxPrefix)
			}
			subDesc := fmt.Sprintf("∀ %s %s : Nat, 0 < %s → %s * %s ≤ %s * (%s) → %s ≤ %s",
				up.cancelA, up.uVar, up.cancelA, up.cancelA, up.uVar, up.cancelA, cmRenderExpr(up.boundExpr, nil), up.uVar, cmRenderExpr(up.boundExpr, nil))
			return ComposedProof{
				Tactic:    sb.String(),
				SubLemmas: []string{subDesc},
				Engines:   []string{SymbolicEngineMultiStepComposer},
			}, true
		}
	}

	// Subcase 2: Monotone upper-bound replacement + equality substitution + Nat Gap-Cone!
	// E.g. `n = a + b → e ≤ a * b → 4 * e ≤ n * n`
	//  or  `a > b → b ≥ 1 → e = a * k → e ≤ a * b → 4 * a * k ≤ (a + b) * (a + b) - 1`.
	hiBase := hiExpr
	subC := int64(0)
	if sb, okS := hiExpr.(cmBin); okS && sb.Op == "-" {
		if cv, okC := cmEvalSignedConst(sb.Right); okC && cv >= 1 {
			hiBase = sb.Left
			subC = cv
		}
	}
	offset := subC
	if strict {
		offset++
	}

	// Build equality-definition map for linear substitutions like `n = a + b`.
	replMap := make(map[string]cmExpr)
	for _, d := range defs {
		replMap[d.varName] = d.rhs
	}

	// Collect order relations between pairs of Nat variables for gap cone.
	type natPairOrd struct {
		aVar, bVar string
		strict     bool // true for `a > b`
	}
	var pairOrds []natPairOrd
	for _, h := range flat.Hyps {
		hc, ok := h.(cmCmp)
		if !ok {
			continue
		}
		va, okA := hc.Left.(cmVar)
		vbv, okB := hc.Right.(cmVar)
		if okA && okB && va.Name != vbv.Name {
			switch hc.Op {
			case ">":
				pairOrds = append(pairOrds, natPairOrd{va.Name, vbv.Name, true})
			case "<":
				pairOrds = append(pairOrds, natPairOrd{vbv.Name, va.Name, true})
			}
		}
	}

	for _, up := range uppers {
		// Check if `loExpr` is `C * uVar` (with `uVar` not appearing in `C` or `hiBase` after defs).
		pLo, okPL := cmExprToPoly(loExpr, vars, false, btypes)
		if !okPL || pLo.isZero() || !pLo.allNonNeg() {
			continue
		}
		uIdx := -1
		for i, v := range vars {
			if v == up.uVar {
				uIdx = i
				break
			}
		}
		if uIdx < 0 {
			continue
		}
		// Check every term of `pLo` has degree exactly 1 in `uVar`!
		cPoly := newCMPoly(vars)
		linInU := true
		for k, c := range pLo.terms {
			exps := cmParsePolyKey(k, len(vars))
			if exps[uIdx] != 1 {
				linInU = false
				break
			}
			ne := make([]int, len(vars))
			copy(ne, exps)
			ne[uIdx] = 0
			cPoly.addTerm(ne, c)
		}
		if !linInU || cPoly.isZero() || !cPoly.allNonNeg() {
			continue
		}
		pBound, okPB := cmExprToPoly(up.boundExpr, vars, false, btypes)
		if !okPB || !pBound.allNonNeg() {
			continue
		}
		// Substitute defs (like `n = a + b`) into `hiBase`, but do NOT replace `uVar` in `pBound`.
		hiRepl := cmSubstExprVars(hiBase, replMap)
		pHi, okPH := cmExprToPoly(hiRepl, vars, false, btypes)
		if !okPH {
			continue
		}
		// Reduced gap: `pHi - cPoly * pBound - offset ≥ 0`!
		redGap := pHi.sub(cPoly.mul(pBound)).sub(cmPolyMakeConst(vars, offset))

		// Identify active variables remaining in `redGap`.
		usedIdx := make(map[int]bool)
		for k := range redGap.terms {
			for i, e := range cmParsePolyKey(k, len(vars)) {
				if e > 0 {
					usedIdx[i] = true
				}
			}
		}
		var activeVars []string
		for i, v := range vars {
			if usedIdx[i] {
				activeVars = append(activeVars, v)
			}
		}

		// Try certifying `redGap ≥ 0` via:
		//  (a) direct allNonNeg,
		//  (b) strict order `a > b` (`a = b + 1 + t`),
		//  (c) symmetric 2-branch split `a ≤ b ∨ b ≤ a` on a 2-var polynomial!
		certMode := "" // "direct", "strict_ord", "sym_split"
		var ordA, ordB string
		var remP1, remP2 *cmPoly

		if redGap.allNonNeg() {
			certMode = "direct"
			remP1 = redGap
		}
		if certMode == "" {
			for _, po := range pairOrds {
				if !po.strict {
					continue
				}
				tV := "_t_chk"
				bVars := append(append([]string{}, vars...), tV)
				sub := make(map[string]*cmPoly, len(vars))
				for _, v := range vars {
					sub[v] = cmPolyMakeVar(bVars, v)
				}
				sub[po.aVar] = cmPolyMakeVar(bVars, po.bVar).add(cmPolyMakeConst(bVars, 1)).add(cmPolyMakeVar(bVars, tV))
				if r, okR := cmPolySubst(redGap, bVars, sub); okR && r.allNonNeg() {
					certMode = "strict_ord"
					ordA, ordB, remP1 = po.aVar, po.bVar, r
					break
				}
			}
		}
		if certMode == "" && len(activeVars) == 2 {
			aV, bV := activeVars[0], activeVars[1]
			tV := "_t_chk"
			bVars := append(append([]string{}, vars...), tV)
			sub1 := make(map[string]*cmPoly, len(vars))
			sub2 := make(map[string]*cmPoly, len(vars))
			for _, v := range vars {
				sub1[v] = cmPolyMakeVar(bVars, v)
				sub2[v] = cmPolyMakeVar(bVars, v)
			}
			sub1[bV] = cmPolyMakeVar(bVars, aV).add(cmPolyMakeVar(bVars, tV))
			sub2[aV] = cmPolyMakeVar(bVars, bV).add(cmPolyMakeVar(bVars, tV))
			r1, ok1 := cmPolySubst(redGap, bVars, sub1)
			r2, ok2 := cmPolySubst(redGap, bVars, sub2)
			if ok1 && ok2 && r1.allNonNeg() && r2.allNonNeg() {
				certMode = "sym_split"
				ordA, ordB, remP1, remP2 = aV, bV, r1, r2
			}
		}
		if certMode == "" {
			continue
		}

		// Emit self-contained pure core Lean 4 proof!
		env := cmMakeLocalEnv(flat, stmt)
		uN := env.VarMap[up.uVar]
		bStr := cmRenderExpr(up.boundExpr, env.VarMap)
		cExprVars := make([]string, len(vars))
		for i, v := range vars {
			cExprVars[i] = env.VarMap[v]
		}
		cStr := cmRenderPolyExpr(cPoly, cExprVars, false)
		loStr := cmRenderExpr(loExpr, env.VarMap)
		hiBaseStr := cmRenderExpr(hiBase, env.VarMap)

		var sb strings.Builder
		fmt.Fprintf(&sb, "intro %s\n", strings.Join(env.IntroNames, " "))

		// Step 1: Prove `uVar ≤ boundExpr`.
		hUle := env.AuxPrefix + "_ule"
		if up.directIdx >= 0 {
			fmt.Fprintf(&sb, "have %s : %s ≤ %s := by omega\n", hUle, uN, bStr)
			// Note: `boundExpr` may be nonlinear (`a * b`), so use `exact` or `Nat.le_of_lt`!
			sb.Reset()
			fmt.Fprintf(&sb, "intro %s\n", strings.Join(env.IntroNames, " "))
			if up.strict {
				fmt.Fprintf(&sb, "have %s : %s ≤ %s := Nat.le_of_lt %s\n", hUle, uN, bStr, env.HypNames[up.directIdx])
			} else {
				fmt.Fprintf(&sb, "have %s : %s ≤ %s := %s\n", hUle, uN, bStr, env.HypNames[up.directIdx])
			}
		} else {
			aN := env.VarMap[up.cancelA]
			fmt.Fprintf(&sb, "have %s_apos : 0 < %s := by omega\n", env.AuxPrefix, aN)
			fmt.Fprintf(&sb, "have %s_hm : %s * %s ≤ %s * (%s) := by\n", env.AuxPrefix, aN, uN, aN, bStr)
			if up.cancelEq >= 0 {
				fmt.Fprintf(&sb, "  have _hl : %s * %s = %s := by apply Int.ofNat.inj; have _he := congrArg Int.ofNat %s; grind\n",
					aN, uN, cmRenderExpr(flat.Hyps[up.cancelLe].(cmCmp).Left, env.VarMap), env.HypNames[up.cancelEq])
			} else {
				fmt.Fprintf(&sb, "  have _hl : %s * %s = %s := by apply Int.ofNat.inj; grind\n",
					aN, uN, cmRenderExpr(flat.Hyps[up.cancelLe].(cmCmp).Left, env.VarMap))
			}
			fmt.Fprintf(&sb, "  have _hr : %s * (%s) = %s := by apply Int.ofNat.inj; grind\n",
				aN, bStr, cmRenderExpr(flat.Hyps[up.cancelLe].(cmCmp).Right, env.VarMap))
			if up.strict {
				fmt.Fprintf(&sb, "  rw [_hl, _hr]; exact Nat.le_of_lt %s\n", env.HypNames[up.cancelLe])
			} else {
				fmt.Fprintf(&sb, "  rw [_hl, _hr]; exact %s\n", env.HypNames[up.cancelLe])
			}
			fmt.Fprintf(&sb, "have %s : %s ≤ %s := Nat.le_of_mul_le_mul_left %s_hm %s_apos\n", hUle, uN, bStr, env.AuxPrefix, env.AuxPrefix)
		}

		// Step 2: Monotone multiplication `loExpr ≤ cStr * boundExpr`.
		fmt.Fprintf(&sb, "have %s_loeq : (%s) = (%s) * %s := by apply Int.ofNat.inj; grind\n", env.AuxPrefix, loStr, cStr, uN)
		fmt.Fprintf(&sb, "have %s_mono : (%s) ≤ (%s) * (%s) := by rw [%s_loeq]; exact Nat.mul_le_mul_left (%s) %s\n",
			env.AuxPrefix, loStr, cStr, bStr, env.AuxPrefix, cStr, hUle)

		// Step 3: Collect rewrite hyps for substituted variable definitions appearing in `hiBase`.
		hiVars := cmExprBinderVars(hiBase, map[string]bool{})
		bSet := make(map[string]bool, len(vars))
		for _, v := range vars {
			bSet[v] = true
		}
		hiVars = cmExprBinderVars(hiBase, bSet)
		var defRws []string
		for _, d := range defs {
			if hiVars[d.varName] {
				if d.flipped {
					defRws = append(defRws, "← "+env.HypNames[d.hypIdx])
				} else {
					defRws = append(defRws, env.HypNames[d.hypIdx])
				}
			}
		}

		// Step 4: Certify `cStr * boundExpr + offset ≤ hiBase`.
		tN := env.AuxPrefix + "_t"
		htN := env.AuxPrefix + "_ht"
		mapVars := func(bVars []string) []string {
			out := make([]string, len(bVars))
			for i, v := range bVars {
				if v == "_t_chk" {
					out[i] = tN
				} else {
					out[i] = env.VarMap[v]
				}
			}
			return out
		}

		switch certMode {
		case "direct":
			remStr := cmRenderPolyExpr(remP1, mapVars(remP1.vars), false)
			if len(defRws) > 0 {
				fmt.Fprintf(&sb, "have %s_gap : (%s) = (%s) * (%s) + %d + (%s) := by rw [%s]; apply Int.ofNat.inj; grind\n",
					env.AuxPrefix, hiBaseStr, cStr, bStr, offset, remStr, strings.Join(defRws, ", "))
			} else {
				fmt.Fprintf(&sb, "have %s_gap : (%s) = (%s) * (%s) + %d + (%s) := by apply Int.ofNat.inj; grind\n",
					env.AuxPrefix, hiBaseStr, cStr, bStr, offset, remStr)
			}
			sb.WriteString("omega")
		case "strict_ord":
			aN, bN := env.VarMap[ordA], env.VarMap[ordB]
			remStr := cmRenderPolyExpr(remP1, mapVars(remP1.vars), false)
			rws := append(append([]string{}, defRws...), htN)
			fmt.Fprintf(&sb, "obtain ⟨%s, %s⟩ : ∃ %s : Nat, %s = %s + 1 + %s := ⟨%s - %s - 1, by omega⟩\n", tN, htN, tN, aN, bN, tN, aN, bN)
			fmt.Fprintf(&sb, "have %s_gap : (%s) = (%s) * (%s) + %d + (%s) := by rw [%s]; apply Int.ofNat.inj; grind\n",
				env.AuxPrefix, hiBaseStr, cStr, bStr, offset, remStr, strings.Join(rws, ", "))
			sb.WriteString("omega")
		case "sym_split":
			aN, bN := env.VarMap[ordA], env.VarMap[ordB]
			rem1 := cmRenderPolyExpr(remP1, mapVars(remP1.vars), false)
			rem2 := cmRenderPolyExpr(remP2, mapVars(remP2.vars), false)
			rws := append(append([]string{}, defRws...), htN)
			fmt.Fprintf(&sb, "rcases Nat.le_total %s %s with %s_le | %s_ge\n", aN, bN, env.AuxPrefix, env.AuxPrefix)
			fmt.Fprintf(&sb, "· obtain ⟨%s, %s⟩ : ∃ %s : Nat, %s = %s + %s := ⟨%s - %s, by omega⟩\n", tN, htN, tN, bN, aN, tN, bN, aN)
			fmt.Fprintf(&sb, "  have %s_gap : (%s) = (%s) * (%s) + %d + (%s) := by rw [%s]; apply Int.ofNat.inj; grind\n",
				env.AuxPrefix, hiBaseStr, cStr, bStr, offset, rem1, strings.Join(rws, ", "))
			sb.WriteString("  omega\n")
			fmt.Fprintf(&sb, "· obtain ⟨%s, %s⟩ : ∃ %s : Nat, %s = %s + %s := ⟨%s - %s, by omega⟩\n", tN, htN, tN, aN, bN, tN, aN, bN)
			fmt.Fprintf(&sb, "  have %s_gap : (%s) = (%s) * (%s) + %d + (%s) := by rw [%s]; apply Int.ofNat.inj; grind\n",
				env.AuxPrefix, hiBaseStr, cStr, bStr, offset, rem2, strings.Join(rws, ", "))
			sb.WriteString("  omega")
		}

		subDesc := fmt.Sprintf("∀ %s, (%s) ≤ (%s) * (%s) ∧ (%s) * (%s) + %d ≤ (%s)",
			strings.Join(vars, " "), cmRenderExpr(loExpr, nil), cmRenderPolyExpr(cPoly, vars, false), cmRenderExpr(up.boundExpr, nil),
			cmRenderPolyExpr(cPoly, vars, false), cmRenderExpr(up.boundExpr, nil), offset, cmRenderExpr(hiBase, nil))
		return ComposedProof{
			Tactic:    sb.String(),
			SubLemmas: []string{subDesc},
			Engines:   []string{SymbolicEngineMultiStepComposer},
		}, true
	}

	return ComposedProof{}, false
}

// ============================================================================
// Combinator 8: Euclidean Div-Mod Substitution (`Nat.div_add_mod`)
// ============================================================================

func cmSynthEuclidDivMod(flat cmFlatStmt, stmt string, depth int) (ComposedProof, bool) {
	if !strings.Contains(stmt, "/") || !strings.Contains(stmt, "%") {
		return ComposedProof{}, false
	}
	if res, ok := cmSynthEuclidDivModPower(flat, stmt); ok {
		return res, true
	}
	vars, okNat := cmAllBindersOfType(flat.Binders, "Nat")
	if !okNat || len(vars) < 1 || len(vars) > 5 {
		return ComposedProof{}, false
	}
	cmpGoal, okG := flat.Goal.(cmCmp)
	if !okG {
		return ComposedProof{}, false
	}
	loExpr, hiExpr, strict, okI := cmNormalizeIneqCmp(cmpGoal)
	if !okI || strict {
		return ComposedProof{}, false
	}

	// Scan for `(n / d)` and `(n % d)` pairs where `n` is a Nat variable.
	divPairs := make(map[[2]string]bool)
	modPairs := make(map[[2]string]bool)
	var scan func(e cmExpr)
	scan = func(e cmExpr) {
		switch n := e.(type) {
		case cmBin:
			if n.Op == "/" || n.Op == "%" {
				if nv, okN := n.Left.(cmVar); okN {
					if dv, okD := n.Right.(cmVar); okD {
						if n.Op == "/" {
							divPairs[[2]string{nv.Name, dv.Name}] = true
						} else {
							modPairs[[2]string{nv.Name, dv.Name}] = true
						}
					}
				}
			}
			scan(n.Left)
			scan(n.Right)
		case cmCall:
			for _, a := range n.Args {
				scan(a)
			}
		}
	}
	scan(loExpr)
	scan(hiExpr)

	var pair [2]string
	found := false
	for pr := range divPairs {
		if modPairs[pr] {
			pair = pr
			found = true
			break
		}
	}
	if !found {
		return ComposedProof{}, false
	}
	nVar, dVar := pair[0], pair[1]
	qVar, rVar := "_eq", "_er"

	var substDivMod func(e cmExpr) cmExpr
	substDivMod = func(e cmExpr) cmExpr {
		switch x := e.(type) {
		case cmVar:
			if x.Name == nVar {
				return cmBin{Op: "+", Left: cmBin{Op: "*", Left: cmVar{Name: dVar}, Right: cmVar{Name: qVar}}, Right: cmVar{Name: rVar}}
			}
			return x
		case cmBin:
			if x.Op == "/" {
				if nv, okN := x.Left.(cmVar); okN && nv.Name == nVar {
					if dv, okD := x.Right.(cmVar); okD && dv.Name == dVar {
						return cmVar{Name: qVar}
					}
				}
			}
			if x.Op == "%" {
				if nv, okN := x.Left.(cmVar); okN && nv.Name == nVar {
					if dv, okD := x.Right.(cmVar); okD && dv.Name == dVar {
						return cmVar{Name: rVar}
					}
				}
			}
			return cmBin{Op: x.Op, Left: substDivMod(x.Left), Right: substDivMod(x.Right)}
		default:
			return x
		}
	}

	subLo := substDivMod(loExpr)
	subHi := substDivMod(hiExpr)

	// Build reduced variable list (replacing `nVar` with `qVar, rVar`).
	var subVars []string
	for _, v := range vars {
		if v != nVar {
			subVars = append(subVars, v)
		}
	}
	subVars = append(subVars, qVar, rVar)
	subBtypes := make(map[string]string, len(subVars))
	var subBinders []cmBinder
	for _, v := range subVars {
		subBtypes[v] = "Nat"
		subBinders = append(subBinders, cmBinder{Name: v, Type: "Nat"})
	}

	pLo, okL := cmExprToPoly(subLo, subVars, false, subBtypes)
	pHi, okH := cmExprToPoly(subHi, subVars, false, subBtypes)
	if !okL || !okH {
		return ComposedProof{}, false
	}
	diffPoly := pHi.sub(pLo)

	env := cmMakeLocalEnv(flat, stmt)
	nN, dN := env.VarMap[nVar], env.VarMap[dVar]
	qN := env.AuxPrefix + "_q"
	rN := env.AuxPrefix + "_r"
	hdm := env.AuxPrefix + "_dm"

	// Strategy 1: Probe atomic algebraic engine on the substituted pure-Nat inequality!
	subGoalNat := cmCmp{Op: "≤", Left: subLo, Right: subHi}
	subStmtNat := cmRenderFlatStmt(subBinders, nil, subGoalNat)
	if cmValidateStatement(subStmtNat) == nil {
		if hit, okHit := composeAtomicProbe(subStmtNat); okHit {
			var sb strings.Builder
			solved := cmSolvedSub{Stmt: subStmtNat, Tactic: hit.Tactic}
			header, subNames := cmEmitSubLemmasHeader(env, []cmSolvedSub{solved})
			sb.WriteString(header)
			fmt.Fprintf(&sb, "intro %s\n", strings.Join(env.IntroNames, " "))
			fmt.Fprintf(&sb, "have %s : %s * (%s / %s) + %s %% %s = %s := Nat.div_add_mod %s %s\n", hdm, dN, nN, dN, nN, dN, nN, nN, dN)
			fmt.Fprintf(&sb, "generalize %s / %s = %s at %s ⊢\n", nN, dN, qN, hdm)
			fmt.Fprintf(&sb, "generalize %s %% %s = %s at %s ⊢\n", nN, dN, rN, hdm)
			fmt.Fprintf(&sb, "rw [← %s]\n", hdm)
			var argExprs []string
			for _, v := range subVars {
				switch v {
				case qVar:
					argExprs = append(argExprs, qN)
				case rVar:
					argExprs = append(argExprs, rN)
				default:
					argExprs = append(argExprs, env.VarMap[v])
				}
			}
			fmt.Fprintf(&sb, "exact %s %s", subNames[0], strings.Join(argExprs, " "))
			return ComposedProof{
				Tactic:    sb.String(),
				SubLemmas: []string{subStmtNat},
				Engines:   []string{hit.Engine},
			}, true
		}
	}

	// Strategy 2: Exact multivariate polynomial square root `pHi - pLo = Q^2` (over Int)!
	if sqrtQ, okSq := cmPolyExactSqrt(diffPoly); okSq {
		intVars := make([]string, len(subVars))
		varMapToLocal := make(map[string]string, len(subVars))
		for i, v := range subVars {
			switch v {
			case qVar:
				intVars[i] = fmt.Sprintf("(%s : Int)", qN)
				varMapToLocal[v] = qN
			case rVar:
				intVars[i] = fmt.Sprintf("(%s : Int)", rN)
				varMapToLocal[v] = rN
			default:
				intVars[i] = fmt.Sprintf("(%s : Int)", env.VarMap[v])
				varMapToLocal[v] = env.VarMap[v]
			}
		}
		qExprStr := cmRenderPolyExpr(sqrtQ, intVars, true)
		subLoStr := cmRenderExpr(subLo, varMapToLocal)
		subHiStr := cmRenderExpr(subHi, varMapToLocal)

		var sb strings.Builder
		fmt.Fprintf(&sb, "intro %s\n", strings.Join(env.IntroNames, " "))
		fmt.Fprintf(&sb, "have %s : %s * (%s / %s) + %s %% %s = %s := Nat.div_add_mod %s %s\n", hdm, dN, nN, dN, nN, dN, nN, nN, dN)
		fmt.Fprintf(&sb, "generalize %s / %s = %s at %s ⊢\n", nN, dN, qN, hdm)
		fmt.Fprintf(&sb, "generalize %s %% %s = %s at %s ⊢\n", nN, dN, rN, hdm)
		fmt.Fprintf(&sb, "rw [← %s]\n", hdm)
		fmt.Fprintf(&sb, "have %s_sq : ∀ _z : Int, (0 : Int) ≤ _z * _z := by\n", env.AuxPrefix)
		sb.WriteString("  intro _z; rcases Int.le_total 0 _z with _h | _h\n")
		sb.WriteString("  · exact Int.mul_nonneg _h _h\n")
		sb.WriteString("  · exact Int.mul_nonneg_of_nonpos_of_nonpos _h _h\n")
		fmt.Fprintf(&sb, "have %s_nn := %s_sq (%s)\n", env.AuxPrefix, env.AuxPrefix, qExprStr)
		fmt.Fprintf(&sb, "have %s_id : (((%s) : Nat) : Int) - (((%s) : Nat) : Int) = (%s) * (%s) := by grind\n",
			env.AuxPrefix, subHiStr, subLoStr, qExprStr, qExprStr)
		sb.WriteString("omega")

		return ComposedProof{
			Tactic:    sb.String(),
			SubLemmas: []string{subStmtNat},
			Engines:   []string{SymbolicEngineMultiStepComposer},
		}, true
	}

	return ComposedProof{}, false
}

// ============================================================================
// Combinator 9: Power-of-b Even-Product Division & Exponential Floor
// ============================================================================

type cmPowDivMatch struct {
	base    int64
	kVar    string
	bExpr   cmExpr // cofactor B in `((b ^ (k + 1)) * B) / b`
	bOnLeft bool   // true if `(B * (b ^ (k + 1))) / b`
	origDiv cmExpr // the exact `... / b` AST node
}

func cmFindPowEvenDiv(e cmExpr) (cmPowDivMatch, bool) {
	if e == nil {
		return cmPowDivMatch{}, false
	}
	if bin, ok := e.(cmBin); ok {
		if bin.Op == "/" {
			if bDiv, okD := cmEvalSignedConst(bin.Right); okD && bDiv >= 2 && bDiv <= 16 {
				if mul, okM := bin.Left.(cmBin); okM && mul.Op == "*" {
					checkPowSucc := func(pw cmExpr) (string, bool) {
						pb, okP := pw.(cmBin)
						if !okP || pb.Op != "^" {
							return "", false
						}
						bv, okB := cmEvalSignedConst(pb.Left)
						if !okB || bv != bDiv {
							return "", false
						}
						add, okA := pb.Right.(cmBin)
						if !okA || add.Op != "+" {
							return "", false
						}
						if kv, okK := add.Left.(cmVar); okK {
							if c1, ok1 := cmEvalSignedConst(add.Right); ok1 && c1 == 1 {
								return kv.Name, true
							}
						}
						if kv, okK := add.Right.(cmVar); okK {
							if c1, ok1 := cmEvalSignedConst(add.Left); ok1 && c1 == 1 {
								return kv.Name, true
							}
						}
						return "", false
					}
					if kv, okK := checkPowSucc(mul.Left); okK {
						return cmPowDivMatch{base: bDiv, kVar: kv, bExpr: mul.Right, bOnLeft: false, origDiv: e}, true
					}
					if kv, okK := checkPowSucc(mul.Right); okK {
						return cmPowDivMatch{base: bDiv, kVar: kv, bExpr: mul.Left, bOnLeft: true, origDiv: e}, true
					}
				}
			}
		}
		if m, ok := cmFindPowEvenDiv(bin.Left); ok {
			return m, true
		}
		if m, ok := cmFindPowEvenDiv(bin.Right); ok {
			return m, true
		}
	}
	return cmPowDivMatch{}, false
}

func cmFindPowEvenDivInProp(p cmProp) (cmPowDivMatch, bool) {
	switch n := p.(type) {
	case cmAnd:
		if m, ok := cmFindPowEvenDivInProp(n.Left); ok {
			return m, true
		}
		return cmFindPowEvenDivInProp(n.Right)
	case cmCmp:
		if m, ok := cmFindPowEvenDiv(n.Left); ok {
			return m, true
		}
		return cmFindPowEvenDiv(n.Right)
	}
	return cmPowDivMatch{}, false
}

func cmMatchBasePowVar(e cmExpr, base int64, kVar string) bool {
	pb, ok := e.(cmBin)
	if !ok || pb.Op != "^" {
		return false
	}
	bv, okB := cmEvalSignedConst(pb.Left)
	kv, okK := pb.Right.(cmVar)
	return okB && bv == base && okK && kv.Name == kVar
}

func cmMatchBasePowDouble(e cmExpr, base int64, kVar string) (mult int64, ok bool) {
	checkPow2K := func(x cmExpr) bool {
		pb, okP := x.(cmBin)
		if !okP || pb.Op != "^" {
			return false
		}
		bv, okB := cmEvalSignedConst(pb.Left)
		if !okB || bv != base {
			return false
		}
		if mb, okM := pb.Right.(cmBin); okM && mb.Op == "*" {
			if c2, ok2 := cmEvalSignedConst(mb.Left); ok2 && c2 == 2 {
				if kv, okK := mb.Right.(cmVar); okK && kv.Name == kVar {
					return true
				}
			}
			if c2, ok2 := cmEvalSignedConst(mb.Right); ok2 && c2 == 2 {
				if kv, okK := mb.Left.(cmVar); okK && kv.Name == kVar {
					return true
				}
			}
		}
		if ab, okA := pb.Right.(cmBin); okA && ab.Op == "+" {
			v1, ok1 := ab.Left.(cmVar)
			v2, ok2 := ab.Right.(cmVar)
			if ok1 && ok2 && v1.Name == kVar && v2.Name == kVar {
				return true
			}
		}
		return false
	}
	if checkPow2K(e) {
		return 1, true
	}
	if mb, okM := e.(cmBin); okM && mb.Op == "*" {
		if cm, okC := cmEvalSignedConst(mb.Left); okC && cm >= 1 && checkPow2K(mb.Right) {
			return cm, true
		}
		if cm, okC := cmEvalSignedConst(mb.Right); okC && cm >= 1 && checkPow2K(mb.Left) {
			return cm, true
		}
	}
	return 0, false
}

func cmMatchBasePowSuccSubC(e cmExpr, base int64, kVar string) (cVal int64, ok bool) {
	sb, okS := e.(cmBin)
	if !okS || sb.Op != "-" {
		return 0, false
	}
	cv, okC := cmEvalSignedConst(sb.Right)
	if !okC || cv < 1 {
		return 0, false
	}
	pb, okP := sb.Left.(cmBin)
	if !okP || pb.Op != "^" {
		return 0, false
	}
	bv, okB := cmEvalSignedConst(pb.Left)
	if !okB || bv != base {
		return 0, false
	}
	add, okA := pb.Right.(cmBin)
	if !okA || add.Op != "+" {
		return 0, false
	}
	if kv, okK := add.Left.(cmVar); okK && kv.Name == kVar {
		if c1, ok1 := cmEvalSignedConst(add.Right); ok1 && c1 == 1 {
			return cv, true
		}
	}
	if kv, okK := add.Right.(cmVar); okK && kv.Name == kVar {
		if c1, ok1 := cmEvalSignedConst(add.Left); ok1 && c1 == 1 {
			return cv, true
		}
	}
	return 0, false
}

func cmSynthPowEvenDiv(flat cmFlatStmt, stmt string, depth int) (ComposedProof, bool) {
	if !strings.Contains(stmt, "/") || !strings.Contains(stmt, "^") {
		return ComposedProof{}, false
	}
	if _, okNat := cmAllBindersOfType(flat.Binders, "Nat"); !okNat {
		return ComposedProof{}, false
	}
	pm, okM := cmFindPowEvenDivInProp(flat.Goal)
	if !okM {
		return ComposedProof{}, false
	}
	vb := cmExtractLinearBounds(flat.Binders, flat.Hyps)
	kMin := vb.lo[pm.kVar]
	if kMin < 0 {
		kMin = 0
	}

	env := cmMakeLocalEnv(flat, stmt)
	kN := env.VarMap[pm.kVar]
	bStr := cmRenderExpr(pm.bExpr, env.VarMap)
	origDivStr := cmRenderExpr(pm.origDiv, env.VarMap)

	// Verify each leaf of flat.Goal closes cleanly after rewriting `pm.origDiv`!
	proveLeaf := func(leaf cmProp, indent string) (string, bool) {
		cmp, okC := leaf.(cmCmp)
		if !okC {
			return "", false
		}
		// Leaf kind A: `b ^ k ∣ origDiv`
		if cmp.Op == "∣" && cmExprEqual(cmp.Right, pm.origDiv) && cmMatchBasePowVar(cmp.Left, pm.base, pm.kVar) {
			if pm.bOnLeft {
				return fmt.Sprintf("%sexact Nat.dvd_mul_left _ _", indent), true
			}
			return fmt.Sprintf("%sexact Nat.dvd_mul_right _ _", indent), true
		}
		// Leaf kind B: `origDiv ≥ M * b ^ (2 * k)` where `bExpr = b ^ (k + 1) - C`
		lo, hi, strict, okI := cmNormalizeIneqCmp(cmp)
		if !okI || strict || !cmExprEqual(hi, pm.origDiv) {
			return "", false
		}
		mCoeff, ok2K := cmMatchBasePowDouble(lo, pm.base, pm.kVar)
		cSub, okSub := cmMatchBasePowSuccSubC(pm.bExpr, pm.base, pm.kVar)
		if !ok2K || !okSub || mCoeff >= pm.base {
			return "", false
		}
		// Soundness check: `(base - mCoeff) * base ^ kMin >= cSub`!
		bPowMin := new(big.Int).Exp(big.NewInt(pm.base), big.NewInt(kMin), nil)
		lhsMargin := new(big.Int).Mul(big.NewInt(pm.base-mCoeff), bPowMin)
		if lhsMargin.Cmp(big.NewInt(cSub)) < 0 {
			return "", false
		}

		var sb strings.Builder
		if kMin == 0 {
			fmt.Fprintf(&sb, "%shave _h1 : 1 ≤ %d ^ %s := Nat.one_le_pow %s %d (by decide)\n", indent, pm.base, kN, kN, pm.base)
		} else {
			fmt.Fprintf(&sb, "%shave _h1 : %s ≤ %d ^ %s := Nat.le_trans (by decide : %s ≤ %d ^ %d) (Nat.pow_le_pow_right (by decide) (by omega))\n",
				indent, bPowMin.String(), pm.base, kN, bPowMin.String(), pm.base, kMin)
		}
		fmt.Fprintf(&sb, "%shave _hp : %d ^ (%s + 1) = %d * %d ^ %s := Nat.pow_succ'\n", indent, pm.base, kN, pm.base, pm.base, kN)
		fmt.Fprintf(&sb, "%shave _hge : %d * %d ^ %s ≤ %s := by omega\n", indent, mCoeff, pm.base, kN, bStr)
		fmt.Fprintf(&sb, "%shave _h2k : %d ^ (2 * %s) = %d ^ %s * %d ^ %s := by\n", indent, pm.base, kN, pm.base, kN, pm.base, kN)
		fmt.Fprintf(&sb, "%s  have _he : 2 * %s = %s + %s := by omega\n", indent, kN, kN, kN)
		fmt.Fprintf(&sb, "%s  rw [_he, Nat.pow_add]\n", indent)
		fmt.Fprintf(&sb, "%shave _hmul := Nat.mul_le_mul_left (%d ^ %s) _hge\n", indent, pm.base, kN)
		if pm.bOnLeft {
			fmt.Fprintf(&sb, "%srw [Nat.mul_comm (%s) (%d ^ %s)]\n", indent, bStr, pm.base, kN)
		}
		if mCoeff == 1 {
			fmt.Fprintf(&sb, "%ssimpa only [_h2k, Nat.one_mul] using _hmul", indent)
		} else {
			fmt.Fprintf(&sb, "%shave _hlo : %s = %d ^ %s * (%d * %d ^ %s) := by rw [_h2k]; apply Int.ofNat.inj; grind\n",
				indent, cmRenderExpr(lo, env.VarMap), pm.base, kN, mCoeff, pm.base, kN)
			fmt.Fprintf(&sb, "%srw [_hlo]; exact _hmul", indent)
		}
		return sb.String(), true
	}

	var leafProofs []string
	var checkTree func(p cmProp, indent int) (string, bool)
	checkTree = func(p cmProp, indent int) (string, bool) {
		pad := strings.Repeat(" ", indent)
		if a, ok := p.(cmAnd); ok {
			lp, okL := checkTree(a.Left, indent+2)
			if !okL {
				return "", false
			}
			rp, okR := checkTree(a.Right, indent+2)
			if !okR {
				return "", false
			}
			var sb strings.Builder
			fmt.Fprintf(&sb, "%srefine ⟨?_, ?_⟩\n", pad)
			fmt.Fprintf(&sb, "%s·\n%s\n", pad, lp)
			fmt.Fprintf(&sb, "%s·\n%s", pad, rp)
			return sb.String(), true
		}
		lp, ok := proveLeaf(p, pad)
		if !ok {
			return "", false
		}
		leafProofs = append(leafProofs, lp)
		return lp, true
	}

	treeTactic, okTree := checkTree(flat.Goal, 0)
	if !okTree {
		return ComposedProof{}, false
	}

	var sb strings.Builder
	fmt.Fprintf(&sb, "intro %s\n", strings.Join(env.IntroNames, " "))
	hdiv := env.AuxPrefix + "_div"
	if pm.bOnLeft {
		fmt.Fprintf(&sb, "have %s : %s = (%s) * %d ^ %s := by\n", hdiv, origDivStr, bStr, pm.base, kN)
		fmt.Fprintf(&sb, "  have _hp : %d ^ (%s + 1) = %d * %d ^ %s := Nat.pow_succ'\n", pm.base, kN, pm.base, pm.base, kN)
		fmt.Fprintf(&sb, "  have _hre : (%s) * (%d ^ (%s + 1)) = %d * ((%s) * %d ^ %s) := by rw [_hp]; apply Int.ofNat.inj; grind\n",
			bStr, pm.base, kN, pm.base, bStr, pm.base, kN)
		fmt.Fprintf(&sb, "  rw [_hre]; exact Nat.mul_div_right _ (by decide)\n")
	} else {
		fmt.Fprintf(&sb, "have %s : %s = %d ^ %s * (%s) := by\n", hdiv, origDivStr, pm.base, kN, bStr)
		fmt.Fprintf(&sb, "  have _hp : %d ^ (%s + 1) = %d * %d ^ %s := Nat.pow_succ'\n", pm.base, kN, pm.base, pm.base, kN)
		fmt.Fprintf(&sb, "  rw [_hp, Nat.mul_assoc]; exact Nat.mul_div_right _ (by decide)\n")
	}
	fmt.Fprintf(&sb, "rw [%s]\n", hdiv)
	sb.WriteString(treeTactic)

	subDesc := fmt.Sprintf("∀ %s : Nat, %s = %d ^ %s * (%s)", pm.kVar, cmRenderExpr(pm.origDiv, nil), pm.base, pm.kVar, cmRenderExpr(pm.bExpr, nil))
	return ComposedProof{
		Tactic:    sb.String(),
		SubLemmas: []string{subDesc},
		Engines:   []string{SymbolicEngineMultiStepComposer},
	}, true
}

// ============================================================================
// Combinator 10: Small-Case Pell / Quadratic Diophantine Threshold Elimination
// ============================================================================

func cmSynthPellThreshold(flat cmFlatStmt, stmt string, depth int) (ComposedProof, bool) {
	if len(flat.Hyps) < 2 {
		return ComposedProof{}, false
	}
	vars, okInt := cmAllBindersOfType(flat.Binders, "Int")
	if !okInt || len(vars) < 2 || len(vars) > 6 {
		return ComposedProof{}, false
	}
	cmpGoal, okG := flat.Goal.(cmCmp)
	if !okG {
		return ComposedProof{}, false
	}
	loExpr, hiExpr, strict, okI := cmNormalizeIneqCmp(cmpGoal)
	if !okI {
		return ComposedProof{}, false
	}
	btypes := cmBinderTypeMap(flat.Binders)

	// Extract variable definitions `v = linear(x, y)` (e.g. `x1 = 3 * x + 4 * y`).
	repl := make(map[string]cmExpr)
	for _, h := range flat.Hyps {
		hc, ok := h.(cmCmp)
		if !ok || hc.Op != "=" {
			continue
		}
		if v, okV := hc.Left.(cmVar); okV {
			rv := cmExprBinderVars(hc.Right, map[string]bool{v.Name: true})
			if !rv[v.Name] {
				if p, okP := cmExprToPoly(hc.Right, vars, true, btypes); okP && cmPolyTotalDeg(p) <= 1 {
					repl[v.Name] = hc.Right
				}
			}
		} else if v, okV := hc.Right.(cmVar); okV {
			lv := cmExprBinderVars(hc.Left, map[string]bool{v.Name: true})
			if !lv[v.Name] {
				if p, okP := cmExprToPoly(hc.Left, vars, true, btypes); okP && cmPolyTotalDeg(p) <= 1 {
					repl[v.Name] = hc.Left
				}
			}
		}
	}

	// Substitute linear definitions into the goal and verify it is a linear lower bound `p*x + q*y + c0 ≥ T`.
	subLo := cmSubstExprVars(loExpr, repl)
	subHi := cmSubstExprVars(hiExpr, repl)
	pLo, okL := cmExprToPoly(subLo, vars, true, btypes)
	pHi, okH := cmExprToPoly(subHi, vars, true, btypes)
	if !okL || !okH {
		return ComposedProof{}, false
	}
	goalDiff := pHi.sub(pLo)
	if strict {
		goalDiff = goalDiff.sub(cmPolyMakeConst(vars, 1))
	}
	if cmPolyTotalDeg(goalDiff) != 1 {
		return ComposedProof{}, false
	}

	vb := cmExtractLinearBounds(flat.Binders, flat.Hyps)

	// Find a Pell-type quadratic equation `a * x^2 - b * y^2 = C` (with `a, b ≥ 1`) among hypotheses.
	nv := len(vars)
	for _, h := range flat.Hyps {
		hc, ok := h.(cmCmp)
		if !ok || hc.Op != "=" {
			continue
		}
		pl, ok1 := cmExprToPoly(hc.Left, vars, true, btypes)
		pr, ok2 := cmExprToPoly(hc.Right, vars, true, btypes)
		if !ok1 || !ok2 {
			continue
		}
		eqP := pl.sub(pr)
		if cmPolyTotalDeg(eqP) != 2 {
			continue
		}

		// Check if `eqP = c1 * v1^2 + c2 * v2^2 + c0` with `c1` and `c2` of opposite signs!
		var sqIdx []int
		var sqCoeff []int64
		c0 := int64(0)
		pureDiag := true
		for k, c := range eqP.terms {
			if !c.IsInt64() {
				pureDiag = false
				break
			}
			exps := cmParsePolyKey(k, nv)
			tot := 0
			vi := -1
			for i, e := range exps {
				tot += e
				if e > 0 {
					vi = i
				}
			}
			if tot == 0 {
				c0 = c.Int64()
			} else if tot == 2 && vi >= 0 && exps[vi] == 2 {
				sqIdx = append(sqIdx, vi)
				sqCoeff = append(sqCoeff, c.Int64())
			} else {
				pureDiag = false
				break
			}
		}
		if !pureDiag || len(sqIdx) != 2 {
			continue
		}
		if (sqCoeff[0] > 0) == (sqCoeff[1] > 0) {
			continue
		}
		// Orient as `a * x^2 - b * y^2 = C` with `a > 0, b > 0`.
		xIdx, yIdx := sqIdx[0], sqIdx[1]
		aC, bC, rhsC := sqCoeff[0], -sqCoeff[1], -c0
		if sqCoeff[0] < 0 {
			xIdx, yIdx = sqIdx[1], sqIdx[0]
			aC, bC, rhsC = sqCoeff[1], -sqCoeff[0], -c0
		}
		xVar, yVar := vars[xIdx], vars[yIdx]
		if !vb.hasLo[xVar] || vb.lo[xVar] < 1 || !vb.hasLo[yVar] || vb.lo[yVar] < 1 {
			continue
		}
		xMin, yMin := vb.lo[xVar], vb.lo[yVar]

		// Verify goalDiff involves ONLY `xVar` and `yVar` with nonnegative linear coeffs!
		coeffX, coeffY, goalConst := int64(0), int64(0), int64(0)
		goalValid := true
		for k, c := range goalDiff.terms {
			if !c.IsInt64() {
				goalValid = false
				break
			}
			exps := cmParsePolyKey(k, nv)
			tot := 0
			vi := -1
			for i, e := range exps {
				tot += e
				if e > 0 {
					vi = i
				}
			}
			if tot == 0 {
				goalConst = c.Int64()
			} else if tot == 1 && vi == xIdx {
				coeffX = c.Int64()
			} else if tot == 1 && vi == yIdx {
				coeffY = c.Int64()
			} else {
				goalValid = false
				break
			}
		}
		if !goalValid || coeffX < 0 || coeffY < 0 || (coeffX == 0 && coeffY == 0) {
			continue
		}

		// Find smallest positive solution `(x0, y0)` with `y0 ≥ yMin, x0 ≥ xMin` (scanning up to yMin + 16).
		type elimStep struct {
			yVal int64
			rhs  int64 // bC * yVal^2 + rhsC
			kLo  int64 // aC * kLo^2 < rhs < aC * (kLo + 1)^2 (or rhs < aC * xMin^2)
		}
		var elims []elimStep
		foundSol := false
		var x0, y0 int64
		for yv := yMin; yv <= yMin+16; yv++ {
			rhs := bC*yv*yv + rhsC
			if rhs < aC*xMin*xMin {
				elims = append(elims, elimStep{yVal: yv, rhs: rhs, kLo: -1})
				continue
			}
			if rhs%aC == 0 {
				if sq, okSq := cmBigIntSqrtExact(big.NewInt(rhs / aC)); okSq && sq.IsInt64() && sq.Int64() >= xMin {
					x0, y0 = sq.Int64(), yv
					foundSol = true
					break
				}
			}
			// Find bracket `kLo >= 0` with `aC * kLo^2 < rhs < aC * (kLo + 1)^2`.
			kLo := new(big.Int).Sqrt(big.NewInt(rhs / aC)).Int64()
			for aC*(kLo+1)*(kLo+1) <= rhs {
				kLo++
			}
			for aC*kLo*kLo >= rhs && kLo > 0 {
				kLo--
			}
			if !(aC*kLo*kLo < rhs && rhs < aC*(kLo+1)*(kLo+1)) {
				break
			}
			elims = append(elims, elimStep{yVal: yv, rhs: rhs, kLo: kLo})
		}
		if !foundSol {
			continue
		}

		// Soundness check: `coeffX * x0 + coeffY * y0 + goalConst >= 0`!
		if coeffX*x0+coeffY*y0+goalConst < 0 {
			continue
		}

		env := cmMakeLocalEnv(flat, stmt)
		xN, yN := env.VarMap[xVar], env.VarMap[yVar]

		var sb strings.Builder
		fmt.Fprintf(&sb, "intro %s\n", strings.Join(env.IntroNames, " "))
		fmt.Fprintf(&sb, "have %s_eq : %d * (%s * %s) - %d * (%s * %s) = %d := by grind\n",
			env.AuxPrefix, aC, xN, xN, bC, yN, yN, rhsC)

		// Step 1: Prove `y ≥ y0` by eliminating `y = yMin .. y0 - 1` without Classical!
		if y0 > yMin {
			var disj []string
			disj = append(disj, fmt.Sprintf("%s ≥ %d", yN, y0))
			for _, el := range elims {
				disj = append(disj, fmt.Sprintf("%s = %d", yN, el.yVal))
			}
			rcParts := []string{"_hok"}
			for i := range elims {
				rcParts = append(rcParts, fmt.Sprintf("_hy%d", i))
			}
			fmt.Fprintf(&sb, "have %s_yge : %s ≥ %d := by\n", env.AuxPrefix, yN, y0)
			fmt.Fprintf(&sb, "  have _hsp : %s := by omega\n", strings.Join(disj, " ∨ "))
			fmt.Fprintf(&sb, "  rcases _hsp with %s\n", strings.Join(rcParts, " | "))
			sb.WriteString("  · exact _hok\n")
			for i, el := range elims {
				fmt.Fprintf(&sb, "  · have _hxsq : %d * (%s * %s) = %d := by rw [_hy%d] at %s_eq; omega\n", aC, xN, xN, el.rhs, i, env.AuxPrefix)
				if el.kLo < 0 {
					fmt.Fprintf(&sb, "    have _hnn : 0 ≤ (%s - %d) * (%s + %d) := Int.mul_nonneg (by omega) (by omega)\n", xN, xMin, xN, xMin)
					fmt.Fprintf(&sb, "    have _hid : %s * %s - %d = (%s - %d) * (%s + %d) := by grind\n", xN, xN, xMin*xMin, xN, xMin, xN, xMin)
					sb.WriteString("    omega\n")
				} else {
					k1 := el.kLo + 1
					fmt.Fprintf(&sb, "    have _hs : %s ≤ %d ∨ %s ≥ %d := by omega\n", xN, el.kLo, xN, k1)
					sb.WriteString("    rcases _hs with _hl | _hr\n")
					fmt.Fprintf(&sb, "    · have _hnn : 0 ≤ (%d - %s) * (%d + %s) := Int.mul_nonneg (by omega) (by omega)\n", el.kLo, xN, el.kLo, xN)
					fmt.Fprintf(&sb, "      have _hid : %d - %s * %s = (%d - %s) * (%d + %s) := by grind\n", el.kLo*el.kLo, xN, xN, el.kLo, xN, el.kLo, xN)
					sb.WriteString("      omega\n")
					fmt.Fprintf(&sb, "    · have _hnn : 0 ≤ (%s - %d) * (%s + %d) := Int.mul_nonneg (by omega) (by omega)\n", xN, k1, xN, k1)
					fmt.Fprintf(&sb, "      have _hid : %s * %s - %d = (%s - %d) * (%s + %d) := by grind\n", xN, xN, k1*k1, xN, k1, xN, k1)
					sb.WriteString("      omega\n")
				}
			}
		}

		// Step 2: Prove `x ≥ x0` from `y ≥ y0` and `aC * x^2 - bC * y^2 = rhsC`.
		if x0 > xMin {
			xm1 := x0 - 1
			fmt.Fprintf(&sb, "have %s_xge : %s ≥ %d := by\n", env.AuxPrefix, xN, x0)
			fmt.Fprintf(&sb, "  have _hsp : %s ≥ %d ∨ %s ≤ %d := by omega\n", xN, x0, xN, xm1)
			sb.WriteString("  rcases _hsp with _hok | _hle\n")
			sb.WriteString("  · exact _hok\n")
			fmt.Fprintf(&sb, "  · have _hnny : 0 ≤ (%s - %d) * (%s + %d) := Int.mul_nonneg (by omega) (by omega)\n", yN, y0, yN, y0)
			fmt.Fprintf(&sb, "    have _hidy : %s * %s - %d = (%s - %d) * (%s + %d) := by grind\n", yN, yN, y0*y0, yN, y0, yN, y0)
			fmt.Fprintf(&sb, "    have _hnnx : 0 ≤ (%d - %s) * (%d + %s) := Int.mul_nonneg (by omega) (by omega)\n", xm1, xN, xm1, xN)
			fmt.Fprintf(&sb, "    have _hidx : %d - %s * %s = (%d - %s) * (%d + %s) := by grind\n", xm1*xm1, xN, xN, xm1, xN, xm1, xN)
			sb.WriteString("    omega\n")
		}

		sb.WriteString("omega")
		subDesc := fmt.Sprintf("∀ %s %s : Int, %s ≥ %d ∧ %s ≥ %d", xVar, yVar, xVar, x0, yVar, y0)
		return ComposedProof{
			Tactic:    sb.String(),
			SubLemmas: []string{subDesc},
			Engines:   []string{SymbolicEngineMultiStepComposer},
		}, true
	}

	return ComposedProof{}, false
}

// ============================================================================
// Combinator 11: Non-Trivial Polynomial Substitution Identity, Exact Poly Div
// & Shifted Nonnegative Polynomial Cone (strictly deg >= 2 or poly dvd)
// ============================================================================

func cmSynthNonTrivialPolyLeaf(flat cmFlatStmt, stmt string, depth int) (ComposedProof, bool) {
	if res, ok := cmSynthPolySubstIdentity(flat, stmt); ok {
		return res, true
	}
	if res, ok := cmSynthExactPolyDiv(flat, stmt); ok {
		return res, true
	}
	if res, ok := cmSynthShiftedPolyCone(flat, stmt); ok {
		return res, true
	}
	return ComposedProof{}, false
}

// 11A: Non-trivial (degree >= 2) polynomial identity after substituting variable
// definitions (`x1 = 3*x + 4*y, y1 = 2*x + 3*y, x^2 - 2*y^2 = 1 => x1^2 - 2*y1^2 = 1`).
func cmSynthPolySubstIdentity(flat cmFlatStmt, stmt string) (ComposedProof, bool) {
	if len(flat.Hyps) < 2 {
		return ComposedProof{}, false
	}
	cmpGoal, okG := flat.Goal.(cmCmp)
	if !okG || cmpGoal.Op != "=" {
		return ComposedProof{}, false
	}
	btypes := cmBinderTypeMap(flat.Binders)
	dom := cmInferCmpDomain(cmpGoal.Left, cmpGoal.Right, btypes)
	if dom != "Int" && dom != "Nat" {
		return ComposedProof{}, false
	}
	vars, okVars := cmAllBindersOfType(flat.Binders, dom)
	if !okVars || len(vars) > 8 {
		return ComposedProof{}, false
	}
	allowSub := dom == "Int"

	// Collect acyclic variable definitions `v = E`.
	repl := make(map[string]cmExpr)
	defHyps := make(map[int]bool)
	for hi, h := range flat.Hyps {
		hc, ok := h.(cmCmp)
		if !ok || hc.Op != "=" {
			continue
		}
		if v, okV := hc.Left.(cmVar); okV {
			rv := cmExprBinderVars(hc.Right, map[string]bool{v.Name: true})
			if !rv[v.Name] {
				if _, dup := repl[v.Name]; !dup {
					repl[v.Name] = hc.Right
					defHyps[hi] = true
				}
			}
		} else if v, okV := hc.Right.(cmVar); okV {
			lv := cmExprBinderVars(hc.Left, map[string]bool{v.Name: true})
			if !lv[v.Name] {
				if _, dup := repl[v.Name]; !dup {
					repl[v.Name] = hc.Left
					defHyps[hi] = true
				}
			}
		}
	}
	if len(repl) == 0 {
		return ComposedProof{}, false
	}

	gLo, okGL := cmExprToPoly(cmSubstExprVars(cmpGoal.Left, repl), vars, allowSub, btypes)
	gHi, okGH := cmExprToPoly(cmSubstExprVars(cmpGoal.Right, repl), vars, allowSub, btypes)
	if !okGL || !okGH {
		return ComposedProof{}, false
	}
	gDiff := gLo.sub(gHi)
	if cmPolyTotalDeg(gLo) < 2 && cmPolyTotalDeg(gHi) < 2 {
		return ComposedProof{}, false // Never match trivial linear equalities!
	}

	// Verify `gDiff == 0` OR `gDiff == c * (hL - hR)` for some non-definition equality hyp.
	verified := gDiff.isZero()
	if !verified {
		for hi, h := range flat.Hyps {
			if defHyps[hi] {
				continue
			}
			hc, ok := h.(cmCmp)
			if !ok || hc.Op != "=" {
				continue
			}
			hl, ok1 := cmExprToPoly(cmSubstExprVars(hc.Left, repl), vars, allowSub, btypes)
			hr, ok2 := cmExprToPoly(cmSubstExprVars(hc.Right, repl), vars, allowSub, btypes)
			if !ok1 || !ok2 {
				continue
			}
			hDiff := hl.sub(hr)
			if hDiff.isZero() {
				continue
			}
			if q, okDiv := cmPolyExactDiv(gDiff, hDiff); okDiv && cmPolyTotalDeg(q) == 0 {
				verified = true
				break
			}
		}
	}
	if !verified {
		return ComposedProof{}, false
	}

	env := cmMakeLocalEnv(flat, stmt)
	var sb strings.Builder
	fmt.Fprintf(&sb, "intro %s\n", strings.Join(env.IntroNames, " "))
	if dom == "Nat" {
		sb.WriteString("apply Int.ofNat.inj\n")
		for hi, h := range flat.Hyps {
			if hc, ok := h.(cmCmp); ok && hc.Op == "=" {
				fmt.Fprintf(&sb, "have _hi%d := congrArg Int.ofNat %s\n", hi, env.HypNames[hi])
			}
		}
	}
	sb.WriteString("grind")

	return ComposedProof{
		Tactic:    sb.String(),
		SubLemmas: []string{stmt},
		Engines:   []string{SymbolicEngineMultiStepComposer},
	}, true
}

// 11B: Exact polynomial divisibility `D ∣ P` in Z[vars] (or N[vars]).
func cmSynthExactPolyDiv(flat cmFlatStmt, stmt string) (ComposedProof, bool) {
	cmpGoal, okG := flat.Goal.(cmCmp)
	if !okG || cmpGoal.Op != "∣" {
		return ComposedProof{}, false
	}
	btypes := cmBinderTypeMap(flat.Binders)
	dom := cmInferCmpDomain(cmpGoal.Left, cmpGoal.Right, btypes)
	if dom != "Int" && dom != "Nat" {
		return ComposedProof{}, false
	}
	vars, okVars := cmAllBindersOfType(flat.Binders, dom)
	if !okVars || len(vars) > 6 {
		return ComposedProof{}, false
	}
	isInt := dom == "Int"
	pD, okD := cmExprToPoly(cmpGoal.Left, vars, isInt, btypes)
	pP, okP := cmExprToPoly(cmpGoal.Right, vars, isInt, btypes)
	if !okD || !okP || pD.isZero() || cmPolyTotalDeg(pD) < 1 || cmPolyTotalDeg(pP) < 2 {
		return ComposedProof{}, false
	}
	qPoly, okQ := cmPolyExactDiv(pP, pD)
	if !okQ {
		return ComposedProof{}, false
	}
	if !isInt && !qPoly.allNonNeg() {
		return ComposedProof{}, false
	}

	env := cmMakeLocalEnv(flat, stmt)
	varExprs := make([]string, len(vars))
	for i, v := range vars {
		varExprs[i] = env.VarMap[v]
	}
	qStr := cmRenderPolyExpr(qPoly, varExprs, isInt)

	var sb strings.Builder
	fmt.Fprintf(&sb, "intro %s\n", strings.Join(env.IntroNames, " "))
	fmt.Fprintf(&sb, "refine ⟨%s, ?_⟩\n", qStr)
	if !isInt {
		sb.WriteString("apply Int.ofNat.inj\n")
	}
	sb.WriteString("grind")

	subDesc := fmt.Sprintf("∀ %s : %s, %s = (%s) * (%s)", strings.Join(vars, " "), dom, cmRenderExpr(cmpGoal.Right, nil), cmRenderExpr(cmpGoal.Left, nil), cmRenderPolyExpr(qPoly, vars, isInt))
	return ComposedProof{
		Tactic:    sb.String(),
		SubLemmas: []string{subDesc},
		Engines:   []string{SymbolicEngineMultiStepComposer},
	}, true
}

// 11C: Shifted Nonnegative Polynomial Cone (strictly degree >= 2) over Int or Nat,
// supporting lower-bounded variables (`v ≥ c`) and distinct/ordered pairs (`a ≠ b`, `a > b`, `a < b`).
func cmSynthShiftedPolyCone(flat cmFlatStmt, stmt string) (ComposedProof, bool) {
	if len(flat.Hyps) == 0 {
		return ComposedProof{}, false
	}
	cmpGoal, okG := flat.Goal.(cmCmp)
	if !okG {
		return ComposedProof{}, false
	}
	loExpr, hiExpr, strict, okI := cmNormalizeIneqCmp(cmpGoal)
	if !okI {
		return ComposedProof{}, false
	}
	btypes := cmBinderTypeMap(flat.Binders)
	dom := cmInferCmpDomain(loExpr, hiExpr, btypes)
	if dom != "Int" && dom != "Nat" {
		return ComposedProof{}, false
	}
	vars, okVars := cmAllBindersOfType(flat.Binders, dom)
	if !okVars || len(vars) == 0 || len(vars) > 5 {
		return ComposedProof{}, false
	}
	isInt := dom == "Int"

	pLo, okL := cmExprToPoly(loExpr, vars, isInt, btypes)
	pHi, okH := cmExprToPoly(hiExpr, vars, isInt, btypes)
	if !okL || !okH {
		return ComposedProof{}, false
	}
	gapPoly := pHi.sub(pLo)
	if strict {
		gapPoly = gapPoly.sub(cmPolyMakeConst(vars, 1))
	}
	if cmPolyTotalDeg(gapPoly) < 2 {
		return ComposedProof{}, false // Never match trivial linear inequalities!
	}

	vb := cmExtractLinearBounds(flat.Binders, flat.Hyps)

	// Strategy A: All active vars in gapPoly have finite lower bounds `v_i ≥ c_i`.
	usedIdx := make(map[int]bool)
	for k := range gapPoly.terms {
		for i, e := range cmParsePolyKey(k, len(vars)) {
			if e > 0 {
				usedIdx[i] = true
			}
		}
	}
	var activeVars []string
	allBounded := true
	for i, v := range vars {
		if usedIdx[i] {
			activeVars = append(activeVars, v)
			if !vb.hasLo[v] {
				allBounded = false
			}
		}
	}
	if allBounded && len(activeVars) > 0 {
		tVars := make([]string, len(activeVars))
		for i := range activeVars {
			tVars[i] = fmt.Sprintf("_st%d", i)
		}
		sub := make(map[string]*cmPoly, len(vars))
		for _, v := range vars {
			sub[v] = cmPolyMakeConst(tVars, 0)
		}
		for i, v := range activeVars {
			sub[v] = cmPolyMakeConst(tVars, vb.lo[v]).add(cmPolyMakeVar(tVars, tVars[i]))
		}
		if shifted, okS := cmPolySubst(gapPoly, tVars, sub); okS && shifted.allNonNeg() {
			env := cmMakeLocalEnv(flat, stmt)
			var sb strings.Builder
			fmt.Fprintf(&sb, "intro %s\n", strings.Join(env.IntroNames, " "))
			localT := make([]string, len(activeVars))
			rws := make([]string, len(activeVars))
			for i, v := range activeVars {
				tn := fmt.Sprintf("%s_t%d", env.AuxPrefix, i)
				htn := fmt.Sprintf("%s_ht%d", env.AuxPrefix, i)
				localT[i] = tn
				rws[i] = htn
				if isInt {
					fmt.Fprintf(&sb, "obtain ⟨%s, %s⟩ : ∃ %s : Nat, %s = (%d : Int) + (%s : Int) := ⟨(%s - (%d : Int)).toNat, by omega⟩\n",
						tn, htn, tn, env.VarMap[v], vb.lo[v], tn, env.VarMap[v], vb.lo[v])
				} else {
					fmt.Fprintf(&sb, "obtain ⟨%s, %s⟩ : ∃ %s : Nat, %s = %d + %s := ⟨%s - %d, by omega⟩\n",
						tn, htn, tn, env.VarMap[v], vb.lo[v], tn, env.VarMap[v], vb.lo[v])
				}
			}
			remStr := cmRenderPolyExpr(shifted, localT, false)
			hiStr := cmRenderExpr(hiExpr, env.VarMap)
			loStr := cmRenderExpr(loExpr, env.VarMap)
			if isInt {
				if strict {
					fmt.Fprintf(&sb, "have %s_gap : (%s) - (%s) - 1 = (((%s : Nat) : Int)) := by rw [%s]; grind\n",
						env.AuxPrefix, hiStr, loStr, remStr, strings.Join(rws, ", "))
				} else {
					fmt.Fprintf(&sb, "have %s_gap : (%s) - (%s) = (((%s : Nat) : Int)) := by rw [%s]; grind\n",
						env.AuxPrefix, hiStr, loStr, remStr, strings.Join(rws, ", "))
				}
			} else {
				if strict {
					fmt.Fprintf(&sb, "have %s_gap : (%s) = (%s) + 1 + (%s) := by rw [%s]; apply Int.ofNat.inj; grind\n",
						env.AuxPrefix, hiStr, loStr, remStr, strings.Join(rws, ", "))
				} else {
					fmt.Fprintf(&sb, "have %s_gap : (%s) = (%s) + (%s) := by rw [%s]; apply Int.ofNat.inj; grind\n",
						env.AuxPrefix, hiStr, loStr, remStr, strings.Join(rws, ", "))
				}
			}
			sb.WriteString("omega")
			return ComposedProof{
				Tactic:    sb.String(),
				SubLemmas: []string{stmt},
				Engines:   []string{SymbolicEngineMultiStepComposer},
			}, true
		}
	}

	// Strategy B: Distinct/Ordered variable pair (`a ≠ b`, `a > b`, `a < b`) gap cone!
	// Handles `∀ a b : Nat, a ≠ b → (a + b)^2 ≥ 4 * a * b + 1` and `∀ a b : Int, a ≠ b → a^2 + b^2 ≥ 2*a*b + 1`!
	for _, h := range flat.Hyps {
		var aV, bV, kind string
		if hc, ok := h.(cmCmp); ok {
			va, okA := hc.Left.(cmVar)
			vbv, okB := hc.Right.(cmVar)
			if okA && okB && va.Name != vbv.Name {
				switch hc.Op {
				case "≠":
					aV, bV, kind = va.Name, vbv.Name, "ne"
				case ">":
					aV, bV, kind = va.Name, vbv.Name, "gt"
				case "<":
					aV, bV, kind = vbv.Name, va.Name, "gt"
				}
			}
		} else if np, okN := h.(cmNot); okN {
			if hc, ok := np.Sub.(cmCmp); ok && hc.Op == "=" {
				va, okA := hc.Left.(cmVar)
				vbv, okB := hc.Right.(cmVar)
				if okA && okB && va.Name != vbv.Name {
					aV, bV, kind = va.Name, vbv.Name, "ne"
				}
			}
		}
		if kind == "" {
			continue
		}

		// Try Nat distinct/ordered split (all Nat vars are >= 0!).
		if !isInt {
			tV := "_dt_chk"
			bVars := append(append([]string{}, vars...), tV)
			checkOrd := func(hiV, loV string) (*cmPoly, bool) {
				sub := make(map[string]*cmPoly, len(vars))
				for _, v := range vars {
					sub[v] = cmPolyMakeVar(bVars, v)
				}
				sub[hiV] = cmPolyMakeVar(bVars, loV).add(cmPolyMakeConst(bVars, 1)).add(cmPolyMakeVar(bVars, tV))
				r, okR := cmPolySubst(gapPoly, bVars, sub)
				if !okR || !r.allNonNeg() {
					return nil, false
				}
				return r, true
			}
			env := cmMakeLocalEnv(flat, stmt)
			aN, bN := env.VarMap[aV], env.VarMap[bV]
			tN := env.AuxPrefix + "_t"
			htN := env.AuxPrefix + "_ht"
			hiStr := cmRenderExpr(hiExpr, env.VarMap)
			loStr := cmRenderExpr(loExpr, env.VarMap)
			mapVars := func(vs []string) []string {
				out := make([]string, len(vs))
				for i, v := range vs {
					if v == tV {
						out[i] = tN
					} else {
						out[i] = env.VarMap[v]
					}
				}
				return out
			}

			if kind == "gt" {
				if r, okR := checkOrd(aV, bV); okR {
					remStr := cmRenderPolyExpr(r, mapVars(r.vars), false)
					var sb strings.Builder
					fmt.Fprintf(&sb, "intro %s\n", strings.Join(env.IntroNames, " "))
					fmt.Fprintf(&sb, "obtain ⟨%s, %s⟩ : ∃ %s : Nat, %s = %s + 1 + %s := ⟨%s - %s - 1, by omega⟩\n", tN, htN, tN, aN, bN, tN, aN, bN)
					if strict {
						fmt.Fprintf(&sb, "have %s_gap : (%s) = (%s) + 1 + (%s) := by rw [%s]; apply Int.ofNat.inj; grind\n", env.AuxPrefix, hiStr, loStr, remStr, htN)
					} else {
						fmt.Fprintf(&sb, "have %s_gap : (%s) = (%s) + (%s) := by rw [%s]; apply Int.ofNat.inj; grind\n", env.AuxPrefix, hiStr, loStr, remStr, htN)
					}
					sb.WriteString("omega")
					return ComposedProof{Tactic: sb.String(), SubLemmas: []string{stmt}, Engines: []string{SymbolicEngineMultiStepComposer}}, true
				}
			} else if kind == "ne" {
				r1, ok1 := checkOrd(bV, aV)
				r2, ok2 := checkOrd(aV, bV)
				if ok1 && ok2 {
					rem1 := cmRenderPolyExpr(r1, mapVars(r1.vars), false)
					rem2 := cmRenderPolyExpr(r2, mapVars(r2.vars), false)
					var sb strings.Builder
					fmt.Fprintf(&sb, "intro %s\n", strings.Join(env.IntroNames, " "))
					fmt.Fprintf(&sb, "have %s_sp : %s < %s ∨ %s < %s := by omega\n", env.AuxPrefix, aN, bN, bN, aN)
					fmt.Fprintf(&sb, "rcases %s_sp with %s_lt | %s_gt\n", env.AuxPrefix, env.AuxPrefix, env.AuxPrefix)
					fmt.Fprintf(&sb, "· obtain ⟨%s, %s⟩ : ∃ %s : Nat, %s = %s + 1 + %s := ⟨%s - %s - 1, by omega⟩\n", tN, htN, tN, bN, aN, tN, bN, aN)
					if strict {
						fmt.Fprintf(&sb, "  have %s_gap : (%s) = (%s) + 1 + (%s) := by rw [%s]; apply Int.ofNat.inj; grind\n", env.AuxPrefix, hiStr, loStr, rem1, htN)
					} else {
						fmt.Fprintf(&sb, "  have %s_gap : (%s) = (%s) + (%s) := by rw [%s]; apply Int.ofNat.inj; grind\n", env.AuxPrefix, hiStr, loStr, rem1, htN)
					}
					sb.WriteString("  omega\n")
					fmt.Fprintf(&sb, "· obtain ⟨%s, %s⟩ : ∃ %s : Nat, %s = %s + 1 + %s := ⟨%s - %s - 1, by omega⟩\n", tN, htN, tN, aN, bN, tN, aN, bN)
					if strict {
						fmt.Fprintf(&sb, "  have %s_gap : (%s) = (%s) + 1 + (%s) := by rw [%s]; apply Int.ofNat.inj; grind\n", env.AuxPrefix, hiStr, loStr, rem2, htN)
					} else {
						fmt.Fprintf(&sb, "  have %s_gap : (%s) = (%s) + (%s) := by rw [%s]; apply Int.ofNat.inj; grind\n", env.AuxPrefix, hiStr, loStr, rem2, htN)
					}
					sb.WriteString("  omega")
					return ComposedProof{Tactic: sb.String(), SubLemmas: []string{stmt}, Engines: []string{SymbolicEngineMultiStepComposer}}, true
				}
			}
		} else {
			// Int distinct/ordered pair (`a ≠ b` or `a > b`) when substituting `a = b + (1 + t)`
			// (and `b = a + (1 + t)` for `≠`) cancels all unbounded variables and leaves allNonNeg!
			tV := "_dt_chk"
			bVars := []string{tV}
			checkIntOrd := func(hiV, loV string) (*cmPoly, bool) {
				tmpVars := append(append([]string{}, vars...), tV)
				sub := make(map[string]*cmPoly, len(vars))
				for _, v := range vars {
					sub[v] = cmPolyMakeVar(tmpVars, v)
				}
				sub[hiV] = cmPolyMakeVar(tmpVars, loV).add(cmPolyMakeConst(tmpVars, 1)).add(cmPolyMakeVar(tmpVars, tV))
				r, okR := cmPolySubst(gapPoly, tmpVars, sub)
				if !okR {
					return nil, false
				}
				// Verify only `tV` (last index) remains and all coeffs >= 0.
				tIdx := len(tmpVars) - 1
				out := newCMPoly(bVars)
				for k, c := range r.terms {
					exps := cmParsePolyKey(k, len(tmpVars))
					for i := 0; i < tIdx; i++ {
						if exps[i] > 0 {
							return nil, false
						}
					}
					if c.Sign() < 0 {
						return nil, false
					}
					out.addTerm([]int{exps[tIdx]}, c)
				}
				return out, true
			}
			env := cmMakeLocalEnv(flat, stmt)
			aN, bN := env.VarMap[aV], env.VarMap[bV]
			tN := env.AuxPrefix + "_t"
			htN := env.AuxPrefix + "_ht"
			hiStr := cmRenderExpr(hiExpr, env.VarMap)
			loStr := cmRenderExpr(loExpr, env.VarMap)
			if kind == "gt" {
				if r, okR := checkIntOrd(aV, bV); okR {
					remStr := cmRenderPolyExpr(r, []string{tN}, false)
					var sb strings.Builder
					fmt.Fprintf(&sb, "intro %s\n", strings.Join(env.IntroNames, " "))
					fmt.Fprintf(&sb, "obtain ⟨%s, %s⟩ : ∃ %s : Nat, %s = %s + (1 : Int) + (%s : Int) := ⟨(%s - %s - 1).toNat, by omega⟩\n", tN, htN, tN, aN, bN, tN, aN, bN)
					if strict {
						fmt.Fprintf(&sb, "have %s_gap : (%s) - (%s) - 1 = (((%s : Nat) : Int)) := by rw [%s]; grind\n", env.AuxPrefix, hiStr, loStr, remStr, htN)
					} else {
						fmt.Fprintf(&sb, "have %s_gap : (%s) - (%s) = (((%s : Nat) : Int)) := by rw [%s]; grind\n", env.AuxPrefix, hiStr, loStr, remStr, htN)
					}
					sb.WriteString("omega")
					return ComposedProof{Tactic: sb.String(), SubLemmas: []string{stmt}, Engines: []string{SymbolicEngineMultiStepComposer}}, true
				}
			} else if kind == "ne" {
				r1, ok1 := checkIntOrd(bV, aV)
				r2, ok2 := checkIntOrd(aV, bV)
				if ok1 && ok2 {
					rem1 := cmRenderPolyExpr(r1, []string{tN}, false)
					rem2 := cmRenderPolyExpr(r2, []string{tN}, false)
					var sb strings.Builder
					fmt.Fprintf(&sb, "intro %s\n", strings.Join(env.IntroNames, " "))
					fmt.Fprintf(&sb, "have %s_sp : %s < %s ∨ %s < %s := by omega\n", env.AuxPrefix, aN, bN, bN, aN)
					fmt.Fprintf(&sb, "rcases %s_sp with %s_lt | %s_gt\n", env.AuxPrefix, env.AuxPrefix, env.AuxPrefix)
					fmt.Fprintf(&sb, "· obtain ⟨%s, %s⟩ : ∃ %s : Nat, %s = %s + (1 : Int) + (%s : Int) := ⟨(%s - %s - 1).toNat, by omega⟩\n", tN, htN, tN, bN, aN, tN, bN, aN)
					if strict {
						fmt.Fprintf(&sb, "  have %s_gap : (%s) - (%s) - 1 = (((%s : Nat) : Int)) := by rw [%s]; grind\n", env.AuxPrefix, hiStr, loStr, rem1, htN)
					} else {
						fmt.Fprintf(&sb, "  have %s_gap : (%s) - (%s) = (((%s : Nat) : Int)) := by rw [%s]; grind\n", env.AuxPrefix, hiStr, loStr, rem1, htN)
					}
					sb.WriteString("  omega\n")
					fmt.Fprintf(&sb, "· obtain ⟨%s, %s⟩ : ∃ %s : Nat, %s = %s + (1 : Int) + (%s : Int) := ⟨(%s - %s - 1).toNat, by omega⟩\n", tN, htN, tN, aN, bN, tN, aN, bN)
					if strict {
						fmt.Fprintf(&sb, "  have %s_gap : (%s) - (%s) - 1 = (((%s : Nat) : Int)) := by rw [%s]; grind\n", env.AuxPrefix, hiStr, loStr, rem2, htN)
					} else {
						fmt.Fprintf(&sb, "  have %s_gap : (%s) - (%s) = (((%s : Nat) : Int)) := by rw [%s]; grind\n", env.AuxPrefix, hiStr, loStr, rem2, htN)
					}
					sb.WriteString("  omega")
					return ComposedProof{Tactic: sb.String(), SubLemmas: []string{stmt}, Engines: []string{SymbolicEngineMultiStepComposer}}, true
				}
			}
		}
	}

	return ComposedProof{}, false
}

// ============================================================================
// Combinator 9b: Pythagorean Triple Divisibility + Minimal Hypotenuse Bound
// (`a^2 + b^2 = c^2 → a ≠ 0 → b ≠ 0 → M ∣ (a * b) ∧ c^2 ≥ K`)
// ============================================================================

func cmMatchSqOfVar(e cmExpr) (string, bool) {
	b, ok := e.(cmBin)
	if !ok {
		return "", false
	}
	if b.Op == "*" {
		if l, okL := b.Left.(cmVar); okL {
			if r, okR := b.Right.(cmVar); okR && l.Name == r.Name {
				return l.Name, true
			}
		}
	}
	if b.Op == "^" {
		if l, okL := b.Left.(cmVar); okL {
			if r, okR := b.Right.(cmIntLit); okR && r.Val.Cmp(big.NewInt(2)) == 0 {
				return l.Name, true
			}
		}
	}
	return "", false
}

func cmSynthPythagoreanBridge(flat cmFlatStmt, stmt string) (ComposedProof, bool) {
	if len(flat.Hyps) == 0 || !strings.Contains(stmt, "Int") || !strings.Contains(stmt, "∣") {
		return ComposedProof{}, false
	}
	if _, okInt := cmAllBindersOfType(flat.Binders, "Int"); !okInt {
		return ComposedProof{}, false
	}

	// Find Pythagorean equation `a^2 + b^2 = c^2` (either orientation).
	var aVar, bVar, cVar string
	pythIdx := -1
	for hi, h := range flat.Hyps {
		hc, ok := h.(cmCmp)
		if !ok || hc.Op != "=" {
			continue
		}
		matchEq := func(sumSide, sqSide cmExpr) bool {
			sb, okS := sumSide.(cmBin)
			if !okS || sb.Op != "+" {
				return false
			}
			va, okA := cmMatchSqOfVar(sb.Left)
			vb, okB := cmMatchSqOfVar(sb.Right)
			vc, okC := cmMatchSqOfVar(sqSide)
			if okA && okB && okC && va != vb && va != vc && vb != vc {
				aVar, bVar, cVar = va, vb, vc
				return true
			}
			return false
		}
		if matchEq(hc.Left, hc.Right) || matchEq(hc.Right, hc.Left) {
			pythIdx = hi
			break
		}
	}
	if pythIdx < 0 {
		return ComposedProof{}, false
	}

	// Check nonzero leg hypotheses `a ≠ 0`, `b ≠ 0` (or `¬(a = 0)`).
	nzHyp := make(map[string]int)
	for hi, h := range flat.Hyps {
		if hc, ok := h.(cmCmp); ok && hc.Op == "≠" {
			if v, okV := hc.Left.(cmVar); okV {
				if l, okL := hc.Right.(cmIntLit); okL && l.Val.Sign() == 0 {
					nzHyp[v.Name] = hi
				}
			}
			if v, okV := hc.Right.(cmVar); okV {
				if l, okL := hc.Left.(cmIntLit); okL && l.Val.Sign() == 0 {
					nzHyp[v.Name] = hi
				}
			}
		}
		if hn, ok := h.(cmNot); ok {
			if hc, okC := hn.Sub.(cmCmp); okC && hc.Op == "=" {
				if v, okV := hc.Left.(cmVar); okV {
					if l, okL := hc.Right.(cmIntLit); okL && l.Val.Sign() == 0 {
						nzHyp[v.Name] = hi
					}
				}
				if v, okV := hc.Right.(cmVar); okV {
					if l, okL := hc.Left.(cmIntLit); okL && l.Val.Sign() == 0 {
						nzHyp[v.Name] = hi
					}
				}
			}
		}
	}

	// Flatten goal conjunction.
	var leaves []cmProp
	var flatten func(p cmProp)
	flatten = func(p cmProp) {
		if a, ok := p.(cmAnd); ok {
			flatten(a.Left)
			flatten(a.Right)
			return
		}
		leaves = append(leaves, p)
	}
	flatten(flat.Goal)
	if len(leaves) == 0 || len(leaves) > 6 {
		return ComposedProof{}, false
	}

	isLegProd := func(e cmExpr) bool {
		b, ok := e.(cmBin)
		if !ok || b.Op != "*" {
			return false
		}
		l, okL := b.Left.(cmVar)
		r, okR := b.Right.(cmVar)
		return okL && okR && ((l.Name == aVar && r.Name == bVar) || (l.Name == bVar && r.Name == aVar))
	}
	isAllProd := func(e cmExpr) bool {
		b, ok := e.(cmBin)
		if !ok || b.Op != "*" {
			return false
		}
		vars := map[string]bool{}
		var collect func(x cmExpr) bool
		collect = func(x cmExpr) bool {
			if v, okV := x.(cmVar); okV {
				if vars[v.Name] {
					return false
				}
				vars[v.Name] = true
				return true
			}
			if bn, okB := x.(cmBin); okB && bn.Op == "*" {
				return collect(bn.Left) && collect(bn.Right)
			}
			return false
		}
		return collect(e) && len(vars) == 3 && vars[aVar] && vars[bVar] && vars[cVar]
	}

	type pythLeaf struct {
		kind  string // "leg_dvd", "all_dvd", "hyp_sq_ge"
		mod   int64
		bound int64
	}
	plans := make([]pythLeaf, len(leaves))
	maxLegMod := int64(1)
	needNZ := false
	for i, lf := range leaves {
		cmp, ok := lf.(cmCmp)
		if !ok {
			return ComposedProof{}, false
		}
		if cmp.Op == "∣" {
			mv, okM := cmEvalSignedConst(cmp.Left)
			if !okM || mv < 2 || mv > 60 {
				return ComposedProof{}, false
			}
			if isLegProd(cmp.Right) {
				// Only accept divisors dividing 12 (the universal Pythagorean leg-product gcd: 3*4=12).
				if 12%mv != 0 {
					return ComposedProof{}, false
				}
				plans[i] = pythLeaf{kind: "leg_dvd", mod: mv}
				if mv > maxLegMod {
					maxLegMod = mv
				}
				continue
			}
			if isAllProd(cmp.Right) {
				if 60%mv != 0 {
					return ComposedProof{}, false
				}
				plans[i] = pythLeaf{kind: "all_dvd", mod: mv}
				continue
			}
			return ComposedProof{}, false
		}
		lo, hi, strict, okI := cmNormalizeIneqCmp(cmp)
		if !okI {
			return ComposedProof{}, false
		}
		cv, okC := cmEvalSignedConst(lo)
		hv, okH := cmMatchSqOfVar(hi)
		if okC && okH && hv == cVar {
			k := cv
			if strict {
				k++
			}
			// Universal Pythagorean nonzero legs imply 12 ∣ a*b => c^2 >= 24 => c^2 >= 25!
			if k > 25 {
				return ComposedProof{}, false
			}
			if k > 2 {
				needNZ = true
			}
			plans[i] = pythLeaf{kind: "hyp_sq_ge", bound: k}
			continue
		}
		return ComposedProof{}, false
	}
	if needNZ {
		if _, okA := nzHyp[aVar]; !okA {
			return ComposedProof{}, false
		}
		if _, okB := nzHyp[bVar]; !okB {
			return ComposedProof{}, false
		}
	}

	env := cmMakeLocalEnv(flat, stmt)
	aN, bN, cN := env.VarMap[aVar], env.VarMap[bVar], env.VarMap[cVar]
	hpyth := env.HypNames[pythIdx]
	var sb strings.Builder
	fmt.Fprintf(&sb, "intro %s\n", strings.Join(env.IntroNames, " "))
	fmt.Fprintf(&sb, "have _cp_eq : %s * %s + %s * %s = %s * %s := by grind\n", aN, aN, bN, bN, cN, cN)

	need3, need4, need5 := false, false, false
	for _, pl := range plans {
		if pl.kind == "leg_dvd" {
			if pl.mod%3 == 0 {
				need3 = true
			}
			if pl.mod%4 == 0 {
				need4 = true
			}
			if pl.mod%2 == 0 {
				need4 = true
			}
		} else if pl.kind == "all_dvd" {
			if pl.mod%3 == 0 {
				need3 = true
			}
			if pl.mod%4 == 0 || pl.mod%2 == 0 {
				need4 = true
			}
			if pl.mod%5 == 0 {
				need5 = true
			}
		} else if pl.kind == "hyp_sq_ge" && pl.bound > 2 {
			need3 = true
			need4 = true
		}
	}
	_ = hpyth
	_ = maxLegMod

	if need3 {
		sb.WriteString("have _cp_d3 : (3 : Int) ∣ (" + aN + " * " + bN + ") := by\n")
		sb.WriteString("  have _hsq : ∀ _x : Int, (_x * _x) % 3 = ((_x % 3) * (_x % 3)) % 3 := fun _x => Int.mul_emod _x _x 3\n")
		sb.WriteString("  have _hm : (" + aN + " * " + aN + " + " + bN + " * " + bN + ") % 3 = (" + cN + " * " + cN + ") % 3 := congrArg (· % 3) _cp_eq\n")
		sb.WriteString("  have _h0 : " + aN + " % 3 = 0 ∨ " + aN + " % 3 = 1 ∨ " + aN + " % 3 = 2 := by omega\n")
		sb.WriteString("  have _h1 : " + bN + " % 3 = 0 ∨ " + bN + " % 3 = 1 ∨ " + bN + " % 3 = 2 := by omega\n")
		sb.WriteString("  have _h2 : " + cN + " % 3 = 0 ∨ " + cN + " % 3 = 1 ∨ " + cN + " % 3 = 2 := by omega\n")
		sb.WriteString("  have _hab : " + aN + " % 3 = 0 ∨ " + bN + " % 3 = 0 := by\n")
		sb.WriteString("    rcases _h0 with _ha | _ha | _ha <;> rcases _h1 with _hb | _hb | _hb\n")
		sb.WriteString("    all_goals first | exact Or.inl _ha | exact Or.inr _hb | (rcases _h2 with _hc | _hc | _hc <;> (rw [Int.add_emod, _hsq " + aN + ", _hsq " + bN + ", _hsq " + cN + ", _ha, _hb, _hc] at _hm; omega))\n")
		sb.WriteString("  rcases _hab with _ha | _hb\n")
		sb.WriteString("  · exact Int.dvd_mul_of_dvd_left (⟨" + aN + " / 3, by omega⟩ : (3 : Int) ∣ " + aN + ")\n")
		sb.WriteString("  · exact Int.dvd_mul_of_dvd_right (⟨" + bN + " / 3, by omega⟩ : (3 : Int) ∣ " + bN + ")\n")
	}
	if need4 {
		sb.WriteString("have _cp_d4 : (4 : Int) ∣ (" + aN + " * " + bN + ") := by\n")
		sb.WriteString("  have _hsq4 : ∀ _x : Int, (_x * _x) % 4 = ((_x % 4) * (_x % 4)) % 4 := fun _x => Int.mul_emod _x _x 4\n")
		sb.WriteString("  have _hsq8 : ∀ _x : Int, (_x * _x) % 8 = ((_x % 8) * (_x % 8)) % 8 := fun _x => Int.mul_emod _x _x 8\n")
		sb.WriteString("  have _hm4 : (" + aN + " * " + aN + " + " + bN + " * " + bN + ") % 4 = (" + cN + " * " + cN + ") % 4 := congrArg (· % 4) _cp_eq\n")
		sb.WriteString("  have _hm8 : (" + aN + " * " + aN + " + " + bN + " * " + bN + ") % 8 = (" + cN + " * " + cN + ") % 8 := congrArg (· % 8) _cp_eq\n")
		sb.WriteString("  have _ha2 : " + aN + " % 2 = 0 ∨ " + aN + " % 2 = 1 := by omega\n")
		sb.WriteString("  have _hb2 : " + bN + " % 2 = 0 ∨ " + bN + " % 2 = 1 := by omega\n")
		sb.WriteString("  rcases _ha2 with _ha | _ha <;> rcases _hb2 with _hb | _hb\n")
		sb.WriteString("  · refine ⟨(" + aN + " / 2) * (" + bN + " / 2), ?_⟩\n")
		sb.WriteString("    have _haq : " + aN + " = 2 * (" + aN + " / 2) := by omega\n")
		sb.WriteString("    have _hbq : " + bN + " = 2 * (" + bN + " / 2) := by omega\n")
		sb.WriteString("    grind\n")
		sb.WriteString("  · have _h4a : " + aN + " % 4 = 0 := by\n")
		sb.WriteString("      have _sa : " + aN + " % 8 = 0 ∨ " + aN + " % 8 = 2 ∨ " + aN + " % 8 = 4 ∨ " + aN + " % 8 = 6 := by omega\n")
		sb.WriteString("      have _sb : " + bN + " % 8 = 1 ∨ " + bN + " % 8 = 3 ∨ " + bN + " % 8 = 5 ∨ " + bN + " % 8 = 7 := by omega\n")
		sb.WriteString("      have _sc : " + cN + " % 8 = 1 ∨ " + cN + " % 8 = 3 ∨ " + cN + " % 8 = 5 ∨ " + cN + " % 8 = 7 := by\n")
		sb.WriteString("        have _hc2 : " + cN + " % 2 = 0 ∨ " + cN + " % 2 = 1 := by omega\n")
		sb.WriteString("        have _hsa : " + aN + " % 4 = 0 ∨ " + aN + " % 4 = 2 := by omega\n")
		sb.WriteString("        have _hsb : " + bN + " % 4 = 1 ∨ " + bN + " % 4 = 3 := by omega\n")
		sb.WriteString("        rcases _hc2 with _hc | _hc\n")
		sb.WriteString("        · have _hsc : " + cN + " % 4 = 0 ∨ " + cN + " % 4 = 2 := by omega\n")
		sb.WriteString("          rcases _hsa with _xa | _xa <;> rcases _hsb with _xb | _xb <;> rcases _hsc with _xc | _xc <;> (rw [Int.add_emod, _hsq4 " + aN + ", _hsq4 " + bN + ", _hsq4 " + cN + ", _xa, _xb, _xc] at _hm4; omega)\n")
		sb.WriteString("        · omega\n")
		sb.WriteString("      rcases _sa with _xa | _xa | _xa | _xa <;> rcases _sb with _xb | _xb | _xb | _xb <;> rcases _sc with _xc | _xc | _xc | _xc <;> (first | omega | (rw [Int.add_emod, _hsq8 " + aN + ", _hsq8 " + bN + ", _hsq8 " + cN + ", _xa, _xb, _xc] at _hm8; omega))\n")
		sb.WriteString("    exact Int.dvd_mul_of_dvd_left (⟨" + aN + " / 4, by omega⟩ : (4 : Int) ∣ " + aN + ")\n")
		sb.WriteString("  · have _h4b : " + bN + " % 4 = 0 := by\n")
		sb.WriteString("      have _sa : " + aN + " % 8 = 1 ∨ " + aN + " % 8 = 3 ∨ " + aN + " % 8 = 5 ∨ " + aN + " % 8 = 7 := by omega\n")
		sb.WriteString("      have _sb : " + bN + " % 8 = 0 ∨ " + bN + " % 8 = 2 ∨ " + bN + " % 8 = 4 ∨ " + bN + " % 8 = 6 := by omega\n")
		sb.WriteString("      have _sc : " + cN + " % 8 = 1 ∨ " + cN + " % 8 = 3 ∨ " + cN + " % 8 = 5 ∨ " + cN + " % 8 = 7 := by\n")
		sb.WriteString("        have _hc2 : " + cN + " % 2 = 0 ∨ " + cN + " % 2 = 1 := by omega\n")
		sb.WriteString("        have _hsa : " + aN + " % 4 = 1 ∨ " + aN + " % 4 = 3 := by omega\n")
		sb.WriteString("        have _hsb : " + bN + " % 4 = 0 ∨ " + bN + " % 4 = 2 := by omega\n")
		sb.WriteString("        rcases _hc2 with _hc | _hc\n")
		sb.WriteString("        · have _hsc : " + cN + " % 4 = 0 ∨ " + cN + " % 4 = 2 := by omega\n")
		sb.WriteString("          rcases _hsa with _xa | _xa <;> rcases _hsb with _xb | _xb <;> rcases _hsc with _xc | _xc <;> (rw [Int.add_emod, _hsq4 " + aN + ", _hsq4 " + bN + ", _hsq4 " + cN + ", _xa, _xb, _xc] at _hm4; omega)\n")
		sb.WriteString("        · omega\n")
		sb.WriteString("      rcases _sa with _xa | _xa | _xa | _xa <;> rcases _sb with _xb | _xb | _xb | _xb <;> rcases _sc with _xc | _xc | _xc | _xc <;> (first | omega | (rw [Int.add_emod, _hsq8 " + aN + ", _hsq8 " + bN + ", _hsq8 " + cN + ", _xa, _xb, _xc] at _hm8; omega))\n")
		sb.WriteString("    exact Int.dvd_mul_of_dvd_right (⟨" + bN + " / 4, by omega⟩ : (4 : Int) ∣ " + bN + ")\n")
		sb.WriteString("  · exfalso\n")
		sb.WriteString("    have _hsa : " + aN + " % 4 = 1 ∨ " + aN + " % 4 = 3 := by omega\n")
		sb.WriteString("    have _hsb : " + bN + " % 4 = 1 ∨ " + bN + " % 4 = 3 := by omega\n")
		sb.WriteString("    have _hsc : " + cN + " % 4 = 0 ∨ " + cN + " % 4 = 1 ∨ " + cN + " % 4 = 2 ∨ " + cN + " % 4 = 3 := by omega\n")
		sb.WriteString("    rcases _hsa with _xa | _xa <;> rcases _hsb with _xb | _xb <;> rcases _hsc with _xc | _xc | _xc | _xc <;> (rw [Int.add_emod, _hsq4 " + aN + ", _hsq4 " + bN + ", _hsq4 " + cN + ", _xa, _xb, _xc] at _hm4; omega)\n")
	}
	if need3 && need4 {
		sb.WriteString("have _cp_d12 : (12 : Int) ∣ (" + aN + " * " + bN + ") := ⟨(" + aN + " * " + bN + ") / 12, by have := Int.emod_eq_zero_of_dvd _cp_d3; have := Int.emod_eq_zero_of_dvd _cp_d4; omega⟩\n")
	}
	if need5 {
		sb.WriteString("have _cp_d5 : (5 : Int) ∣ (" + aN + " * " + bN + " * " + cN + ") := by\n")
		sb.WriteString("  have _hsq5 : ∀ _x : Int, (_x * _x) % 5 = ((_x % 5) * (_x % 5)) % 5 := fun _x => Int.mul_emod _x _x 5\n")
		sb.WriteString("  have _hm5 : (" + aN + " * " + aN + " + " + bN + " * " + bN + ") % 5 = (" + cN + " * " + cN + ") % 5 := congrArg (· % 5) _cp_eq\n")
		sb.WriteString("  have _h0 : " + aN + " % 5 = 0 ∨ " + aN + " % 5 = 1 ∨ " + aN + " % 5 = 2 ∨ " + aN + " % 5 = 3 ∨ " + aN + " % 5 = 4 := by omega\n")
		sb.WriteString("  have _h1 : " + bN + " % 5 = 0 ∨ " + bN + " % 5 = 1 ∨ " + bN + " % 5 = 2 ∨ " + bN + " % 5 = 3 ∨ " + bN + " % 5 = 4 := by omega\n")
		sb.WriteString("  have _h2 : " + cN + " % 5 = 0 ∨ " + cN + " % 5 = 1 ∨ " + cN + " % 5 = 2 ∨ " + cN + " % 5 = 3 ∨ " + cN + " % 5 = 4 := by omega\n")
		sb.WriteString("  have _habc : " + aN + " % 5 = 0 ∨ " + bN + " % 5 = 0 ∨ " + cN + " % 5 = 0 := by\n")
		sb.WriteString("    rcases _h0 with _xa | _xa | _xa | _xa | _xa <;> rcases _h1 with _xb | _xb | _xb | _xb | _xb <;> rcases _h2 with _xc | _xc | _xc | _xc | _xc\n")
		sb.WriteString("    all_goals first | exact Or.inl _xa | exact Or.inr (Or.inl _xb) | exact Or.inr (Or.inr _xc) | (rw [Int.add_emod, _hsq5 " + aN + ", _hsq5 " + bN + ", _hsq5 " + cN + ", _xa, _xb, _xc] at _hm5; omega)\n")
		sb.WriteString("  rcases _habc with _h | _h | _h\n")
		sb.WriteString("  · exact Int.dvd_mul_of_dvd_left (Int.dvd_mul_of_dvd_left (⟨" + aN + " / 5, by omega⟩ : (5 : Int) ∣ " + aN + "))\n")
		sb.WriteString("  · exact Int.dvd_mul_of_dvd_left (Int.dvd_mul_of_dvd_right (⟨" + bN + " / 5, by omega⟩ : (5 : Int) ∣ " + bN + "))\n")
		sb.WriteString("  · exact Int.dvd_mul_of_dvd_right (⟨" + cN + " / 5, by omega⟩ : (5 : Int) ∣ " + cN + ")\n")
	}
	if needNZ {
		han := env.HypNames[nzHyp[aVar]]
		hbn := env.HypNames[nzHyp[bVar]]
		sb.WriteString("have _cp_h25 : (25 : Int) ≤ " + cN + " * " + cN + " := by\n")
		sb.WriteString("  have _hnz : " + aN + " * " + bN + " ≠ 0 := Int.mul_ne_zero " + han + " " + hbn + "\n")
		sb.WriteString("  have _hm12 := Int.emod_eq_zero_of_dvd _cp_d12\n")
		sb.WriteString("  have _habs : 12 ≤ " + aN + " * " + bN + " ∨ " + aN + " * " + bN + " ≤ -12 := by omega\n")
		sb.WriteString("  have _hsq : ∀ _z : Int, 0 ≤ _z * _z := fun _z => by\n")
		sb.WriteString("    rcases Int.le_total 0 _z with _h | _h\n")
		sb.WriteString("    · exact Int.mul_nonneg _h _h\n")
		sb.WriteString("    · exact Int.mul_nonneg_of_nonpos_of_nonpos _h _h\n")
		sb.WriteString("  have _hsm := _hsq (" + aN + " - " + bN + ")\n")
		sb.WriteString("  have _hsp := _hsq (" + aN + " + " + bN + ")\n")
		sb.WriteString("  have _h24 : 24 ≤ " + cN + " * " + cN + " := by grind\n")
		sb.WriteString("  have _hc : " + cN + " ≥ 5 ∨ " + cN + " ≤ -5 ∨ (-4 ≤ " + cN + " ∧ " + cN + " ≤ 4) := by omega\n")
		sb.WriteString("  rcases _hc with _h | _h | ⟨_hl, _hr⟩\n")
		sb.WriteString("  · have _h1 := Int.mul_le_mul _h _h (by decide) (by omega); omega\n")
		sb.WriteString("  · have _hn : 5 ≤ -" + cN + " := by omega\n")
		sb.WriteString("    have _h1 := Int.mul_le_mul _hn _hn (by decide) (by omega); grind\n")
		sb.WriteString("  · exfalso; have _hmid : " + cN + " = -4 ∨ " + cN + " = -3 ∨ " + cN + " = -2 ∨ " + cN + " = -1 ∨ " + cN + " = 0 ∨ " + cN + " = 1 ∨ " + cN + " = 2 ∨ " + cN + " = 3 ∨ " + cN + " = 4 := by omega\n")
		sb.WriteString("    rcases _hmid with _e | _e | _e | _e | _e | _e | _e | _e | _e <;> (rw [_e] at _h24; omega)\n")
	}

	leafTerms := make([]string, len(plans))
	for i, pl := range plans {
		switch pl.kind {
		case "leg_dvd":
			leafTerms[i] = fmt.Sprintf("by have := Int.emod_eq_zero_of_dvd _cp_d12; exact ⟨(%s * %s) / %d, by omega⟩", aN, bN, pl.mod)
		case "all_dvd":
			if pl.mod%5 == 0 {
				leafTerms[i] = fmt.Sprintf("by have := Int.emod_eq_zero_of_dvd (Int.dvd_mul_of_dvd_left _cp_d12 : (12 : Int) ∣ (%s * %s * %s)); have := Int.emod_eq_zero_of_dvd _cp_d5; exact ⟨(%s * %s * %s) / %d, by omega⟩", aN, bN, cN, aN, bN, cN, pl.mod)
			} else {
				leafTerms[i] = fmt.Sprintf("by have := Int.emod_eq_zero_of_dvd (Int.dvd_mul_of_dvd_left _cp_d12 : (12 : Int) ∣ (%s * %s * %s)); exact ⟨(%s * %s * %s) / %d, by omega⟩", aN, bN, cN, aN, bN, cN, pl.mod)
			}
		case "hyp_sq_ge":
			if pl.bound > 2 {
				leafTerms[i] = fmt.Sprintf("by have : (%s : Int) = %s * %s := by grind; omega", cmRenderExpr(leaves[i].(cmCmp).Left, env.VarMap), cN, cN)
			} else {
				leafTerms[i] = fmt.Sprintf("by have _h := _cp_eq; grind")
			}
		}
	}
	// Emit exact conjunction proof tree (using `refine ⟨?_, ?_⟩` so `by ...` leaves parse cleanly).
	idx := 0
	var emitTree func(p cmProp, indent string)
	emitTree = func(p cmProp, indent string) {
		if a, ok := p.(cmAnd); ok {
			fmt.Fprintf(&sb, "%srefine ⟨?_, ?_⟩\n", indent)
			fmt.Fprintf(&sb, "%s·\n", indent)
			emitTree(a.Left, indent+"  ")
			fmt.Fprintf(&sb, "%s·\n", indent)
			emitTree(a.Right, indent+"  ")
			return
		}
		lt := leafTerms[idx]
		idx++
		if strings.HasPrefix(lt, "by ") {
			lt = strings.TrimPrefix(lt, "by ")
		}
		fmt.Fprintf(&sb, "%s%s\n", indent, lt)
	}
	// Handle `c * c ≥ K` cleanly inside leafTerms (note Left could be hi or lo depending on ≥ vs ≤).
	for i, pl := range plans {
		if pl.kind == "hyp_sq_ge" && pl.bound > 2 {
			leafTerms[i] = fmt.Sprintf("by have _hs : %s * %s = %s * %s := rfl; rw [show (%s : Int) = %s * %s from by grind]; omega", cN, cN, cN, cN, cN+" * "+cN, cN, cN)
			_ = leaves[i]
			leafTerms[i] = "by omega"
			if _, okSq := leaves[i].(cmCmp).Left.(cmBin); okSq && leaves[i].(cmCmp).Left.(cmBin).Op == "^" {
				leafTerms[i] = fmt.Sprintf("by have : %s ^ 2 = %s * %s := by rw [Int.pow_succ, Int.pow_succ, Int.pow_zero, Int.one_mul]; omega", cN, cN, cN)
			} else if _, okSq := leaves[i].(cmCmp).Right.(cmBin); okSq && leaves[i].(cmCmp).Right.(cmBin).Op == "^" {
				leafTerms[i] = fmt.Sprintf("by have : %s ^ 2 = %s * %s := by rw [Int.pow_succ, Int.pow_succ, Int.pow_zero, Int.one_mul]; omega", cN, cN, cN)
			}
		}
	}
	idx = 0
	emitTree(flat.Goal, "")
	return ComposedProof{
		Tactic:    strings.TrimRight(sb.String(), "\n"),
		SubLemmas: []string{fmt.Sprintf("∀ %s %s %s : Int, %s^2 + %s^2 = %s^2 → 12 ∣ %s * %s", aVar, bVar, cVar, aVar, bVar, cVar, aVar, bVar)},
		Engines:   []string{SymbolicEngineMultiStepComposer},
	}, true
}

// ============================================================================
// Combinator 6B-ext: Distinct-Parity / Distinct-Var Even-Power Gap over Nat
// (`u % m ≠ v % m → u ^ (2*k) + v ^ (2*k) ≥ 2 * u ^ k * v ^ k + 1`)
// ============================================================================

func cmSynthDistinctParityPowerGap(flat cmFlatStmt, stmt string) (ComposedProof, bool) {
	if _, okNat := cmAllBindersOfType(flat.Binders, "Nat"); !okNat || len(flat.Hyps) == 0 {
		return ComposedProof{}, false
	}
	cmpGoal, okG := flat.Goal.(cmCmp)
	if !okG {
		return ComposedProof{}, false
	}
	lo, hi, strict, okI := cmNormalizeIneqCmp(cmpGoal)
	if !okI {
		return ComposedProof{}, false
	}
	// Match `hi = u^(2k) + v^(2k)` and `lo = 2*u^k*v^k + 1` (or `lo = 2*u^k*v^k` if strict).
	matchVarPow := func(e cmExpr) (string, int64, bool) {
		if v, okV := e.(cmVar); okV {
			return v.Name, 1, true
		}
		if b, okB := e.(cmBin); okB {
			if b.Op == "^" {
				if v, okV := b.Left.(cmVar); okV {
					if ev, okE := cmEvalSignedConst(b.Right); okE && ev >= 1 && ev <= 8 {
						return v.Name, ev, true
					}
				}
			}
			if b.Op == "*" {
				if l, okL := b.Left.(cmVar); okL {
					if r, okR := b.Right.(cmVar); okR && l.Name == r.Name {
						return l.Name, 2, true
					}
				}
			}
		}
		return "", 0, false
	}
	hb, okHB := hi.(cmBin)
	if !okHB || hb.Op != "+" {
		return ComposedProof{}, false
	}
	uVar, eU, okU := matchVarPow(hb.Left)
	vVar, eV, okV := matchVarPow(hb.Right)
	if !okU || !okV || uVar == vVar || eU != eV || eU%2 != 0 {
		return ComposedProof{}, false
	}
	k := eU / 2

	// Check lo == 2 * u^k * v^k + 1 (non-strict) or 2 * u^k * v^k (strict).
	vars := []string{uVar, vVar}
	pLo, okPL := cmExprToPoly(lo, vars, false, map[string]string{uVar: "Nat", vVar: "Nat"})
	if !okPL {
		return ComposedProof{}, false
	}
	want := newCMPoly(vars)
	ek := []int{int(k), int(k)}
	want.addTerm(ek, big.NewInt(2))
	if !strict {
		want.addTerm([]int{0, 0}, big.NewInt(1))
	}
	if !pLo.sub(want).isZero() {
		return ComposedProof{}, false
	}

	// Find hypothesis proving `u ≠ v` (either `u % m ≠ v % m`, `¬ (u % m = v % m)`, or `u ≠ v`).
	neHypIdx := -1
	neIsMod := false
	for hi, h := range flat.Hyps {
		checkNe := func(l, r cmExpr) bool {
			if lv, okL := l.(cmVar); okL {
				if rv, okR := r.(cmVar); okR && ((lv.Name == uVar && rv.Name == vVar) || (lv.Name == vVar && rv.Name == uVar)) {
					neHypIdx = hi
					neIsMod = false
					return true
				}
			}
			if lb, okL := l.(cmBin); okL && lb.Op == "%" {
				if rb, okR := r.(cmBin); okR && rb.Op == "%" {
					m1, okM1 := cmEvalSignedConst(lb.Right)
					m2, okM2 := cmEvalSignedConst(rb.Right)
					if okM1 && okM2 && m1 == m2 && m1 >= 2 {
						v1, okV1 := lb.Left.(cmVar)
						v2, okV2 := rb.Left.(cmVar)
						if okV1 && okV2 && ((v1.Name == uVar && v2.Name == vVar) || (v1.Name == vVar && v2.Name == uVar)) {
							neHypIdx = hi
							neIsMod = true
							return true
						}
					}
				}
			}
			return false
		}
		if hc, okC := h.(cmCmp); okC && hc.Op == "≠" {
			if checkNe(hc.Left, hc.Right) {
				break
			}
		}
		if hn, okN := h.(cmNot); okN {
			if hc, okC := hn.Sub.(cmCmp); okC && hc.Op == "=" {
				if checkNe(hc.Left, hc.Right) {
					break
				}
			}
		}
	}
	if neHypIdx < 0 {
		return ComposedProof{}, false
	}

	env := cmMakeLocalEnv(flat, stmt)
	uN, vN := env.VarMap[uVar], env.VarMap[vVar]
	hne := env.HypNames[neHypIdx]
	var sb strings.Builder
	fmt.Fprintf(&sb, "intro %s\n", strings.Join(env.IntroNames, " "))
	if neIsMod {
		fmt.Fprintf(&sb, "have _dp_ne : %s ≠ %s := fun _he => %s (by rw [_he])\n", uN, vN, hne)
	} else {
		fmt.Fprintf(&sb, "have _dp_ne : %s ≠ %s := fun _he => by first | exact %s _he | exact %s _he.symm\n", uN, vN, hne, hne)
	}
	if k == 1 {
		fmt.Fprintf(&sb, "have _dp_pne : (%s : Int) - (%s : Int) ≠ 0 := by omega\n", uN, vN)
	} else {
		fmt.Fprintf(&sb, "have _dp_pk : %s ^ %d ≠ %s ^ %d := by\n", uN, k, vN, k)
		fmt.Fprintf(&sb, "  rcases Nat.lt_or_gt_of_ne _dp_ne with _hl | _hg\n")
		fmt.Fprintf(&sb, "  · exact Nat.ne_of_lt (Nat.pow_lt_pow_left _hl (by decide))\n")
		fmt.Fprintf(&sb, "  · exact Nat.ne_of_gt (Nat.pow_lt_pow_left _hg (by decide))\n")
		fmt.Fprintf(&sb, "have _dp_pne : ((%s ^ %d : Nat) : Int) - ((%s ^ %d : Nat) : Int) ≠ 0 := by omega\n", uN, k, vN, k)
	}
	sb.WriteString("have _dp_sq1 : ∀ _z : Int, _z ≠ 0 → (1 : Int) ≤ _z * _z := fun _z _hz => by\n")
	sb.WriteString("  rcases Int.le_total 0 _z with _h | _h\n")
	sb.WriteString("  · have _h1 : 1 ≤ _z := by omega\n")
	sb.WriteString("    have _h2 : 1 * 1 ≤ _z * _z := Int.mul_le_mul _h1 _h1 (by decide) (by omega)\n")
	sb.WriteString("    omega\n")
	sb.WriteString("  · have _h1 : 1 ≤ -_z := by omega\n")
	sb.WriteString("    have _h2 : 1 * 1 ≤ (-_z) * (-_z) := Int.mul_le_mul _h1 _h1 (by decide) (by omega)\n")
	sb.WriteString("    grind\n")
	if k == 1 {
		fmt.Fprintf(&sb, "have _dp_g := _dp_sq1 ((%s : Int) - (%s : Int)) _dp_pne\n", uN, vN)
	} else {
		fmt.Fprintf(&sb, "have _dp_g := _dp_sq1 (((%s ^ %d : Nat) : Int) - ((%s ^ %d : Nat) : Int)) _dp_pne\n", uN, k, vN, k)
	}
	fmt.Fprintf(&sb, "have _dp_id : ((%s : Nat) : Int) - ((%s : Nat) : Int) = ", cmRenderExpr(hi, env.VarMap), cmRenderExpr(lo, env.VarMap))
	if k == 1 {
		fmt.Fprintf(&sb, "((%s : Int) - (%s : Int)) * ((%s : Int) - (%s : Int)) - %d := by grind\n", uN, vN, uN, vN, func() int {
			if strict {
				return 0
			}
			return 1
		}())
	} else {
		fmt.Fprintf(&sb, "(((%s ^ %d : Nat) : Int) - ((%s ^ %d : Nat) : Int)) * (((%s ^ %d : Nat) : Int) - ((%s ^ %d : Nat) : Int)) - %d := by grind\n", uN, k, vN, k, uN, k, vN, k, func() int {
			if strict {
				return 0
			}
			return 1
		}())
	}
	sb.WriteString("omega")
	return ComposedProof{
		Tactic:    sb.String(),
		SubLemmas: []string{stmt},
		Engines:   []string{SymbolicEngineMultiStepComposer},
	}, true
}

// ============================================================================
// Combinator 7 (ext): Modular Regular-Graph Quadratic Cap Tightening
// (`n % m = r → a * e = n * k → b * e ≤ n * n → b * e ≤ n * (n - deficit)`)
// ============================================================================

func cmSynthModRegularQuadCap(flat cmFlatStmt, stmt string) (ComposedProof, bool) {
	if _, okNat := cmAllBindersOfType(flat.Binders, "Nat"); !okNat {
		return ComposedProof{}, false
	}
	cmpGoal, okG := flat.Goal.(cmCmp)
	if !okG {
		return ComposedProof{}, false
	}
	loExpr, hiExpr, strict, okI := cmNormalizeIneqCmp(cmpGoal)
	if !okI || strict {
		return ComposedProof{}, false
	}

	// Collect `n % m = r` hypotheses.
	type modHyp struct {
		idx int
		m   int64
		r   int64
	}
	modHyps := map[string][]modHyp{}
	for hi, h := range flat.Hyps {
		hc, ok := h.(cmCmp)
		if !ok || hc.Op != "=" {
			continue
		}
		check := func(modSide, remSide cmExpr) bool {
			mb, okM := modSide.(cmBin)
			if !okM || mb.Op != "%" {
				return false
			}
			nv, okV := mb.Left.(cmVar)
			mv, okMV := cmEvalSignedConst(mb.Right)
			rv, okRV := cmEvalSignedConst(remSide)
			if okV && okMV && okRV && mv >= 2 && rv >= 0 && rv < mv {
				modHyps[nv.Name] = append(modHyps[nv.Name], modHyp{idx: hi, m: mv, r: rv})
				return true
			}
			return false
		}
		check(hc.Left, hc.Right)
		check(hc.Right, hc.Left)
	}
	if len(modHyps) == 0 {
		return ComposedProof{}, false
	}

	// Match `a * e = n * k` and goal `b * e ≤ n * (n - deficit)`.
	for eqIdx, h := range flat.Hyps {
		aVal, eVar, v1, v2, eqFlipped, ok := cmMatchEvenMulEqProd(h)
		if !ok || aVal < 2 {
			continue
		}
		orients := [][2]string{{v1, v2}, {v2, v1}}
		for _, pair := range orients {
			nVar, kVar := pair[0], pair[1]
			mhs := modHyps[nVar]
			if len(mhs) == 0 {
				continue
			}
			// Match goal LHS `bVal * eVar`.
			bl, okL := loExpr.(cmBin)
			if !okL || bl.Op != "*" {
				continue
			}
			var bVal int64
			if cv, okC := cmEvalSignedConst(bl.Left); okC && cv >= 1 {
				if ev, okE := bl.Right.(cmVar); okE && ev.Name == eVar {
					bVal = cv
				}
			} else if cv, okC := cmEvalSignedConst(bl.Right); okC && cv >= 1 {
				if ev, okE := bl.Left.(cmVar); okE && ev.Name == eVar {
					bVal = cv
				}
			}
			if bVal < 1 || bVal%aVal != 0 {
				continue
			}
			cVal := bVal / aVal

			// Match goal RHS `nVar * (nVar - deficit)` (or commuted).
			bh, okH := hiExpr.(cmBin)
			if !okH || bh.Op != "*" {
				continue
			}
			var rExpr cmExpr
			if lv, okLV := bh.Left.(cmVar); okLV && lv.Name == nVar {
				rExpr = bh.Right
			} else if rv, okRV := bh.Right.(cmVar); okRV && rv.Name == nVar {
				rExpr = bh.Left
			} else {
				continue
			}
			sbE, okSB := rExpr.(cmBin)
			if !okSB || sbE.Op != "-" {
				continue
			}
			nvG, okNG := sbE.Left.(cmVar)
			defVal, okDV := cmEvalSignedConst(sbE.Right)
			if !okNG || nvG.Name != nVar || !okDV || defVal < 1 {
				continue
			}

			// Find matching hypothesis `bVal * eVar ≤ nVar * nVar` (or `nVar ^ 2`).
			quadIdx := -1
			for qi, qh := range flat.Hyps {
				qc, okQ := qh.(cmCmp)
				if !okQ {
					continue
				}
				qLo, qHi, qStrict, okQI := cmNormalizeIneqCmp(qc)
				if !okQI || qStrict {
					continue
				}
				if !cmExprEqual(qLo, loExpr) {
					continue
				}
				if qv, okQV := cmMatchSqOfVar(qHi); okQV && qv == nVar {
					quadIdx = qi
					break
				}
			}
			if quadIdx < 0 {
				continue
			}

			// Verify modular tightening soundly!
			for _, mh := range mhs {
				if mh.r < 1 || mh.m%aVal != 0 {
					continue
				}
				g := int64(gcdInt(int(aVal), int(mh.r)))
				dVal := aVal / g
				cd := cVal * dVal
				if mh.m%cd != 0 {
					continue
				}
				maxDef := mh.r % cd
				if defVal > maxDef {
					continue
				}
				env := cmMakeLocalEnv(flat, stmt)
				nN, kN, eN := env.VarMap[nVar], env.VarMap[kVar], env.VarMap[eVar]
				hmod := env.HypNames[mh.idx]
				heq := env.HypNames[eqIdx]
				hquad := env.HypNames[quadIdx]
				_ = eqFlipped
				_ = eN
				var sb strings.Builder
				fmt.Fprintf(&sb, "intro %s\n", strings.Join(env.IntroNames, " "))
				fmt.Fprintf(&sb, "have _mq_n0 : 0 < %s := by omega\n", nN)
				fmt.Fprintf(&sb, "have _mq_be : %d * %s = %s * (%d * %s) := by grind\n", bVal, eN, nN, cVal, kN)
				fmt.Fprintf(&sb, "have _mq_nn : %s * (%d * %s) ≤ %s * %s := by rw [← _mq_be]; have := %s; grind\n", nN, cVal, kN, nN, nN, hquad)
				fmt.Fprintf(&sb, "have _mq_ck : %d * %s ≤ %s := Nat.le_of_mul_le_mul_left _mq_nn _mq_n0\n", cVal, kN, nN)
				fmt.Fprintf(&sb, "have _mq_k : %s %% %d = 0 := by\n", kN, dVal)
				fmt.Fprintf(&sb, "  have _hm : (%s * %s) %% %d = 0 := by rw [show %s * %s = %d * %s from by grind]; omega\n", nN, kN, aVal, nN, kN, aVal, eN)
				fmt.Fprintf(&sb, "  rw [Nat.mul_mod, show %s %% %d = %d from by omega] at _hm\n", nN, aVal, mh.r%aVal)
				sb.WriteString("  omega\n")
				fmt.Fprintf(&sb, "have _mq_ckd : %d * %s ≤ %s - %d := by have := %s; omega\n", cVal, kN, nN, defVal, hmod)
				fmt.Fprintf(&sb, "have _mq_mul := Nat.mul_le_mul_left %s _mq_ckd\n", nN)
				fmt.Fprintf(&sb, "rw [_mq_be]; exact _mq_mul")
				_ = heq
				return ComposedProof{
					Tactic:    sb.String(),
					SubLemmas: []string{fmt.Sprintf("∀ %s %s : Nat, %s %% %d = %d → %d ∣ %s → %d * %s ≤ %s - %d", nVar, kVar, nVar, mh.m, mh.r, dVal, kVar, cVal, kVar, nVar, defVal)},
					Engines:   []string{SymbolicEngineMultiStepComposer},
				}, true
			}
		}
	}
	return ComposedProof{}, false
}

// ============================================================================
// Combinator 8 (ext): whnf-Safe Monotone Power Linear-Base Euclidean Reduction
// (`∀ n d : Nat, d ≥ 2 → n % d = d - 1 → (n + 1) ^ k ≥ d ^ k * (n / d + 1) ^ k`)
// ============================================================================

func cmSynthEuclidDivModPower(flat cmFlatStmt, stmt string) (ComposedProof, bool) {
	vars, okNat := cmAllBindersOfType(flat.Binders, "Nat")
	if !okNat || len(vars) < 2 || len(vars) > 5 {
		return ComposedProof{}, false
	}
	cmpGoal, okG := flat.Goal.(cmCmp)
	if !okG {
		return ComposedProof{}, false
	}
	loExpr, hiExpr, strict, okI := cmNormalizeIneqCmp(cmpGoal)
	if !okI || strict {
		return ComposedProof{}, false
	}

	// Scan both goal and hypotheses for `(n / d)` and `(n % d)` pairs.
	divPairs := make(map[[2]string]bool)
	modPairs := make(map[[2]string]bool)
	var scanE func(e cmExpr)
	scanE = func(e cmExpr) {
		switch x := e.(type) {
		case cmBin:
			if x.Op == "/" || x.Op == "%" {
				if nv, okN := x.Left.(cmVar); okN {
					if dv, okD := x.Right.(cmVar); okD {
						if x.Op == "/" {
							divPairs[[2]string{nv.Name, dv.Name}] = true
						} else {
							modPairs[[2]string{nv.Name, dv.Name}] = true
						}
					}
				}
			}
			scanE(x.Left)
			scanE(x.Right)
		case cmCall:
			for _, a := range x.Args {
				scanE(a)
			}
		}
	}
	var scanP func(p cmProp)
	scanP = func(p cmProp) {
		switch x := p.(type) {
		case cmCmp:
			scanE(x.Left)
			scanE(x.Right)
		case cmAnd:
			scanP(x.Left)
			scanP(x.Right)
		case cmOr:
			scanP(x.Left)
			scanP(x.Right)
		case cmNot:
			scanP(x.Sub)
		}
	}
	scanE(loExpr)
	scanE(hiExpr)
	for _, h := range flat.Hyps {
		scanP(h)
	}

	// Match `X ^ k` or `C ^ k * X ^ k` (with shared exponent k >= 1).
	matchScaledPow := func(e cmExpr) (scale cmExpr, base cmExpr, exp int64, ok bool) {
		if b, isB := e.(cmBin); isB && b.Op == "^" {
			if ev, okE := cmEvalSignedConst(b.Right); okE && ev >= 2 && ev <= 8 {
				return cmIntLit{Val: big.NewInt(1)}, b.Left, ev, true
			}
		}
		if b, isB := e.(cmBin); isB && b.Op == "*" {
			lPow, okL := b.Left.(cmBin)
			rPow, okR := b.Right.(cmBin)
			if okL && okR && lPow.Op == "^" && rPow.Op == "^" {
				el, okEL := cmEvalSignedConst(lPow.Right)
				er, okER := cmEvalSignedConst(rPow.Right)
				if okEL && okER && el == er && el >= 2 && el <= 8 {
					return lPow.Left, rPow.Left, el, true
				}
			}
		}
		return nil, nil, 0, false
	}

	loScale, loBase, loExp, okLP := matchScaledPow(loExpr)
	hiScale, hiBase, hiExp, okHP := matchScaledPow(hiExpr)
	if !okLP || !okHP || loExp != hiExp {
		return ComposedProof{}, false
	}
	k := loExp

	for pair := range divPairs {
		if !modPairs[pair] {
			continue
		}
		nVar, dVar := pair[0], pair[1]
		// Check hypothesis gives `n % d = d - remOff` (or `d ≥ remOff` and `n % d = const`).
		vb := cmExtractLinearBounds(flat.Binders, flat.Hyps)
		dMin := vb.lo[dVar]
		rHypIdx := -1
		rEqConst := int64(-1)
		rEqDMinus := int64(-1)
		for hi, h := range flat.Hyps {
			hc, okC := h.(cmCmp)
			if !okC || hc.Op != "=" {
				continue
			}
			check := func(modE, rhsE cmExpr) bool {
				mb, okM := modE.(cmBin)
				if !okM || mb.Op != "%" {
					return false
				}
				nv, okN := mb.Left.(cmVar)
				dv, okD := mb.Right.(cmVar)
				if !okN || !okD || nv.Name != nVar || dv.Name != dVar {
					return false
				}
				if cv, okCV := cmEvalSignedConst(rhsE); okCV && cv >= 0 {
					rHypIdx, rEqConst = hi, cv
					return true
				}
				if sbE, okSB := rhsE.(cmBin); okSB && sbE.Op == "-" {
					dv2, okD2 := sbE.Left.(cmVar)
					cv, okCV := cmEvalSignedConst(sbE.Right)
					if okD2 && dv2.Name == dVar && okCV && cv >= 1 && dMin >= cv {
						rHypIdx, rEqDMinus = hi, cv
						return true
					}
				}
				return false
			}
			if check(hc.Left, hc.Right) || check(hc.Right, hc.Left) {
				break
			}
		}
		if rHypIdx < 0 {
			continue
		}

		// Substitute `n = d*q + r`, `n/d = q`, `n%d = r`, and `r` into `loScale * loBase` and `hiScale * hiBase`.
		pVars := []string{dVar, "_q"}
		convLin := func(e cmExpr) (*cmPoly, bool) {
			var conv func(x cmExpr) (*cmPoly, bool)
			conv = func(x cmExpr) (*cmPoly, bool) {
				switch n := x.(type) {
				case cmIntLit:
					p := newCMPoly(pVars)
					p.addTerm([]int{0, 0}, n.Val)
					return p, true
				case cmVar:
					if n.Name == dVar {
						p := newCMPoly(pVars)
						p.addTerm([]int{1, 0}, big.NewInt(1))
						return p, true
					}
					if n.Name == nVar {
						p := newCMPoly(pVars)
						p.addTerm([]int{1, 1}, big.NewInt(1)) // d * q
						if rEqDMinus >= 1 {
							p.addTerm([]int{1, 0}, big.NewInt(1))
							p.addTerm([]int{0, 0}, big.NewInt(-rEqDMinus))
						} else {
							p.addTerm([]int{0, 0}, big.NewInt(rEqConst))
						}
						return p, true
					}
					return nil, false
				case cmBin:
					if n.Op == "/" {
						nv, okN := n.Left.(cmVar)
						dv, okD := n.Right.(cmVar)
						if okN && okD && nv.Name == nVar && dv.Name == dVar {
							p := newCMPoly(pVars)
							p.addTerm([]int{0, 1}, big.NewInt(1))
							return p, true
						}
					}
					if n.Op == "%" {
						nv, okN := n.Left.(cmVar)
						dv, okD := n.Right.(cmVar)
						if okN && okD && nv.Name == nVar && dv.Name == dVar {
							p := newCMPoly(pVars)
							if rEqDMinus >= 1 {
								p.addTerm([]int{1, 0}, big.NewInt(1))
								p.addTerm([]int{0, 0}, big.NewInt(-rEqDMinus))
							} else {
								p.addTerm([]int{0, 0}, big.NewInt(rEqConst))
							}
							return p, true
						}
					}
					l, okL := conv(n.Left)
					r, okR := conv(n.Right)
					if !okL || !okR {
						return nil, false
					}
					switch n.Op {
					case "+":
						return l.add(r), true
					case "-":
						return l.sub(r), true
					case "*":
						return l.mul(r), true
					}
				}
				return nil, false
			}
			return conv(e)
		}

		pLS, ok1 := convLin(loScale)
		pLB, ok2 := convLin(loBase)
		pHS, ok3 := convLin(hiScale)
		pHB, ok4 := convLin(hiBase)
		if !ok1 || !ok2 || !ok3 || !ok4 {
			continue
		}
		diff := pHS.mul(pHB).sub(pLS.mul(pLB))
		// Verify diff is nonnegative for all d >= dMin, q >= 0 (checking coeffs after shifting d = dMin + t).
		shiftOK := true
		for key, c := range diff.terms {
			if c == nil || c.Sign() == 0 {
				continue
			}
			ex := cmParsePolyKey(key, 2)
			if ex[0] > 1 || ex[1] > 1 {
				shiftOK = false
				break
			}
		}
		if !shiftOK {
			continue
		}
		// Compute diff(dMin + t, q) = c00 + c10*t + c01*q + c11*t*q; require all 4 >= 0!
		getC := func(ed, eq int) int64 {
			if c := diff.terms[cmPolyKey([]int{ed, eq})]; c != nil && c.IsInt64() {
				return c.Int64()
			}
			return 0
		}
		c00 := getC(0, 0) + getC(1, 0)*dMin
		c10 := getC(1, 0)
		c01 := getC(0, 1) + getC(1, 1)*dMin
		c11 := getC(1, 1)
		if c00 < 0 || c10 < 0 || c01 < 0 || c11 < 0 {
			continue
		}

		// Emit whnf-safe pure Lean proof!
		env := cmMakeLocalEnv(flat, stmt)
		nN, dN := env.VarMap[nVar], env.VarMap[dVar]
		loSN, loBN := cmRenderExpr(loScale, env.VarMap), cmRenderExpr(loBase, env.VarMap)
		hiSN, hiBN := cmRenderExpr(hiScale, env.VarMap), cmRenderExpr(hiBase, env.VarMap)
		loIs1 := false
		if l, okL := loScale.(cmIntLit); okL && l.Val.Cmp(big.NewInt(1)) == 0 {
			loIs1 = true
		}
		hiIs1 := false
		if l, okL := hiScale.(cmIntLit); okL && l.Val.Cmp(big.NewInt(1)) == 0 {
			hiIs1 = true
		}
		hr := env.HypNames[rHypIdx]
		var sb strings.Builder
		fmt.Fprintf(&sb, "intro %s\n", strings.Join(env.IntroNames, " "))
		fmt.Fprintf(&sb, "have _ed_dpos : 0 < %s := by omega\n", dN)
		fmt.Fprintf(&sb, "have _ed_dm : %s * (%s / %s) + %s %% %s = %s := Nat.div_add_mod %s %s\n", dN, nN, dN, nN, dN, nN, nN, dN)
		fmt.Fprintf(&sb, "have _ed_mlt : %s %% %s < %s := Nat.mod_lt %s _ed_dpos\n", nN, dN, dN, nN)
		if !loIs1 {
			fmt.Fprintf(&sb, "rw [← Nat.mul_pow (%s) (%s) %d]\n", loSN, loBN, k)
		}
		if !hiIs1 {
			fmt.Fprintf(&sb, "rw [← Nat.mul_pow (%s) (%s) %d]\n", hiSN, hiBN, k)
		}
		fmt.Fprintf(&sb, "apply Nat.pow_le_pow_left _ %d\n", k)
		fmt.Fprintf(&sb, "have _ed_hr := %s\n", hr)
		fmt.Fprintf(&sb, "generalize %s / %s = _ed_q at _ed_dm ⊢\n", nN, dN)
		fmt.Fprintf(&sb, "generalize %s %% %s = _ed_r at _ed_dm _ed_mlt _ed_hr ⊢\n", nN, dN)
		sb.WriteString("simp only [Nat.mul_add, Nat.mul_one]\n")
		sb.WriteString("omega")
		return ComposedProof{
			Tactic:    sb.String(),
			SubLemmas: []string{fmt.Sprintf("∀ %s %s : Nat, %s * (%s / %s) + %s %% %s = %s", nVar, dVar, dVar, nVar, dVar, nVar, dVar, nVar)},
			Engines:   []string{SymbolicEngineMultiStepComposer},
		}, true
	}
	return ComposedProof{}, false
}
