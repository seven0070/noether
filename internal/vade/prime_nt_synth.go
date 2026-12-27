package vade

import (
	"fmt"
	"math/big"
	"sort"
	"strings"
	"unicode"
	"unicode/utf8"
)

// SynthesizePrimeNTProof synthesizes a zero-AI, zero-Mathlib, pure core Lean 4
// tactic proof body (without leading `by`) across six general finite-field /
// prime / number-theory engines:
//  1. Extended Euclidean Bézout Identity over `Int`
//     (`∀ a b : Nat, ∃ x y : Int, (Nat.gcd a b : Int) = x * (a : Int) + y * (b : Int)`,
//     plus coprime `= 1`, commuted/sign-flipped, and `Nat.gcd a b ∣ c` variants).
//  2. Universal Prime Binomial, Freshman's Dream & Fermat's Little Theorem
//     (`p ∣ noetherChoose p k`, `((a + b) ^ p) % p = (a ^ p + b ^ p) % p`,
//     `(a ^ p) % p = a % p`, `¬(p ∣ a) → (a ^ (p - 1)) % p = 1`, and divisibility variants).
//  3. Wilson's Theorem
//     (`(noetherFact (p - 1) + 1) % p = 0`, `p ∣ noetherFact (p - 1) + 1`,
//     `noetherFact (p - 1) % p = p - 1`, and `Int` divisibility variants).
//  4. Arbitrary Prime p ≡ 3 (mod 4) Sum-of-Two-Squares Descent
//     (`p ∣ a ^ 2 + b ^ 2 → p ∣ a ∧ p ∣ b`, `p ^ 2 ∣ a ^ 2 + b ^ 2`, and `Int` variants).
//  5. Infinitely Many Primes in Residue Classes
//     (`∀ n : Nat, ∃ p : Nat, n < p ∧ NoetherPrime p ∧ p % 4 = 3`, `p % 6 = 5`,
//     `p % 3 = 2`, `p % 4 = 1`, Euclid's theorem, and `n ≤ p` / reordered variants).
//  6. Multi-Prime Power Difference CRT
//     (`NoetherPrime p → NoetherPrime q → K₁ ≤ p → K₂ ≤ q → (M : Int) ∣ ((p : Int) ^ e - (q : Int) ^ e)`,
//     plus `Nat` divisibility, modular equality, and single-prime residue variants).
//
// Every synthesized proof is completely self-contained (depending only on core
// definitions injected by `EnsureCoreDefsFor`), general over arbitrary binder
// names and orderings, and strictly guarded against mathematically false claims.
func SynthesizePrimeNTProof(stmt string) (string, bool) {
	if parsed, ok := pnParseStatement(stmt); ok {
		if flat, ok := pnFlatten(parsed); ok {
			if proof, ok := pnSynthBezout(flat); ok {
				return proof, true
			}
			if proof, ok := pnSynthWilson(flat); ok {
				return proof, true
			}
			if proof, ok := pnSynthTwoSquaresPrime3Mod4(flat); ok {
				return proof, true
			}
			if proof, ok := pnSynthPrimeBinomialFermat(flat); ok {
				return proof, true
			}
			if proof, ok := pnSynthInfPrimesResidue(flat); ok {
				return proof, true
			}
			if proof, ok := pnSynthPrimePowerCRT(flat); ok {
				return proof, true
			}
		}
	}
	if proof, ok := pnSynthWave2(stmt); ok {
		return proof, true
	}
	return "", false
}

// ============================================================================
// Lexer, AST & Recursive-Descent Parser (`pn`-prefixed for package isolation)
// ============================================================================

type pnTokKind int

const (
	pnTokEOF pnTokKind = iota
	pnTokIdent
	pnTokInt
	pnTokLParen
	pnTokRParen
	pnTokColon
	pnTokComma
	pnTokForall
	pnTokExists
	pnTokFun
	pnTokFatArrow
	pnTokArrow
	pnTokIff
	pnTokAnd
	pnTokOr
	pnTokNot
	pnTokEq
	pnTokNeq
	pnTokLt
	pnTokLe
	pnTokGt
	pnTokGe
	pnTokDvd
	pnTokPlus
	pnTokMinus
	pnTokStar
	pnTokSlash
	pnTokPercent
	pnTokCaret
	pnTokUpArrow // ↑ coercion
)

type pnTok struct {
	kind pnTokKind
	text string
}

func pnLex(src string) ([]pnTok, bool) {
	var toks []pnTok
	for i := 0; i < len(src); {
		r, w := utf8.DecodeRuneInString(src[i:])
		if unicode.IsSpace(r) {
			i += w
			continue
		}
		switch r {
		case '∀':
			toks = append(toks, pnTok{pnTokForall, "∀"})
			i += w
			continue
		case '∃':
			toks = append(toks, pnTok{pnTokExists, "∃"})
			i += w
			continue
		case '→':
			toks = append(toks, pnTok{pnTokArrow, "→"})
			i += w
			continue
		case '↔':
			toks = append(toks, pnTok{pnTokIff, "↔"})
			i += w
			continue
		case '↦':
			toks = append(toks, pnTok{pnTokFatArrow, "↦"})
			i += w
			continue
		case '∧':
			toks = append(toks, pnTok{pnTokAnd, "∧"})
			i += w
			continue
		case '∨':
			toks = append(toks, pnTok{pnTokOr, "∨"})
			i += w
			continue
		case '¬':
			toks = append(toks, pnTok{pnTokNot, "¬"})
			i += w
			continue
		case '≠':
			toks = append(toks, pnTok{pnTokNeq, "≠"})
			i += w
			continue
		case '≤':
			toks = append(toks, pnTok{pnTokLe, "≤"})
			i += w
			continue
		case '≥':
			toks = append(toks, pnTok{pnTokGe, "≥"})
			i += w
			continue
		case '∣':
			toks = append(toks, pnTok{pnTokDvd, "∣"})
			i += w
			continue
		case '↑':
			toks = append(toks, pnTok{pnTokUpArrow, "↑"})
			i += w
			continue
		}

		rest := src[i:]
		switch {
		case strings.HasPrefix(rest, "<->"):
			toks = append(toks, pnTok{pnTokIff, "<->"})
			i += 3
			continue
		case strings.HasPrefix(rest, "->"):
			toks = append(toks, pnTok{pnTokArrow, "->"})
			i += 2
			continue
		case strings.HasPrefix(rest, "=>"):
			toks = append(toks, pnTok{pnTokFatArrow, "=>"})
			i += 2
			continue
		case strings.HasPrefix(rest, "/\\"):
			toks = append(toks, pnTok{pnTokAnd, "/\\"})
			i += 2
			continue
		case strings.HasPrefix(rest, "\\/"):
			toks = append(toks, pnTok{pnTokOr, "\\/"})
			i += 2
			continue
		case strings.HasPrefix(rest, "!="):
			toks = append(toks, pnTok{pnTokNeq, "!="})
			i += 2
			continue
		case strings.HasPrefix(rest, "<="):
			toks = append(toks, pnTok{pnTokLe, "<="})
			i += 2
			continue
		case strings.HasPrefix(rest, ">="):
			toks = append(toks, pnTok{pnTokGe, ">="})
			i += 2
			continue
		}

		switch src[i] {
		case '(':
			toks = append(toks, pnTok{pnTokLParen, "("})
			i++
			continue
		case ')':
			toks = append(toks, pnTok{pnTokRParen, ")"})
			i++
			continue
		case ':':
			toks = append(toks, pnTok{pnTokColon, ":"})
			i++
			continue
		case ',':
			toks = append(toks, pnTok{pnTokComma, ","})
			i++
			continue
		case '=':
			toks = append(toks, pnTok{pnTokEq, "="})
			i++
			continue
		case '<':
			toks = append(toks, pnTok{pnTokLt, "<"})
			i++
			continue
		case '>':
			toks = append(toks, pnTok{pnTokGt, ">"})
			i++
			continue
		case '+':
			toks = append(toks, pnTok{pnTokPlus, "+"})
			i++
			continue
		case '-':
			toks = append(toks, pnTok{pnTokMinus, "-"})
			i++
			continue
		case '*':
			toks = append(toks, pnTok{pnTokStar, "*"})
			i++
			continue
		case '/':
			toks = append(toks, pnTok{pnTokSlash, "/"})
			i++
			continue
		case '%':
			toks = append(toks, pnTok{pnTokPercent, "%"})
			i++
			continue
		case '^':
			toks = append(toks, pnTok{pnTokCaret, "^"})
			i++
			continue
		case '!':
			toks = append(toks, pnTok{pnTokNot, "!"})
			i++
			continue
		}

		if src[i] >= '0' && src[i] <= '9' {
			start := i
			for i < len(src) && src[i] >= '0' && src[i] <= '9' {
				i++
			}
			toks = append(toks, pnTok{pnTokInt, src[start:i]})
			continue
		}

		if isPNIdentStart(src[i]) {
			start := i
			for i < len(src) && (isPNIdentPart(src[i]) || (src[i] == '.' && i+1 < len(src) && isPNIdentStart(src[i+1]))) {
				i++
			}
			word := src[start:i]
			switch word {
			case "forall":
				toks = append(toks, pnTok{pnTokForall, word})
			case "exists":
				toks = append(toks, pnTok{pnTokExists, word})
			case "fun":
				toks = append(toks, pnTok{pnTokFun, word})
			case "Not":
				toks = append(toks, pnTok{pnTokNot, word})
			default:
				toks = append(toks, pnTok{pnTokIdent, word})
			}
			continue
		}

		return nil, false
	}
	toks = append(toks, pnTok{pnTokEOF, ""})
	return toks, true
}

func isPNIdentStart(b byte) bool {
	return (b >= 'a' && b <= 'z') || (b >= 'A' && b <= 'Z') || b == '_'
}

func isPNIdentPart(b byte) bool {
	return isPNIdentStart(b) || (b >= '0' && b <= '9') || b == '\''
}

type pnBinder struct {
	name string
	typ  string // "Nat", "Int", or ""
}

type pnProp interface {
	pnPropNode()
}

type pnForall struct {
	binders []pnBinder
	body    pnProp
}

type pnExists struct {
	binders []pnBinder
	body    pnProp
}

type pnImp struct {
	hyp  pnProp
	body pnProp
}

type pnIff struct {
	left  pnProp
	right pnProp
}

type pnAnd struct {
	left  pnProp
	right pnProp
}

type pnOr struct {
	left  pnProp
	right pnProp
}

type pnNot struct {
	inner pnProp
}

type pnCmp struct {
	op    pnTokKind
	left  pnExpr
	right pnExpr
}

type pnPred struct {
	name string
	args []pnExpr
}

func (pnForall) pnPropNode() {}
func (pnExists) pnPropNode() {}
func (pnImp) pnPropNode()    {}
func (pnIff) pnPropNode()    {}
func (pnAnd) pnPropNode()    {}
func (pnOr) pnPropNode()     {}
func (pnNot) pnPropNode()    {}
func (pnCmp) pnPropNode()    {}
func (pnPred) pnPropNode()   {}

type pnExpr interface {
	pnExprNode()
}

type pnIntLit struct {
	val *big.Int
}

type pnVar struct {
	name string
}

type pnNeg struct {
	inner pnExpr
}

type pnBin struct {
	op    pnTokKind
	left  pnExpr
	right pnExpr
}

type pnCast struct {
	inner      pnExpr
	targetType string // "Int", "Nat", or "" (for ↑)
}

type pnCall struct {
	fn   string
	args []pnExpr
}

func (pnIntLit) pnExprNode() {}
func (pnVar) pnExprNode()    {}
func (pnNeg) pnExprNode()    {}
func (pnBin) pnExprNode()    {}
func (pnCast) pnExprNode()   {}
func (pnCall) pnExprNode()   {}

type pnParser struct {
	toks []pnTok
	pos  int
}

func (p *pnParser) peek() pnTok {
	if p.pos >= len(p.toks) {
		return pnTok{pnTokEOF, ""}
	}
	return p.toks[p.pos]
}

func (p *pnParser) next() pnTok {
	t := p.peek()
	if p.pos < len(p.toks) {
		p.pos++
	}
	return t
}

func pnParseStatement(src string) (pnProp, bool) {
	toks, ok := pnLex(src)
	if !ok {
		return nil, false
	}
	p := &pnParser{toks: toks}
	prop, ok := p.parseProp()
	if !ok || p.peek().kind != pnTokEOF {
		return nil, false
	}
	return prop, true
}

func (p *pnParser) parseProp() (pnProp, bool) {
	if p.peek().kind == pnTokForall {
		p.next()
		binders, ok := p.parseBinders()
		if !ok || p.peek().kind != pnTokComma {
			return nil, false
		}
		p.next()
		body, ok := p.parseProp()
		if !ok {
			return nil, false
		}
		return pnForall{binders: binders, body: body}, true
	}
	if p.peek().kind == pnTokExists {
		p.next()
		binders, ok := p.parseBinders()
		if !ok || p.peek().kind != pnTokComma {
			return nil, false
		}
		p.next()
		body, ok := p.parseProp()
		if !ok {
			return nil, false
		}
		return pnExists{binders: binders, body: body}, true
	}
	return p.parseIff()
}

func (p *pnParser) parseBinders() ([]pnBinder, bool) {
	var binders []pnBinder
	for p.peek().kind != pnTokComma && p.peek().kind != pnTokEOF {
		if p.peek().kind == pnTokLParen {
			p.next()
			var names []string
			for p.peek().kind == pnTokIdent {
				names = append(names, p.next().text)
			}
			if len(names) == 0 {
				return nil, false
			}
			typ := ""
			if p.peek().kind == pnTokColon {
				p.next()
				t, ok := p.parseSimpleType()
				if !ok {
					return nil, false
				}
				typ = t
			}
			if p.peek().kind != pnTokRParen {
				return nil, false
			}
			p.next()
			for _, n := range names {
				binders = append(binders, pnBinder{name: n, typ: typ})
			}
		} else if p.peek().kind == pnTokIdent {
			var names []string
			for p.peek().kind == pnTokIdent {
				names = append(names, p.next().text)
			}
			typ := ""
			if p.peek().kind == pnTokColon {
				p.next()
				t, ok := p.parseSimpleType()
				if !ok {
					return nil, false
				}
				typ = t
			}
			for _, n := range names {
				binders = append(binders, pnBinder{name: n, typ: typ})
			}
		} else {
			return nil, false
		}
	}
	if len(binders) == 0 {
		return nil, false
	}
	return binders, true
}

func (p *pnParser) parseSimpleType() (string, bool) {
	if p.peek().kind != pnTokIdent {
		return "", false
	}
	t := p.next().text
	if t != "Nat" && t != "Int" {
		return "", false
	}
	return t, true
}

func (p *pnParser) parseIff() (pnProp, bool) {
	left, ok := p.parseImp()
	if !ok {
		return nil, false
	}
	if p.peek().kind == pnTokIff {
		p.next()
		right, ok := p.parseIff()
		if !ok {
			return nil, false
		}
		return pnIff{left: left, right: right}, true
	}
	return left, true
}

func (p *pnParser) parseImp() (pnProp, bool) {
	left, ok := p.parseOr()
	if !ok {
		return nil, false
	}
	if p.peek().kind == pnTokArrow {
		p.next()
		right, ok := p.parseProp()
		if !ok {
			return nil, false
		}
		return pnImp{hyp: left, body: right}, true
	}
	return left, true
}

func (p *pnParser) parseOr() (pnProp, bool) {
	left, ok := p.parseAnd()
	if !ok {
		return nil, false
	}
	if p.peek().kind == pnTokOr {
		p.next()
		right, ok := p.parseOr()
		if !ok {
			return nil, false
		}
		return pnOr{left: left, right: right}, true
	}
	return left, true
}

func (p *pnParser) parseAnd() (pnProp, bool) {
	left, ok := p.parseNot()
	if !ok {
		return nil, false
	}
	if p.peek().kind == pnTokAnd {
		p.next()
		right, ok := p.parseAnd()
		if !ok {
			return nil, false
		}
		return pnAnd{left: left, right: right}, true
	}
	return left, true
}

func (p *pnParser) parseNot() (pnProp, bool) {
	if p.peek().kind == pnTokNot {
		p.next()
		inner, ok := p.parseNot()
		if !ok {
			return nil, false
		}
		return pnNot{inner: inner}, true
	}
	return p.parseAtomProp()
}

func isPNRelOp(k pnTokKind) bool {
	switch k {
	case pnTokEq, pnTokNeq, pnTokLt, pnTokLe, pnTokGt, pnTokGe, pnTokDvd:
		return true
	}
	return false
}

func (p *pnParser) parseAtomProp() (pnProp, bool) {
	// Named predicates: NoetherPrime <atom>, Nat.Coprime <atom> <atom>, False, True.
	if p.peek().kind == pnTokIdent {
		name := p.peek().text
		switch name {
		case "NoetherPrime":
			p.next()
			arg, ok := p.parseArgAtom()
			if !ok {
				return nil, false
			}
			return pnPred{name: "NoetherPrime", args: []pnExpr{arg}}, true
		case "Nat.Coprime":
			p.next()
			a1, ok1 := p.parseArgAtom()
			a2, ok2 := p.parseArgAtom()
			if !ok1 || !ok2 {
				return nil, false
			}
			return pnPred{name: "Nat.Coprime", args: []pnExpr{a1, a2}}, true
		case "False", "True":
			p.next()
			return pnPred{name: name}, true
		}
	}

	// Try relational expression `lhs rel rhs` first (handles `((a + b) ^ p) % p = ...` and `(24 : Int) ∣ ...`).
	saved := p.pos
	if lhs, ok := p.parseExpr(); ok && isPNRelOp(p.peek().kind) {
		op := p.next().kind
		if rhs, ok := p.parseExpr(); ok {
			return pnCmp{op: op, left: lhs, right: rhs}, true
		}
	}
	p.pos = saved

	// Grouped proposition `( prop )`.
	if p.peek().kind == pnTokLParen {
		p.next()
		inner, ok := p.parseProp()
		if !ok || p.peek().kind != pnTokRParen {
			return nil, false
		}
		p.next()
		return inner, true
	}

	return nil, false
}

func (p *pnParser) parseExpr() (pnExpr, bool) {
	return p.parseAddSub()
}

func (p *pnParser) parseAddSub() (pnExpr, bool) {
	left, ok := p.parseMulDivMod()
	if !ok {
		return nil, false
	}
	for p.peek().kind == pnTokPlus || p.peek().kind == pnTokMinus {
		op := p.next().kind
		right, ok := p.parseMulDivMod()
		if !ok {
			return nil, false
		}
		left = pnBin{op: op, left: left, right: right}
	}
	return left, true
}

func (p *pnParser) parseMulDivMod() (pnExpr, bool) {
	left, ok := p.parseUnary()
	if !ok {
		return nil, false
	}
	for p.peek().kind == pnTokStar || p.peek().kind == pnTokSlash || p.peek().kind == pnTokPercent {
		op := p.next().kind
		right, ok := p.parseUnary()
		if !ok {
			return nil, false
		}
		left = pnBin{op: op, left: left, right: right}
	}
	return left, true
}

func (p *pnParser) parseUnary() (pnExpr, bool) {
	if p.peek().kind == pnTokMinus {
		p.next()
		inner, ok := p.parseUnary()
		if !ok {
			return nil, false
		}
		return pnNeg{inner: inner}, true
	}
	if p.peek().kind == pnTokUpArrow {
		p.next()
		inner, ok := p.parseUnary()
		if !ok {
			return nil, false
		}
		return pnCast{inner: inner, targetType: "Int"}, true
	}
	return p.parsePow()
}

func (p *pnParser) parsePow() (pnExpr, bool) {
	base, ok := p.parseAppOrAtom()
	if !ok {
		return nil, false
	}
	if p.peek().kind == pnTokCaret {
		p.next()
		exp, ok := p.parseUnary()
		if !ok {
			return nil, false
		}
		return pnBin{op: pnTokCaret, left: base, right: exp}, true
	}
	return base, true
}

func (p *pnParser) parseAppOrAtom() (pnExpr, bool) {
	if p.peek().kind == pnTokIdent {
		name := p.peek().text
		switch name {
		case "Nat.gcd", "noetherChoose":
			p.next()
			a1, ok1 := p.parseArgAtom()
			a2, ok2 := p.parseArgAtom()
			if !ok1 || !ok2 {
				return nil, false
			}
			return pnCall{fn: name, args: []pnExpr{a1, a2}}, true
		case "noetherFact":
			p.next()
			a1, ok1 := p.parseArgAtom()
			if !ok1 {
				return nil, false
			}
			return pnCall{fn: name, args: []pnExpr{a1}}, true
		case "Int.ofNat":
			p.next()
			a1, ok1 := p.parseArgAtom()
			if !ok1 {
				return nil, false
			}
			return pnCast{inner: a1, targetType: "Int"}, true
		}
	}
	return p.parseArgAtom()
}

func (p *pnParser) parseArgAtom() (pnExpr, bool) {
	switch p.peek().kind {
	case pnTokInt:
		raw := p.next().text
		v, ok := new(big.Int).SetString(raw, 10)
		if !ok {
			return nil, false
		}
		return pnIntLit{val: v}, true
	case pnTokIdent:
		name := p.next().text
		// Disallow keywords / known multi-arg functions as bare value atoms.
		switch name {
		case "Nat", "Int", "Prop", "Bool", "NoetherPrime", "Nat.gcd", "Nat.Coprime", "noetherFact", "noetherChoose", "noetherSum", "Int.ofNat":
			return nil, false
		}
		return pnVar{name: name}, true
	case pnTokLParen:
		p.next()
		inner, ok := p.parseExpr()
		if !ok {
			return nil, false
		}
		if p.peek().kind == pnTokColon {
			p.next()
			typ, ok := p.parseSimpleType()
			if !ok {
				return nil, false
			}
			inner = pnCast{inner: inner, targetType: typ}
		}
		if p.peek().kind != pnTokRParen {
			return nil, false
		}
		p.next()
		return inner, true
	case pnTokUpArrow:
		p.next()
		inner, ok := p.parseArgAtom()
		if !ok {
			return nil, false
		}
		return pnCast{inner: inner, targetType: "Int"}, true
	}
	return nil, false
}

// ============================================================================
// Statement Flattener, Hygiene & Shared AST Matchers
// ============================================================================

type pnIntroKind int

const (
	pnIntroVar pnIntroKind = iota
	pnIntroHyp
)

type pnIntroStep struct {
	kind pnIntroKind
	name string
	typ  string // for pnIntroVar ("Nat", "Int", "")
}

type pnHypAtom struct {
	prop pnProp
	term string // Lean proof term, e.g. "_pn_h0" or "_pn_h0.1.2"
}

type pnFlatStmt struct {
	steps  []pnIntroStep
	vars   map[string]string // var name -> "Nat" | "Int" | ""
	hyps   []pnHypAtom
	goal   pnProp
	prefix string // fresh hygiene prefix (e.g. "_pn", "_pn1", ...)
	used   map[string]bool
}

func pnCollectIdentsProp(p pnProp, used map[string]bool) {
	switch n := p.(type) {
	case pnForall:
		for _, b := range n.binders {
			used[b.name] = true
		}
		pnCollectIdentsProp(n.body, used)
	case pnExists:
		for _, b := range n.binders {
			used[b.name] = true
		}
		pnCollectIdentsProp(n.body, used)
	case pnImp:
		pnCollectIdentsProp(n.hyp, used)
		pnCollectIdentsProp(n.body, used)
	case pnIff:
		pnCollectIdentsProp(n.left, used)
		pnCollectIdentsProp(n.right, used)
	case pnAnd:
		pnCollectIdentsProp(n.left, used)
		pnCollectIdentsProp(n.right, used)
	case pnOr:
		pnCollectIdentsProp(n.left, used)
		pnCollectIdentsProp(n.right, used)
	case pnNot:
		pnCollectIdentsProp(n.inner, used)
	case pnCmp:
		pnCollectIdentsExpr(n.left, used)
		pnCollectIdentsExpr(n.right, used)
	case pnPred:
		used[n.name] = true
		for _, a := range n.args {
			pnCollectIdentsExpr(a, used)
		}
	}
}

func pnCollectIdentsExpr(e pnExpr, used map[string]bool) {
	switch n := e.(type) {
	case pnVar:
		used[n.name] = true
	case pnNeg:
		pnCollectIdentsExpr(n.inner, used)
	case pnBin:
		pnCollectIdentsExpr(n.left, used)
		pnCollectIdentsExpr(n.right, used)
	case pnCast:
		pnCollectIdentsExpr(n.inner, used)
	case pnCall:
		used[n.fn] = true
		for _, a := range n.args {
			pnCollectIdentsExpr(a, used)
		}
	}
}

func pnChooseFreshPrefix(used map[string]bool) string {
	for i := 0; ; i++ {
		cand := "_pn"
		if i > 0 {
			cand = fmt.Sprintf("_pn%d", i)
		}
		clash := false
		for id := range used {
			if id == cand || strings.HasPrefix(id, cand+"_") {
				clash = true
				break
			}
		}
		if !clash {
			return cand
		}
	}
}

func pnFlatten(root pnProp) (*pnFlatStmt, bool) {
	used := make(map[string]bool)
	pnCollectIdentsProp(root, used)
	pf := pnChooseFreshPrefix(used)

	flat := &pnFlatStmt{
		vars:   make(map[string]string),
		prefix: pf,
		used:   used,
	}

	hypIdx := 0
	var addHypAtoms func(p pnProp, term string)
	addHypAtoms = func(p pnProp, term string) {
		if a, ok := p.(pnAnd); ok {
			addHypAtoms(a.left, term+".1")
			addHypAtoms(a.right, term+".2")
			return
		}
		flat.hyps = append(flat.hyps, pnHypAtom{prop: p, term: term})
	}

	cur := root
	for {
		switch n := cur.(type) {
		case pnForall:
			for _, b := range n.binders {
				if _, dup := flat.vars[b.name]; dup {
					// Shadowed universal binder: decline for clarity & soundness.
					return nil, false
				}
				flat.vars[b.name] = b.typ
				flat.steps = append(flat.steps, pnIntroStep{kind: pnIntroVar, name: b.name, typ: b.typ})
			}
			cur = n.body
		case pnImp:
			hName := fmt.Sprintf("%s_h%d", pf, hypIdx)
			hypIdx++
			flat.steps = append(flat.steps, pnIntroStep{kind: pnIntroHyp, name: hName})
			addHypAtoms(n.hyp, hName)
			cur = n.body
		default:
			flat.goal = cur
			return flat, true
		}
	}
}

func (f *pnFlatStmt) isNatVar(name string) bool {
	t, ok := f.vars[name]
	return ok && (t == "Nat" || t == "")
}

func (f *pnFlatStmt) isIntVar(name string) bool {
	t, ok := f.vars[name]
	return ok && t == "Int"
}

func (f *pnFlatStmt) emitIntro() string {
	if len(f.steps) == 0 {
		return ""
	}
	names := make([]string, len(f.steps))
	for i, s := range f.steps {
		names[i] = s.name
	}
	return "intro " + strings.Join(names, " ") + "\n"
}

func (f *pnFlatStmt) findPrimeHyps() map[string]string {
	out := make(map[string]string)
	for _, h := range f.hyps {
		if pr, ok := h.prop.(pnPred); ok && pr.name == "NoetherPrime" && len(pr.args) == 1 {
			if v, ok := pr.args[0].(pnVar); ok && f.isNatVar(v.name) {
				if _, exists := out[v.name]; !exists {
					out[v.name] = h.term
				}
			}
		}
	}
	return out
}

func pnAsInt64(e pnExpr) (int64, bool) {
	switch n := e.(type) {
	case pnIntLit:
		if n.val.IsInt64() {
			return n.val.Int64(), true
		}
	case pnNeg:
		v, ok := pnAsInt64(n.inner)
		if ok {
			return -v, true
		}
	case pnCast:
		return pnAsInt64(n.inner)
	}
	return 0, false
}

func pnAsVarName(e pnExpr) (string, bool) {
	if v, ok := e.(pnVar); ok {
		return v.name, true
	}
	return "", false
}

// pnUnwrapIntCast unwraps `(e : Int)` / `Int.ofNat e` / `↑e` if present,
// returning the inner expression and whether an Int cast was seen.
func pnUnwrapIntCast(e pnExpr) (pnExpr, bool) {
	seen := false
	for {
		c, ok := e.(pnCast)
		if !ok || (c.targetType != "Int" && c.targetType != "") {
			break
		}
		seen = true
		e = c.inner
	}
	return e, seen
}

// pnMatchVarMinusConst checks if e is `v - c` where c is a positive int literal.
func pnMatchVarMinusConst(e pnExpr, varName string, c int64) bool {
	b, ok := e.(pnBin)
	if !ok || b.op != pnTokMinus {
		return false
	}
	v, okV := pnAsVarName(b.left)
	k, okK := pnAsInt64(b.right)
	return okV && okK && v == varName && k == c
}

// pnMatchVarModConst checks if e is `v % m` for positive constant m.
func pnMatchVarModConst(e pnExpr) (string, int64, bool) {
	b, ok := e.(pnBin)
	if !ok || b.op != pnTokPercent {
		return "", 0, false
	}
	v, okV := pnAsVarName(b.left)
	m, okM := pnAsInt64(b.right)
	if !okV || !okM || m <= 0 {
		return "", 0, false
	}
	return v, m, true
}

// pnMatchVarPowConst recognizes `v ^ e` or repeated multiplication `v * v * ... * v`
// (for Nat or Int-casted base), returning (varName, exp, wasIntCast, wasExpandedMul, ok).
func pnMatchVarPowConst(e pnExpr) (string, int64, bool, bool, bool) {
	// Direct cast wrapping a Nat power: ((p ^ e : Nat) : Int)
	if inner, cast := pnUnwrapIntCast(e); cast {
		if v, exp, _, expMul, ok := pnMatchVarPowConst(inner); ok {
			return v, exp, true, expMul, true
		}
	}
	if b, ok := e.(pnBin); ok {
		if b.op == pnTokCaret {
			exp, okE := pnAsInt64(b.right)
			if !okE || exp < 1 {
				return "", 0, false, false, false
			}
			inner, cast := pnUnwrapIntCast(b.left)
			if v, okV := pnAsVarName(inner); okV {
				return v, exp, cast, false, true
			}
			return "", 0, false, false, false
		}
		if b.op == pnTokStar {
			// Flatten chain of `*` of identical variable.
			var factors []pnExpr
			var collect func(pnExpr)
			collect = func(x pnExpr) {
				if m, ok := x.(pnBin); ok && m.op == pnTokStar {
					collect(m.left)
					collect(m.right)
					return
				}
				factors = append(factors, x)
			}
			collect(e)
			if len(factors) < 2 {
				return "", 0, false, false, false
			}
			firstInner, firstCast := pnUnwrapIntCast(factors[0])
			v0, okV := pnAsVarName(firstInner)
			if !okV {
				return "", 0, false, false, false
			}
			for _, f := range factors[1:] {
				fi, fc := pnUnwrapIntCast(f)
				vn, ok := pnAsVarName(fi)
				if !ok || vn != v0 || fc != firstCast {
					return "", 0, false, false, false
				}
			}
			return v0, int64(len(factors)), firstCast, true, true
		}
	}
	return "", 0, false, false, false
}

// pnMatchVarModEq checks `v % m = r` or `r = v % m`.
func pnMatchVarModEq(p pnProp) (string, int64, int64, bool) {
	c, ok := p.(pnCmp)
	if !ok || c.op != pnTokEq {
		return "", 0, 0, false
	}
	if v, m, ok := pnMatchVarModConst(c.left); ok {
		if r, okR := pnAsInt64(c.right); okR && r >= 0 {
			return v, m, r, true
		}
	}
	if v, m, ok := pnMatchVarModConst(c.right); ok {
		if r, okR := pnAsInt64(c.left); okR && r >= 0 {
			return v, m, r, true
		}
	}
	return "", 0, 0, false
}

// pnMatchNatBound checks if p is a constant lower bound on varName (`K ≤ v`, `K < v`, `v ≥ K`, `v > K`)
// or an explicit disequality `v ≠ r` / `r ≠ v`.
// Returns (lowerBound, hasLower, neqVal, hasNeq).
func pnMatchNatBound(p pnProp, varName string) (int64, bool, int64, bool) {
	if notP, ok := p.(pnNot); ok {
		if eq, ok := notP.inner.(pnCmp); ok && eq.op == pnTokEq {
			if v, okV := pnAsVarName(eq.left); okV && v == varName {
				if r, okR := pnAsInt64(eq.right); okR && r >= 0 {
					return 0, false, r, true
				}
			}
			if v, okV := pnAsVarName(eq.right); okV && v == varName {
				if r, okR := pnAsInt64(eq.left); okR && r >= 0 {
					return 0, false, r, true
				}
			}
		}
		return 0, false, 0, false
	}
	c, ok := p.(pnCmp)
	if !ok {
		return 0, false, 0, false
	}
	if c.op == pnTokNeq {
		if v, okV := pnAsVarName(c.left); okV && v == varName {
			if r, okR := pnAsInt64(c.right); okR && r >= 0 {
				return 0, false, r, true
			}
		}
		if v, okV := pnAsVarName(c.right); okV && v == varName {
			if r, okR := pnAsInt64(c.left); okR && r >= 0 {
				return 0, false, r, true
			}
		}
		return 0, false, 0, false
	}
	// Check K ≤ v, K < v
	if k, okK := pnAsInt64(c.left); okK && k >= 0 {
		if v, okV := pnAsVarName(c.right); okV && v == varName {
			switch c.op {
			case pnTokLe:
				return k, true, 0, false
			case pnTokLt:
				return k + 1, true, 0, false
			}
		}
	}
	// Check v ≥ K, v > K
	if v, okV := pnAsVarName(c.left); okV && v == varName {
		if k, okK := pnAsInt64(c.right); okK && k >= 0 {
			switch c.op {
			case pnTokGe:
				return k, true, 0, false
			case pnTokGt:
				return k + 1, true, 0, false
			}
		}
	}
	return 0, false, 0, false
}

// ============================================================================
// Engine 1: Extended Euclidean Bézout Identity over `Int`
// ============================================================================

type pnBezoutTerm struct {
	intVar string // existentially bound Int var (x or y)
	natVar string // universally bound Nat var (a or b)
	sign   int    // +1 or -1
}

// pnParseBezoutLinear parses `± x * (a : Int) ± y * (b : Int)` (with either factor order).
func pnParseBezoutLinear(e pnExpr, exSet map[string]bool, flat *pnFlatStmt) (pnBezoutTerm, pnBezoutTerm, bool) {
	b, ok := e.(pnBin)
	if !ok || (b.op != pnTokPlus && b.op != pnTokMinus) {
		return pnBezoutTerm{}, pnBezoutTerm{}, false
	}
	t1, ok1 := pnParseBezoutMono(b.left, 1, exSet, flat)
	s2 := 1
	if b.op == pnTokMinus {
		s2 = -1
	}
	t2, ok2 := pnParseBezoutMono(b.right, s2, exSet, flat)
	if !ok1 || !ok2 {
		return pnBezoutTerm{}, pnBezoutTerm{}, false
	}
	if t1.intVar == t2.intVar {
		return pnBezoutTerm{}, pnBezoutTerm{}, false
	}
	return t1, t2, true
}

func pnParseBezoutMono(e pnExpr, sign int, exSet map[string]bool, flat *pnFlatStmt) (pnBezoutTerm, bool) {
	for {
		if neg, ok := e.(pnNeg); ok {
			sign = -sign
			e = neg.inner
			continue
		}
		break
	}
	mul, ok := e.(pnBin)
	if !ok || mul.op != pnTokStar {
		return pnBezoutTerm{}, false
	}
	tryPair := func(ivExpr, nvExpr pnExpr) (pnBezoutTerm, bool) {
		iv, okI := pnAsVarName(ivExpr)
		if !okI || !exSet[iv] {
			return pnBezoutTerm{}, false
		}
		nvInner, _ := pnUnwrapIntCast(nvExpr)
		nv, okN := pnAsVarName(nvInner)
		if !okN || !flat.isNatVar(nv) {
			return pnBezoutTerm{}, false
		}
		return pnBezoutTerm{intVar: iv, natVar: nv, sign: sign}, true
	}
	if t, ok := tryPair(mul.left, mul.right); ok {
		return t, true
	}
	return tryPair(mul.right, mul.left)
}

func pnMatchGCDCall(e pnExpr, a, b string) (swapped bool, ok bool) {
	inner, _ := pnUnwrapIntCast(e)
	call, isCall := inner.(pnCall)
	if !isCall || call.fn != "Nat.gcd" || len(call.args) != 2 {
		return false, false
	}
	v0, ok0 := pnAsVarName(call.args[0])
	v1, ok1 := pnAsVarName(call.args[1])
	if !ok0 || !ok1 {
		return false, false
	}
	if v0 == a && v1 == b {
		return false, true
	}
	if v0 == b && v1 == a {
		return true, true
	}
	return false, false
}

func pnFindCoprimeHyp(flat *pnFlatStmt, a, b string) (term string, swapped bool, ok bool) {
	for _, h := range flat.hyps {
		if pr, isPr := h.prop.(pnPred); isPr && pr.name == "Nat.Coprime" && len(pr.args) == 2 {
			v0, ok0 := pnAsVarName(pr.args[0])
			v1, ok1 := pnAsVarName(pr.args[1])
			if ok0 && ok1 {
				if v0 == a && v1 == b {
					return h.term, false, true
				}
				if v0 == b && v1 == a {
					return h.term, true, true
				}
			}
		}
		if c, isCmp := h.prop.(pnCmp); isCmp && c.op == pnTokEq {
			if sw, okG := pnMatchGCDCall(c.left, a, b); okG {
				if k, okK := pnAsInt64(c.right); okK && k == 1 {
					return h.term, sw, true
				}
			}
			if sw, okG := pnMatchGCDCall(c.right, a, b); okG {
				if k, okK := pnAsInt64(c.left); okK && k == 1 {
					return h.term, sw, true
				}
			}
		}
	}
	return "", false, false
}

func pnFindGCDDvdHyp(flat *pnFlatStmt, a, b, cVar string) (term string, swapped bool, isInt bool, ok bool) {
	for _, h := range flat.hyps {
		cmp, isCmp := h.prop.(pnCmp)
		if !isCmp || cmp.op != pnTokDvd {
			continue
		}
		sw, okG := pnMatchGCDCall(cmp.left, a, b)
		if !okG {
			continue
		}
		_, lhsInt := pnUnwrapIntCast(cmp.left)
		rInner, _ := pnUnwrapIntCast(cmp.right)
		rv, okR := pnAsVarName(rInner)
		if okR && rv == cVar {
			return h.term, sw, lhsInt || flat.isIntVar(cVar), true
		}
	}
	return "", false, false, false
}

func pnSynthBezout(flat *pnFlatStmt) (string, bool) {
	// Extract exactly 2 existential Int binders (possibly nested `∃ x : Int, ∃ y : Int, ...`).
	var exBinders []pnBinder
	cur := flat.goal
	for {
		ex, ok := cur.(pnExists)
		if !ok {
			break
		}
		exBinders = append(exBinders, ex.binders...)
		cur = ex.body
	}
	if len(exBinders) != 2 {
		return "", false
	}
	// Soundness: BOTH existential witnesses MUST be Int (Bézout is false over Nat!).
	if exBinders[0].typ != "Int" || exBinders[1].typ != "Int" {
		return "", false
	}
	if exBinders[0].name == exBinders[1].name {
		return "", false
	}
	// Soundness: reject existential binders that shadow universally bound variables.
	if _, shadowed := flat.vars[exBinders[0].name]; shadowed {
		return "", false
	}
	if _, shadowed := flat.vars[exBinders[1].name]; shadowed {
		return "", false
	}
	exSet := map[string]bool{exBinders[0].name: true, exBinders[1].name: true}

	eq, ok := cur.(pnCmp)
	if !ok || eq.op != pnTokEq {
		return "", false
	}

	var t1, t2 pnBezoutTerm
	var rhsExpr pnExpr
	if a1, a2, okL := pnParseBezoutLinear(eq.left, exSet, flat); okL {
		t1, t2, rhsExpr = a1, a2, eq.right
	} else if a1, a2, okR := pnParseBezoutLinear(eq.right, exSet, flat); okR {
		t1, t2, rhsExpr = a1, a2, eq.left
	} else {
		return "", false
	}

	aVar := t1.natVar
	bVar := t2.natVar
	pf := flat.prefix

	// Classify the target RHS expression:
	//   mode 0: (Nat.gcd a b : Int) [or commuted]
	//   mode 1: 1 (requires coprimality hypothesis!)
	//   mode 2: (c : Int) or c : Int (requires Nat.gcd a b ∣ c or coprimality!)
	type bezMode int
	const (
		bezModeGCD bezMode = iota
		bezModeOne
		bezModeMultVar
	)
	var mode bezMode
	var copTerm string
	var copSwapped bool
	var dvdTerm string
	var dvdSwapped bool
	var dvdIsInt bool
	var targetVar string
	var targetIsIntVar bool

	if _, okG := pnMatchGCDCall(rhsExpr, aVar, bVar); okG {
		mode = bezModeGCD
	} else if k, okK := pnAsInt64(rhsExpr); okK && k == 1 {
		ct, sw, okC := pnFindCoprimeHyp(flat, aVar, bVar)
		if !okC {
			return "", false
		}
		mode = bezModeOne
		copTerm = ct
		copSwapped = sw
	} else {
		rInner, _ := pnUnwrapIntCast(rhsExpr)
		rv, okR := pnAsVarName(rInner)
		if !okR || exSet[rv] || (!flat.isNatVar(rv) && !flat.isIntVar(rv)) {
			return "", false
		}
		targetVar = rv
		targetIsIntVar = flat.isIntVar(rv)
		if dt, sw, isI, okD := pnFindGCDDvdHyp(flat, aVar, bVar, rv); okD {
			mode = bezModeMultVar
			dvdTerm = dt
			dvdSwapped = sw
			dvdIsInt = isI
		} else if ct, sw, okC := pnFindCoprimeHyp(flat, aVar, bVar); okC {
			mode = bezModeMultVar
			copTerm = ct
			copSwapped = sw
		} else {
			return "", false
		}
	}

	var sb strings.Builder
	sb.WriteString(flat.emitIntro())

	// Core self-contained strong-induction Extended Euclidean Bézout lemma.
	fmt.Fprintf(&sb, "have %s_bez : ∀ %s_b %s_a : Nat, ∃ %s_x %s_y : Int, (Nat.gcd %s_a %s_b : Int) = %s_x * (%s_a : Int) + %s_y * (%s_b : Int) := by\n",
		pf, pf, pf, pf, pf, pf, pf, pf, pf, pf, pf)
	fmt.Fprintf(&sb, "  intro %s_b\n", pf)
	fmt.Fprintf(&sb, "  induction %s_b using Nat.strongRecOn with\n", pf)
	fmt.Fprintf(&sb, "  | ind %s_b %s_ih =>\n", pf, pf)
	fmt.Fprintf(&sb, "    intro %s_a\n", pf)
	fmt.Fprintf(&sb, "    by_cases %s_hb : %s_b = 0\n", pf, pf)
	fmt.Fprintf(&sb, "    · subst %s_hb\n", pf)
	fmt.Fprintf(&sb, "      refine ⟨1, 0, ?_⟩\n")
	fmt.Fprintf(&sb, "      simp\n")
	fmt.Fprintf(&sb, "    · have %s_hlt : %s_a %% %s_b < %s_b := Nat.mod_lt %s_a (Nat.pos_of_ne_zero %s_hb)\n", pf, pf, pf, pf, pf, pf)
	fmt.Fprintf(&sb, "      rcases %s_ih (%s_a %% %s_b) %s_hlt %s_b with ⟨%s_x, %s_y, %s_hxy⟩\n", pf, pf, pf, pf, pf, pf, pf, pf)
	fmt.Fprintf(&sb, "      refine ⟨%s_y, %s_x - %s_y * ((%s_a / %s_b : Nat) : Int), ?_⟩\n", pf, pf, pf, pf, pf)
	fmt.Fprintf(&sb, "      have %s_hg : Nat.gcd %s_a %s_b = Nat.gcd %s_b (%s_a %% %s_b) := by\n", pf, pf, pf, pf, pf, pf)
	fmt.Fprintf(&sb, "        rw [Nat.gcd_comm, Nat.gcd_rec, Nat.gcd_comm]\n")
	fmt.Fprintf(&sb, "      have %s_hd : (%s_a : Int) = (%s_b : Int) * ((%s_a / %s_b : Nat) : Int) + ((%s_a %% %s_b : Nat) : Int) := by\n", pf, pf, pf, pf, pf, pf, pf)
	fmt.Fprintf(&sb, "        have %s_h := Nat.div_add_mod %s_a %s_b\n", pf, pf, pf)
	fmt.Fprintf(&sb, "        omega\n")
	fmt.Fprintf(&sb, "      rw [%s_hg, %s_hxy, %s_hd]\n", pf, pf, pf)
	fmt.Fprintf(&sb, "      grind\n")

	fmt.Fprintf(&sb, "rcases %s_bez %s %s with ⟨%s_bx, %s_by, %s_hbez⟩\n", pf, bVar, aVar, pf, pf, pf)

	signed := func(expr string, sign int) string {
		if sign < 0 {
			return fmt.Sprintf("(-(%s))", expr)
		}
		return expr
	}

	var wForT1, wForT2 string
	switch mode {
	case bezModeGCD:
		wForT1 = signed(pf+"_bx", t1.sign)
		wForT2 = signed(pf+"_by", t2.sign)
		w0, w1 := wForT1, wForT2
		if exBinders[0].name == t2.intVar {
			w0, w1 = wForT2, wForT1
		}
		fmt.Fprintf(&sb, "have %s_gcomm : Nat.gcd %s %s = Nat.gcd %s %s := Nat.gcd_comm %s %s\n", pf, bVar, aVar, aVar, bVar, bVar, aVar)
		fmt.Fprintf(&sb, "refine ⟨%s, %s, ?_⟩\n", w0, w1)
		fmt.Fprintf(&sb, "grind\n")

	case bezModeOne:
		fmt.Fprintf(&sb, "have %s_hg1 : Nat.gcd %s %s = 1 := by\n", pf, aVar, bVar)
		if copSwapped {
			fmt.Fprintf(&sb, "  rw [Nat.gcd_comm]\n")
		}
		fmt.Fprintf(&sb, "  have %s_hc := %s\n", pf, copTerm)
		fmt.Fprintf(&sb, "  try dsimp [Nat.Coprime] at %s_hc\n", pf)
		fmt.Fprintf(&sb, "  omega\n")
		fmt.Fprintf(&sb, "rw [%s_hg1] at %s_hbez\n", pf, pf)
		wForT1 = signed(pf+"_bx", t1.sign)
		wForT2 = signed(pf+"_by", t2.sign)
		w0, w1 := wForT1, wForT2
		if exBinders[0].name == t2.intVar {
			w0, w1 = wForT2, wForT1
		}
		fmt.Fprintf(&sb, "refine ⟨%s, %s, ?_⟩\n", w0, w1)
		fmt.Fprintf(&sb, "grind\n")

	case bezModeMultVar:
		if copTerm != "" {
			fmt.Fprintf(&sb, "have %s_hg1 : Nat.gcd %s %s = 1 := by\n", pf, aVar, bVar)
			if copSwapped {
				fmt.Fprintf(&sb, "  rw [Nat.gcd_comm]\n")
			}
			fmt.Fprintf(&sb, "  have %s_hc := %s\n", pf, copTerm)
			fmt.Fprintf(&sb, "  try dsimp [Nat.Coprime] at %s_hc\n", pf)
			fmt.Fprintf(&sb, "  omega\n")
			fmt.Fprintf(&sb, "rw [%s_hg1] at %s_hbez\n", pf, pf)
			cInt := targetVar
			if !targetIsIntVar {
				cInt = fmt.Sprintf("(%s : Int)", targetVar)
			}
			wForT1 = signed(fmt.Sprintf("%s_bx * %s", pf, cInt), t1.sign)
			wForT2 = signed(fmt.Sprintf("%s_by * %s", pf, cInt), t2.sign)
			w0, w1 := wForT1, wForT2
			if exBinders[0].name == t2.intVar {
				w0, w1 = wForT2, wForT1
			}
			fmt.Fprintf(&sb, "refine ⟨%s, %s, ?_⟩\n", w0, w1)
			fmt.Fprintf(&sb, "grind\n")
		} else {
			fmt.Fprintf(&sb, "have %s_hdvd := %s\n", pf, dvdTerm)
			if dvdSwapped {
				fmt.Fprintf(&sb, "rw [Nat.gcd_comm] at %s_hdvd\n", pf)
			}
			if dvdIsInt {
				fmt.Fprintf(&sb, "rcases %s_hdvd with ⟨%s_k, %s_hk⟩\n", pf, pf, pf)
				wForT1 = signed(fmt.Sprintf("%s_bx * %s_k", pf, pf), t1.sign)
				wForT2 = signed(fmt.Sprintf("%s_by * %s_k", pf, pf), t2.sign)
				w0, w1 := wForT1, wForT2
				if exBinders[0].name == t2.intVar {
					w0, w1 = wForT2, wForT1
				}
				fmt.Fprintf(&sb, "refine ⟨%s, %s, ?_⟩\n", w0, w1)
				fmt.Fprintf(&sb, "grind\n")
			} else {
				fmt.Fprintf(&sb, "rcases %s_hdvd with ⟨%s_k, %s_hk⟩\n", pf, pf, pf)
				fmt.Fprintf(&sb, "have %s_hki : (%s : Int) = (Nat.gcd %s %s : Int) * (%s_k : Int) := by\n", pf, targetVar, aVar, bVar, pf)
				fmt.Fprintf(&sb, "  rw [%s_hk, Int.natCast_mul]\n", pf)
				wForT1 = signed(fmt.Sprintf("%s_bx * (%s_k : Int)", pf, pf), t1.sign)
				wForT2 = signed(fmt.Sprintf("%s_by * (%s_k : Int)", pf, pf), t2.sign)
				w0, w1 := wForT1, wForT2
				if exBinders[0].name == t2.intVar {
					w0, w1 = wForT2, wForT1
				}
				fmt.Fprintf(&sb, "refine ⟨%s, %s, ?_⟩\n", w0, w1)
				fmt.Fprintf(&sb, "grind\n")
			}
		}
	}

	return strings.TrimRight(sb.String(), "\n"), true
}

// ============================================================================
// Shared Pure Core Lean 4 Prime/Binomial/FLT Proof Block Generators
// ============================================================================

func pnEmitEuclidBlock(sb *strings.Builder, pf, pVar, hpTerm string) {
	fmt.Fprintf(sb, "have %s_p2 : 2 ≤ %s := (%s).1\n", pf, pVar, hpTerm)
	fmt.Fprintf(sb, "have %s_euclid : ∀ %s_x %s_y : Nat, %s ∣ %s_x * %s_y → %s ∣ %s_x ∨ %s ∣ %s_y := by\n",
		pf, pf, pf, pVar, pf, pf, pVar, pf, pVar, pf)
	fmt.Fprintf(sb, "  intro %s_x %s_y %s_hdvd\n", pf, pf, pf)
	fmt.Fprintf(sb, "  rcases (%s).2 (Nat.gcd %s %s_x) (Nat.gcd_dvd_left %s %s_x) with %s_h1 | %s_heq\n",
		hpTerm, pVar, pf, pVar, pf, pf, pf)
	fmt.Fprintf(sb, "  · exact Or.inr (Nat.Coprime.dvd_of_dvd_mul_left %s_h1 %s_hdvd)\n", pf, pf)
	fmt.Fprintf(sb, "  · exact Or.inl (by rw [← %s_heq]; exact Nat.gcd_dvd_right %s %s_x)\n", pf, pVar, pf)
}

// pnEmitFreshmanFLTBlock emits self-contained pure-core Lean 4 proofs of:
//   - <pf>_euclid
//   - <pf>_freshman_eq : ∀ x y, ∃ q, (x + y) ^ p = x ^ p + y ^ p + p * q
//   - <pf>_freshman    : ∀ x y, ((x + y) ^ p) % p = (x ^ p + y ^ p) % p
//   - <pf>_flt         : ∀ a, (a ^ p) % p = a % p              (if needFLT || needFLT1)
//   - <pf>_flt1        : ∀ a, ¬(p ∣ a) → (a ^ (p - 1)) % p = 1 (if needFLT1)
//
// Uses local Nat.rec definitions so it works even when `noetherChoose`/`noetherSum`
// are NOT present in the statement preamble.
func pnEmitFreshmanFLTBlock(sb *strings.Builder, pf, pVar, hpTerm string, needFLT, needFLT1 bool) {
	pnEmitEuclidBlock(sb, pf, pVar, hpTerm)
	fmt.Fprintf(sb, "let %s_ch : Nat → Nat → Nat :=\n", pf)
	fmt.Fprintf(sb, "  Nat.rec (fun %s_k => match %s_k with | 0 => 1 | _ + 1 => 0)\n", pf, pf)
	fmt.Fprintf(sb, "    (fun _ %s_ih %s_k => match %s_k with | 0 => 1 | %s_j + 1 => %s_ih %s_j + %s_ih (%s_j + 1))\n",
		pf, pf, pf, pf, pf, pf, pf, pf)
	fmt.Fprintf(sb, "have %s_ch0 : ∀ %s_n : Nat, %s_ch %s_n 0 = 1 := by intro %s_n; cases %s_n <;> rfl\n",
		pf, pf, pf, pf, pf, pf)
	fmt.Fprintf(sb, "have %s_chgt : ∀ %s_n %s_k : Nat, %s_n < %s_k → %s_ch %s_n %s_k = 0 := by\n",
		pf, pf, pf, pf, pf, pf, pf, pf)
	fmt.Fprintf(sb, "  intro %s_n\n", pf)
	fmt.Fprintf(sb, "  induction %s_n with\n", pf)
	fmt.Fprintf(sb, "  | zero => intro %s_k %s_hk; cases %s_k with | zero => omega | succ %s_m => rfl\n", pf, pf, pf, pf)
	fmt.Fprintf(sb, "  | succ %s_m %s_ih =>\n", pf, pf)
	fmt.Fprintf(sb, "    intro %s_k %s_hk\n", pf, pf)
	fmt.Fprintf(sb, "    cases %s_k with\n", pf)
	fmt.Fprintf(sb, "    | zero => omega\n")
	fmt.Fprintf(sb, "    | succ %s_j =>\n", pf)
	fmt.Fprintf(sb, "      show %s_ch %s_m %s_j + %s_ch %s_m (%s_j + 1) = 0\n", pf, pf, pf, pf, pf, pf)
	fmt.Fprintf(sb, "      rw [%s_ih %s_j (by omega), %s_ih (%s_j + 1) (by omega)]\n", pf, pf, pf, pf)
	fmt.Fprintf(sb, "have %s_chself : ∀ %s_n : Nat, %s_ch %s_n %s_n = 1 := by\n", pf, pf, pf, pf, pf)
	fmt.Fprintf(sb, "  intro %s_n\n", pf)
	fmt.Fprintf(sb, "  induction %s_n with\n", pf)
	fmt.Fprintf(sb, "  | zero => rfl\n")
	fmt.Fprintf(sb, "  | succ %s_m %s_ih =>\n", pf, pf)
	fmt.Fprintf(sb, "    show %s_ch %s_m %s_m + %s_ch %s_m (%s_m + 1) = 1\n", pf, pf, pf, pf, pf, pf)
	fmt.Fprintf(sb, "    rw [%s_ih, %s_chgt %s_m (%s_m + 1) (by omega)]\n", pf, pf, pf, pf)
	fmt.Fprintf(sb, "have %s_abs : ∀ %s_n %s_k : Nat, (%s_k + 1) * %s_ch (%s_n + 1) (%s_k + 1) = (%s_n + 1) * %s_ch %s_n %s_k := by\n",
		pf, pf, pf, pf, pf, pf, pf, pf, pf, pf, pf)
	fmt.Fprintf(sb, "  intro %s_n\n", pf)
	fmt.Fprintf(sb, "  induction %s_n with\n", pf)
	fmt.Fprintf(sb, "  | zero =>\n")
	fmt.Fprintf(sb, "    intro %s_k\n", pf)
	fmt.Fprintf(sb, "    cases %s_k with\n", pf)
	fmt.Fprintf(sb, "    | zero => rfl\n")
	fmt.Fprintf(sb, "    | succ %s_j =>\n", pf)
	fmt.Fprintf(sb, "      have %s_hz1 : %s_ch (0 + 1) (%s_j + 1 + 1) = 0 := %s_chgt 1 (%s_j + 2) (by omega)\n", pf, pf, pf, pf, pf)
	fmt.Fprintf(sb, "      have %s_hz2 : %s_ch 0 (%s_j + 1) = 0 := rfl\n", pf, pf, pf)
	fmt.Fprintf(sb, "      rw [%s_hz1, %s_hz2]\n", pf, pf)
	fmt.Fprintf(sb, "      simp\n")
	fmt.Fprintf(sb, "  | succ %s_m %s_ih =>\n", pf, pf)
	fmt.Fprintf(sb, "    intro %s_k\n", pf)
	fmt.Fprintf(sb, "    cases %s_k with\n", pf)
	fmt.Fprintf(sb, "    | zero =>\n")
	fmt.Fprintf(sb, "      have %s_h1 : %s_ch (%s_m + 1 + 1) (0 + 1) = %s_ch (%s_m + 1) 0 + %s_ch (%s_m + 1) (0 + 1) := rfl\n",
		pf, pf, pf, pf, pf, pf, pf)
	fmt.Fprintf(sb, "      have %s_h2 := %s_ih 0\n", pf, pf)
	fmt.Fprintf(sb, "      have %s_h3 := %s_ch0 (%s_m + 1)\n", pf, pf, pf)
	fmt.Fprintf(sb, "      have %s_h4 := %s_ch0 %s_m\n", pf, pf, pf)
	fmt.Fprintf(sb, "      grind\n")
	fmt.Fprintf(sb, "    | succ %s_j =>\n", pf)
	fmt.Fprintf(sb, "      have %s_hpasc : %s_ch (%s_m + 1 + 1) (%s_j + 1 + 1) = %s_ch (%s_m + 1) (%s_j + 1) + %s_ch (%s_m + 1) (%s_j + 1 + 1) := rfl\n",
		pf, pf, pf, pf, pf, pf, pf, pf, pf, pf)
	fmt.Fprintf(sb, "      have %s_hpasc2 : %s_ch (%s_m + 1) (%s_j + 1) = %s_ch %s_m %s_j + %s_ch %s_m (%s_j + 1) := rfl\n",
		pf, pf, pf, pf, pf, pf, pf, pf, pf, pf)
	fmt.Fprintf(sb, "      have %s_h1 := %s_ih %s_j\n", pf, pf, pf)
	fmt.Fprintf(sb, "      have %s_h2 := %s_ih (%s_j + 1)\n", pf, pf, pf)
	fmt.Fprintf(sb, "      grind\n")
	fmt.Fprintf(sb, "have %s_pdvd_ch : ∀ %s_k : Nat, 0 < %s_k → %s_k < %s → %s ∣ %s_ch %s %s_k := by\n",
		pf, pf, pf, pf, pVar, pVar, pf, pVar, pf)
	fmt.Fprintf(sb, "  intro %s_k %s_hk0 %s_hkp\n", pf, pf, pf)
	fmt.Fprintf(sb, "  have %s_heq : %s_k * %s_ch %s %s_k = %s * %s_ch (%s - 1) (%s_k - 1) := by\n",
		pf, pf, pf, pVar, pf, pVar, pf, pVar, pf)
	fmt.Fprintf(sb, "    have %s_h := %s_abs (%s - 1) (%s_k - 1)\n", pf, pf, pVar, pf)
	fmt.Fprintf(sb, "    have %s_hp1 : %s - 1 + 1 = %s := by omega\n", pf, pVar, pVar)
	fmt.Fprintf(sb, "    have %s_hk1 : %s_k - 1 + 1 = %s_k := by omega\n", pf, pf, pf)
	fmt.Fprintf(sb, "    rw [%s_hp1, %s_hk1] at %s_h\n", pf, pf, pf)
	fmt.Fprintf(sb, "    exact %s_h\n", pf)
	fmt.Fprintf(sb, "  rcases %s_euclid %s_k (%s_ch %s %s_k) ⟨%s_ch (%s - 1) (%s_k - 1), %s_heq⟩ with %s_hpk | %s_hpch\n",
		pf, pf, pf, pVar, pf, pf, pVar, pf, pf, pf, pf)
	fmt.Fprintf(sb, "  · have %s_hle := Nat.le_of_dvd %s_hk0 %s_hpk\n", pf, pf, pf)
	fmt.Fprintf(sb, "    omega\n")
	fmt.Fprintf(sb, "  · exact %s_hpch\n", pf)
	fmt.Fprintf(sb, "let %s_sum : (Nat → Nat) → Nat → Nat := fun %s_f => Nat.rec 0 (fun %s_n %s_acc => %s_acc + %s_f %s_n)\n",
		pf, pf, pf, pf, pf, pf, pf)
	fmt.Fprintf(sb, "have %s_sum_add : ∀ (%s_f %s_g : Nat → Nat) (%s_n : Nat), %s_sum (fun %s_i => %s_f %s_i + %s_g %s_i) %s_n = %s_sum %s_f %s_n + %s_sum %s_g %s_n := by\n",
		pf, pf, pf, pf, pf, pf, pf, pf, pf, pf, pf, pf, pf, pf, pf, pf, pf)
	fmt.Fprintf(sb, "  intro %s_f %s_g %s_n\n", pf, pf, pf)
	fmt.Fprintf(sb, "  induction %s_n with\n", pf)
	fmt.Fprintf(sb, "  | zero => rfl\n")
	fmt.Fprintf(sb, "  | succ %s_m %s_ih =>\n", pf, pf)
	fmt.Fprintf(sb, "    show %s_sum (fun %s_i => %s_f %s_i + %s_g %s_i) %s_m + (%s_f %s_m + %s_g %s_m) = (%s_sum %s_f %s_m + %s_f %s_m) + (%s_sum %s_g %s_m + %s_g %s_m)\n",
		pf, pf, pf, pf, pf, pf, pf, pf, pf, pf, pf, pf, pf, pf, pf, pf, pf, pf, pf, pf, pf)
	fmt.Fprintf(sb, "    omega\n")
	fmt.Fprintf(sb, "have %s_sum_scale : ∀ (%s_c : Nat) (%s_f : Nat → Nat) (%s_n : Nat), %s_sum (fun %s_i => %s_c * %s_f %s_i) %s_n = %s_c * %s_sum %s_f %s_n := by\n",
		pf, pf, pf, pf, pf, pf, pf, pf, pf, pf, pf, pf, pf, pf)
	fmt.Fprintf(sb, "  intro %s_c %s_f %s_n\n", pf, pf, pf)
	fmt.Fprintf(sb, "  induction %s_n with\n", pf)
	fmt.Fprintf(sb, "  | zero => show 0 = %s_c * 0; omega\n", pf)
	fmt.Fprintf(sb, "  | succ %s_m %s_ih =>\n", pf, pf)
	fmt.Fprintf(sb, "    show %s_sum (fun %s_i => %s_c * %s_f %s_i) %s_m + %s_c * %s_f %s_m = %s_c * (%s_sum %s_f %s_m + %s_f %s_m)\n",
		pf, pf, pf, pf, pf, pf, pf, pf, pf, pf, pf, pf, pf, pf, pf)
	fmt.Fprintf(sb, "    rw [%s_ih, Nat.mul_add]\n", pf)
	fmt.Fprintf(sb, "have %s_sum_congr : ∀ (%s_f %s_g : Nat → Nat) (%s_n : Nat), (∀ %s_i, %s_i < %s_n → %s_f %s_i = %s_g %s_i) → %s_sum %s_f %s_n = %s_sum %s_g %s_n := by\n",
		pf, pf, pf, pf, pf, pf, pf, pf, pf, pf, pf, pf, pf, pf, pf, pf, pf)
	fmt.Fprintf(sb, "  intro %s_f %s_g %s_n %s_hc\n", pf, pf, pf, pf)
	fmt.Fprintf(sb, "  induction %s_n with\n", pf)
	fmt.Fprintf(sb, "  | zero => rfl\n")
	fmt.Fprintf(sb, "  | succ %s_m %s_ih =>\n", pf, pf)
	fmt.Fprintf(sb, "    show %s_sum %s_f %s_m + %s_f %s_m = %s_sum %s_g %s_m + %s_g %s_m\n",
		pf, pf, pf, pf, pf, pf, pf, pf, pf, pf)
	fmt.Fprintf(sb, "    rw [%s_ih (fun %s_i %s_hi => %s_hc %s_i (by omega)), %s_hc %s_m (by omega)]\n",
		pf, pf, pf, pf, pf, pf, pf)
	fmt.Fprintf(sb, "have %s_sum_shift : ∀ (%s_f : Nat → Nat) (%s_n : Nat), %s_sum %s_f (%s_n + 1) = %s_f 0 + %s_sum (fun %s_i => %s_f (%s_i + 1)) %s_n := by\n",
		pf, pf, pf, pf, pf, pf, pf, pf, pf, pf, pf, pf)
	fmt.Fprintf(sb, "  intro %s_f %s_n\n", pf, pf)
	fmt.Fprintf(sb, "  induction %s_n with\n", pf)
	fmt.Fprintf(sb, "  | zero => show 0 + %s_f 0 = %s_f 0 + 0; omega\n", pf, pf)
	fmt.Fprintf(sb, "  | succ %s_m %s_ih =>\n", pf, pf)
	fmt.Fprintf(sb, "    show %s_sum %s_f (%s_m + 1) + %s_f (%s_m + 1) = %s_f 0 + (%s_sum (fun %s_i => %s_f (%s_i + 1)) %s_m + %s_f (%s_m + 1))\n",
		pf, pf, pf, pf, pf, pf, pf, pf, pf, pf, pf, pf, pf)
	fmt.Fprintf(sb, "    omega\n")
	fmt.Fprintf(sb, "have %s_binom : ∀ (%s_x %s_y %s_n : Nat), (%s_x + %s_y) ^ %s_n = %s_sum (fun %s_k => %s_ch %s_n %s_k * %s_x ^ (%s_n - %s_k) * %s_y ^ %s_k) (%s_n + 1) := by\n",
		pf, pf, pf, pf, pf, pf, pf, pf, pf, pf, pf, pf, pf, pf, pf, pf, pf, pf)
	fmt.Fprintf(sb, "  intro %s_x %s_y %s_n\n", pf, pf, pf)
	fmt.Fprintf(sb, "  induction %s_n with\n", pf)
	fmt.Fprintf(sb, "  | zero => show 1 = 0 + 1 * 1 * 1; omega\n")
	fmt.Fprintf(sb, "  | succ %s_m %s_ih =>\n", pf, pf)
	fmt.Fprintf(sb, "    have %s_hl : (%s_x + %s_y) ^ (%s_m + 1) = %s_x * (%s_x + %s_y) ^ %s_m + %s_y * (%s_x + %s_y) ^ %s_m := by\n",
		pf, pf, pf, pf, pf, pf, pf, pf, pf, pf, pf, pf)
	fmt.Fprintf(sb, "      rw [Nat.pow_succ]\n")
	fmt.Fprintf(sb, "      grind\n")
	fmt.Fprintf(sb, "    have %s_hsx := %s_sum_scale %s_x (fun %s_k => %s_ch %s_m %s_k * %s_x ^ (%s_m - %s_k) * %s_y ^ %s_k) (%s_m + 1)\n",
		pf, pf, pf, pf, pf, pf, pf, pf, pf, pf, pf, pf, pf)
	fmt.Fprintf(sb, "    have %s_hsy := %s_sum_scale %s_y (fun %s_k => %s_ch %s_m %s_k * %s_x ^ (%s_m - %s_k) * %s_y ^ %s_k) (%s_m + 1)\n",
		pf, pf, pf, pf, pf, pf, pf, pf, pf, pf, pf, pf, pf)
	fmt.Fprintf(sb, "    rw [%s_hl, %s_ih, ← %s_hsx, ← %s_hsy]\n", pf, pf, pf, pf)
	fmt.Fprintf(sb, "    have %s_hr_split : %s_sum (fun %s_k => %s_ch (%s_m + 1) %s_k * %s_x ^ (%s_m + 1 - %s_k) * %s_y ^ %s_k) (%s_m + 1 + 1) =\n",
		pf, pf, pf, pf, pf, pf, pf, pf, pf, pf, pf, pf)
	fmt.Fprintf(sb, "        %s_x ^ (%s_m + 1) + %s_sum (fun %s_j => %s_ch (%s_m + 1) (%s_j + 1) * %s_x ^ (%s_m - %s_j) * %s_y ^ (%s_j + 1)) %s_m + %s_y ^ (%s_m + 1) := by\n",
		pf, pf, pf, pf, pf, pf, pf, pf, pf, pf, pf, pf, pf, pf, pf)
	fmt.Fprintf(sb, "      have %s_hlast : %s_sum (fun %s_k => %s_ch (%s_m + 1) %s_k * %s_x ^ (%s_m + 1 - %s_k) * %s_y ^ %s_k) (%s_m + 1 + 1) =\n",
		pf, pf, pf, pf, pf, pf, pf, pf, pf, pf, pf, pf)
	fmt.Fprintf(sb, "          %s_sum (fun %s_k => %s_ch (%s_m + 1) %s_k * %s_x ^ (%s_m + 1 - %s_k) * %s_y ^ %s_k) (%s_m + 1) + %s_ch (%s_m + 1) (%s_m + 1) * %s_x ^ (%s_m + 1 - (%s_m + 1)) * %s_y ^ (%s_m + 1) := rfl\n",
		pf, pf, pf, pf, pf, pf, pf, pf, pf, pf, pf, pf, pf, pf, pf, pf, pf, pf, pf)
	fmt.Fprintf(sb, "      have %s_hsh := %s_sum_shift (fun %s_k => %s_ch (%s_m + 1) %s_k * %s_x ^ (%s_m + 1 - %s_k) * %s_y ^ %s_k) %s_m\n",
		pf, pf, pf, pf, pf, pf, pf, pf, pf, pf, pf, pf)
	fmt.Fprintf(sb, "      rw [%s_hlast, %s_chself (%s_m + 1), Nat.sub_self, %s_hsh]\n", pf, pf, pf, pf)
	fmt.Fprintf(sb, "      have %s_hc : %s_sum (fun %s_i => %s_ch (%s_m + 1) (%s_i + 1) * %s_x ^ (%s_m + 1 - (%s_i + 1)) * %s_y ^ (%s_i + 1)) %s_m =\n",
		pf, pf, pf, pf, pf, pf, pf, pf, pf, pf, pf, pf)
	fmt.Fprintf(sb, "          %s_sum (fun %s_j => %s_ch (%s_m + 1) (%s_j + 1) * %s_x ^ (%s_m - %s_j) * %s_y ^ (%s_j + 1)) %s_m :=\n",
		pf, pf, pf, pf, pf, pf, pf, pf, pf, pf, pf)
	fmt.Fprintf(sb, "        %s_sum_congr _ _ _ (fun %s_i _ => by\n", pf, pf)
	fmt.Fprintf(sb, "          have %s_hs : %s_m + 1 - (%s_i + 1) = %s_m - %s_i := by omega\n", pf, pf, pf, pf, pf)
	fmt.Fprintf(sb, "          rw [%s_hs])\n", pf)
	fmt.Fprintf(sb, "      rw [%s_hc, %s_ch0 (%s_m + 1)]\n", pf, pf, pf)
	fmt.Fprintf(sb, "      simp [Nat.pow_zero]\n")
	fmt.Fprintf(sb, "    have %s_ha_split : %s_sum (fun %s_k => %s_x * (%s_ch %s_m %s_k * %s_x ^ (%s_m - %s_k) * %s_y ^ %s_k)) (%s_m + 1) =\n",
		pf, pf, pf, pf, pf, pf, pf, pf, pf, pf, pf, pf, pf)
	fmt.Fprintf(sb, "        %s_x ^ (%s_m + 1) + %s_sum (fun %s_j => %s_ch %s_m (%s_j + 1) * %s_x ^ (%s_m - %s_j) * %s_y ^ (%s_j + 1)) %s_m := by\n",
		pf, pf, pf, pf, pf, pf, pf, pf, pf, pf, pf, pf, pf)
	fmt.Fprintf(sb, "      have %s_hsh := %s_sum_shift (fun %s_k => %s_x * (%s_ch %s_m %s_k * %s_x ^ (%s_m - %s_k) * %s_y ^ %s_k)) %s_m\n",
		pf, pf, pf, pf, pf, pf, pf, pf, pf, pf, pf, pf, pf)
	fmt.Fprintf(sb, "      rw [%s_hsh, %s_ch0 %s_m]\n", pf, pf, pf)
	fmt.Fprintf(sb, "      have %s_h0 : %s_x * (1 * %s_x ^ (%s_m - 0) * %s_y ^ 0) = %s_x ^ (%s_m + 1) := by\n",
		pf, pf, pf, pf, pf, pf, pf)
	fmt.Fprintf(sb, "        simp [Nat.pow_succ, Nat.mul_comm]\n")
	fmt.Fprintf(sb, "      rw [%s_h0]\n", pf)
	fmt.Fprintf(sb, "      congr 1\n")
	fmt.Fprintf(sb, "      apply %s_sum_congr\n", pf)
	fmt.Fprintf(sb, "      intro %s_j %s_hj\n", pf, pf)
	fmt.Fprintf(sb, "      have %s_he : %s_m - %s_j = (%s_m - (%s_j + 1)) + 1 := by omega\n", pf, pf, pf, pf, pf)
	fmt.Fprintf(sb, "      rw [%s_he, Nat.pow_succ]\n", pf)
	fmt.Fprintf(sb, "      grind\n")
	fmt.Fprintf(sb, "    have %s_hb_split : %s_sum (fun %s_k => %s_y * (%s_ch %s_m %s_k * %s_x ^ (%s_m - %s_k) * %s_y ^ %s_k)) (%s_m + 1) =\n",
		pf, pf, pf, pf, pf, pf, pf, pf, pf, pf, pf, pf, pf)
	fmt.Fprintf(sb, "        %s_sum (fun %s_j => %s_ch %s_m %s_j * %s_x ^ (%s_m - %s_j) * %s_y ^ (%s_j + 1)) %s_m + %s_y ^ (%s_m + 1) := by\n",
		pf, pf, pf, pf, pf, pf, pf, pf, pf, pf, pf, pf, pf)
	fmt.Fprintf(sb, "      have %s_hl2 : %s_sum (fun %s_k => %s_y * (%s_ch %s_m %s_k * %s_x ^ (%s_m - %s_k) * %s_y ^ %s_k)) (%s_m + 1) =\n",
		pf, pf, pf, pf, pf, pf, pf, pf, pf, pf, pf, pf, pf)
	fmt.Fprintf(sb, "          %s_sum (fun %s_k => %s_y * (%s_ch %s_m %s_k * %s_x ^ (%s_m - %s_k) * %s_y ^ %s_k)) %s_m + %s_y * (%s_ch %s_m %s_m * %s_x ^ (%s_m - %s_m) * %s_y ^ %s_m) := rfl\n",
		pf, pf, pf, pf, pf, pf, pf, pf, pf, pf, pf, pf, pf, pf, pf, pf, pf, pf, pf, pf, pf)
	fmt.Fprintf(sb, "      rw [%s_hl2, %s_chself %s_m, Nat.sub_self]\n", pf, pf, pf)
	fmt.Fprintf(sb, "      have %s_hlast2 : %s_y * (1 * %s_x ^ 0 * %s_y ^ %s_m) = %s_y ^ (%s_m + 1) := by\n",
		pf, pf, pf, pf, pf, pf, pf)
	fmt.Fprintf(sb, "        simp [Nat.pow_succ, Nat.mul_comm]\n")
	fmt.Fprintf(sb, "      rw [%s_hlast2]\n", pf)
	fmt.Fprintf(sb, "      congr 1\n")
	fmt.Fprintf(sb, "      apply %s_sum_congr\n", pf)
	fmt.Fprintf(sb, "      intro %s_j %s_hj\n", pf, pf)
	fmt.Fprintf(sb, "      rw [Nat.pow_succ]\n")
	fmt.Fprintf(sb, "      grind\n")
	fmt.Fprintf(sb, "    have %s_hmid : %s_sum (fun %s_j => %s_ch (%s_m + 1) (%s_j + 1) * %s_x ^ (%s_m - %s_j) * %s_y ^ (%s_j + 1)) %s_m =\n",
		pf, pf, pf, pf, pf, pf, pf, pf, pf, pf, pf, pf)
	fmt.Fprintf(sb, "        %s_sum (fun %s_j => %s_ch %s_m %s_j * %s_x ^ (%s_m - %s_j) * %s_y ^ (%s_j + 1)) %s_m +\n",
		pf, pf, pf, pf, pf, pf, pf, pf, pf, pf, pf)
	fmt.Fprintf(sb, "        %s_sum (fun %s_j => %s_ch %s_m (%s_j + 1) * %s_x ^ (%s_m - %s_j) * %s_y ^ (%s_j + 1)) %s_m := by\n",
		pf, pf, pf, pf, pf, pf, pf, pf, pf, pf, pf)
	fmt.Fprintf(sb, "      have %s_hadd := %s_sum_add (fun %s_j => %s_ch %s_m %s_j * %s_x ^ (%s_m - %s_j) * %s_y ^ (%s_j + 1)) (fun %s_j => %s_ch %s_m (%s_j + 1) * %s_x ^ (%s_m - %s_j) * %s_y ^ (%s_j + 1)) %s_m\n",
		pf, pf, pf, pf, pf, pf, pf, pf, pf, pf, pf, pf, pf, pf, pf, pf, pf, pf, pf, pf, pf)
	fmt.Fprintf(sb, "      rw [← %s_hadd]\n", pf)
	fmt.Fprintf(sb, "      apply %s_sum_congr\n", pf)
	fmt.Fprintf(sb, "      intro %s_j _\n", pf)
	fmt.Fprintf(sb, "      have %s_hp : %s_ch (%s_m + 1) (%s_j + 1) = %s_ch %s_m %s_j + %s_ch %s_m (%s_j + 1) := rfl\n",
		pf, pf, pf, pf, pf, pf, pf, pf, pf, pf)
	fmt.Fprintf(sb, "      rw [%s_hp]\n", pf)
	fmt.Fprintf(sb, "      grind\n")
	fmt.Fprintf(sb, "    rw [%s_hr_split, %s_ha_split, %s_hb_split, %s_hmid]\n", pf, pf, pf, pf)
	fmt.Fprintf(sb, "    omega\n")
	fmt.Fprintf(sb, "have %s_sum_dvd : ∀ (%s_f : Nat → Nat) (%s_n : Nat), (∀ %s_i, %s_i < %s_n → %s ∣ %s_f %s_i) → %s ∣ %s_sum %s_f %s_n := by\n",
		pf, pf, pf, pf, pf, pf, pVar, pf, pf, pVar, pf, pf, pf)
	fmt.Fprintf(sb, "  intro %s_f %s_n %s_hf\n", pf, pf, pf)
	fmt.Fprintf(sb, "  induction %s_n with\n", pf)
	fmt.Fprintf(sb, "  | zero => exact Nat.dvd_zero %s\n", pVar)
	fmt.Fprintf(sb, "  | succ %s_m %s_ih =>\n", pf, pf)
	fmt.Fprintf(sb, "    show %s ∣ %s_sum %s_f %s_m + %s_f %s_m\n", pVar, pf, pf, pf, pf, pf)
	fmt.Fprintf(sb, "    exact Nat.dvd_add (%s_ih (fun %s_i %s_hi => %s_hf %s_i (by omega))) (%s_hf %s_m (by omega))\n",
		pf, pf, pf, pf, pf, pf, pf)
	fmt.Fprintf(sb, "have %s_freshman_eq : ∀ %s_x %s_y : Nat, ∃ %s_q : Nat, (%s_x + %s_y) ^ %s = %s_x ^ %s + %s_y ^ %s + %s * %s_q := by\n",
		pf, pf, pf, pf, pf, pf, pVar, pf, pVar, pf, pVar, pVar, pf)
	fmt.Fprintf(sb, "  intro %s_x %s_y\n", pf, pf)
	fmt.Fprintf(sb, "  have %s_hb := %s_binom %s_x %s_y %s\n", pf, pf, pf, pf, pVar)
	fmt.Fprintf(sb, "  have %s_hlast : %s_sum (fun %s_k => %s_ch %s %s_k * %s_x ^ (%s - %s_k) * %s_y ^ %s_k) (%s + 1) =\n",
		pf, pf, pf, pf, pVar, pf, pf, pVar, pf, pf, pf, pVar)
	fmt.Fprintf(sb, "      %s_sum (fun %s_k => %s_ch %s %s_k * %s_x ^ (%s - %s_k) * %s_y ^ %s_k) %s + %s_ch %s %s * %s_x ^ (%s - %s) * %s_y ^ %s := rfl\n",
		pf, pf, pf, pVar, pf, pf, pVar, pf, pf, pf, pVar, pf, pVar, pVar, pf, pVar, pVar, pf, pVar)
	fmt.Fprintf(sb, "  rw [%s_hlast, %s_chself %s, Nat.sub_self] at %s_hb\n", pf, pf, pVar, pf)
	fmt.Fprintf(sb, "  have %s_hfront : %s_sum (fun %s_k => %s_ch %s %s_k * %s_x ^ (%s - %s_k) * %s_y ^ %s_k) %s =\n",
		pf, pf, pf, pf, pVar, pf, pf, pVar, pf, pf, pf, pVar)
	fmt.Fprintf(sb, "      %s_ch %s 0 * %s_x ^ (%s - 0) * %s_y ^ 0 + %s_sum (fun %s_j => %s_ch %s (%s_j + 1) * %s_x ^ (%s - (%s_j + 1)) * %s_y ^ (%s_j + 1)) (%s - 1) := by\n",
		pf, pVar, pf, pVar, pf, pf, pf, pf, pVar, pf, pf, pVar, pf, pf, pf, pVar)
	fmt.Fprintf(sb, "    have %s_h := %s_sum_shift (fun %s_k => %s_ch %s %s_k * %s_x ^ (%s - %s_k) * %s_y ^ %s_k) (%s - 1)\n",
		pf, pf, pf, pf, pVar, pf, pf, pVar, pf, pf, pf, pVar)
	fmt.Fprintf(sb, "    have %s_hp1 : %s - 1 + 1 = %s := by omega\n", pf, pVar, pVar)
	fmt.Fprintf(sb, "    rw [%s_hp1] at %s_h\n", pf, pf)
	fmt.Fprintf(sb, "    exact %s_h\n", pf)
	fmt.Fprintf(sb, "  rw [%s_hfront, %s_ch0 %s] at %s_hb\n", pf, pf, pVar, pf)
	fmt.Fprintf(sb, "  simp only [Nat.sub_zero, Nat.pow_zero, Nat.one_mul, Nat.mul_one] at %s_hb\n", pf)
	fmt.Fprintf(sb, "  have %s_hdvd_mid : %s ∣ %s_sum (fun %s_j => %s_ch %s (%s_j + 1) * %s_x ^ (%s - (%s_j + 1)) * %s_y ^ (%s_j + 1)) (%s - 1) := by\n",
		pf, pVar, pf, pf, pf, pVar, pf, pf, pVar, pf, pf, pf, pVar)
	fmt.Fprintf(sb, "    apply %s_sum_dvd\n", pf)
	fmt.Fprintf(sb, "    intro %s_j %s_hj\n", pf, pf)
	fmt.Fprintf(sb, "    exact Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_right_of_dvd (%s_pdvd_ch (%s_j + 1) (by omega) (by omega)) _) _\n", pf, pf)
	fmt.Fprintf(sb, "  rcases %s_hdvd_mid with ⟨%s_q, %s_hq⟩\n", pf, pf, pf)
	fmt.Fprintf(sb, "  exact ⟨%s_q, by omega⟩\n", pf)
	fmt.Fprintf(sb, "have %s_freshman : ∀ %s_x %s_y : Nat, ((%s_x + %s_y) ^ %s) %% %s = (%s_x ^ %s + %s_y ^ %s) %% %s := by\n",
		pf, pf, pf, pf, pf, pVar, pVar, pf, pVar, pf, pVar, pVar)
	fmt.Fprintf(sb, "  intro %s_x %s_y\n", pf, pf)
	fmt.Fprintf(sb, "  rcases %s_freshman_eq %s_x %s_y with ⟨%s_q, %s_hq⟩\n", pf, pf, pf, pf, pf)
	fmt.Fprintf(sb, "  rw [%s_hq, Nat.add_mul_mod_self_left]\n", pf)

	if needFLT || needFLT1 {
		fmt.Fprintf(sb, "have %s_flt : ∀ %s_a : Nat, (%s_a ^ %s) %% %s = %s_a %% %s := by\n",
			pf, pf, pf, pVar, pVar, pf, pVar)
		fmt.Fprintf(sb, "  intro %s_a\n", pf)
		fmt.Fprintf(sb, "  induction %s_a with\n", pf)
		fmt.Fprintf(sb, "  | zero => rw [Nat.zero_pow (by omega)]\n")
		fmt.Fprintf(sb, "  | succ %s_k %s_ih => rw [%s_freshman %s_k 1, Nat.one_pow, Nat.add_mod, %s_ih, ← Nat.add_mod]\n",
			pf, pf, pf, pf, pf)
	}
	if needFLT1 {
		fmt.Fprintf(sb, "have %s_flt1 : ∀ %s_a : Nat, ¬(%s ∣ %s_a) → (%s_a ^ (%s - 1)) %% %s = 1 := by\n",
			pf, pf, pVar, pf, pf, pVar, pVar)
		fmt.Fprintf(sb, "  intro %s_a %s_hnd\n", pf, pf)
		fmt.Fprintf(sb, "  have %s_ha_pos : 0 < %s_a := by\n", pf, pf)
		fmt.Fprintf(sb, "    by_cases %s_h0 : %s_a = 0\n", pf, pf)
		fmt.Fprintf(sb, "    · subst %s_h0; exact False.elim (%s_hnd (Nat.dvd_zero %s))\n", pf, pf, pVar)
		fmt.Fprintf(sb, "    · omega\n")
		fmt.Fprintf(sb, "  have %s_hpow_pos : 1 ≤ %s_a ^ (%s - 1) := Nat.one_le_pow (%s - 1) %s_a %s_ha_pos\n",
			pf, pf, pVar, pVar, pf, pf)
		fmt.Fprintf(sb, "  have %s_hpow_split : %s_a ^ %s = %s_a * %s_a ^ (%s - 1) := by\n",
			pf, pf, pVar, pf, pf, pVar)
		fmt.Fprintf(sb, "    have %s_h := Nat.pow_succ %s_a (%s - 1)\n", pf, pf, pVar)
		fmt.Fprintf(sb, "    have %s_hp1 : (%s - 1).succ = %s := by omega\n", pf, pVar, pVar)
		fmt.Fprintf(sb, "    rw [%s_hp1, Nat.mul_comm] at %s_h\n", pf, pf)
		fmt.Fprintf(sb, "    exact %s_h\n", pf)
		fmt.Fprintf(sb, "  have %s_hmod_eq : (%s_a * %s_a ^ (%s - 1)) %% %s = %s_a %% %s := by\n",
			pf, pf, pf, pVar, pVar, pf, pVar)
		fmt.Fprintf(sb, "    rw [← %s_hpow_split]\n", pf)
		fmt.Fprintf(sb, "    exact %s_flt %s_a\n", pf, pf)
		fmt.Fprintf(sb, "  have %s_hle : %s_a ≤ %s_a * %s_a ^ (%s - 1) := by\n", pf, pf, pf, pf, pVar)
		fmt.Fprintf(sb, "    have %s_ht := Nat.mul_le_mul_left %s_a %s_hpow_pos\n", pf, pf, pf)
		fmt.Fprintf(sb, "    simp at %s_ht\n", pf)
		fmt.Fprintf(sb, "    exact %s_ht\n", pf)
		fmt.Fprintf(sb, "  have %s_hdvd_sub : %s ∣ %s_a * %s_a ^ (%s - 1) - %s_a := by\n",
			pf, pVar, pf, pf, pVar, pf)
		fmt.Fprintf(sb, "    refine ⟨(%s_a * %s_a ^ (%s - 1)) / %s - %s_a / %s, ?_⟩\n", pf, pf, pVar, pVar, pf, pVar)
		fmt.Fprintf(sb, "    have %s_h1 := Nat.div_add_mod (%s_a * %s_a ^ (%s - 1)) %s\n", pf, pf, pf, pVar, pVar)
		fmt.Fprintf(sb, "    have %s_h2 := Nat.div_add_mod %s_a %s\n", pf, pf, pVar)
		fmt.Fprintf(sb, "    have %s_h3 := Nat.div_le_div_right (c := %s) %s_hle\n", pf, pVar, pf)
		fmt.Fprintf(sb, "    have %s_h4 := Nat.mul_sub_left_distrib %s ((%s_a * %s_a ^ (%s - 1)) / %s) (%s_a / %s)\n",
			pf, pVar, pf, pf, pVar, pVar, pf, pVar)
		fmt.Fprintf(sb, "    omega\n")
		fmt.Fprintf(sb, "  have %s_hfac : %s_a * (%s_a ^ (%s - 1) - 1) = %s_a * %s_a ^ (%s - 1) - %s_a := by\n",
			pf, pf, pf, pVar, pf, pf, pVar, pf)
		fmt.Fprintf(sb, "    rw [Nat.mul_sub_left_distrib, Nat.mul_one]\n")
		fmt.Fprintf(sb, "  rw [← %s_hfac] at %s_hdvd_sub\n", pf, pf)
		fmt.Fprintf(sb, "  rcases %s_euclid %s_a (%s_a ^ (%s - 1) - 1) %s_hdvd_sub with %s_hpa | %s_hp1\n",
			pf, pf, pf, pVar, pf, pf, pf)
		fmt.Fprintf(sb, "  · exact False.elim (%s_hnd %s_hpa)\n", pf, pf)
		fmt.Fprintf(sb, "  · rcases %s_hp1 with ⟨%s_q, %s_hq⟩\n", pf, pf, pf)
		fmt.Fprintf(sb, "    have %s_heq : %s_a ^ (%s - 1) = 1 + %s * %s_q := by omega\n", pf, pf, pVar, pVar, pf)
		fmt.Fprintf(sb, "    rw [%s_heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]\n", pf)
	}
}

// ============================================================================
// Engine 2: Universal Prime Binomial, Freshman's Dream & Fermat's Little Theorem
// ============================================================================

func pnSynthPrimeBinomialFermat(flat *pnFlatStmt) (string, bool) {
	primes := flat.findPrimeHyps()
	if len(primes) == 0 {
		return "", false
	}
	if proof, ok := pnSynthPrimeChoose(flat, primes); ok {
		return proof, true
	}
	if proof, ok := pnSynthFreshmanDream(flat, primes); ok {
		return proof, true
	}
	if proof, ok := pnSynthFermatLittle(flat, primes); ok {
		return proof, true
	}
	return "", false
}

// Sub-engine 2A: `p ∣ noetherChoose p k` (and `noetherChoose p k % p = 0`, `(p : Int) ∣ (noetherChoose p k : Int)`).
func pnSynthPrimeChoose(flat *pnFlatStmt, primes map[string]string) (string, bool) {
	type chooseGoalKind int
	const (
		chooseDvdNat chooseGoalKind = iota
		chooseModZero
		chooseDvdInt
	)

	var pVar, kVar string
	var kind chooseGoalKind
	var eqSwapped bool

	matchChoose := func(e pnExpr) (string, string, bool) {
		inner, _ := pnUnwrapIntCast(e)
		call, ok := inner.(pnCall)
		if !ok || call.fn != "noetherChoose" || len(call.args) != 2 {
			return "", "", false
		}
		v0, ok0 := pnAsVarName(call.args[0])
		v1, ok1 := pnAsVarName(call.args[1])
		if !ok0 || !ok1 {
			return "", "", false
		}
		return v0, v1, true
	}

	switch g := flat.goal.(type) {
	case pnCmp:
		if g.op == pnTokDvd {
			pInner, pCast := pnUnwrapIntCast(g.left)
			pv, okP := pnAsVarName(pInner)
			cv0, cv1, okC := matchChoose(g.right)
			if !okP || !okC || pv != cv0 {
				return "", false
			}
			pVar, kVar = pv, cv1
			if pCast {
				kind = chooseDvdInt
			} else {
				kind = chooseDvdNat
			}
		} else if g.op == pnTokEq {
			matchModZero := func(modE, zeroE pnExpr) (string, string, bool) {
				z, okZ := pnAsInt64(zeroE)
				if !okZ || z != 0 {
					return "", "", false
				}
				mb, okM := modE.(pnBin)
				if !okM || mb.op != pnTokPercent {
					return "", "", false
				}
				pv, okP := pnAsVarName(mb.right)
				cv0, cv1, okC := matchChoose(mb.left)
				if !okP || !okC || pv != cv0 {
					return "", "", false
				}
				return pv, cv1, true
			}
			if pv, kv, ok := matchModZero(g.left, g.right); ok {
				pVar, kVar, kind, eqSwapped = pv, kv, chooseModZero, false
			} else if pv, kv, ok := matchModZero(g.right, g.left); ok {
				pVar, kVar, kind, eqSwapped = pv, kv, chooseModZero, true
			} else {
				return "", false
			}
		} else {
			return "", false
		}
	default:
		return "", false
	}

	hpTerm, hasPrime := primes[pVar]
	if !hasPrime || !flat.isNatVar(kVar) {
		return "", false
	}

	// Soundness guard: MUST verify BOTH `0 < k` and `k < p` from hypotheses!
	hasLower := false
	hasUpper := false
	for _, h := range flat.hyps {
		if lb, hasLB, neqV, hasNeq := pnMatchNatBound(h.prop, kVar); (hasLB && lb >= 1) || (hasNeq && neqV == 0) {
			hasLower = true
		}
		if c, ok := h.prop.(pnCmp); ok {
			// k < p, p > k, k + 1 ≤ p, p ≥ k + 1, k ≤ p - 1, p - 1 ≥ k
			switch c.op {
			case pnTokLt:
				if lv, okL := pnAsVarName(c.left); okL && lv == kVar {
					if rv, okR := pnAsVarName(c.right); okR && rv == pVar {
						hasUpper = true
					}
				}
			case pnTokGt:
				if lv, okL := pnAsVarName(c.left); okL && lv == pVar {
					if rv, okR := pnAsVarName(c.right); okR && rv == kVar {
						hasUpper = true
					}
				}
			case pnTokLe:
				if lv, okL := pnAsVarName(c.left); okL && lv == kVar && pnMatchVarMinusConst(c.right, pVar, 1) {
					hasUpper = true
				}
				if b, okB := c.left.(pnBin); okB && b.op == pnTokPlus {
					if lv, okL := pnAsVarName(b.left); okL && lv == kVar {
						if one, ok1 := pnAsInt64(b.right); ok1 && one == 1 {
							if rv, okR := pnAsVarName(c.right); okR && rv == pVar {
								hasUpper = true
							}
						}
					}
				}
			case pnTokGe:
				if rv, okR := pnAsVarName(c.right); okR && rv == kVar && pnMatchVarMinusConst(c.left, pVar, 1) {
					hasUpper = true
				}
				if b, okB := c.right.(pnBin); okB && b.op == pnTokPlus {
					if rv, okR := pnAsVarName(b.left); okR && rv == kVar {
						if one, ok1 := pnAsInt64(b.right); ok1 && one == 1 {
							if lv, okL := pnAsVarName(c.left); okL && lv == pVar {
								hasUpper = true
							}
						}
					}
				}
			}
		}
	}
	if !hasLower || !hasUpper {
		return "", false
	}

	pf := flat.prefix
	var sb strings.Builder
	sb.WriteString(flat.emitIntro())
	pnEmitEuclidBlock(&sb, pf, pVar, hpTerm)
	fmt.Fprintf(&sb, "have %s_hk0 : 0 < %s := by omega\n", pf, kVar)
	fmt.Fprintf(&sb, "have %s_hkp : %s < %s := by omega\n", pf, kVar, pVar)
	fmt.Fprintf(&sb, "have %s_ch0 : ∀ %s_n : Nat, noetherChoose %s_n 0 = 1 := by intro %s_n; cases %s_n <;> rfl\n",
		pf, pf, pf, pf, pf)
	fmt.Fprintf(&sb, "have %s_chgt : ∀ %s_n %s_k : Nat, %s_n < %s_k → noetherChoose %s_n %s_k = 0 := by\n",
		pf, pf, pf, pf, pf, pf, pf)
	fmt.Fprintf(&sb, "  intro %s_n\n", pf)
	fmt.Fprintf(&sb, "  induction %s_n with\n", pf)
	fmt.Fprintf(&sb, "  | zero => intro %s_k %s_hk; cases %s_k with | zero => omega | succ %s_m => rfl\n", pf, pf, pf, pf)
	fmt.Fprintf(&sb, "  | succ %s_m %s_ih =>\n", pf, pf)
	fmt.Fprintf(&sb, "    intro %s_k %s_hk\n", pf, pf)
	fmt.Fprintf(&sb, "    cases %s_k with\n", pf)
	fmt.Fprintf(&sb, "    | zero => omega\n")
	fmt.Fprintf(&sb, "    | succ %s_j =>\n", pf)
	fmt.Fprintf(&sb, "      show noetherChoose %s_m %s_j + noetherChoose %s_m (%s_j + 1) = 0\n", pf, pf, pf, pf)
	fmt.Fprintf(&sb, "      rw [%s_ih %s_j (by omega), %s_ih (%s_j + 1) (by omega)]\n", pf, pf, pf, pf)
	fmt.Fprintf(&sb, "have %s_abs : ∀ %s_n %s_k : Nat, (%s_k + 1) * noetherChoose (%s_n + 1) (%s_k + 1) = (%s_n + 1) * noetherChoose %s_n %s_k := by\n",
		pf, pf, pf, pf, pf, pf, pf, pf, pf)
	fmt.Fprintf(&sb, "  intro %s_n\n", pf)
	fmt.Fprintf(&sb, "  induction %s_n with\n", pf)
	fmt.Fprintf(&sb, "  | zero =>\n")
	fmt.Fprintf(&sb, "    intro %s_k\n", pf)
	fmt.Fprintf(&sb, "    cases %s_k with\n", pf)
	fmt.Fprintf(&sb, "    | zero => rfl\n")
	fmt.Fprintf(&sb, "    | succ %s_j =>\n", pf)
	fmt.Fprintf(&sb, "      have %s_hz1 : noetherChoose (0 + 1) (%s_j + 1 + 1) = 0 := %s_chgt 1 (%s_j + 2) (by omega)\n", pf, pf, pf, pf)
	fmt.Fprintf(&sb, "      have %s_hz2 : noetherChoose 0 (%s_j + 1) = 0 := rfl\n", pf, pf)
	fmt.Fprintf(&sb, "      rw [%s_hz1, %s_hz2]\n", pf, pf)
	fmt.Fprintf(&sb, "      simp\n")
	fmt.Fprintf(&sb, "  | succ %s_m %s_ih =>\n", pf, pf)
	fmt.Fprintf(&sb, "    intro %s_k\n", pf)
	fmt.Fprintf(&sb, "    cases %s_k with\n", pf)
	fmt.Fprintf(&sb, "    | zero =>\n")
	fmt.Fprintf(&sb, "      have %s_h1 : noetherChoose (%s_m + 1 + 1) (0 + 1) = noetherChoose (%s_m + 1) 0 + noetherChoose (%s_m + 1) (0 + 1) := rfl\n",
		pf, pf, pf, pf)
	fmt.Fprintf(&sb, "      have %s_h2 := %s_ih 0\n", pf, pf)
	fmt.Fprintf(&sb, "      have %s_h3 := %s_ch0 (%s_m + 1)\n", pf, pf, pf)
	fmt.Fprintf(&sb, "      have %s_h4 := %s_ch0 %s_m\n", pf, pf, pf)
	fmt.Fprintf(&sb, "      grind\n")
	fmt.Fprintf(&sb, "    | succ %s_j =>\n", pf)
	fmt.Fprintf(&sb, "      have %s_hpasc : noetherChoose (%s_m + 1 + 1) (%s_j + 1 + 1) = noetherChoose (%s_m + 1) (%s_j + 1) + noetherChoose (%s_m + 1) (%s_j + 1 + 1) := rfl\n",
		pf, pf, pf, pf, pf, pf, pf)
	fmt.Fprintf(&sb, "      have %s_hpasc2 : noetherChoose (%s_m + 1) (%s_j + 1) = noetherChoose %s_m %s_j + noetherChoose %s_m (%s_j + 1) := rfl\n",
		pf, pf, pf, pf, pf, pf, pf)
	fmt.Fprintf(&sb, "      have %s_h1 := %s_ih %s_j\n", pf, pf, pf)
	fmt.Fprintf(&sb, "      have %s_h2 := %s_ih (%s_j + 1)\n", pf, pf, pf)
	fmt.Fprintf(&sb, "      grind\n")
	fmt.Fprintf(&sb, "have %s_res : %s ∣ noetherChoose %s %s := by\n", pf, pVar, pVar, kVar)
	fmt.Fprintf(&sb, "  have %s_heq : %s * noetherChoose %s %s = %s * noetherChoose (%s - 1) (%s - 1) := by\n",
		pf, kVar, pVar, kVar, pVar, pVar, kVar)
	fmt.Fprintf(&sb, "    have %s_h := %s_abs (%s - 1) (%s - 1)\n", pf, pf, pVar, kVar)
	fmt.Fprintf(&sb, "    have %s_hp1 : %s - 1 + 1 = %s := by omega\n", pf, pVar, pVar)
	fmt.Fprintf(&sb, "    have %s_hk1 : %s - 1 + 1 = %s := by omega\n", pf, kVar, kVar)
	fmt.Fprintf(&sb, "    rw [%s_hp1, %s_hk1] at %s_h\n", pf, pf, pf)
	fmt.Fprintf(&sb, "    exact %s_h\n", pf)
	fmt.Fprintf(&sb, "  rcases %s_euclid %s (noetherChoose %s %s) ⟨noetherChoose (%s - 1) (%s - 1), %s_heq⟩ with %s_hpk | %s_hpch\n",
		pf, kVar, pVar, kVar, pVar, kVar, pf, pf, pf)
	fmt.Fprintf(&sb, "  · have %s_hle := Nat.le_of_dvd %s_hk0 %s_hpk\n", pf, pf, pf)
	fmt.Fprintf(&sb, "    omega\n")
	fmt.Fprintf(&sb, "  · exact %s_hpch\n", pf)

	switch kind {
	case chooseDvdNat:
		fmt.Fprintf(&sb, "exact %s_res\n", pf)
	case chooseModZero:
		if eqSwapped {
			fmt.Fprintf(&sb, "exact (Nat.mod_eq_zero_of_dvd %s_res).symm\n", pf)
		} else {
			fmt.Fprintf(&sb, "exact Nat.mod_eq_zero_of_dvd %s_res\n", pf)
		}
	case chooseDvdInt:
		fmt.Fprintf(&sb, "exact Int.ofNat_dvd.mpr %s_res\n", pf)
	}
	return strings.TrimRight(sb.String(), "\n"), true
}

// Sub-engine 2B: Freshman's Dream `((a + b) ^ p) % p = (a ^ p + b ^ p) % p` (plus divisibility forms).
func pnSynthFreshmanDream(flat *pnFlatStmt, primes map[string]string) (string, bool) {
	type freshKind int
	const (
		freshModEq freshKind = iota
		freshModEqInner
		freshDvdNat
		freshSubModZero
		freshDvdInt
	)

	matchAddPow := func(e pnExpr) (a, b, p string, isInt bool, ok bool) {
		pow, isPow := e.(pnBin)
		if !isPow || pow.op != pnTokCaret {
			return "", "", "", false, false
		}
		pv, okP := pnAsVarName(pow.right)
		if !okP {
			return "", "", "", false, false
		}
		add, isAdd := pow.left.(pnBin)
		if !isAdd || add.op != pnTokPlus {
			return "", "", "", false, false
		}
		la, lCast := pnUnwrapIntCast(add.left)
		rb, rCast := pnUnwrapIntCast(add.right)
		av, okA := pnAsVarName(la)
		bv, okB := pnAsVarName(rb)
		if !okA || !okB || lCast != rCast {
			return "", "", "", false, false
		}
		return av, bv, pv, lCast, true
	}

	matchSumPow := func(e pnExpr, a, b, p string, expectInt bool) (swappedSum bool, innerMod bool, ok bool) {
		add, isAdd := e.(pnBin)
		if !isAdd || add.op != pnTokPlus {
			return false, false, false
		}
		extractTerm := func(t pnExpr) (v string, hasMod bool, isInt bool, ok bool) {
			if mb, okM := t.(pnBin); okM && mb.op == pnTokPercent {
				mp, okMP := pnAsVarName(mb.right)
				if !okMP || mp != p {
					return "", false, false, false
				}
				t = mb.left
				hasMod = true
			}
			pow, okP := t.(pnBin)
			if !okP || pow.op != pnTokCaret {
				return "", false, false, false
			}
			ep, okEP := pnAsVarName(pow.right)
			if !okEP || ep != p {
				return "", false, false, false
			}
			inner, cast := pnUnwrapIntCast(pow.left)
			vn, okV := pnAsVarName(inner)
			if !okV {
				return "", false, false, false
			}
			return vn, hasMod, cast, true
		}
		v1, m1, i1, ok1 := extractTerm(add.left)
		v2, m2, i2, ok2 := extractTerm(add.right)
		if !ok1 || !ok2 || i1 != expectInt || i2 != expectInt || m1 != m2 {
			return false, false, false
		}
		if v1 == a && v2 == b {
			return false, m1, true
		}
		if v1 == b && v2 == a {
			return true, m1, true
		}
		return false, false, false
	}

	g, ok := flat.goal.(pnCmp)
	if !ok {
		return "", false
	}

	var pVar, aVar, bVar string
	var kind freshKind
	var eqSwapped, sumSwapped bool

	switch g.op {
	case pnTokEq:
		tryModEq := func(l, r pnExpr) (bool, bool, bool) {
			lm, okL := l.(pnBin)
			rm, okR := r.(pnBin)
			if !okL || !okR || lm.op != pnTokPercent || rm.op != pnTokPercent {
				return false, false, false
			}
			lp, okLP := pnAsVarName(lm.right)
			rp, okRP := pnAsVarName(rm.right)
			if !okLP || !okRP || lp != rp {
				return false, false, false
			}
			a, b, p, isInt, okA := matchAddPow(lm.left)
			if !okA || isInt || p != lp {
				return false, false, false
			}
			sw, innerMod, okS := matchSumPow(rm.left, a, b, p, false)
			if !okS {
				return false, false, false
			}
			pVar, aVar, bVar = p, a, b
			if innerMod {
				kind = freshModEqInner
			} else {
				kind = freshModEq
			}
			return sw, true, true
		}
		if sw, _, ok := tryModEq(g.left, g.right); ok {
			sumSwapped, eqSwapped = sw, false
		} else if sw, _, ok := tryModEq(g.right, g.left); ok {
			sumSwapped, eqSwapped = sw, true
		} else {
			// Check `((a + b) ^ p - (a ^ p + b ^ p)) % p = 0`
			trySubZero := func(modE, zeroE pnExpr) (bool, bool) {
				z, okZ := pnAsInt64(zeroE)
				if !okZ || z != 0 {
					return false, false
				}
				mb, okM := modE.(pnBin)
				if !okM || mb.op != pnTokPercent {
					return false, false
				}
				pv, okP := pnAsVarName(mb.right)
				sub, okSub := mb.left.(pnBin)
				if !okP || !okSub || sub.op != pnTokMinus {
					return false, false
				}
				a, b, p, isInt, okA := matchAddPow(sub.left)
				if !okA || isInt || p != pv {
					return false, false
				}
				sw, innerMod, okS := matchSumPow(sub.right, a, b, p, false)
				if !okS || innerMod {
					return false, false
				}
				pVar, aVar, bVar, kind = p, a, b, freshSubModZero
				return sw, true
			}
			if sw, ok := trySubZero(g.left, g.right); ok {
				sumSwapped, eqSwapped = sw, false
			} else if sw, ok := trySubZero(g.right, g.left); ok {
				sumSwapped, eqSwapped = sw, true
			} else {
				return "", false
			}
		}

	case pnTokDvd:
		pInner, pCast := pnUnwrapIntCast(g.left)
		pv, okP := pnAsVarName(pInner)
		sub, okSub := g.right.(pnBin)
		if !okP || !okSub || sub.op != pnTokMinus {
			return "", false
		}
		a, b, p, isInt, okA := matchAddPow(sub.left)
		if !okA || p != pv || isInt != pCast {
			return "", false
		}
		sw, innerMod, okS := matchSumPow(sub.right, a, b, p, pCast)
		if !okS || innerMod {
			return "", false
		}
		pVar, aVar, bVar, sumSwapped = p, a, b, sw
		if pCast {
			kind = freshDvdInt
		} else {
			kind = freshDvdNat
		}

	default:
		return "", false
	}

	hpTerm, hasPrime := primes[pVar]
	if !hasPrime || !flat.isNatVar(aVar) || !flat.isNatVar(bVar) {
		return "", false
	}

	pf := flat.prefix
	var sb strings.Builder
	sb.WriteString(flat.emitIntro())
	pnEmitFreshmanFLTBlock(&sb, pf, pVar, hpTerm, false, false)

	switch kind {
	case freshModEq:
		fmt.Fprintf(&sb, "have %s_res := %s_freshman %s %s\n", pf, pf, aVar, bVar)
		if sumSwapped {
			fmt.Fprintf(&sb, "rw [Nat.add_comm (%s ^ %s) (%s ^ %s)] at %s_res\n", aVar, pVar, bVar, pVar, pf)
		}
		if eqSwapped {
			fmt.Fprintf(&sb, "exact %s_res.symm\n", pf)
		} else {
			fmt.Fprintf(&sb, "exact %s_res\n", pf)
		}
	case freshModEqInner:
		fmt.Fprintf(&sb, "have %s_res := %s_freshman %s %s\n", pf, pf, aVar, bVar)
		if sumSwapped {
			fmt.Fprintf(&sb, "rw [Nat.add_comm (%s ^ %s) (%s ^ %s)] at %s_res\n", aVar, pVar, bVar, pVar, pf)
		}
		fmt.Fprintf(&sb, "rw [Nat.add_mod] at %s_res\n", pf)
		if eqSwapped {
			fmt.Fprintf(&sb, "exact %s_res.symm\n", pf)
		} else {
			fmt.Fprintf(&sb, "exact %s_res\n", pf)
		}
	case freshDvdNat:
		fmt.Fprintf(&sb, "rcases %s_freshman_eq %s %s with ⟨%s_q, %s_hq⟩\n", pf, aVar, bVar, pf, pf)
		fmt.Fprintf(&sb, "refine ⟨%s_q, by omega⟩\n", pf)
	case freshSubModZero:
		fmt.Fprintf(&sb, "rcases %s_freshman_eq %s %s with ⟨%s_q, %s_hq⟩\n", pf, aVar, bVar, pf, pf)
		fmt.Fprintf(&sb, "have %s_hd : %s ∣ (%s + %s) ^ %s - (%s ^ %s + %s ^ %s) := ⟨%s_q, by omega⟩\n",
			pf, pVar, aVar, bVar, pVar, aVar, pVar, bVar, pVar, pf)
		if sumSwapped {
			fmt.Fprintf(&sb, "rw [Nat.add_comm (%s ^ %s) (%s ^ %s)] at %s_hd\n", aVar, pVar, bVar, pVar, pf)
		}
		if eqSwapped {
			fmt.Fprintf(&sb, "exact (Nat.mod_eq_zero_of_dvd %s_hd).symm\n", pf)
		} else {
			fmt.Fprintf(&sb, "exact Nat.mod_eq_zero_of_dvd %s_hd\n", pf)
		}
	case freshDvdInt:
		fmt.Fprintf(&sb, "rcases %s_freshman_eq %s %s with ⟨%s_q, %s_hq⟩\n", pf, aVar, bVar, pf, pf)
		fmt.Fprintf(&sb, "refine ⟨(%s_q : Int), ?_⟩\n", pf)
		fmt.Fprintf(&sb, "have %s_c1 : (((%s + %s) ^ %s : Nat) : Int) = ((%s : Int) + (%s : Int)) ^ %s := by rw [Int.natCast_pow, Int.natCast_add]\n",
			pf, aVar, bVar, pVar, aVar, bVar, pVar)
		fmt.Fprintf(&sb, "have %s_c2 : ((%s ^ %s : Nat) : Int) = (%s : Int) ^ %s := Int.natCast_pow %s %s\n",
			pf, aVar, pVar, aVar, pVar, aVar, pVar)
		fmt.Fprintf(&sb, "have %s_c3 : ((%s ^ %s : Nat) : Int) = (%s : Int) ^ %s := Int.natCast_pow %s %s\n",
			pf, bVar, pVar, bVar, pVar, bVar, pVar)
		fmt.Fprintf(&sb, "have %s_c4 : ((%s * %s_q : Nat) : Int) = (%s : Int) * (%s_q : Int) := Int.natCast_mul %s %s_q\n",
			pf, pVar, pf, pVar, pf, pVar, pf)
		fmt.Fprintf(&sb, "rw [← %s_c1, ← %s_c2, ← %s_c3, ← %s_c4]\n", pf, pf, pf, pf)
		fmt.Fprintf(&sb, "omega\n")
	}
	return strings.TrimRight(sb.String(), "\n"), true
}

// pnFindNotPrimeDvdProof looks for a hypothesis implying `¬(p ∣ a)` and returns
// Lean tactic lines proving `have <pf>_hnd : ¬(<p> ∣ <a>) := by ...`.
func pnFindNotPrimeDvdProof(flat *pnFlatStmt, pVar, aVar string) (string, bool) {
	pf := flat.prefix
	for _, h := range flat.hyps {
		// Direct `¬(p ∣ a)`
		if nt, ok := h.prop.(pnNot); ok {
			if c, okC := nt.inner.(pnCmp); okC && c.op == pnTokDvd {
				lv, okL := pnAsVarName(c.left)
				rv, okR := pnAsVarName(c.right)
				if okL && okR && lv == pVar && rv == aVar {
					return fmt.Sprintf("have %s_hnd : ¬(%s ∣ %s) := %s\n", pf, pVar, aVar, h.term), true
				}
			}
			// `¬(a % p = 0)` or `¬(0 = a % p)`
			if c, okC := nt.inner.(pnCmp); okC && c.op == pnTokEq {
				if isModVarVarZero(c.left, c.right, aVar, pVar) || isModVarVarZero(c.right, c.left, aVar, pVar) {
					return fmt.Sprintf("have %s_hnd : ¬(%s ∣ %s) := fun %s_hd => %s (by have %s_hm := Nat.mod_eq_zero_of_dvd %s_hd; omega)\n",
						pf, pVar, aVar, pf, h.term, pf, pf), true
				}
			}
		}
		// `a % p ≠ 0`, `0 ≠ a % p`, `0 < a % p`, `1 ≤ a % p`, `a % p > 0`, `a % p ≥ 1`
		if c, ok := h.prop.(pnCmp); ok {
			switch c.op {
			case pnTokNeq:
				if isModVarVarZero(c.left, c.right, aVar, pVar) || isModVarVarZero(c.right, c.left, aVar, pVar) {
					return fmt.Sprintf("have %s_hnd : ¬(%s ∣ %s) := fun %s_hd => by have %s_hm := Nat.mod_eq_zero_of_dvd %s_hd; have %s_hne := %s; omega\n",
						pf, pVar, aVar, pf, pf, pf, pf, h.term), true
				}
			case pnTokLt:
				if z, okZ := pnAsInt64(c.left); okZ && z == 0 && isModVarVar(c.right, aVar, pVar) {
					return fmt.Sprintf("have %s_hnd : ¬(%s ∣ %s) := fun %s_hd => by have %s_hm := Nat.mod_eq_zero_of_dvd %s_hd; have %s_hlt := %s; omega\n",
						pf, pVar, aVar, pf, pf, pf, pf, h.term), true
				}
			case pnTokLe:
				if one, ok1 := pnAsInt64(c.left); ok1 && one == 1 && isModVarVar(c.right, aVar, pVar) {
					return fmt.Sprintf("have %s_hnd : ¬(%s ∣ %s) := fun %s_hd => by have %s_hm := Nat.mod_eq_zero_of_dvd %s_hd; have %s_hle := %s; omega\n",
						pf, pVar, aVar, pf, pf, pf, pf, h.term), true
				}
			case pnTokGt:
				if z, okZ := pnAsInt64(c.right); okZ && z == 0 && isModVarVar(c.left, aVar, pVar) {
					return fmt.Sprintf("have %s_hnd : ¬(%s ∣ %s) := fun %s_hd => by have %s_hm := Nat.mod_eq_zero_of_dvd %s_hd; have %s_hgt := %s; omega\n",
						pf, pVar, aVar, pf, pf, pf, pf, h.term), true
				}
			case pnTokGe:
				if one, ok1 := pnAsInt64(c.right); ok1 && one == 1 && isModVarVar(c.left, aVar, pVar) {
					return fmt.Sprintf("have %s_hnd : ¬(%s ∣ %s) := fun %s_hd => by have %s_hm := Nat.mod_eq_zero_of_dvd %s_hd; have %s_hge := %s; omega\n",
						pf, pVar, aVar, pf, pf, pf, pf, h.term), true
				}
			}
		}
	}
	// Coprime hypothesis `Nat.gcd a p = 1` / `Nat.Coprime a p`
	if ct, sw, okC := pnFindCoprimeHyp(flat, aVar, pVar); okC {
		var sb strings.Builder
		fmt.Fprintf(&sb, "have %s_hnd : ¬(%s ∣ %s) := fun %s_hd => by\n", pf, pVar, aVar, pf)
		fmt.Fprintf(&sb, "  have %s_hc := %s\n", pf, ct)
		fmt.Fprintf(&sb, "  try dsimp [Nat.Coprime] at %s_hc\n", pf)
		if sw {
			fmt.Fprintf(&sb, "  have %s_hg : %s ∣ Nat.gcd %s %s := Nat.dvd_gcd (Nat.dvd_refl %s) %s_hd\n", pf, pVar, pVar, aVar, pVar, pf)
		} else {
			fmt.Fprintf(&sb, "  have %s_hg : %s ∣ Nat.gcd %s %s := Nat.dvd_gcd %s_hd (Nat.dvd_refl %s)\n", pf, pVar, aVar, pVar, pf, pVar)
		}
		fmt.Fprintf(&sb, "  have %s_hg1 : %s ∣ 1 := by simpa [%s_hc] using %s_hg\n", pf, pVar, pf, pf)
		fmt.Fprintf(&sb, "  have %s_hle := Nat.le_of_dvd (by decide) %s_hg1\n", pf, pf)
		fmt.Fprintf(&sb, "  omega\n")
		return sb.String(), true
	}
	// Both `0 < a` (or `1 ≤ a` or `a ≠ 0`) AND `a < p` (or `a ≤ p - 1`)
	hasPos := false
	hasLtP := false
	for _, h := range flat.hyps {
		if lb, hasLB, neqV, hasNeq := pnMatchNatBound(h.prop, aVar); (hasLB && lb >= 1) || (hasNeq && neqV == 0) {
			hasPos = true
		}
		if c, ok := h.prop.(pnCmp); ok {
			if c.op == pnTokLt {
				if lv, okL := pnAsVarName(c.left); okL && lv == aVar {
					if rv, okR := pnAsVarName(c.right); okR && rv == pVar {
						hasLtP = true
					}
				}
			} else if c.op == pnTokGt {
				if lv, okL := pnAsVarName(c.left); okL && lv == pVar {
					if rv, okR := pnAsVarName(c.right); okR && rv == aVar {
						hasLtP = true
					}
				}
			} else if c.op == pnTokLe {
				if lv, okL := pnAsVarName(c.left); okL && lv == aVar && pnMatchVarMinusConst(c.right, pVar, 1) {
					hasLtP = true
				}
			} else if c.op == pnTokGe {
				if rv, okR := pnAsVarName(c.right); okR && rv == aVar && pnMatchVarMinusConst(c.left, pVar, 1) {
					hasLtP = true
				}
			}
		}
	}
	if hasPos && hasLtP {
		return fmt.Sprintf("have %s_hnd : ¬(%s ∣ %s) := fun %s_hd => by have %s_hle := Nat.le_of_dvd (by omega) %s_hd; omega\n",
			pf, pVar, aVar, pf, pf, pf), true
	}
	return "", false
}

func isModVarVar(e pnExpr, aVar, pVar string) bool {
	b, ok := e.(pnBin)
	if !ok || b.op != pnTokPercent {
		return false
	}
	lv, okL := pnAsVarName(b.left)
	rv, okR := pnAsVarName(b.right)
	return okL && okR && lv == aVar && rv == pVar
}

func isModVarVarZero(modE, zeroE pnExpr, aVar, pVar string) bool {
	z, okZ := pnAsInt64(zeroE)
	return okZ && z == 0 && isModVarVar(modE, aVar, pVar)
}

// Sub-engine 2C & 2D: Fermat's Little Theorem (Full `a^p % p = a % p` and Coprime `a^(p-1) % p = 1`).
func pnSynthFermatLittle(flat *pnFlatStmt, primes map[string]string) (string, bool) {
	type fltKind int
	const (
		fltFullMod fltKind = iota
		fltFullDvdNat
		fltFullSubModZero
		fltFullDvdInt
		fltCopModOne
		fltCopDvdNat
		fltCopSubModZero
		fltCopDvdInt
	)

	g, ok := flat.goal.(pnCmp)
	if !ok {
		return "", false
	}

	var pVar, aVar string
	var kind fltKind
	var eqSwapped bool

	matchPowP := func(e pnExpr, p string, expectInt bool) (string, bool) {
		pow, ok := e.(pnBin)
		if !ok || pow.op != pnTokCaret {
			return "", false
		}
		ep, okE := pnAsVarName(pow.right)
		if !okE || ep != p {
			return "", false
		}
		inner, cast := pnUnwrapIntCast(pow.left)
		av, okA := pnAsVarName(inner)
		if !okA || cast != expectInt {
			return "", false
		}
		return av, true
	}

	matchPowPM1 := func(e pnExpr, p string, expectInt bool) (string, bool) {
		pow, ok := e.(pnBin)
		if !ok || pow.op != pnTokCaret {
			return "", false
		}
		if !pnMatchVarMinusConst(pow.right, p, 1) {
			return "", false
		}
		inner, cast := pnUnwrapIntCast(pow.left)
		av, okA := pnAsVarName(inner)
		if !okA || cast != expectInt {
			return "", false
		}
		return av, true
	}

	matched := false
	switch g.op {
	case pnTokEq:
		// 1. `(a ^ p) % p = a % p` or reversed
		tryFullMod := func(l, r pnExpr) bool {
			lm, okL := l.(pnBin)
			rm, okR := r.(pnBin)
			if !okL || !okR || lm.op != pnTokPercent || rm.op != pnTokPercent {
				return false
			}
			lp, okLP := pnAsVarName(lm.right)
			rp, okRP := pnAsVarName(rm.right)
			ra, okRA := pnAsVarName(rm.left)
			if !okLP || !okRP || !okRA || lp != rp {
				return false
			}
			la, okLA := matchPowP(lm.left, lp, false)
			if !okLA || la != ra {
				return false
			}
			pVar, aVar, kind = lp, la, fltFullMod
			return true
		}
		if tryFullMod(g.left, g.right) {
			eqSwapped, matched = false, true
		} else if tryFullMod(g.right, g.left) {
			eqSwapped, matched = true, true
		}

		// 2. `(a ^ (p - 1)) % p = 1` or reversed
		if !matched {
			tryCopMod := func(l, r pnExpr) bool {
				one, ok1 := pnAsInt64(r)
				if !ok1 || one != 1 {
					return false
				}
				lm, okL := l.(pnBin)
				if !okL || lm.op != pnTokPercent {
					return false
				}
				lp, okLP := pnAsVarName(lm.right)
				if !okLP {
					return false
				}
				la, okLA := matchPowPM1(lm.left, lp, false)
				if !okLA {
					return false
				}
				pVar, aVar, kind = lp, la, fltCopModOne
				return true
			}
			if tryCopMod(g.left, g.right) {
				eqSwapped, matched = false, true
			} else if tryCopMod(g.right, g.left) {
				eqSwapped, matched = true, true
			}
		}

		// 3. `(a ^ p - a) % p = 0` or `(a ^ (p - 1) - 1) % p = 0`
		if !matched {
			trySubZero := func(l, r pnExpr) bool {
				z, okZ := pnAsInt64(r)
				if !okZ || z != 0 {
					return false
				}
				lm, okL := l.(pnBin)
				if !okL || lm.op != pnTokPercent {
					return false
				}
				lp, okLP := pnAsVarName(lm.right)
				sub, okSub := lm.left.(pnBin)
				if !okLP || !okSub || sub.op != pnTokMinus {
					return false
				}
				if la, okLA := matchPowP(sub.left, lp, false); okLA {
					if ra, okRA := pnAsVarName(sub.right); okRA && ra == la {
						pVar, aVar, kind = lp, la, fltFullSubModZero
						return true
					}
				}
				if la, okLA := matchPowPM1(sub.left, lp, false); okLA {
					if one, ok1 := pnAsInt64(sub.right); ok1 && one == 1 {
						pVar, aVar, kind = lp, la, fltCopSubModZero
						return true
					}
				}
				return false
			}
			if trySubZero(g.left, g.right) {
				eqSwapped, matched = false, true
			} else if trySubZero(g.right, g.left) {
				eqSwapped, matched = true, true
			}
		}

	case pnTokDvd:
		pInner, pCast := pnUnwrapIntCast(g.left)
		pv, okP := pnAsVarName(pInner)
		sub, okSub := g.right.(pnBin)
		if !okP || !okSub || sub.op != pnTokMinus {
			return "", false
		}
		if la, okLA := matchPowP(sub.left, pv, pCast); okLA {
			rInner, rCast := pnUnwrapIntCast(sub.right)
			if ra, okRA := pnAsVarName(rInner); okRA && ra == la && rCast == pCast {
				pVar, aVar = pv, la
				if pCast {
					kind = fltFullDvdInt
				} else {
					kind = fltFullDvdNat
				}
				matched = true
			}
		}
		if !matched {
			if la, okLA := matchPowPM1(sub.left, pv, pCast); okLA {
				if one, ok1 := pnAsInt64(sub.right); ok1 && one == 1 {
					pVar, aVar = pv, la
					if pCast {
						kind = fltCopDvdInt
					} else {
						kind = fltCopDvdNat
					}
					matched = true
				}
			}
		}
	}

	if !matched {
		return "", false
	}

	hpTerm, hasPrime := primes[pVar]
	if !hasPrime || !flat.isNatVar(aVar) {
		return "", false
	}

	needCop := kind == fltCopModOne || kind == fltCopDvdNat || kind == fltCopSubModZero || kind == fltCopDvdInt
	var notDvdLines string
	if needCop {
		var okND bool
		notDvdLines, okND = pnFindNotPrimeDvdProof(flat, pVar, aVar)
		if !okND {
			return "", false
		}
	}

	pf := flat.prefix
	var sb strings.Builder
	sb.WriteString(flat.emitIntro())
	pnEmitFreshmanFLTBlock(&sb, pf, pVar, hpTerm, true, needCop)

	switch kind {
	case fltFullMod:
		if eqSwapped {
			fmt.Fprintf(&sb, "exact (%s_flt %s).symm\n", pf, aVar)
		} else {
			fmt.Fprintf(&sb, "exact %s_flt %s\n", pf, aVar)
		}
	case fltFullDvdNat, fltFullSubModZero, fltFullDvdInt:
		fmt.Fprintf(&sb, "have %s_hle : %s ≤ %s ^ %s := by\n", pf, aVar, aVar, pVar)
		fmt.Fprintf(&sb, "  by_cases %s_ha0 : %s = 0\n", pf, aVar)
		fmt.Fprintf(&sb, "  · rw [%s_ha0]; exact Nat.zero_le _\n", pf)
		fmt.Fprintf(&sb, "  · have %s_h1 : %s ^ 1 ≤ %s ^ %s := Nat.pow_le_pow_right (by omega) (by omega)\n", pf, aVar, aVar, pVar)
		fmt.Fprintf(&sb, "    simpa using %s_h1\n", pf)
		fmt.Fprintf(&sb, "have %s_hmod := %s_flt %s\n", pf, pf, aVar)
		fmt.Fprintf(&sb, "have %s_hdvd : %s ∣ %s ^ %s - %s := by\n", pf, pVar, aVar, pVar, aVar)
		fmt.Fprintf(&sb, "  refine ⟨(%s ^ %s) / %s - %s / %s, ?_⟩\n", aVar, pVar, pVar, aVar, pVar)
		fmt.Fprintf(&sb, "  have %s_h1 := Nat.div_add_mod (%s ^ %s) %s\n", pf, aVar, pVar, pVar)
		fmt.Fprintf(&sb, "  have %s_h2 := Nat.div_add_mod %s %s\n", pf, aVar, pVar)
		fmt.Fprintf(&sb, "  have %s_h3 := Nat.div_le_div_right (c := %s) %s_hle\n", pf, pVar, pf)
		fmt.Fprintf(&sb, "  have %s_h4 := Nat.mul_sub_left_distrib %s ((%s ^ %s) / %s) (%s / %s)\n",
			pf, pVar, aVar, pVar, pVar, aVar, pVar)
		fmt.Fprintf(&sb, "  omega\n")
		switch kind {
		case fltFullDvdNat:
			fmt.Fprintf(&sb, "exact %s_hdvd\n", pf)
		case fltFullSubModZero:
			if eqSwapped {
				fmt.Fprintf(&sb, "exact (Nat.mod_eq_zero_of_dvd %s_hdvd).symm\n", pf)
			} else {
				fmt.Fprintf(&sb, "exact Nat.mod_eq_zero_of_dvd %s_hdvd\n", pf)
			}
		case fltFullDvdInt:
			fmt.Fprintf(&sb, "rcases %s_hdvd with ⟨%s_q, %s_hq⟩\n", pf, pf, pf)
			fmt.Fprintf(&sb, "refine ⟨(%s_q : Int), ?_⟩\n", pf)
			fmt.Fprintf(&sb, "have %s_c1 : ((%s ^ %s : Nat) : Int) = (%s : Int) ^ %s := Int.natCast_pow %s %s\n",
				pf, aVar, pVar, aVar, pVar, aVar, pVar)
			fmt.Fprintf(&sb, "have %s_c2 : ((%s * %s_q : Nat) : Int) = (%s : Int) * (%s_q : Int) := Int.natCast_mul %s %s_q\n",
				pf, pVar, pf, pVar, pf, pVar, pf)
			fmt.Fprintf(&sb, "rw [← %s_c1, ← %s_c2]\n", pf, pf)
			fmt.Fprintf(&sb, "omega\n")
		}

	case fltCopModOne:
		sb.WriteString(notDvdLines)
		if eqSwapped {
			fmt.Fprintf(&sb, "exact (%s_flt1 %s %s_hnd).symm\n", pf, aVar, pf)
		} else {
			fmt.Fprintf(&sb, "exact %s_flt1 %s %s_hnd\n", pf, aVar, pf)
		}

	case fltCopDvdNat, fltCopSubModZero, fltCopDvdInt:
		sb.WriteString(notDvdLines)
		fmt.Fprintf(&sb, "have %s_hm1 := %s_flt1 %s %s_hnd\n", pf, pf, aVar, pf)
		fmt.Fprintf(&sb, "have %s_hdvd : %s ∣ %s ^ (%s - 1) - 1 := by\n", pf, pVar, aVar, pVar)
		fmt.Fprintf(&sb, "  refine ⟨(%s ^ (%s - 1)) / %s, ?_⟩\n", aVar, pVar, pVar)
		fmt.Fprintf(&sb, "  have %s_h1 := Nat.div_add_mod (%s ^ (%s - 1)) %s\n", pf, aVar, pVar, pVar)
		fmt.Fprintf(&sb, "  omega\n")
		switch kind {
		case fltCopDvdNat:
			fmt.Fprintf(&sb, "exact %s_hdvd\n", pf)
		case fltCopSubModZero:
			if eqSwapped {
				fmt.Fprintf(&sb, "exact (Nat.mod_eq_zero_of_dvd %s_hdvd).symm\n", pf)
			} else {
				fmt.Fprintf(&sb, "exact Nat.mod_eq_zero_of_dvd %s_hdvd\n", pf)
			}
		case fltCopDvdInt:
			fmt.Fprintf(&sb, "rcases %s_hdvd with ⟨%s_q, %s_hq⟩\n", pf, pf, pf)
			fmt.Fprintf(&sb, "refine ⟨(%s_q : Int), ?_⟩\n", pf)
			fmt.Fprintf(&sb, "have %s_c1 : ((%s ^ (%s - 1) : Nat) : Int) = (%s : Int) ^ (%s - 1) := Int.natCast_pow %s (%s - 1)\n",
				pf, aVar, pVar, aVar, pVar, aVar, pVar)
			fmt.Fprintf(&sb, "have %s_c2 : ((%s * %s_q : Nat) : Int) = (%s : Int) * (%s_q : Int) := Int.natCast_mul %s %s_q\n",
				pf, pVar, pf, pVar, pf, pVar, pf)
			fmt.Fprintf(&sb, "have %s_hdm := Nat.div_add_mod (%s ^ (%s - 1)) %s\n", pf, aVar, pVar, pVar)
			fmt.Fprintf(&sb, "rw [← %s_c1, ← %s_c2]\n", pf, pf)
			fmt.Fprintf(&sb, "omega\n")
		}
	}

	return strings.TrimRight(sb.String(), "\n"), true
}

// ============================================================================
// Engine 3: Wilson's Theorem
// ============================================================================

func pnSynthWilson(flat *pnFlatStmt) (string, bool) {
	primes := flat.findPrimeHyps()
	if len(primes) == 0 {
		return "", false
	}

	type wilsonKind int
	const (
		wilsonModZero wilsonKind = iota
		wilsonDvdNat
		wilsonModPM1
		wilsonDvdInt
	)

	matchFactPM1 := func(e pnExpr, p string, expectInt bool) bool {
		inner, cast := pnUnwrapIntCast(e)
		if cast != expectInt {
			return false
		}
		call, ok := inner.(pnCall)
		if !ok || call.fn != "noetherFact" || len(call.args) != 1 {
			return false
		}
		return pnMatchVarMinusConst(call.args[0], p, 1)
	}

	matchFactPlusOne := func(e pnExpr, p string, expectInt bool) (swappedAdd bool, ok bool) {
		add, isAdd := e.(pnBin)
		if !isAdd || add.op != pnTokPlus {
			return false, false
		}
		if matchFactPM1(add.left, p, expectInt) {
			if one, ok1 := pnAsInt64(add.right); ok1 && one == 1 {
				return false, true
			}
		}
		if matchFactPM1(add.right, p, expectInt) {
			if one, ok1 := pnAsInt64(add.left); ok1 && one == 1 {
				return true, true
			}
		}
		return false, false
	}

	g, ok := flat.goal.(pnCmp)
	if !ok {
		return "", false
	}

	var pVar string
	var kind wilsonKind
	var eqSwapped, addSwapped bool
	matched := false

	switch g.op {
	case pnTokEq:
		tryModZero := func(l, r pnExpr) bool {
			z, okZ := pnAsInt64(r)
			if !okZ || z != 0 {
				return false
			}
			mb, okM := l.(pnBin)
			if !okM || mb.op != pnTokPercent {
				return false
			}
			pv, okP := pnAsVarName(mb.right)
			if !okP {
				return false
			}
			sw, okF := matchFactPlusOne(mb.left, pv, false)
			if !okF {
				return false
			}
			pVar, kind, addSwapped = pv, wilsonModZero, sw
			return true
		}
		if tryModZero(g.left, g.right) {
			eqSwapped, matched = false, true
		} else if tryModZero(g.right, g.left) {
			eqSwapped, matched = true, true
		}

		if !matched {
			tryModPM1 := func(l, r pnExpr) bool {
				mb, okM := l.(pnBin)
				if !okM || mb.op != pnTokPercent {
					return false
				}
				pv, okP := pnAsVarName(mb.right)
				if !okP {
					return false
				}
				if !matchFactPM1(mb.left, pv, false) || !pnMatchVarMinusConst(r, pv, 1) {
					return false
				}
				pVar, kind = pv, wilsonModPM1
				return true
			}
			if tryModPM1(g.left, g.right) {
				eqSwapped, matched = false, true
			} else if tryModPM1(g.right, g.left) {
				eqSwapped, matched = true, true
			}
		}

	case pnTokDvd:
		pInner, pCast := pnUnwrapIntCast(g.left)
		pv, okP := pnAsVarName(pInner)
		if !okP {
			return "", false
		}
		if sw, okF := matchFactPlusOne(g.right, pv, pCast); okF {
			pVar, addSwapped = pv, sw
			if pCast {
				kind = wilsonDvdInt
			} else {
				kind = wilsonDvdNat
			}
			matched = true
		}
	}

	if !matched {
		return "", false
	}
	hpTerm, hasPrime := primes[pVar]
	if !hasPrime {
		return "", false
	}

	pf := flat.prefix
	var sb strings.Builder
	sb.WriteString(flat.emitIntro())

	// Prove core lemma: `noetherFact (p - 1) % p = p - 1`
	fmt.Fprintf(&sb, "have %s_wilson_mod : noetherFact (%s - 1) %% %s = %s - 1 := by\n", pf, pVar, pVar, pVar)
	fmt.Fprintf(&sb, "  have %s_p2 : 2 ≤ %s := (%s).1\n", pf, pVar, hpTerm)
	fmt.Fprintf(&sb, "  by_cases %s_hp2 : %s = 2\n", pf, pVar)
	fmt.Fprintf(&sb, "  · subst %s_hp2; decide\n", pf)
	fmt.Fprintf(&sb, "  have %s_p3 : 3 ≤ %s := by omega\n", pf, pVar)

	// Emit indented Freshman + FLT(coprime) inside the `have` block.
	var fltBuf strings.Builder
	pnEmitFreshmanFLTBlock(&fltBuf, pf, pVar, hpTerm, true, true)
	for _, line := range strings.Split(strings.TrimRight(fltBuf.String(), "\n"), "\n") {
		sb.WriteString("  ")
		sb.WriteString(line)
		sb.WriteByte('\n')
	}

	// Constructive modular inverse on {1, ..., p - 1} + pairing proof on _down (p - 2).
	fmt.Fprintf(&sb, "  let %s_inv : Nat → Nat := fun %s_x => (%s_x ^ (%s - 2)) %% %s\n", pf, pf, pf, pVar, pVar)
	fmt.Fprintf(&sb, "  have %s_inv_mul : ∀ %s_x : Nat, 1 ≤ %s_x → %s_x < %s → (%s_x * %s_inv %s_x) %% %s = 1 := by\n",
		pf, pf, pf, pf, pVar, pf, pf, pf, pVar)
	fmt.Fprintf(&sb, "    intro %s_x %s_hx1 %s_hxp\n", pf, pf, pf)
	fmt.Fprintf(&sb, "    have %s_hnd : ¬(%s ∣ %s_x) := fun %s_hd => by have %s_hl := Nat.le_of_dvd (by omega) %s_hd; omega\n",
		pf, pVar, pf, pf, pf, pf)
	fmt.Fprintf(&sb, "    have %s_h1 : (%s_x * ((%s_x ^ (%s - 2)) %% %s)) %% %s = (%s_x * %s_x ^ (%s - 2)) %% %s := by\n",
		pf, pf, pf, pVar, pVar, pVar, pf, pf, pVar, pVar)
	fmt.Fprintf(&sb, "      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]\n")
	fmt.Fprintf(&sb, "    have %s_h2 : %s_x * %s_x ^ (%s - 2) = %s_x ^ (%s - 1) := by\n",
		pf, pf, pf, pVar, pf, pVar)
	fmt.Fprintf(&sb, "      have %s_he : %s - 1 = (%s - 2) + 1 := by omega\n", pf, pVar, pVar)
	fmt.Fprintf(&sb, "      rw [%s_he, Nat.pow_succ, Nat.mul_comm]\n", pf)
	fmt.Fprintf(&sb, "    show (%s_x * ((%s_x ^ (%s - 2)) %% %s)) %% %s = 1\n", pf, pf, pVar, pVar, pVar)
	fmt.Fprintf(&sb, "    rw [%s_h1, %s_h2]\n", pf, pf)
	fmt.Fprintf(&sb, "    exact %s_flt1 %s_x %s_hnd\n", pf, pf, pf)
	fmt.Fprintf(&sb, "  have %s_inv_bounds : ∀ %s_x : Nat, 1 ≤ %s_x → %s_x < %s → 1 ≤ %s_inv %s_x ∧ %s_inv %s_x < %s := by\n",
		pf, pf, pf, pf, pVar, pf, pf, pf, pf, pVar)
	fmt.Fprintf(&sb, "    intro %s_x %s_hx1 %s_hxp\n", pf, pf, pf)
	fmt.Fprintf(&sb, "    have %s_hlt : %s_inv %s_x < %s := Nat.mod_lt _ (by omega)\n", pf, pf, pf, pVar)
	fmt.Fprintf(&sb, "    have %s_hne0 : %s_inv %s_x ≠ 0 := by\n", pf, pf, pf)
	fmt.Fprintf(&sb, "      intro %s_h0\n", pf)
	fmt.Fprintf(&sb, "      have %s_hm := %s_inv_mul %s_x %s_hx1 %s_hxp\n", pf, pf, pf, pf, pf)
	fmt.Fprintf(&sb, "      rw [%s_h0] at %s_hm\n", pf, pf)
	fmt.Fprintf(&sb, "      simp at %s_hm\n", pf)
	fmt.Fprintf(&sb, "    exact ⟨by omega, %s_hlt⟩\n", pf)
	fmt.Fprintf(&sb, "  have %s_inv_invol : ∀ %s_x : Nat, 1 ≤ %s_x → %s_x < %s → %s_inv (%s_inv %s_x) = %s_x := by\n",
		pf, pf, pf, pf, pVar, pf, pf, pf, pf)
	fmt.Fprintf(&sb, "    intro %s_x %s_hx1 %s_hxp\n", pf, pf, pf)
	fmt.Fprintf(&sb, "    have ⟨%s_hy1, %s_hyp⟩ := %s_inv_bounds %s_x %s_hx1 %s_hxp\n", pf, pf, pf, pf, pf, pf)
	fmt.Fprintf(&sb, "    have ⟨%s_hz1, %s_hzp⟩ := %s_inv_bounds (%s_inv %s_x) %s_hy1 %s_hyp\n", pf, pf, pf, pf, pf, pf, pf)
	fmt.Fprintf(&sb, "    have %s_hxy := %s_inv_mul %s_x %s_hx1 %s_hxp\n", pf, pf, pf, pf, pf)
	fmt.Fprintf(&sb, "    have %s_hyz := %s_inv_mul (%s_inv %s_x) %s_hy1 %s_hyp\n", pf, pf, pf, pf, pf, pf)
	fmt.Fprintf(&sb, "    have %s_hA : (%s_x * (%s_inv %s_x * %s_inv (%s_inv %s_x))) %% %s = %s_x := by\n",
		pf, pf, pf, pf, pf, pf, pf, pVar, pf)
	fmt.Fprintf(&sb, "      rw [Nat.mul_mod, %s_hyz, Nat.mul_one, Nat.mod_mod, Nat.mod_eq_of_lt %s_hxp]\n", pf, pf)
	fmt.Fprintf(&sb, "    have %s_hB : ((%s_x * %s_inv %s_x) * %s_inv (%s_inv %s_x)) %% %s = %s_inv (%s_inv %s_x) := by\n",
		pf, pf, pf, pf, pf, pf, pf, pVar, pf, pf, pf)
	fmt.Fprintf(&sb, "      rw [Nat.mul_mod, %s_hxy, Nat.one_mul, Nat.mod_mod, Nat.mod_eq_of_lt %s_hzp]\n", pf, pf)
	fmt.Fprintf(&sb, "    rw [Nat.mul_assoc] at %s_hB\n", pf)
	fmt.Fprintf(&sb, "    rw [← %s_hB, %s_hA]\n", pf, pf)
	fmt.Fprintf(&sb, "  have %s_inv_mid : ∀ %s_x : Nat, 2 ≤ %s_x → %s_x ≤ %s - 2 → 2 ≤ %s_inv %s_x ∧ %s_inv %s_x ≤ %s - 2 ∧ %s_inv %s_x ≠ %s_x := by\n",
		pf, pf, pf, pf, pVar, pf, pf, pf, pf, pVar, pf, pf, pf)
	fmt.Fprintf(&sb, "    intro %s_x %s_hx2 %s_hxp2\n", pf, pf, pf)
	fmt.Fprintf(&sb, "    have ⟨%s_hy1, %s_hyp⟩ := %s_inv_bounds %s_x (by omega) (by omega)\n", pf, pf, pf, pf)
	fmt.Fprintf(&sb, "    have %s_hxy := %s_inv_mul %s_x (by omega) (by omega)\n", pf, pf, pf)
	fmt.Fprintf(&sb, "    have %s_hne1 : %s_inv %s_x ≠ 1 := by\n", pf, pf, pf)
	fmt.Fprintf(&sb, "      intro %s_h1\n", pf)
	fmt.Fprintf(&sb, "      rw [%s_h1, Nat.mul_one, Nat.mod_eq_of_lt (by omega)] at %s_hxy\n", pf, pf)
	fmt.Fprintf(&sb, "      omega\n")
	fmt.Fprintf(&sb, "    have %s_hnepm1 : %s_inv %s_x ≠ %s - 1 := by\n", pf, pf, pf, pVar)
	fmt.Fprintf(&sb, "      intro %s_hpm1\n", pf)
	fmt.Fprintf(&sb, "      rw [%s_hpm1] at %s_hxy\n", pf, pf)
	fmt.Fprintf(&sb, "      have %s_hsum : %s_x * (%s - 1) + %s_x = %s_x * %s := by\n", pf, pf, pVar, pf, pf, pVar)
	fmt.Fprintf(&sb, "        have %s_h := Nat.mul_succ %s_x (%s - 1)\n", pf, pf, pVar)
	fmt.Fprintf(&sb, "        have %s_hp1 : (%s - 1).succ = %s := by omega\n", pf, pVar, pVar)
	fmt.Fprintf(&sb, "        rw [%s_hp1] at %s_h\n", pf, pf)
	fmt.Fprintf(&sb, "        exact %s_h.symm\n", pf)
	fmt.Fprintf(&sb, "      have %s_hm0 : (%s_x * (%s - 1) + %s_x) %% %s = 0 := by rw [%s_hsum]; exact Nat.mul_mod_left %s_x %s\n",
		pf, pf, pVar, pf, pVar, pf, pf, pVar)
	fmt.Fprintf(&sb, "      rw [Nat.add_mod, %s_hxy] at %s_hm0\n", pf, pf)
	fmt.Fprintf(&sb, "      have %s_hxmod : %s_x %% %s = %s_x := Nat.mod_eq_of_lt (by omega)\n", pf, pf, pVar, pf)
	fmt.Fprintf(&sb, "      rw [%s_hxmod, Nat.mod_eq_of_lt (by omega)] at %s_hm0\n", pf, pf)
	fmt.Fprintf(&sb, "      omega\n")
	fmt.Fprintf(&sb, "    have %s_hneq : %s_inv %s_x ≠ %s_x := by\n", pf, pf, pf, pf)
	fmt.Fprintf(&sb, "      intro %s_heq\n", pf)
	fmt.Fprintf(&sb, "      rw [%s_heq] at %s_hxy\n", pf, pf)
	fmt.Fprintf(&sb, "      have %s_hdvd : %s ∣ %s_x * %s_x - 1 := by\n", pf, pVar, pf, pf)
	fmt.Fprintf(&sb, "        refine ⟨(%s_x * %s_x) / %s, ?_⟩\n", pf, pf, pVar)
	fmt.Fprintf(&sb, "        have %s_hdm := Nat.div_add_mod (%s_x * %s_x) %s\n", pf, pf, pf, pVar)
	fmt.Fprintf(&sb, "        omega\n")
	fmt.Fprintf(&sb, "      have %s_hfac : (%s_x - 1) * (%s_x + 1) = %s_x * %s_x - 1 := by\n", pf, pf, pf, pf, pf)
	fmt.Fprintf(&sb, "        have %s_h1 : %s_x = (%s_x - 1) + 1 := by omega\n", pf, pf, pf)
	fmt.Fprintf(&sb, "        have %s_h2 : (%s_x - 1) * (%s_x + 1) + 1 = ((%s_x - 1) + 1) * ((%s_x - 1) + 1) := by grind\n", pf, pf, pf, pf, pf)
	fmt.Fprintf(&sb, "        rw [← %s_h1] at %s_h2\n", pf, pf)
	fmt.Fprintf(&sb, "        omega\n")
	fmt.Fprintf(&sb, "      rw [← %s_hfac] at %s_hdvd\n", pf, pf)
	fmt.Fprintf(&sb, "      rcases %s_euclid (%s_x - 1) (%s_x + 1) %s_hdvd with %s_hd1 | %s_hd2\n", pf, pf, pf, pf, pf, pf)
	fmt.Fprintf(&sb, "      · have %s_hl := Nat.le_of_dvd (by omega) %s_hd1; omega\n", pf, pf)
	fmt.Fprintf(&sb, "      · have %s_hl := Nat.le_of_dvd (by omega) %s_hd2; omega\n", pf, pf)
	fmt.Fprintf(&sb, "    exact ⟨by omega, by omega, %s_hneq⟩\n", pf)
	fmt.Fprintf(&sb, "  let %s_prod : List Nat → Nat := List.rec 1 (fun %s_h _ %s_acc => %s_h * %s_acc)\n", pf, pf, pf, pf, pf)
	fmt.Fprintf(&sb, "  have %s_prod_app : ∀ %s_l1 %s_l2 : List Nat, %s_prod (%s_l1 ++ %s_l2) = %s_prod %s_l1 * %s_prod %s_l2 := by\n",
		pf, pf, pf, pf, pf, pf, pf, pf, pf, pf)
	fmt.Fprintf(&sb, "    intro %s_l1 %s_l2\n", pf, pf)
	fmt.Fprintf(&sb, "    induction %s_l1 with\n", pf)
	fmt.Fprintf(&sb, "    | nil => show %s_prod %s_l2 = 1 * %s_prod %s_l2; omega\n", pf, pf, pf, pf)
	fmt.Fprintf(&sb, "    | cons %s_h %s_t %s_ih =>\n", pf, pf, pf)
	fmt.Fprintf(&sb, "      show %s_h * %s_prod (%s_t ++ %s_l2) = (%s_h * %s_prod %s_t) * %s_prod %s_l2\n",
		pf, pf, pf, pf, pf, pf, pf, pf, pf)
	fmt.Fprintf(&sb, "      rw [%s_ih, Nat.mul_assoc]\n", pf)
	fmt.Fprintf(&sb, "  let %s_nodup : List Nat → Prop := List.rec True (fun %s_h %s_t %s_acc => (%s_h ∉ %s_t) ∧ %s_acc)\n",
		pf, pf, pf, pf, pf, pf, pf)
	fmt.Fprintf(&sb, "  have %s_mem_split : ∀ (%s_y : Nat) (%s_l : List Nat), %s_y ∈ %s_l → ∃ %s_l1 %s_l2 : List Nat, %s_l = %s_l1 ++ %s_y :: %s_l2 := by\n",
		pf, pf, pf, pf, pf, pf, pf, pf, pf, pf, pf)
	fmt.Fprintf(&sb, "    intro %s_y %s_l %s_hmem\n", pf, pf, pf)
	fmt.Fprintf(&sb, "    induction %s_l with\n", pf)
	fmt.Fprintf(&sb, "    | nil => cases %s_hmem\n", pf)
	fmt.Fprintf(&sb, "    | cons %s_h %s_t %s_ih =>\n", pf, pf, pf)
	fmt.Fprintf(&sb, "      rcases List.mem_cons.mp %s_hmem with %s_heq | %s_hm\n", pf, pf, pf)
	fmt.Fprintf(&sb, "      · subst %s_heq; exact ⟨[], %s_t, rfl⟩\n", pf, pf)
	fmt.Fprintf(&sb, "      · rcases %s_ih %s_hm with ⟨%s_l1, %s_l2, %s_heq⟩\n", pf, pf, pf, pf, pf)
	fmt.Fprintf(&sb, "        exact ⟨%s_h :: %s_l1, %s_l2, by rw [%s_heq]; rfl⟩\n", pf, pf, pf, pf)
	fmt.Fprintf(&sb, "  have %s_nodup_del : ∀ (%s_l1 %s_l2 : List Nat) (%s_y : Nat), %s_nodup (%s_l1 ++ %s_y :: %s_l2) → %s_nodup (%s_l1 ++ %s_l2) ∧ %s_y ∉ (%s_l1 ++ %s_l2) := by\n",
		pf, pf, pf, pf, pf, pf, pf, pf, pf, pf, pf, pf, pf, pf)
	fmt.Fprintf(&sb, "    intro %s_l1 %s_l2 %s_y\n", pf, pf, pf)
	fmt.Fprintf(&sb, "    induction %s_l1 with\n", pf)
	fmt.Fprintf(&sb, "    | nil => intro %s_hnd; exact ⟨%s_hnd.2, %s_hnd.1⟩\n", pf, pf, pf)
	fmt.Fprintf(&sb, "    | cons %s_h %s_t %s_ih =>\n", pf, pf, pf)
	fmt.Fprintf(&sb, "      intro %s_hnd\n", pf)
	fmt.Fprintf(&sb, "      have %s_hnot : %s_h ∉ (%s_t ++ %s_y :: %s_l2) := %s_hnd.1\n", pf, pf, pf, pf, pf, pf)
	fmt.Fprintf(&sb, "      have ⟨%s_hnd', %s_hynot⟩ := %s_ih %s_hnd.2\n", pf, pf, pf, pf)
	fmt.Fprintf(&sb, "      have %s_hnot' : %s_h ∉ (%s_t ++ %s_l2) := by\n", pf, pf, pf, pf)
	fmt.Fprintf(&sb, "        intro %s_hm\n", pf)
	fmt.Fprintf(&sb, "        apply %s_hnot\n", pf)
	fmt.Fprintf(&sb, "        rcases List.mem_append.mp %s_hm with %s_hm1 | %s_hm2\n", pf, pf, pf)
	fmt.Fprintf(&sb, "        · exact List.mem_append_left _ %s_hm1\n", pf)
	fmt.Fprintf(&sb, "        · exact List.mem_append_right _ (List.mem_cons_of_mem %s_y %s_hm2)\n", pf, pf)
	fmt.Fprintf(&sb, "      have %s_hyne : %s_y ≠ %s_h := by\n", pf, pf, pf)
	fmt.Fprintf(&sb, "        intro %s_heq; subst %s_heq\n", pf, pf)
	fmt.Fprintf(&sb, "        exact %s_hnot (List.mem_append_right _ List.mem_cons_self)\n", pf)
	fmt.Fprintf(&sb, "      have %s_hynot' : %s_y ∉ (%s_h :: (%s_t ++ %s_l2)) := by\n", pf, pf, pf, pf, pf)
	fmt.Fprintf(&sb, "        intro %s_hm\n", pf)
	fmt.Fprintf(&sb, "        rcases List.mem_cons.mp %s_hm with %s_heq | %s_hm2\n", pf, pf, pf)
	fmt.Fprintf(&sb, "        · exact %s_hyne %s_heq\n", pf, pf)
	fmt.Fprintf(&sb, "        · exact %s_hynot %s_hm2\n", pf, pf)
	fmt.Fprintf(&sb, "      exact ⟨⟨%s_hnot', %s_hnd'⟩, %s_hynot'⟩\n", pf, pf, pf)
	fmt.Fprintf(&sb, "  have %s_pair_prod : ∀ (%s_n : Nat) (%s_l : List Nat), %s_l.length = %s_n → %s_nodup %s_l → (∀ %s_z, %s_z ∈ %s_l → 2 ≤ %s_z ∧ %s_z ≤ %s - 2 ∧ %s_inv %s_z ∈ %s_l) → %s_prod %s_l %% %s = 1 := by\n",
		pf, pf, pf, pf, pf, pf, pf, pf, pf, pf, pf, pf, pVar, pf, pf, pf, pf, pf, pVar)
	fmt.Fprintf(&sb, "    intro %s_n\n", pf)
	fmt.Fprintf(&sb, "    induction %s_n using Nat.strongRecOn with\n", pf)
	fmt.Fprintf(&sb, "    | ind %s_n %s_ih =>\n", pf, pf)
	fmt.Fprintf(&sb, "      intro %s_l %s_hlen %s_hnd %s_hcl\n", pf, pf, pf, pf)
	fmt.Fprintf(&sb, "      cases %s_l with\n", pf)
	fmt.Fprintf(&sb, "      | nil => show 1 %% %s = 1; exact Nat.mod_eq_of_lt (by omega)\n", pVar)
	fmt.Fprintf(&sb, "      | cons %s_x %s_xs =>\n", pf, pf)
	fmt.Fprintf(&sb, "        have %s_hx_cl := %s_hcl %s_x List.mem_cons_self\n", pf, pf, pf)
	fmt.Fprintf(&sb, "        have %s_hx_mid := %s_inv_mid %s_x %s_hx_cl.1 %s_hx_cl.2.1\n", pf, pf, pf, pf, pf)
	fmt.Fprintf(&sb, "        have %s_hinv_in_xs : %s_inv %s_x ∈ %s_xs := by\n", pf, pf, pf, pf)
	fmt.Fprintf(&sb, "          rcases List.mem_cons.mp %s_hx_cl.2.2 with %s_heq | %s_hm\n", pf, pf, pf)
	fmt.Fprintf(&sb, "          · exact False.elim (%s_hx_mid.2.2 %s_heq)\n", pf, pf)
	fmt.Fprintf(&sb, "          · exact %s_hm\n", pf)
	fmt.Fprintf(&sb, "        rcases %s_mem_split (%s_inv %s_x) %s_xs %s_hinv_in_xs with ⟨%s_l1, %s_l2, %s_hxs_eq⟩\n",
		pf, pf, pf, pf, pf, pf, pf, pf)
	fmt.Fprintf(&sb, "        subst %s_hxs_eq\n", pf)
	fmt.Fprintf(&sb, "        have %s_hx_not_xs : %s_x ∉ (%s_l1 ++ %s_inv %s_x :: %s_l2) := %s_hnd.1\n", pf, pf, pf, pf, pf, pf, pf)
	fmt.Fprintf(&sb, "        have ⟨%s_hnd', %s_hinv_not'⟩ := %s_nodup_del %s_l1 %s_l2 (%s_inv %s_x) %s_hnd.2\n",
		pf, pf, pf, pf, pf, pf, pf, pf)
	fmt.Fprintf(&sb, "        have %s_hx_not' : %s_x ∉ (%s_l1 ++ %s_l2) := by\n", pf, pf, pf, pf)
	fmt.Fprintf(&sb, "          intro %s_hm\n", pf)
	fmt.Fprintf(&sb, "          apply %s_hx_not_xs\n", pf)
	fmt.Fprintf(&sb, "          rcases List.mem_append.mp %s_hm with %s_hm1 | %s_hm2\n", pf, pf, pf)
	fmt.Fprintf(&sb, "          · exact List.mem_append_left _ %s_hm1\n", pf)
	fmt.Fprintf(&sb, "          · exact List.mem_append_right _ (List.mem_cons_of_mem _ %s_hm2)\n", pf)
	fmt.Fprintf(&sb, "        have %s_hcl' : ∀ %s_z, %s_z ∈ (%s_l1 ++ %s_l2) → 2 ≤ %s_z ∧ %s_z ≤ %s - 2 ∧ %s_inv %s_z ∈ (%s_l1 ++ %s_l2) := by\n",
		pf, pf, pf, pf, pf, pf, pf, pVar, pf, pf, pf, pf)
	fmt.Fprintf(&sb, "          intro %s_z %s_hz\n", pf, pf)
	fmt.Fprintf(&sb, "          have %s_hz_orig : %s_z ∈ (%s_x :: (%s_l1 ++ %s_inv %s_x :: %s_l2)) := by\n",
		pf, pf, pf, pf, pf, pf, pf)
	fmt.Fprintf(&sb, "            apply List.mem_cons_of_mem\n")
	fmt.Fprintf(&sb, "            rcases List.mem_append.mp %s_hz with %s_hm1 | %s_hm2\n", pf, pf, pf)
	fmt.Fprintf(&sb, "            · exact List.mem_append_left _ %s_hm1\n", pf)
	fmt.Fprintf(&sb, "            · exact List.mem_append_right _ (List.mem_cons_of_mem _ %s_hm2)\n", pf)
	fmt.Fprintf(&sb, "          have %s_hz_cl := %s_hcl %s_z %s_hz_orig\n", pf, pf, pf, pf)
	fmt.Fprintf(&sb, "          refine ⟨%s_hz_cl.1, %s_hz_cl.2.1, ?_⟩\n", pf, pf)
	fmt.Fprintf(&sb, "          have %s_hne_x : %s_inv %s_z ≠ %s_x := by\n", pf, pf, pf, pf)
	fmt.Fprintf(&sb, "            intro %s_heq\n", pf)
	fmt.Fprintf(&sb, "            have %s_hi := %s_inv_invol %s_z (by omega) (by omega)\n", pf, pf, pf)
	fmt.Fprintf(&sb, "            rw [%s_heq] at %s_hi\n", pf, pf)
	fmt.Fprintf(&sb, "            exact %s_hinv_not' (%s_hi ▸ %s_hz)\n", pf, pf, pf)
	fmt.Fprintf(&sb, "          have %s_hne_ix : %s_inv %s_z ≠ %s_inv %s_x := by\n", pf, pf, pf, pf, pf)
	fmt.Fprintf(&sb, "            intro %s_heq\n", pf)
	fmt.Fprintf(&sb, "            have %s_hi1 := %s_inv_invol %s_z (by omega) (by omega)\n", pf, pf, pf)
	fmt.Fprintf(&sb, "            have %s_hi2 := %s_inv_invol %s_x (by omega) (by omega)\n", pf, pf, pf)
	fmt.Fprintf(&sb, "            rw [%s_heq, %s_hi2] at %s_hi1\n", pf, pf, pf)
	fmt.Fprintf(&sb, "            exact %s_hx_not' (%s_hi1 ▸ %s_hz)\n", pf, pf, pf)
	fmt.Fprintf(&sb, "          rcases List.mem_cons.mp %s_hz_cl.2.2 with %s_heq | %s_hm\n", pf, pf, pf)
	fmt.Fprintf(&sb, "          · exact False.elim (%s_hne_x %s_heq)\n", pf, pf)
	fmt.Fprintf(&sb, "          · rcases List.mem_append.mp %s_hm with %s_hm1 | %s_hm2\n", pf, pf, pf)
	fmt.Fprintf(&sb, "            · exact List.mem_append_left _ %s_hm1\n", pf)
	fmt.Fprintf(&sb, "            · rcases List.mem_cons.mp %s_hm2 with %s_heq2 | %s_hm3\n", pf, pf, pf)
	fmt.Fprintf(&sb, "              · exact False.elim (%s_hne_ix %s_heq2)\n", pf, pf)
	fmt.Fprintf(&sb, "              · exact List.mem_append_right _ %s_hm3\n", pf)
	fmt.Fprintf(&sb, "        have %s_hlen' : (%s_l1 ++ %s_l2).length < %s_n := by\n", pf, pf, pf, pf)
	fmt.Fprintf(&sb, "          simp only [List.length_cons, List.length_append] at %s_hlen ⊢\n", pf)
	fmt.Fprintf(&sb, "          omega\n")
	fmt.Fprintf(&sb, "        have %s_hih := %s_ih (%s_l1 ++ %s_l2).length %s_hlen' (%s_l1 ++ %s_l2) rfl %s_hnd' %s_hcl'\n",
		pf, pf, pf, pf, pf, pf, pf, pf, pf)
	fmt.Fprintf(&sb, "        have %s_hprod_eq : %s_prod (%s_x :: (%s_l1 ++ %s_inv %s_x :: %s_l2)) = (%s_x * %s_inv %s_x) * %s_prod (%s_l1 ++ %s_l2) := by\n",
		pf, pf, pf, pf, pf, pf, pf, pf, pf, pf, pf, pf, pf)
	fmt.Fprintf(&sb, "          have %s_h1 : %s_prod (%s_x :: (%s_l1 ++ %s_inv %s_x :: %s_l2)) = %s_x * %s_prod (%s_l1 ++ %s_inv %s_x :: %s_l2) := rfl\n",
		pf, pf, pf, pf, pf, pf, pf, pf, pf, pf, pf, pf, pf)
	fmt.Fprintf(&sb, "          have %s_h2 := %s_prod_app %s_l1 (%s_inv %s_x :: %s_l2)\n", pf, pf, pf, pf, pf, pf)
	fmt.Fprintf(&sb, "          have %s_h3 : %s_prod (%s_inv %s_x :: %s_l2) = %s_inv %s_x * %s_prod %s_l2 := rfl\n",
		pf, pf, pf, pf, pf, pf, pf, pf, pf)
	fmt.Fprintf(&sb, "          have %s_h4 := %s_prod_app %s_l1 %s_l2\n", pf, pf, pf, pf)
	fmt.Fprintf(&sb, "          rw [%s_h1, %s_h2, %s_h3, %s_h4]\n", pf, pf, pf, pf)
	fmt.Fprintf(&sb, "          grind\n")
	fmt.Fprintf(&sb, "        rw [%s_hprod_eq, Nat.mul_mod, %s_inv_mul %s_x (by omega) (by omega), %s_hih, Nat.mul_one, Nat.mod_eq_of_lt (by omega)]\n",
		pf, pf, pf, pf)
	fmt.Fprintf(&sb, "  let %s_down : Nat → List Nat := Nat.rec [] (fun %s_m %s_acc => match %s_m with | 0 => [] | %s_k + 1 => (%s_k + 2) :: %s_acc)\n",
		pf, pf, pf, pf, pf, pf, pf)
	fmt.Fprintf(&sb, "  have %s_down_mem : ∀ (%s_m %s_z : Nat), %s_z ∈ %s_down %s_m ↔ 2 ≤ %s_z ∧ %s_z ≤ %s_m := by\n",
		pf, pf, pf, pf, pf, pf, pf, pf, pf)
	fmt.Fprintf(&sb, "    intro %s_m\n", pf)
	fmt.Fprintf(&sb, "    induction %s_m with\n", pf)
	fmt.Fprintf(&sb, "    | zero =>\n")
	fmt.Fprintf(&sb, "      intro %s_z; constructor\n", pf)
	fmt.Fprintf(&sb, "      · intro %s_h; cases %s_h\n", pf, pf)
	fmt.Fprintf(&sb, "      · intro %s_h; omega\n", pf)
	fmt.Fprintf(&sb, "    | succ %s_k %s_ih =>\n", pf, pf)
	fmt.Fprintf(&sb, "      cases %s_k with\n", pf)
	fmt.Fprintf(&sb, "      | zero =>\n")
	fmt.Fprintf(&sb, "        intro %s_z; constructor\n", pf)
	fmt.Fprintf(&sb, "        · intro %s_h; cases %s_h\n", pf, pf)
	fmt.Fprintf(&sb, "        · intro %s_h; omega\n", pf)
	fmt.Fprintf(&sb, "      | succ %s_j =>\n", pf)
	fmt.Fprintf(&sb, "        intro %s_z\n", pf)
	fmt.Fprintf(&sb, "        show %s_z ∈ (%s_j + 2) :: %s_down (%s_j + 1) ↔ 2 ≤ %s_z ∧ %s_z ≤ %s_j + 2\n",
		pf, pf, pf, pf, pf, pf, pf)
	fmt.Fprintf(&sb, "        constructor\n")
	fmt.Fprintf(&sb, "        · intro %s_hm\n", pf)
	fmt.Fprintf(&sb, "          rcases List.mem_cons.mp %s_hm with %s_heq | %s_hm2\n", pf, pf, pf)
	fmt.Fprintf(&sb, "          · omega\n")
	fmt.Fprintf(&sb, "          · have %s_ht := (%s_ih %s_z).mp %s_hm2; omega\n", pf, pf, pf, pf)
	fmt.Fprintf(&sb, "        · intro ⟨%s_h1, %s_h2⟩\n", pf, pf)
	fmt.Fprintf(&sb, "          by_cases %s_heq : %s_z = %s_j + 2\n", pf, pf, pf)
	fmt.Fprintf(&sb, "          · subst %s_heq; exact List.mem_cons_self\n", pf)
	fmt.Fprintf(&sb, "          · exact List.mem_cons_of_mem _ ((%s_ih %s_z).mpr ⟨%s_h1, by omega⟩)\n", pf, pf, pf)
	fmt.Fprintf(&sb, "  have %s_down_nodup : ∀ %s_m : Nat, %s_nodup (%s_down %s_m) := by\n", pf, pf, pf, pf, pf)
	fmt.Fprintf(&sb, "    intro %s_m\n", pf)
	fmt.Fprintf(&sb, "    induction %s_m with\n", pf)
	fmt.Fprintf(&sb, "    | zero => trivial\n")
	fmt.Fprintf(&sb, "    | succ %s_k %s_ih =>\n", pf, pf)
	fmt.Fprintf(&sb, "      cases %s_k with\n", pf)
	fmt.Fprintf(&sb, "      | zero => trivial\n")
	fmt.Fprintf(&sb, "      | succ %s_j =>\n", pf)
	fmt.Fprintf(&sb, "        show ((%s_j + 2) ∉ %s_down (%s_j + 1)) ∧ %s_nodup (%s_down (%s_j + 1))\n",
		pf, pf, pf, pf, pf, pf)
	fmt.Fprintf(&sb, "        refine ⟨fun %s_hm => ?_, %s_ih⟩\n", pf, pf)
	fmt.Fprintf(&sb, "        have %s_ht := (%s_down_mem (%s_j + 1) (%s_j + 2)).mp %s_hm\n", pf, pf, pf, pf, pf)
	fmt.Fprintf(&sb, "        omega\n")
	fmt.Fprintf(&sb, "  have %s_down_prod : ∀ %s_m : Nat, 1 ≤ %s_m → %s_prod (%s_down %s_m) = noetherFact %s_m := by\n",
		pf, pf, pf, pf, pf, pf, pf)
	fmt.Fprintf(&sb, "    intro %s_m\n", pf)
	fmt.Fprintf(&sb, "    induction %s_m with\n", pf)
	fmt.Fprintf(&sb, "    | zero => intro %s_h; omega\n", pf)
	fmt.Fprintf(&sb, "    | succ %s_k %s_ih =>\n", pf, pf)
	fmt.Fprintf(&sb, "      cases %s_k with\n", pf)
	fmt.Fprintf(&sb, "      | zero => intro _; rfl\n")
	fmt.Fprintf(&sb, "      | succ %s_j =>\n", pf)
	fmt.Fprintf(&sb, "        intro _\n")
	fmt.Fprintf(&sb, "        show (%s_j + 2) * %s_prod (%s_down (%s_j + 1)) = (%s_j + 2) * noetherFact (%s_j + 1)\n",
		pf, pf, pf, pf, pf, pf)
	fmt.Fprintf(&sb, "        rw [%s_ih (by omega)]\n", pf)
	fmt.Fprintf(&sb, "  have %s_hprod_one : %s_prod (%s_down (%s - 2)) %% %s = 1 := by\n", pf, pf, pf, pVar, pVar)
	fmt.Fprintf(&sb, "    apply %s_pair_prod (%s_down (%s - 2)).length (%s_down (%s - 2)) rfl (%s_down_nodup (%s - 2))\n",
		pf, pf, pVar, pf, pVar, pf, pVar)
	fmt.Fprintf(&sb, "    intro %s_z %s_hz\n", pf, pf)
	fmt.Fprintf(&sb, "    have ⟨%s_h1, %s_h2⟩ := (%s_down_mem (%s - 2) %s_z).mp %s_hz\n", pf, pf, pf, pVar, pf, pf)
	fmt.Fprintf(&sb, "    have %s_hmid := %s_inv_mid %s_z %s_h1 %s_h2\n", pf, pf, pf, pf, pf)
	fmt.Fprintf(&sb, "    exact ⟨%s_h1, %s_h2, (%s_down_mem (%s - 2) (%s_inv %s_z)).mpr ⟨%s_hmid.1, %s_hmid.2.1⟩⟩\n",
		pf, pf, pf, pVar, pf, pf, pf, pf)
	fmt.Fprintf(&sb, "  have %s_hfact_pm2 : noetherFact (%s - 2) %% %s = 1 := by\n", pf, pVar, pVar)
	fmt.Fprintf(&sb, "    rw [← %s_down_prod (%s - 2) (by omega)]\n", pf, pVar)
	fmt.Fprintf(&sb, "    exact %s_hprod_one\n", pf)
	fmt.Fprintf(&sb, "  have %s_hfact_pm1 : noetherFact (%s - 1) = (%s - 1) * noetherFact (%s - 2) := by\n", pf, pVar, pVar, pVar)
	fmt.Fprintf(&sb, "    have %s_he : (%s - 2) + 1 = %s - 1 := by omega\n", pf, pVar, pVar)
	fmt.Fprintf(&sb, "    have %s_hf : noetherFact ((%s - 2) + 1) = ((%s - 2) + 1) * noetherFact (%s - 2) := rfl\n", pf, pVar, pVar, pVar)
	fmt.Fprintf(&sb, "    rw [%s_he] at %s_hf\n", pf, pf)
	fmt.Fprintf(&sb, "    exact %s_hf\n", pf)
	fmt.Fprintf(&sb, "  rw [%s_hfact_pm1, Nat.mul_mod, %s_hfact_pm2, Nat.mul_one, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]\n", pf, pf)

	// Conclude the requested Wilson goal variant.
	switch kind {
	case wilsonModPM1:
		if eqSwapped {
			fmt.Fprintf(&sb, "exact %s_wilson_mod.symm\n", pf)
		} else {
			fmt.Fprintf(&sb, "exact %s_wilson_mod\n", pf)
		}
	case wilsonModZero, wilsonDvdNat, wilsonDvdInt:
		fmt.Fprintf(&sb, "have %s_wilson_zero : (noetherFact (%s - 1) + 1) %% %s = 0 := by\n", pf, pVar, pVar)
		fmt.Fprintf(&sb, "  have %s_p2 : 2 ≤ %s := (%s).1\n", pf, pVar, hpTerm)
		fmt.Fprintf(&sb, "  rw [Nat.add_mod, %s_wilson_mod]\n", pf)
		fmt.Fprintf(&sb, "  have %s_hs : %s - 1 + 1 %% %s = %s := by\n", pf, pVar, pVar, pVar)
		fmt.Fprintf(&sb, "    rw [Nat.mod_eq_of_lt (by omega)]\n")
		fmt.Fprintf(&sb, "    omega\n")
		fmt.Fprintf(&sb, "  rw [%s_hs, Nat.mod_self]\n", pf)
		switch kind {
		case wilsonModZero:
			if addSwapped {
				fmt.Fprintf(&sb, "rw [Nat.add_comm 1 (noetherFact (%s - 1))]\n", pVar)
			}
			if eqSwapped {
				fmt.Fprintf(&sb, "exact %s_wilson_zero.symm\n", pf)
			} else {
				fmt.Fprintf(&sb, "exact %s_wilson_zero\n", pf)
			}
		case wilsonDvdNat:
			if addSwapped {
				fmt.Fprintf(&sb, "rw [Nat.add_comm 1 (noetherFact (%s - 1))]\n", pVar)
			}
			fmt.Fprintf(&sb, "exact Nat.dvd_of_mod_eq_zero %s_wilson_zero\n", pf)
		case wilsonDvdInt:
			fmt.Fprintf(&sb, "have %s_hd : %s ∣ noetherFact (%s - 1) + 1 := Nat.dvd_of_mod_eq_zero %s_wilson_zero\n", pf, pVar, pVar, pf)
			fmt.Fprintf(&sb, "rcases %s_hd with ⟨%s_q, %s_hq⟩\n", pf, pf, pf)
			fmt.Fprintf(&sb, "refine ⟨(%s_q : Int), ?_⟩\n", pf)
			fmt.Fprintf(&sb, "have %s_hm : ((%s * %s_q : Nat) : Int) = (%s : Int) * (%s_q : Int) := Int.natCast_mul %s %s_q\n",
				pf, pVar, pf, pVar, pf, pVar, pf)
			fmt.Fprintf(&sb, "rw [← %s_hm]\n", pf)
			fmt.Fprintf(&sb, "omega\n")
		}
	}

	return strings.TrimRight(sb.String(), "\n"), true
}

// ============================================================================
// Engine 4: Arbitrary Prime p ≡ 3 (mod 4) Sum-of-Two-Squares Descent
// ============================================================================

type pnSumTwoSqHyp struct {
	pVar        string
	aVar        string
	bVar        string
	hypTerm     string
	isInt       bool
	isModZero   bool
	modReversed bool
	isExpanded  bool
}

func pnMatchSumTwoSqExpr(e pnExpr, flat *pnFlatStmt) (aVar, bVar string, isInt, isExpanded, ok bool) {
	add, isAdd := e.(pnBin)
	if !isAdd || add.op != pnTokPlus {
		return "", "", false, false, false
	}
	v1, e1, c1, exp1, ok1 := pnMatchVarPowConst(add.left)
	v2, e2, c2, exp2, ok2 := pnMatchVarPowConst(add.right)
	if !ok1 || !ok2 || e1 != 2 || e2 != 2 || c1 != c2 {
		return "", "", false, false, false
	}
	if flat.isNatVar(v1) && flat.isNatVar(v2) && !c1 {
		return v1, v2, false, exp1 || exp2, true
	}
	if flat.isIntVar(v1) && flat.isIntVar(v2) {
		return v1, v2, true, exp1 || exp2, true
	}
	return "", "", false, false, false
}

func pnSynthTwoSquaresPrime3Mod4(flat *pnFlatStmt) (string, bool) {
	primes := flat.findPrimeHyps()
	if len(primes) == 0 {
		return "", false
	}

	// Collect all primes with an explicit `p % 4 = 3` hypothesis (strictly reject p % 4 = 1/0/2 or missing!).
	mod3Hyps := make(map[string]string)
	for _, h := range flat.hyps {
		if pv, m, r, ok := pnMatchVarModEq(h.prop); ok && m == 4 && r == 3 {
			if _, isP := primes[pv]; isP {
				mod3Hyps[pv] = h.term
			}
		}
	}
	if len(mod3Hyps) == 0 {
		return "", false
	}

	// Find a hypothesis `p ∣ a^2 + b^2` (or `(a^2 + b^2) % p = 0`, or `(p : Int) ∣ a^2 + b^2`).
	var found *pnSumTwoSqHyp
	for _, h := range flat.hyps {
		c, ok := h.prop.(pnCmp)
		if !ok {
			continue
		}
		if c.op == pnTokDvd {
			pInner, pCast := pnUnwrapIntCast(c.left)
			pv, okP := pnAsVarName(pInner)
			if !okP || mod3Hyps[pv] == "" {
				continue
			}
			av, bv, isInt, isExp, okS := pnMatchSumTwoSqExpr(c.right, flat)
			if !okS || isInt != pCast {
				continue
			}
			found = &pnSumTwoSqHyp{pVar: pv, aVar: av, bVar: bv, hypTerm: h.term, isInt: isInt, isExpanded: isExp}
			break
		}
		if c.op == pnTokEq {
			tryMod := func(l, r pnExpr, reversed bool) *pnSumTwoSqHyp {
				z, okZ := pnAsInt64(r)
				if !okZ || z != 0 {
					return nil
				}
				mb, okM := l.(pnBin)
				if !okM || mb.op != pnTokPercent {
					return nil
				}
				pv, okP := pnAsVarName(mb.right)
				if !okP || mod3Hyps[pv] == "" {
					return nil
				}
				av, bv, isInt, isExp, okS := pnMatchSumTwoSqExpr(mb.left, flat)
				if !okS || isInt {
					return nil
				}
				return &pnSumTwoSqHyp{pVar: pv, aVar: av, bVar: bv, hypTerm: h.term, isModZero: true, modReversed: reversed, isExpanded: isExp}
			}
			if res := tryMod(c.left, c.right, false); res != nil {
				found = res
				break
			}
			if res := tryMod(c.right, c.left, true); res != nil {
				found = res
				break
			}
		}
	}
	if found == nil {
		return "", false
	}

	pVar, aVar, bVar := found.pVar, found.aVar, found.bVar
	hpTerm := primes[pVar]
	hp4Term := mod3Hyps[pVar]
	pf := flat.prefix

	// Check every conjunct of the goal is one of:
	//   - p ∣ a, p ∣ b, a % p = 0, b % p = 0
	//   - p ^ 2 ∣ a ^ 2 + b ^ 2 (or p * p ∣ ..., or b ^ 2 + a ^ 2, or (a^2 + b^2) % (p^2) = 0)
	//   - (for Int) (p : Int) ∣ a, (p : Int) ∣ b, (p : Int) ^ 2 ∣ a ^ 2 + b ^ 2
	var buildGoalTerm func(node pnProp) (string, bool)
	buildGoalTerm = func(node pnProp) (string, bool) {
		if a, ok := node.(pnAnd); ok {
			lt, okL := buildGoalTerm(a.left)
			rt, okR := buildGoalTerm(a.right)
			if !okL || !okR {
				return "", false
			}
			return fmt.Sprintf("⟨%s, %s⟩", lt, rt), true
		}
		c, ok := node.(pnCmp)
		if !ok {
			return "", false
		}
		if c.op == pnTokDvd {
			// Check `p ∣ a` / `p ∣ b`
			pInner, pCast := pnUnwrapIntCast(c.left)
			if pv, okP := pnAsVarName(pInner); okP && pv == pVar && pCast == found.isInt {
				if rv, okR := pnAsVarName(c.right); okR {
					if rv == aVar {
						return pf + "_hpa", true
					}
					if rv == bVar {
						return pf + "_hpb", true
					}
				}
			}
			// Check `p ^ 2 ∣ a ^ 2 + b ^ 2` (or `p * p ∣ ...`)
			pv, pe, pPowCast, _, okPP := pnMatchVarPowConst(c.left)
			if okPP && pv == pVar && pe == 2 && pPowCast == found.isInt {
				gv1, gv2, gInt, _, okG := pnMatchSumTwoSqExpr(c.right, flat)
				if okG && gInt == found.isInt && ((gv1 == aVar && gv2 == bVar) || (gv1 == bVar && gv2 == aVar)) {
					return fmt.Sprintf("(by simpa [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Int.pow_succ, Int.pow_zero, Int.one_mul, Nat.add_comm, Int.add_comm] using %s_hp2)", pf), true
				}
			}
			return "", false
		}
		if c.op == pnTokEq && !found.isInt {
			tryVarModZero := func(l, r pnExpr) (string, bool) {
				z, okZ := pnAsInt64(r)
				if !okZ || z != 0 {
					return "", false
				}
				mb, okM := l.(pnBin)
				if !okM || mb.op != pnTokPercent {
					return "", false
				}
				if rp, okRP := pnAsVarName(mb.right); okRP && rp == pVar {
					if la, okLA := pnAsVarName(mb.left); okLA {
						if la == aVar {
							return fmt.Sprintf("Nat.mod_eq_zero_of_dvd %s_hpa", pf), true
						}
						if la == bVar {
							return fmt.Sprintf("Nat.mod_eq_zero_of_dvd %s_hpb", pf), true
						}
					}
				}
				if pv, pe, pCast, _, okPP := pnMatchVarPowConst(mb.right); okPP && pv == pVar && pe == 2 && !pCast {
					gv1, gv2, gInt, _, okG := pnMatchSumTwoSqExpr(mb.left, flat)
					if okG && !gInt && ((gv1 == aVar && gv2 == bVar) || (gv1 == bVar && gv2 == aVar)) {
						return fmt.Sprintf("(by have %s_ht : %s ^ 2 ∣ %s ^ 2 + %s ^ 2 := %s_hp2; simpa [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.add_comm] using Nat.mod_eq_zero_of_dvd %s_ht)",
							pf, pVar, aVar, bVar, pf, pf), true
					}
				}
				return "", false
			}
			if t, ok := tryVarModZero(c.left, c.right); ok {
				return t, true
			}
			if t, ok := tryVarModZero(c.right, c.left); ok {
				return fmt.Sprintf("(%s).symm", t), true
			}
		}
		return "", false
	}

	goalTerm, ok := buildGoalTerm(flat.goal)
	if !ok {
		return "", false
	}

	var sb strings.Builder
	sb.WriteString(flat.emitIntro())
	fmt.Fprintf(&sb, "have %s_p4 : %s %% 4 = 3 := by have %s_h := %s; omega\n", pf, pVar, pf, hp4Term)
	pnEmitFreshmanFLTBlock(&sb, pf, pVar, hpTerm, true, true)
	fmt.Fprintf(&sb, "have %s_p3 : 3 ≤ %s := by omega\n", pf, pVar)

	// Pure-Nat odd-power sum divisibility (zero subtraction!)
	fmt.Fprintf(&sb, "have %s_odd_dvd : ∀ (%s_u %s_v %s_m : Nat), (%s_u + %s_v) ∣ (%s_u ^ (2 * %s_m + 1) + %s_v ^ (2 * %s_m + 1)) := by\n",
		pf, pf, pf, pf, pf, pf, pf, pf, pf, pf)
	fmt.Fprintf(&sb, "  intro %s_u %s_v %s_m\n", pf, pf, pf)
	fmt.Fprintf(&sb, "  induction %s_m with\n", pf)
	fmt.Fprintf(&sb, "  | zero => simp\n")
	fmt.Fprintf(&sb, "  | succ %s_k %s_ih =>\n", pf, pf)
	fmt.Fprintf(&sb, "    have %s_hid : (%s_u + %s_v) * (%s_u ^ (2 * %s_k + 2) + %s_v ^ (2 * %s_k + 2)) =\n",
		pf, pf, pf, pf, pf, pf, pf)
	fmt.Fprintf(&sb, "        (%s_u ^ (2 * (%s_k + 1) + 1) + %s_v ^ (2 * (%s_k + 1) + 1)) + %s_u * %s_v * (%s_u ^ (2 * %s_k + 1) + %s_v ^ (2 * %s_k + 1)) := by\n",
		pf, pf, pf, pf, pf, pf, pf, pf, pf, pf)
	fmt.Fprintf(&sb, "      have %s_he1 : 2 * (%s_k + 1) + 1 = (2 * %s_k + 2) + 1 := by omega\n", pf, pf, pf)
	fmt.Fprintf(&sb, "      have %s_he2 : 2 * %s_k + 2 = (2 * %s_k + 1) + 1 := by omega\n", pf, pf, pf)
	fmt.Fprintf(&sb, "      rw [%s_he1, Nat.pow_succ %s_u, Nat.pow_succ %s_v, %s_he2, Nat.pow_succ %s_u, Nat.pow_succ %s_v]\n",
		pf, pf, pf, pf, pf, pf)
	fmt.Fprintf(&sb, "      grind\n")
	fmt.Fprintf(&sb, "    have %s_hbig : (%s_u + %s_v) ∣ (%s_u ^ (2 * (%s_k + 1) + 1) + %s_v ^ (2 * (%s_k + 1) + 1)) + %s_u * %s_v * (%s_u ^ (2 * %s_k + 1) + %s_v ^ (2 * %s_k + 1)) := by\n",
		pf, pf, pf, pf, pf, pf, pf, pf, pf, pf, pf, pf, pf)
	fmt.Fprintf(&sb, "      rw [← %s_hid]\n", pf)
	fmt.Fprintf(&sb, "      exact Nat.dvd_mul_right _ _\n")
	fmt.Fprintf(&sb, "    have %s_htail : (%s_u + %s_v) ∣ %s_u * %s_v * (%s_u ^ (2 * %s_k + 1) + %s_v ^ (2 * %s_k + 1)) :=\n",
		pf, pf, pf, pf, pf, pf, pf, pf, pf)
	fmt.Fprintf(&sb, "      Nat.dvd_mul_left_of_dvd %s_ih (%s_u * %s_v)\n", pf, pf, pf)
	fmt.Fprintf(&sb, "    exact (Nat.dvd_add_left %s_htail).mp %s_hbig\n", pf, pf)

	// Prove general Nat descent helper for this prime p.
	fmt.Fprintf(&sb, "have %s_nat_descent : ∀ %s_x %s_y : Nat, %s ∣ %s_x ^ 2 + %s_y ^ 2 → %s ∣ %s_x ∧ %s ∣ %s_y := by\n",
		pf, pf, pf, pVar, pf, pf, pVar, pf, pVar, pf)
	fmt.Fprintf(&sb, "  intro %s_x %s_y %s_hdvd\n", pf, pf, pf)
	fmt.Fprintf(&sb, "  have %s_hx : %s ∣ %s_x := by\n", pf, pVar, pf)
	fmt.Fprintf(&sb, "    exact Classical.byContradiction fun %s_hndx => by\n", pf)
	fmt.Fprintf(&sb, "      have %s_hndy : ¬(%s ∣ %s_y) := fun %s_hpy => by\n", pf, pVar, pf, pf)
	fmt.Fprintf(&sb, "        have %s_hpy2 : %s ∣ %s_y ^ 2 := by rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_zero]; exact Nat.dvd_mul_left_of_dvd %s_hpy _\n", pf, pVar, pf, pf)
	fmt.Fprintf(&sb, "        have %s_hpx2 : %s ∣ %s_x ^ 2 := (Nat.dvd_add_left %s_hpy2).mp %s_hdvd\n", pf, pVar, pf, pf, pf)
	fmt.Fprintf(&sb, "        rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_zero, Nat.one_mul] at %s_hpx2\n", pf)
	fmt.Fprintf(&sb, "        rcases %s_euclid %s_x %s_x %s_hpx2 with %s_h | %s_h <;> exact %s_hndx %s_h\n", pf, pf, pf, pf, pf, pf, pf, pf)
	fmt.Fprintf(&sb, "      have %s_hodd := %s_odd_dvd (%s_x ^ 2) (%s_y ^ 2) (%s / 4)\n", pf, pf, pf, pf, pVar)
	fmt.Fprintf(&sb, "      have %s_hexp : 2 * (2 * (%s / 4) + 1) = %s - 1 := by omega\n", pf, pVar, pVar)
	fmt.Fprintf(&sb, "      have %s_hpow_x : (%s_x ^ 2) ^ (2 * (%s / 4) + 1) = %s_x ^ (%s - 1) := by rw [← Nat.pow_mul, %s_hexp]\n", pf, pf, pVar, pf, pVar, pf)
	fmt.Fprintf(&sb, "      have %s_hpow_y : (%s_y ^ 2) ^ (2 * (%s / 4) + 1) = %s_y ^ (%s - 1) := by rw [← Nat.pow_mul, %s_hexp]\n", pf, pf, pVar, pf, pVar, pf)
	fmt.Fprintf(&sb, "      rw [%s_hpow_x, %s_hpow_y] at %s_hodd\n", pf, pf, pf)
	fmt.Fprintf(&sb, "      have %s_hpsum : %s ∣ %s_x ^ (%s - 1) + %s_y ^ (%s - 1) := Nat.dvd_trans %s_hdvd %s_hodd\n",
		pf, pVar, pf, pVar, pf, pVar, pf, pf)
	fmt.Fprintf(&sb, "      have %s_hmod0 : (%s_x ^ (%s - 1) + %s_y ^ (%s - 1)) %% %s = 0 := Nat.mod_eq_zero_of_dvd %s_hpsum\n",
		pf, pf, pVar, pf, pVar, pVar, pf)
	fmt.Fprintf(&sb, "      rw [Nat.add_mod, %s_flt1 %s_x %s_hndx, %s_flt1 %s_y %s_hndy, Nat.mod_eq_of_lt (by omega)] at %s_hmod0\n",
		pf, pf, pf, pf, pf, pf, pf)
	fmt.Fprintf(&sb, "      omega\n")
	fmt.Fprintf(&sb, "  have %s_hy : %s ∣ %s_y := by\n", pf, pVar, pf)
	fmt.Fprintf(&sb, "    have %s_hpx2 : %s ∣ %s_x ^ 2 := by rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_zero]; exact Nat.dvd_mul_left_of_dvd %s_hx _\n", pf, pVar, pf, pf)
	fmt.Fprintf(&sb, "    have %s_hpy2 : %s ∣ %s_y ^ 2 := (Nat.dvd_add_right %s_hpx2).mp %s_hdvd\n", pf, pVar, pf, pf, pf)
	fmt.Fprintf(&sb, "    rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_zero, Nat.one_mul] at %s_hpy2\n", pf)
	fmt.Fprintf(&sb, "    rcases %s_euclid %s_y %s_y %s_hpy2 with %s_h | %s_h <;> exact %s_h\n", pf, pf, pf, pf, pf, pf, pf)
	fmt.Fprintf(&sb, "  exact ⟨%s_hx, %s_hy⟩\n", pf, pf)

	if !found.isInt {
		if found.isModZero {
			hypRef := found.hypTerm
			if found.modReversed {
				hypRef = fmt.Sprintf("(%s).symm", found.hypTerm)
			}
			fmt.Fprintf(&sb, "have %s_hdvd_norm : %s ∣ %s ^ 2 + %s ^ 2 := by\n", pf, pVar, aVar, bVar)
			fmt.Fprintf(&sb, "  have %s_hm : (%s ^ 2 + %s ^ 2) %% %s = 0 := by simpa [Nat.pow_succ, Nat.pow_zero, Nat.one_mul] using %s\n",
				pf, aVar, bVar, pVar, hypRef)
			fmt.Fprintf(&sb, "  exact Nat.dvd_of_mod_eq_zero %s_hm\n", pf)
		} else {
			fmt.Fprintf(&sb, "have %s_hdvd_norm : %s ∣ %s ^ 2 + %s ^ 2 := by simpa [Nat.pow_succ, Nat.pow_zero, Nat.one_mul] using %s\n",
				pf, pVar, aVar, bVar, found.hypTerm)
		}
		fmt.Fprintf(&sb, "have ⟨%s_hpa, %s_hpb⟩ := %s_nat_descent %s %s %s_hdvd_norm\n", pf, pf, pf, aVar, bVar, pf)
		fmt.Fprintf(&sb, "have %s_hp2 : %s ^ 2 ∣ %s ^ 2 + %s ^ 2 := by\n", pf, pVar, aVar, bVar)
		fmt.Fprintf(&sb, "  rcases %s_hpa with ⟨%s_ka, %s_hka⟩\n", pf, pf, pf)
		fmt.Fprintf(&sb, "  rcases %s_hpb with ⟨%s_kb, %s_hkb⟩\n", pf, pf, pf)
		fmt.Fprintf(&sb, "  refine ⟨%s_ka ^ 2 + %s_kb ^ 2, ?_⟩\n", pf, pf)
		fmt.Fprintf(&sb, "  rw [%s_hka, %s_hkb]\n", pf, pf)
		fmt.Fprintf(&sb, "  simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]\n")
		fmt.Fprintf(&sb, "  grind\n")
	} else {
		// Lift Int hypothesis `(p : Int) ∣ a^2 + b^2` to Nat via `natAbs`.
		fmt.Fprintf(&sb, "have %s_sq_abs : ∀ %s_z : Int, ((%s_z.natAbs ^ 2 : Nat) : Int) = %s_z ^ 2 := by\n", pf, pf, pf, pf)
		fmt.Fprintf(&sb, "  intro %s_z\n", pf)
		fmt.Fprintf(&sb, "  simp only [Int.natCast_pow, Int.pow_succ, Int.pow_zero, Int.one_mul]\n")
		fmt.Fprintf(&sb, "  rcases Int.natAbs_eq %s_z with %s_h | %s_h <;> grind\n", pf, pf, pf)
		fmt.Fprintf(&sb, "have %s_hdvd_nat : %s ∣ %s.natAbs ^ 2 + %s.natAbs ^ 2 := by\n", pf, pVar, aVar, bVar)
		fmt.Fprintf(&sb, "  apply Int.ofNat_dvd.mp\n")
		fmt.Fprintf(&sb, "  rw [Int.natCast_add, %s_sq_abs %s, %s_sq_abs %s]\n", pf, aVar, pf, bVar)
		fmt.Fprintf(&sb, "  simpa [Int.pow_succ, Int.pow_zero, Int.one_mul] using %s\n", found.hypTerm)
		fmt.Fprintf(&sb, "have ⟨%s_hpa_n, %s_hpb_n⟩ := %s_nat_descent %s.natAbs %s.natAbs %s_hdvd_nat\n", pf, pf, pf, aVar, bVar, pf)
		fmt.Fprintf(&sb, "have %s_hpa : (%s : Int) ∣ %s := Int.ofNat_dvd_left.mpr %s_hpa_n\n", pf, pVar, aVar, pf)
		fmt.Fprintf(&sb, "have %s_hpb : (%s : Int) ∣ %s := Int.ofNat_dvd_left.mpr %s_hpb_n\n", pf, pVar, bVar, pf)
		fmt.Fprintf(&sb, "have %s_hp2 : (%s : Int) ^ 2 ∣ %s ^ 2 + %s ^ 2 := by\n", pf, pVar, aVar, bVar)
		fmt.Fprintf(&sb, "  rcases %s_hpa with ⟨%s_ka, %s_hka⟩\n", pf, pf, pf)
		fmt.Fprintf(&sb, "  rcases %s_hpb with ⟨%s_kb, %s_hkb⟩\n", pf, pf, pf)
		fmt.Fprintf(&sb, "  refine ⟨%s_ka ^ 2 + %s_kb ^ 2, ?_⟩\n", pf, pf)
		fmt.Fprintf(&sb, "  rw [%s_hka, %s_hkb]\n", pf, pf)
		fmt.Fprintf(&sb, "  simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]\n")
		fmt.Fprintf(&sb, "  grind\n")
	}

	fmt.Fprintf(&sb, "exact %s\n", goalTerm)
	return strings.TrimRight(sb.String(), "\n"), true
}

// ============================================================================
// Engine 5: Infinitely Many Primes in Residue Classes
// ============================================================================

type pnInfPrimeAtomKind int

const (
	pnAtomPrime pnInfPrimeAtomKind = iota
	pnAtomBound
	pnAtomMod
)

type pnInfPrimeAnalysis struct {
	nVar        string
	pVar        string
	maxShift    int64 // need p > n + maxShift
	hasPrime    bool
	hasBound    bool
	hasMod      bool
	modulus     int64
	residue     int64
	modReversed bool
}

// pnMatchLinearShift matches `v` (shift 0) or `v + c` / `c + v` (shift c >= 0).
func pnMatchLinearShift(e pnExpr) (string, int64, bool) {
	if v, ok := pnAsVarName(e); ok {
		return v, 0, true
	}
	if b, ok := e.(pnBin); ok && b.op == pnTokPlus {
		if v, okV := pnAsVarName(b.left); okV {
			if c, okC := pnAsInt64(b.right); okC && c >= 0 {
				return v, c, true
			}
		}
		if v, okV := pnAsVarName(b.right); okV {
			if c, okC := pnAsInt64(b.left); okC && c >= 0 {
				return v, c, true
			}
		}
	}
	return "", 0, false
}

func pnSynthInfPrimesResidue(flat *pnFlatStmt) (string, bool) {
	ex, ok := flat.goal.(pnExists)
	if !ok || len(ex.binders) != 1 {
		return "", false
	}
	pBinder := ex.binders[0]
	if pBinder.typ != "" && pBinder.typ != "Nat" {
		return "", false
	}
	pVar := pBinder.name
	// Soundness: reject existential binder shadowing a universally bound variable (e.g. `∀ n, ∃ n, n < n ∧ ...`).
	if _, shadowed := flat.vars[pVar]; shadowed {
		return "", false
	}
	pf := flat.prefix

	an := &pnInfPrimeAnalysis{pVar: pVar}

	var inspectAtom func(node pnProp) bool
	inspectAtom = func(node pnProp) bool {
		if a, ok := node.(pnAnd); ok {
			return inspectAtom(a.left) && inspectAtom(a.right)
		}
		// `NoetherPrime p`
		if pr, ok := node.(pnPred); ok && pr.name == "NoetherPrime" && len(pr.args) == 1 {
			if v, okV := pnAsVarName(pr.args[0]); okV && v == pVar {
				an.hasPrime = true
				return true
			}
			return false
		}
		// `p % M = r` or `r = p % M`
		if v, m, r, ok := pnMatchVarModEq(node); ok && v == pVar {
			if an.hasMod && (an.modulus != m || an.residue != r) {
				return false
			}
			an.hasMod = true
			an.modulus = m
			an.residue = r
			if c, okC := node.(pnCmp); okC {
				if _, okR := pnAsInt64(c.left); okR {
					an.modReversed = true
				}
			}
			return true
		}
		// Lower bound `n < p`, `n ≤ p`, `p > n`, `p ≥ n`, `n + c < p`, `n + c ≤ p`
		if c, ok := node.(pnCmp); ok {
			var nv string
			var shift int64
			matched := false
			switch c.op {
			case pnTokLt:
				if rv, okR := pnAsVarName(c.right); okR && rv == pVar {
					if v, s, okL := pnMatchLinearShift(c.left); okL && v != pVar && flat.isNatVar(v) {
						nv, shift, matched = v, s, true
					}
				}
			case pnTokLe:
				if rv, okR := pnAsVarName(c.right); okR && rv == pVar {
					if v, s, okL := pnMatchLinearShift(c.left); okL && v != pVar && flat.isNatVar(v) {
						nv, shift, matched = v, s, true
					}
				}
			case pnTokGt:
				if lv, okL := pnAsVarName(c.left); okL && lv == pVar {
					if v, s, okR := pnMatchLinearShift(c.right); okR && v != pVar && flat.isNatVar(v) {
						nv, shift, matched = v, s, true
					}
				}
			case pnTokGe:
				if lv, okL := pnAsVarName(c.left); okL && lv == pVar {
					if v, s, okR := pnMatchLinearShift(c.right); okR && v != pVar && flat.isNatVar(v) {
						nv, shift, matched = v, s, true
					}
				}
			}
			if matched {
				if an.hasBound && an.nVar != nv {
					return false
				}
				an.hasBound = true
				an.nVar = nv
				if shift > an.maxShift {
					an.maxShift = shift
				}
				return true
			}
		}
		return false
	}

	if !inspectAtom(ex.body) || !an.hasPrime || !an.hasBound {
		return "", false
	}

	// Strict mathematical soundness guard for residue class!
	// Reject ALL non-coprime classes (`p % 4 = 0`, `p % 4 = 2`, `p % 6 = 0/2/3/4`, etc.)
	// and any residue >= modulus or unsupported modulus.
	isEuclid := !an.hasMod
	isMod4Eq1 := false
	if an.hasMod {
		if an.modulus <= 1 || an.residue < 0 || an.residue >= an.modulus {
			return "", false
		}
		if pnGCDInt64(an.modulus, an.residue) != 1 {
			return "", false
		}
		switch {
		case (an.modulus == 3 && an.residue == 2) ||
			(an.modulus == 4 && an.residue == 3) ||
			(an.modulus == 6 && an.residue == 5):
			// Elementary Euclid-Dirichlet class (M, M - 1).
		case an.modulus == 4 && an.residue == 1:
			isMod4Eq1 = true
		default:
			return "", false
		}
	}

	// Helper to reconstruct the exact conjunction tree of ex.body.
	var emitConjProof func(node pnProp) string
	emitConjProof = func(node pnProp) string {
		if a, ok := node.(pnAnd); ok {
			return fmt.Sprintf("⟨%s, %s⟩", emitConjProof(a.left), emitConjProof(a.right))
		}
		if pr, ok := node.(pnPred); ok && pr.name == "NoetherPrime" {
			return pf + "_hpp"
		}
		if _, _, _, ok := pnMatchVarModEq(node); ok {
			if c, okC := node.(pnCmp); okC {
				if _, okL := pnAsInt64(c.left); okL {
					return fmt.Sprintf("(%s_hpr).symm", pf)
				}
			}
			return pf + "_hpr"
		}
		return fmt.Sprintf("(by omega)")
	}

	boundArg := fmt.Sprintf("(%s + %d)", an.nVar, an.maxShift+1)
	if an.maxShift == 0 {
		boundArg = fmt.Sprintf("(%s + 1)", an.nVar)
	}

	var sb strings.Builder
	sb.WriteString(flat.emitIntro())

	// Local self-contained factorial via Nat.rec (does NOT depend on noetherFact in preamble!).
	fmt.Fprintf(&sb, "let %s_fact : Nat → Nat := Nat.rec 1 (fun %s_k %s_acc => (%s_k + 1) * %s_acc)\n", pf, pf, pf, pf, pf)
	fmt.Fprintf(&sb, "have %s_fact_pos : ∀ %s_m : Nat, 0 < %s_fact %s_m := by\n", pf, pf, pf, pf)
	fmt.Fprintf(&sb, "  intro %s_m\n", pf)
	fmt.Fprintf(&sb, "  induction %s_m with\n", pf)
	fmt.Fprintf(&sb, "  | zero => decide\n")
	fmt.Fprintf(&sb, "  | succ %s_k %s_ih => show 0 < (%s_k + 1) * %s_fact %s_k; exact Nat.mul_pos (Nat.succ_pos %s_k) %s_ih\n",
		pf, pf, pf, pf, pf, pf, pf)
	fmt.Fprintf(&sb, "have %s_dvd_fact : ∀ %s_d %s_m : Nat, 1 ≤ %s_d → %s_d ≤ %s_m → %s_d ∣ %s_fact %s_m := by\n",
		pf, pf, pf, pf, pf, pf, pf, pf, pf)
	fmt.Fprintf(&sb, "  intro %s_d %s_m %s_h1 %s_hle\n", pf, pf, pf, pf)
	fmt.Fprintf(&sb, "  induction %s_m with\n", pf)
	fmt.Fprintf(&sb, "  | zero => omega\n")
	fmt.Fprintf(&sb, "  | succ %s_k %s_ih =>\n", pf, pf)
	fmt.Fprintf(&sb, "    show %s_d ∣ (%s_k + 1) * %s_fact %s_k\n", pf, pf, pf, pf)
	fmt.Fprintf(&sb, "    rcases Nat.eq_or_lt_of_le %s_hle with rfl | %s_hlt\n", pf, pf)
	fmt.Fprintf(&sb, "    · exact Nat.dvd_mul_right _ _\n")
	fmt.Fprintf(&sb, "    · exact Nat.dvd_mul_left_of_dvd (%s_ih (by omega)) _\n", pf)

	if isEuclid {
		fmt.Fprintf(&sb, "have %s_exists_prime : ∀ %s_m : Nat, 2 ≤ %s_m → ∃ %s_p : Nat, NoetherPrime %s_p ∧ %s_p ∣ %s_m := by\n",
			pf, pf, pf, pf, pf, pf, pf)
		fmt.Fprintf(&sb, "  intro %s_m\n", pf)
		fmt.Fprintf(&sb, "  induction %s_m using Nat.strongRecOn with\n", pf)
		fmt.Fprintf(&sb, "  | ind %s_m %s_ih =>\n", pf, pf)
		fmt.Fprintf(&sb, "    intro %s_hm2\n", pf)
		fmt.Fprintf(&sb, "    by_cases %s_hp : NoetherPrime %s_m\n", pf, pf)
		fmt.Fprintf(&sb, "    · exact ⟨%s_m, %s_hp, Nat.dvd_refl %s_m⟩\n", pf, pf, pf)
		fmt.Fprintf(&sb, "    · have %s_hex : ∃ %s_d : Nat, %s_d ∣ %s_m ∧ %s_d ≠ 1 ∧ %s_d ≠ %s_m :=\n", pf, pf, pf, pf, pf, pf, pf)
		fmt.Fprintf(&sb, "        Classical.byContradiction fun %s_hnone => %s_hp ⟨%s_hm2, fun %s_d %s_hd =>\n", pf, pf, pf, pf, pf)
		fmt.Fprintf(&sb, "          Classical.byContradiction fun %s_hne => %s_hnone ⟨%s_d, %s_hd, fun %s_h1 => %s_hne (Or.inl %s_h1), fun %s_h2 => %s_hne (Or.inr %s_h2)⟩⟩\n",
			pf, pf, pf, pf, pf, pf, pf, pf, pf, pf)
		fmt.Fprintf(&sb, "      rcases %s_hex with ⟨%s_d, %s_hdm, %s_hd1, %s_hdne⟩\n", pf, pf, pf, pf, pf)
		fmt.Fprintf(&sb, "      have %s_hdpos := Nat.pos_of_dvd_of_pos %s_hdm (by omega)\n", pf, pf)
		fmt.Fprintf(&sb, "      have %s_hdle := Nat.le_of_dvd (by omega) %s_hdm\n", pf, pf)
		fmt.Fprintf(&sb, "      rcases %s_ih %s_d (by omega) (by omega) with ⟨%s_p, %s_hpp, %s_hpd⟩\n", pf, pf, pf, pf, pf)
		fmt.Fprintf(&sb, "      exact ⟨%s_p, %s_hpp, Nat.dvd_trans %s_hpd %s_hdm⟩\n", pf, pf, pf, pf)
		fmt.Fprintf(&sb, "have %s_hf_pos := %s_fact_pos %s\n", pf, pf, boundArg)
		fmt.Fprintf(&sb, "rcases %s_exists_prime (%s_fact %s + 1) (by omega) with ⟨%s_p, %s_hpp, %s_hpdvd⟩\n",
			pf, pf, boundArg, pf, pf, pf)
		fmt.Fprintf(&sb, "have %s_hgt : %s + %d < %s_p := by\n", pf, an.nVar, an.maxShift, pf)
		fmt.Fprintf(&sb, "  exact Classical.byContradiction fun %s_hle => by\n", pf)
		fmt.Fprintf(&sb, "    have %s_hple : %s_p ≤ %s := by omega\n", pf, pf, boundArg)
		fmt.Fprintf(&sb, "    have %s_hpge1 : 1 ≤ %s_p := by have %s_h := (%s_hpp).1; omega\n", pf, pf, pf, pf)
		fmt.Fprintf(&sb, "    have %s_hpf : %s_p ∣ %s_fact %s := %s_dvd_fact %s_p %s %s_hpge1 %s_hple\n",
			pf, pf, pf, boundArg, pf, pf, boundArg, pf, pf)
		fmt.Fprintf(&sb, "    have %s_hp1 : %s_p ∣ 1 := (Nat.dvd_add_right %s_hpf).mp %s_hpdvd\n", pf, pf, pf, pf)
		fmt.Fprintf(&sb, "    have %s_hple1 := Nat.le_of_dvd (by decide) %s_hp1\n", pf, pf)
		fmt.Fprintf(&sb, "    have %s_hp2 := (%s_hpp).1\n", pf, pf)
		fmt.Fprintf(&sb, "    omega\n")
		fmt.Fprintf(&sb, "exact ⟨%s_p, %s⟩\n", pf, emitConjProof(ex.body))
		return strings.TrimRight(sb.String(), "\n"), true
	}

	if isMod4Eq1 {
		// Infinitely many primes p ≡ 1 (mod 4) via N = (2 * fact(n + s + 1))^2 + 1 + Engine 4's descent!
		fmt.Fprintf(&sb, "have %s_exists_prime : ∀ %s_m : Nat, 2 ≤ %s_m → ∃ %s_p : Nat, NoetherPrime %s_p ∧ %s_p ∣ %s_m := by\n",
			pf, pf, pf, pf, pf, pf, pf)
		fmt.Fprintf(&sb, "  intro %s_m\n", pf)
		fmt.Fprintf(&sb, "  induction %s_m using Nat.strongRecOn with\n", pf)
		fmt.Fprintf(&sb, "  | ind %s_m %s_ih =>\n", pf, pf)
		fmt.Fprintf(&sb, "    intro %s_hm2\n", pf)
		fmt.Fprintf(&sb, "    by_cases %s_hp : NoetherPrime %s_m\n", pf, pf)
		fmt.Fprintf(&sb, "    · exact ⟨%s_m, %s_hp, Nat.dvd_refl %s_m⟩\n", pf, pf, pf)
		fmt.Fprintf(&sb, "    · have %s_hex : ∃ %s_d : Nat, %s_d ∣ %s_m ∧ %s_d ≠ 1 ∧ %s_d ≠ %s_m :=\n", pf, pf, pf, pf, pf, pf, pf)
		fmt.Fprintf(&sb, "        Classical.byContradiction fun %s_hnone => %s_hp ⟨%s_hm2, fun %s_d %s_hd =>\n", pf, pf, pf, pf, pf)
		fmt.Fprintf(&sb, "          Classical.byContradiction fun %s_hne => %s_hnone ⟨%s_d, %s_hd, fun %s_h1 => %s_hne (Or.inl %s_h1), fun %s_h2 => %s_hne (Or.inr %s_h2)⟩⟩\n",
			pf, pf, pf, pf, pf, pf, pf, pf, pf, pf)
		fmt.Fprintf(&sb, "      rcases %s_hex with ⟨%s_d, %s_hdm, %s_hd1, %s_hdne⟩\n", pf, pf, pf, pf, pf)
		fmt.Fprintf(&sb, "      have %s_hdpos := Nat.pos_of_dvd_of_pos %s_hdm (by omega)\n", pf, pf)
		fmt.Fprintf(&sb, "      have %s_hdle := Nat.le_of_dvd (by omega) %s_hdm\n", pf, pf)
		fmt.Fprintf(&sb, "      rcases %s_ih %s_d (by omega) (by omega) with ⟨%s_p, %s_hpp, %s_hpd⟩\n", pf, pf, pf, pf, pf)
		fmt.Fprintf(&sb, "      exact ⟨%s_p, %s_hpp, Nat.dvd_trans %s_hpd %s_hdm⟩\n", pf, pf, pf, pf)
		fmt.Fprintf(&sb, "have %s_hf_pos := %s_fact_pos %s\n", pf, pf, boundArg)
		fmt.Fprintf(&sb, "have %s_hN2 : 2 ≤ (2 * %s_fact %s) ^ 2 + 1 := by\n", pf, pf, boundArg)
		fmt.Fprintf(&sb, "  have %s_h1 : 1 ≤ (2 * %s_fact %s) ^ 2 := Nat.one_le_pow 2 _ (by omega)\n", pf, pf, boundArg)
		fmt.Fprintf(&sb, "  omega\n")
		fmt.Fprintf(&sb, "rcases %s_exists_prime ((2 * %s_fact %s) ^ 2 + 1) %s_hN2 with ⟨%s_p, %s_hpp, %s_hpdvd⟩\n",
			pf, pf, boundArg, pf, pf, pf, pf)
		fmt.Fprintf(&sb, "have %s_hgt : %s + %d < %s_p := by\n", pf, an.nVar, an.maxShift, pf)
		fmt.Fprintf(&sb, "  exact Classical.byContradiction fun %s_hle => by\n", pf)
		fmt.Fprintf(&sb, "    have %s_hple : %s_p ≤ %s := by omega\n", pf, pf, boundArg)
		fmt.Fprintf(&sb, "    have %s_hpge1 : 1 ≤ %s_p := by have %s_h := (%s_hpp).1; omega\n", pf, pf, pf, pf)
		fmt.Fprintf(&sb, "    have %s_hpf : %s_p ∣ %s_fact %s := %s_dvd_fact %s_p %s %s_hpge1 %s_hple\n",
			pf, pf, pf, boundArg, pf, pf, boundArg, pf, pf)
		fmt.Fprintf(&sb, "    have %s_hp2f : %s_p ∣ (2 * %s_fact %s) ^ 2 := by\n", pf, pf, pf, boundArg)
		fmt.Fprintf(&sb, "      rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_zero, Nat.one_mul]\n")
		fmt.Fprintf(&sb, "      exact Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_left_of_dvd %s_hpf 2) _\n", pf)
		fmt.Fprintf(&sb, "    have %s_hp1 : %s_p ∣ 1 := (Nat.dvd_add_right %s_hp2f).mp %s_hpdvd\n", pf, pf, pf, pf)
		fmt.Fprintf(&sb, "    have %s_hple1 := Nat.le_of_dvd (by decide) %s_hp1\n", pf, pf)
		fmt.Fprintf(&sb, "    have %s_hp2 := (%s_hpp).1\n", pf, pf)
		fmt.Fprintf(&sb, "    omega\n")
		fmt.Fprintf(&sb, "have %s_hpr : %s_p %% 4 = 1 := by\n", pf, pf)
		fmt.Fprintf(&sb, "  have %s_hp2 : 2 ≤ %s_p := (%s_hpp).1\n", pf, pf, pf)
		fmt.Fprintf(&sb, "  have %s_hodd : %s_p %% 2 ≠ 0 := by\n", pf, pf)
		fmt.Fprintf(&sb, "    intro %s_he\n", pf)
		fmt.Fprintf(&sb, "    have %s_h2p : 2 ∣ %s_p := Nat.dvd_of_mod_eq_zero %s_he\n", pf, pf, pf)
		fmt.Fprintf(&sb, "    have %s_h2N : 2 ∣ (2 * %s_fact %s) ^ 2 + 1 := Nat.dvd_trans %s_h2p %s_hpdvd\n", pf, pf, boundArg, pf, pf)
		fmt.Fprintf(&sb, "    have %s_h2sq : 2 ∣ (2 * %s_fact %s) ^ 2 := by\n", pf, pf, boundArg)
		fmt.Fprintf(&sb, "      rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_zero, Nat.one_mul]\n")
		fmt.Fprintf(&sb, "      exact Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_right 2 _) _\n")
		fmt.Fprintf(&sb, "    have %s_h21 : 2 ∣ 1 := (Nat.dvd_add_right %s_h2sq).mp %s_h2N\n", pf, pf, pf)
		fmt.Fprintf(&sb, "    have %s_hle := Nat.le_of_dvd (by decide) %s_h21\n", pf, pf)
		fmt.Fprintf(&sb, "    omega\n")
		fmt.Fprintf(&sb, "  have %s_hne3 : %s_p %% 4 ≠ 3 := by\n", pf, pf)
		fmt.Fprintf(&sb, "    intro %s_h3\n", pf)
		var fltBuf strings.Builder
		pnEmitFreshmanFLTBlock(&fltBuf, pf+"f", pf+"_p", pf+"_hpp", true, true)
		for _, line := range strings.Split(strings.TrimRight(fltBuf.String(), "\n"), "\n") {
			sb.WriteString("    ")
			sb.WriteString(line)
			sb.WriteByte('\n')
		}
		fmt.Fprintf(&sb, "    have %s_odd_dvd : ∀ (%s_u %s_v %s_m : Nat), (%s_u + %s_v) ∣ (%s_u ^ (2 * %s_m + 1) + %s_v ^ (2 * %s_m + 1)) := by\n",
			pf, pf, pf, pf, pf, pf, pf, pf, pf, pf)
		fmt.Fprintf(&sb, "      intro %s_u %s_v %s_m\n", pf, pf, pf)
		fmt.Fprintf(&sb, "      induction %s_m with\n", pf)
		fmt.Fprintf(&sb, "      | zero => simp\n")
		fmt.Fprintf(&sb, "      | succ %s_k %s_ih =>\n", pf, pf)
		fmt.Fprintf(&sb, "        have %s_hid : (%s_u + %s_v) * (%s_u ^ (2 * %s_k + 2) + %s_v ^ (2 * %s_k + 2)) =\n",
			pf, pf, pf, pf, pf, pf, pf)
		fmt.Fprintf(&sb, "            (%s_u ^ (2 * (%s_k + 1) + 1) + %s_v ^ (2 * (%s_k + 1) + 1)) + %s_u * %s_v * (%s_u ^ (2 * %s_k + 1) + %s_v ^ (2 * %s_k + 1)) := by\n",
			pf, pf, pf, pf, pf, pf, pf, pf, pf, pf)
		fmt.Fprintf(&sb, "          have %s_he1 : 2 * (%s_k + 1) + 1 = (2 * %s_k + 2) + 1 := by omega\n", pf, pf, pf)
		fmt.Fprintf(&sb, "          have %s_he2 : 2 * %s_k + 2 = (2 * %s_k + 1) + 1 := by omega\n", pf, pf, pf)
		fmt.Fprintf(&sb, "          rw [%s_he1, Nat.pow_succ %s_u, Nat.pow_succ %s_v, %s_he2, Nat.pow_succ %s_u, Nat.pow_succ %s_v]\n",
			pf, pf, pf, pf, pf, pf)
		fmt.Fprintf(&sb, "          grind\n")
		fmt.Fprintf(&sb, "        have %s_hbig : (%s_u + %s_v) ∣ (%s_u ^ (2 * (%s_k + 1) + 1) + %s_v ^ (2 * (%s_k + 1) + 1)) + %s_u * %s_v * (%s_u ^ (2 * %s_k + 1) + %s_v ^ (2 * %s_k + 1)) := by\n",
			pf, pf, pf, pf, pf, pf, pf, pf, pf, pf, pf, pf, pf)
		fmt.Fprintf(&sb, "          rw [← %s_hid]; exact Nat.dvd_mul_right _ _\n", pf)
		fmt.Fprintf(&sb, "        exact (Nat.dvd_add_left (Nat.dvd_mul_left_of_dvd %s_ih (%s_u * %s_v))).mp %s_hbig\n", pf, pf, pf, pf)
		fmt.Fprintf(&sb, "    have %s_hnd1 : ¬(%s_p ∣ 1) := fun %s_hd => by have %s_hl := Nat.le_of_dvd (by decide) %s_hd; omega\n",
			pf, pf, pf, pf, pf)
		fmt.Fprintf(&sb, "    have %s_hndA : ¬(%s_p ∣ 2 * %s_fact %s) := fun %s_hd => by\n", pf, pf, pf, boundArg, pf)
		fmt.Fprintf(&sb, "      have %s_hsq : %s_p ∣ (2 * %s_fact %s) ^ 2 := by rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_zero]; exact Nat.dvd_mul_left_of_dvd %s_hd _\n",
			pf, pf, pf, boundArg, pf)
		fmt.Fprintf(&sb, "      exact %s_hnd1 ((Nat.dvd_add_right %s_hsq).mp %s_hpdvd)\n", pf, pf, pf)
		fmt.Fprintf(&sb, "    have %s_hodd2 := %s_odd_dvd ((2 * %s_fact %s) ^ 2) (1 ^ 2) (%s_p / 4)\n", pf, pf, pf, boundArg, pf)
		fmt.Fprintf(&sb, "    have %s_hexp : 2 * (2 * (%s_p / 4) + 1) = %s_p - 1 := by omega\n", pf, pf, pf)
		fmt.Fprintf(&sb, "    have %s_hpowA : ((2 * %s_fact %s) ^ 2) ^ (2 * (%s_p / 4) + 1) = (2 * %s_fact %s) ^ (%s_p - 1) := by rw [← Nat.pow_mul, %s_hexp]\n",
			pf, pf, boundArg, pf, pf, boundArg, pf, pf)
		fmt.Fprintf(&sb, "    have %s_hpow1 : (1 ^ 2) ^ (2 * (%s_p / 4) + 1) = 1 ^ (%s_p - 1) := by rw [← Nat.pow_mul, %s_hexp]\n",
			pf, pf, pf, pf)
		fmt.Fprintf(&sb, "    rw [%s_hpowA, %s_hpow1] at %s_hodd2\n", pf, pf, pf)
		fmt.Fprintf(&sb, "    have %s_hpsum : %s_p ∣ (2 * %s_fact %s) ^ (%s_p - 1) + 1 ^ (%s_p - 1) := Nat.dvd_trans %s_hpdvd (by simpa using %s_hodd2)\n",
			pf, pf, pf, boundArg, pf, pf, pf, pf)
		fmt.Fprintf(&sb, "    have %s_hmod0 : ((2 * %s_fact %s) ^ (%s_p - 1) + 1 ^ (%s_p - 1)) %% %s_p = 0 := Nat.mod_eq_zero_of_dvd %s_hpsum\n",
			pf, pf, boundArg, pf, pf, pf, pf)
		fmt.Fprintf(&sb, "    rw [Nat.add_mod, %sf_flt1 (2 * %s_fact %s) %s_hndA, %sf_flt1 1 %s_hnd1, Nat.mod_eq_of_lt (by omega)] at %s_hmod0\n",
			pf, pf, boundArg, pf, pf, pf, pf)
		fmt.Fprintf(&sb, "    omega\n")
		fmt.Fprintf(&sb, "  omega\n")
		fmt.Fprintf(&sb, "exact ⟨%s_p, %s⟩\n", pf, emitConjProof(ex.body))
		return strings.TrimRight(sb.String(), "\n"), true
	}

	// Elementary Euclid-Dirichlet proof for (M, M - 1) ∈ {(3, 2), (4, 3), (6, 5)}.
	M := an.modulus
	R := an.residue
	fmt.Fprintf(&sb, "have %s_fin_mul : ∀ %s_u %s_v : Fin %d, (%s_u.val * %s_v.val) %% %d = %d → %s_u.val = %d ∨ %s_v.val = %d := by decide\n",
		pf, pf, pf, M, pf, pf, M, R, pf, R, pf, R)
	fmt.Fprintf(&sb, "have %s_prime_mod : ∀ %s_m : Nat, 2 ≤ %s_m → %s_m %% %d = %d → ∃ %s_p : Nat, NoetherPrime %s_p ∧ %s_p ∣ %s_m ∧ %s_p %% %d = %d := by\n",
		pf, pf, pf, pf, M, R, pf, pf, pf, pf, pf, M, R)
	fmt.Fprintf(&sb, "  intro %s_m\n", pf)
	fmt.Fprintf(&sb, "  induction %s_m using Nat.strongRecOn with\n", pf)
	fmt.Fprintf(&sb, "  | ind %s_m %s_ih =>\n", pf, pf)
	fmt.Fprintf(&sb, "    intro %s_hm2 %s_hmr\n", pf, pf)
	fmt.Fprintf(&sb, "    by_cases %s_hp : NoetherPrime %s_m\n", pf, pf)
	fmt.Fprintf(&sb, "    · exact ⟨%s_m, %s_hp, Nat.dvd_refl %s_m, %s_hmr⟩\n", pf, pf, pf, pf)
	fmt.Fprintf(&sb, "    · have %s_hex : ∃ %s_d : Nat, %s_d ∣ %s_m ∧ %s_d ≠ 1 ∧ %s_d ≠ %s_m :=\n", pf, pf, pf, pf, pf, pf, pf)
	fmt.Fprintf(&sb, "        Classical.byContradiction fun %s_hnone => %s_hp ⟨%s_hm2, fun %s_d %s_hd =>\n", pf, pf, pf, pf, pf)
	fmt.Fprintf(&sb, "          Classical.byContradiction fun %s_hne => %s_hnone ⟨%s_d, %s_hd, fun %s_h1 => %s_hne (Or.inl %s_h1), fun %s_h2 => %s_hne (Or.inr %s_h2)⟩⟩\n",
		pf, pf, pf, pf, pf, pf, pf, pf, pf, pf)
	fmt.Fprintf(&sb, "      rcases %s_hex with ⟨%s_d, ⟨%s_q, %s_hq⟩, %s_hd1, %s_hdm⟩\n", pf, pf, pf, pf, pf, pf)
	fmt.Fprintf(&sb, "      have %s_hd2 : 2 ≤ %s_d := by cases %s_d with | zero => simp at %s_hq; omega | succ %s_r => omega\n",
		pf, pf, pf, pf, pf)
	fmt.Fprintf(&sb, "      have %s_hq2 : 2 ≤ %s_q := by\n", pf, pf)
	fmt.Fprintf(&sb, "        cases %s_q with\n", pf)
	fmt.Fprintf(&sb, "        | zero => simp at %s_hq; omega\n", pf)
	fmt.Fprintf(&sb, "        | succ %s_r => cases %s_r with | zero => simp at %s_hq; omega | succ _ => omega\n", pf, pf, pf)
	fmt.Fprintf(&sb, "      have %s_hd_lt : %s_d < %s_m := by have %s_h : %s_d * 2 ≤ %s_d * %s_q := Nat.mul_le_mul_left %s_d %s_hq2; omega\n",
		pf, pf, pf, pf, pf, pf, pf, pf, pf)
	fmt.Fprintf(&sb, "      have %s_hq_lt : %s_q < %s_m := by have %s_h : 2 * %s_q ≤ %s_d * %s_q := Nat.mul_le_mul_right %s_q %s_hd2; omega\n",
		pf, pf, pf, pf, pf, pf, pf, pf, pf)
	fmt.Fprintf(&sb, "      have %s_hmul : ((%s_d %% %d) * (%s_q %% %d)) %% %d = %d := by rw [← Nat.mul_mod, ← %s_hq]; exact %s_hmr\n",
		pf, pf, M, pf, M, M, R, pf, pf)
	fmt.Fprintf(&sb, "      have %s_hmod_or : %s_d %% %d = %d ∨ %s_q %% %d = %d :=\n", pf, pf, M, R, pf, M, R)
	fmt.Fprintf(&sb, "        %s_fin_mul ⟨%s_d %% %d, Nat.mod_lt %s_d (by decide)⟩ ⟨%s_q %% %d, Nat.mod_lt %s_q (by decide)⟩ %s_hmul\n",
		pf, pf, M, pf, pf, M, pf, pf)
	fmt.Fprintf(&sb, "      rcases %s_hmod_or with %s_hdr | %s_hqr\n", pf, pf, pf)
	fmt.Fprintf(&sb, "      · rcases %s_ih %s_d %s_hd_lt %s_hd2 %s_hdr with ⟨%s_p, %s_hpp, %s_hpd, %s_hpr⟩\n",
		pf, pf, pf, pf, pf, pf, pf, pf, pf)
	fmt.Fprintf(&sb, "        exact ⟨%s_p, %s_hpp, Nat.dvd_trans %s_hpd ⟨%s_q, %s_hq⟩, %s_hpr⟩\n", pf, pf, pf, pf, pf, pf)
	fmt.Fprintf(&sb, "      · rcases %s_ih %s_q %s_hq_lt %s_hq2 %s_hqr with ⟨%s_p, %s_hpp, %s_hpq, %s_hpr⟩\n",
		pf, pf, pf, pf, pf, pf, pf, pf, pf)
	fmt.Fprintf(&sb, "        exact ⟨%s_p, %s_hpp, Nat.dvd_trans %s_hpq ⟨%s_d, by rw [%s_hq, Nat.mul_comm]⟩, %s_hpr⟩\n", pf, pf, pf, pf, pf, pf)
	fmt.Fprintf(&sb, "have %s_hf_pos := %s_fact_pos %s\n", pf, pf, boundArg)
	fmt.Fprintf(&sb, "have %s_hN2 : 2 ≤ %d * %s_fact %s - 1 := by omega\n", pf, M, pf, boundArg)
	fmt.Fprintf(&sb, "have %s_hNr : (%d * %s_fact %s - 1) %% %d = %d := by omega\n", pf, M, pf, boundArg, M, R)
	fmt.Fprintf(&sb, "rcases %s_prime_mod (%d * %s_fact %s - 1) %s_hN2 %s_hNr with ⟨%s_p, %s_hpp, %s_hpdvd, %s_hpr⟩\n",
		pf, M, pf, boundArg, pf, pf, pf, pf, pf, pf)
	fmt.Fprintf(&sb, "have %s_hgt : %s + %d < %s_p := by\n", pf, an.nVar, an.maxShift, pf)
	fmt.Fprintf(&sb, "  exact Classical.byContradiction fun %s_hle => by\n", pf)
	fmt.Fprintf(&sb, "    have %s_hple : %s_p ≤ %s := by omega\n", pf, pf, boundArg)
	fmt.Fprintf(&sb, "    have %s_hpge1 : 1 ≤ %s_p := by have %s_h := (%s_hpp).1; omega\n", pf, pf, pf, pf)
	fmt.Fprintf(&sb, "    have %s_hpf : %s_p ∣ %s_fact %s := %s_dvd_fact %s_p %s %s_hpge1 %s_hple\n",
		pf, pf, pf, boundArg, pf, pf, boundArg, pf, pf)
	fmt.Fprintf(&sb, "    have %s_hpMf : %s_p ∣ %d * %s_fact %s := Nat.dvd_mul_left_of_dvd %s_hpf %d\n",
		pf, pf, M, pf, boundArg, pf, M)
	fmt.Fprintf(&sb, "    have %s_hsum : (%d * %s_fact %s - 1) + 1 = %d * %s_fact %s := by omega\n",
		pf, M, pf, boundArg, M, pf, boundArg)
	fmt.Fprintf(&sb, "    rw [← %s_hsum] at %s_hpMf\n", pf, pf)
	fmt.Fprintf(&sb, "    have %s_hp1 : %s_p ∣ 1 := (Nat.dvd_add_right %s_hpdvd).mp %s_hpMf\n", pf, pf, pf, pf)
	fmt.Fprintf(&sb, "    have %s_hple1 := Nat.le_of_dvd (by decide) %s_hp1\n", pf, pf)
	fmt.Fprintf(&sb, "    have %s_hp2 := (%s_hpp).1\n", pf, pf)
	fmt.Fprintf(&sb, "    omega\n")
	fmt.Fprintf(&sb, "exact ⟨%s_p, %s⟩\n", pf, emitConjProof(ex.body))
	return strings.TrimRight(sb.String(), "\n"), true
}

// ============================================================================
// Engine 6: Multi-Prime Power Difference CRT
// ============================================================================

type pnPrimePowerFactor struct {
	r int64 // prime base
	t int64 // exponent >= 1
	q int64 // r^t
	c int64 // constant value of x^e % q for all coprime x
}

func pnGCDInt64(a, b int64) int64 {
	if a < 0 {
		a = -a
	}
	if b < 0 {
		b = -b
	}
	for b != 0 {
		a, b = b, a%b
	}
	return a
}

func pnPowModInt64(base, exp, mod int64) int64 {
	if mod == 1 {
		return 0
	}
	res := int64(1) % mod
	b := ((base % mod) + mod) % mod
	for e := exp; e > 0; e >>= 1 {
		if e&1 == 1 {
			res = (res * b) % mod
		}
		b = (b * b) % mod
	}
	return res
}

func pnFactorPrimePowers(m int64) []pnPrimePowerFactor {
	var out []pnPrimePowerFactor
	n := m
	for d := int64(2); d*d <= n; d++ {
		if n%d == 0 {
			var t, q int64 = 0, 1
			for n%d == 0 {
				n /= d
				t++
				q *= d
			}
			out = append(out, pnPrimePowerFactor{r: d, t: t, q: q})
		}
	}
	if n > 1 {
		out = append(out, pnPrimePowerFactor{r: n, t: 1, q: n})
	}
	return out
}

type pnPrimeConstraint struct {
	lower    int64
	excluded map[int64]bool
}

func (pc *pnPrimeConstraint) excludesPrime(r int64) bool {
	return r < pc.lower || pc.excluded[r]
}

func pnCollectPrimeConstraints(flat *pnFlatStmt, primes map[string]string) map[string]*pnPrimeConstraint {
	out := make(map[string]*pnPrimeConstraint, len(primes))
	for pv := range primes {
		out[pv] = &pnPrimeConstraint{lower: 2, excluded: make(map[int64]bool)}
	}
	for _, h := range flat.hyps {
		for pv, pc := range out {
			lb, hasLB, neqV, hasNeq := pnMatchNatBound(h.prop, pv)
			if hasLB && lb > pc.lower {
				pc.lower = lb
			}
			if hasNeq {
				pc.excluded[neqV] = true
			}
		}
	}
	return out
}

func pnSynthPrimePowerCRT(flat *pnFlatStmt) (string, bool) {
	primes := flat.findPrimeHyps()
	if len(primes) == 0 {
		return "", false
	}

	type crtGoalKind int
	const (
		crtTwoIntDvd crtGoalKind = iota
		crtTwoIntModZero
		crtTwoNatDvd
		crtTwoNatModZero
		crtTwoNatModEq
		crtTwoIntModEq
		crtOneIntDvd
		crtOneNatDvd
		crtOneNatModEq
		crtOneNatSubModZero
	)

	g, ok := flat.goal.(pnCmp)
	if !ok {
		return "", false
	}

	var kind crtGoalKind
	var pVar, qVar string
	var M, exp, targetConst int64
	var eqSwapped, negDivisor bool
	matched := false

	// Helper to parse `p^e - q^e` (two-prime) or `p^e - c` (single-prime).
	parseSub := func(subExpr pnExpr, expectInt bool) (pv, qv string, e, c int64, isTwo bool, ok bool) {
		sub, isSub := subExpr.(pnBin)
		if !isSub || sub.op != pnTokMinus {
			return "", "", 0, 0, false, false
		}
		v1, e1, cast1, _, ok1 := pnMatchVarPowConst(sub.left)
		if !ok1 || cast1 != expectInt || !flat.isNatVar(v1) {
			return "", "", 0, 0, false, false
		}
		if v2, e2, cast2, _, ok2 := pnMatchVarPowConst(sub.right); ok2 && cast2 == expectInt && flat.isNatVar(v2) {
			if e1 != e2 {
				return "", "", 0, 0, false, false
			}
			return v1, v2, e1, 0, true, true
		}
		if k, okK := pnAsInt64(sub.right); okK && k >= 0 {
			return v1, "", e1, k, false, true
		}
		return "", "", 0, 0, false, false
	}

	switch g.op {
	case pnTokDvd:
		mVal, okM := pnAsInt64(g.left)
		if !okM || mVal == 0 {
			return "", false
		}
		_, lhsInt := pnUnwrapIntCast(g.left)
		if mVal < 0 {
			if !lhsInt {
				return "", false
			}
			negDivisor = true
			mVal = -mVal
		}
		if pv, qv, e, c, isTwo, okS := parseSub(g.right, lhsInt); okS {
			M, exp, pVar, qVar, targetConst = mVal, e, pv, qv, c
			if isTwo {
				if lhsInt {
					kind = crtTwoIntDvd
				} else {
					kind = crtTwoNatDvd
				}
			} else {
				if lhsInt {
					kind = crtOneIntDvd
				} else {
					kind = crtOneNatDvd
				}
			}
			matched = true
		}

	case pnTokEq:
		// 1. `(p ^ e - q ^ e) % M = 0` or `((p : Int) ^ e - (q : Int) ^ e) % (M : Int) = 0` or `(p ^ e - c) % M = 0`
		trySubModZero := func(l, r pnExpr) bool {
			z, okZ := pnAsInt64(r)
			if !okZ || z != 0 {
				return false
			}
			mb, okM := l.(pnBin)
			if !okM || mb.op != pnTokPercent {
				return false
			}
			mVal, okMV := pnAsInt64(mb.right)
			if !okMV || mVal <= 0 {
				return false
			}
			_, mInt := pnUnwrapIntCast(mb.right)
			if pv, qv, e, c, isTwo, okS := parseSub(mb.left, mInt); okS {
				M, exp, pVar, qVar, targetConst = mVal, e, pv, qv, c
				if isTwo {
					if mInt {
						kind = crtTwoIntModZero
					} else {
						kind = crtTwoNatModZero
					}
				} else if !mInt {
					kind = crtOneNatSubModZero
				} else {
					return false
				}
				return true
			}
			return false
		}
		if trySubModZero(g.left, g.right) {
			eqSwapped, matched = false, true
		} else if trySubModZero(g.right, g.left) {
			eqSwapped, matched = true, true
		}

		// 2. `(p ^ e) % M = (q ^ e) % M` (Nat or Int)
		if !matched {
			lm, okL := g.left.(pnBin)
			rm, okR := g.right.(pnBin)
			if okL && okR && lm.op == pnTokPercent && rm.op == pnTokPercent {
				ml, okML := pnAsInt64(lm.right)
				mr, okMR := pnAsInt64(rm.right)
				_, lInt := pnUnwrapIntCast(lm.right)
				_, rInt := pnUnwrapIntCast(rm.right)
				if okML && okMR && ml == mr && ml > 0 && lInt == rInt {
					v1, e1, c1, _, ok1 := pnMatchVarPowConst(lm.left)
					v2, e2, c2, _, ok2 := pnMatchVarPowConst(rm.left)
					if ok1 && ok2 && e1 == e2 && c1 == lInt && c2 == lInt && flat.isNatVar(v1) && flat.isNatVar(v2) {
						M, exp, pVar, qVar = ml, e1, v1, v2
						if lInt {
							kind = crtTwoIntModEq
						} else {
							kind = crtTwoNatModEq
						}
						matched = true
					}
				}
			}
		}

		// 3. `(p ^ e) % M = c` or `c = (p ^ e) % M` (single-prime Nat)
		if !matched {
			tryOneMod := func(l, r pnExpr) bool {
				c, okC := pnAsInt64(r)
				if !okC || c < 0 {
					return false
				}
				mb, okM := l.(pnBin)
				if !okM || mb.op != pnTokPercent {
					return false
				}
				mVal, okMV := pnAsInt64(mb.right)
				_, mInt := pnUnwrapIntCast(mb.right)
				if !okMV || mVal <= 0 || mInt {
					return false
				}
				v1, e1, c1, _, ok1 := pnMatchVarPowConst(mb.left)
				if !ok1 || c1 || !flat.isNatVar(v1) {
					return false
				}
				M, exp, pVar, targetConst, kind = mVal, e1, v1, c, crtOneNatModEq
				return true
			}
			if tryOneMod(g.left, g.right) {
				eqSwapped, matched = false, true
			} else if tryOneMod(g.right, g.left) {
				eqSwapped, matched = true, true
			}
		}
	}

	if !matched {
		return "", false
	}

	// Parameter sanity bounds for deterministic fast kernel `decide`.
	if M < 2 || M > 100000 || exp < 1 || exp > 24 {
		return "", false
	}

	isTwoPrime := qVar != ""
	hpTerm, hasP := primes[pVar]
	if !hasP {
		return "", false
	}
	var hqTerm string
	if isTwoPrime {
		var hasQ bool
		hqTerm, hasQ = primes[qVar]
		if !hasQ {
			return "", false
		}
	}

	constraints := pnCollectPrimeConstraints(flat, primes)
	pcP := constraints[pVar]
	var pcQ *pnPrimeConstraint
	if isTwoPrime {
		pcQ = constraints[qVar]
	}

	// Factor M into prime powers and rigorously verify CRT constancy & prime exclusions!
	factors := pnFactorPrimePowers(M)
	if len(factors) == 0 {
		return "", false
	}
	for i := range factors {
		f := &factors[i]
		if f.q > 256 {
			return "", false
		}
		// Must exclude prime r from dividing p (and q in two-prime mode), otherwise p = r yields 0 mod r!
		if !pcP.excludesPrime(f.r) {
			return "", false
		}
		if isTwoPrime && !pcQ.excludesPrime(f.r) {
			return "", false
		}
		// Verify x^e % r^t takes a SINGLE constant value c across all x coprime to r.
		first := true
		var constant int64
		for x := int64(0); x < f.q; x++ {
			if x%f.r == 0 {
				continue
			}
			v := pnPowModInt64(x, exp, f.q)
			if first {
				constant = v
				first = false
			} else if v != constant {
				return "", false
			}
		}
		if first {
			return "", false
		}
		f.c = constant
	}

	// Additional soundness checks for single-prime target constant c.
	if !isTwoPrime {
		for _, f := range factors {
			if targetConst%f.q != f.c {
				return "", false
			}
		}
		if kind == crtOneNatModEq && targetConst >= M {
			return "", false
		}
		if kind == crtOneNatDvd || kind == crtOneNatSubModZero {
			// Verify `targetConst ≤ p ^ exp` for all p ≥ pcP.lower so Nat subtraction doesn't saturate spuriously.
			minPow := big.NewInt(pcP.lower)
			minPow.Exp(minPow, big.NewInt(exp), nil)
			if minPow.Cmp(big.NewInt(targetConst)) < 0 {
				return "", false
			}
		}
	}

	// Deterministic prime-factor order (already sorted ascending by pnFactorPrimePowers).
	sort.Slice(factors, func(i, j int) bool { return factors[i].r < factors[j].r })

	pf := flat.prefix
	var sb strings.Builder
	sb.WriteString(flat.emitIntro())

	// Reusable tiny modular exponentiation & divisor-modulus helpers.
	fmt.Fprintf(&sb, "have %s_pow_mod : ∀ (%s_a %s_e %s_m : Nat), (%s_a ^ %s_e) %% %s_m = ((%s_a %% %s_m) ^ %s_e) %% %s_m := by\n",
		pf, pf, pf, pf, pf, pf, pf, pf, pf, pf, pf)
	fmt.Fprintf(&sb, "  intro %s_a %s_e %s_m\n", pf, pf, pf)
	fmt.Fprintf(&sb, "  induction %s_e with\n", pf)
	fmt.Fprintf(&sb, "  | zero => rfl\n")
	fmt.Fprintf(&sb, "  | succ %s_k %s_ih =>\n", pf, pf)
	fmt.Fprintf(&sb, "    rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_mod, %s_ih]\n", pf)
	fmt.Fprintf(&sb, "    have %s_h1 := Nat.mul_mod ((%s_a %% %s_m) ^ %s_k) (%s_a %% %s_m) %s_m\n", pf, pf, pf, pf, pf, pf, pf)
	fmt.Fprintf(&sb, "    rw [Nat.mod_mod] at %s_h1\n", pf)
	fmt.Fprintf(&sb, "    rw [← %s_h1]\n", pf)
	fmt.Fprintf(&sb, "have %s_mod_dvd : ∀ (%s_x %s_q %s_r : Nat), %s_r ∣ %s_q → %s_x %% %s_r ≠ 0 → (%s_x %% %s_q) %% %s_r ≠ 0 := by\n",
		pf, pf, pf, pf, pf, pf, pf, pf, pf, pf, pf)
	fmt.Fprintf(&sb, "  intro %s_x %s_q %s_r %s_hd %s_hne %s_h0\n", pf, pf, pf, pf, pf, pf)
	fmt.Fprintf(&sb, "  apply %s_hne\n", pf)
	fmt.Fprintf(&sb, "  rw [← Nat.mod_mod_of_dvd %s_x %s_hd]\n", pf, pf)
	fmt.Fprintf(&sb, "  exact %s_h0\n", pf)
	fmt.Fprintf(&sb, "have %s_cast_dvd : ∀ (%s_m %s_x %s_y : Nat), %s_x %% %s_m = %s_y %% %s_m → %s_m ∣ ((%s_x : Int) - (%s_y : Int)).natAbs := by\n",
		pf, pf, pf, pf, pf, pf, pf, pf, pf, pf, pf)
	fmt.Fprintf(&sb, "  intro %s_m %s_x %s_y %s_hxy\n", pf, pf, pf, pf)
	fmt.Fprintf(&sb, "  apply Nat.dvd_of_mod_eq_zero\n")
	fmt.Fprintf(&sb, "  have %s_hd1 := Nat.div_add_mod %s_x %s_m\n", pf, pf, pf)
	fmt.Fprintf(&sb, "  have %s_hd2 := Nat.div_add_mod %s_y %s_m\n", pf, pf, pf)
	fmt.Fprintf(&sb, "  by_cases %s_hle : %s_y ≤ %s_x\n", pf, pf, pf)
	fmt.Fprintf(&sb, "  · have %s_habs : ((%s_x : Int) - (%s_y : Int)).natAbs = %s_x - %s_y := by omega\n", pf, pf, pf, pf, pf)
	fmt.Fprintf(&sb, "    rw [%s_habs]\n", pf)
	fmt.Fprintf(&sb, "    have %s_hdiv := Nat.div_le_div_right (c := %s_m) %s_hle\n", pf, pf, pf)
	fmt.Fprintf(&sb, "    have %s_hsub : %s_x - %s_y = %s_m * (%s_x / %s_m - %s_y / %s_m) := by\n", pf, pf, pf, pf, pf, pf, pf, pf)
	fmt.Fprintf(&sb, "      have %s_hmul := Nat.mul_sub_left_distrib %s_m (%s_x / %s_m) (%s_y / %s_m)\n", pf, pf, pf, pf, pf, pf)
	fmt.Fprintf(&sb, "      omega\n")
	fmt.Fprintf(&sb, "    rw [%s_hsub]\n", pf)
	fmt.Fprintf(&sb, "    exact Nat.mul_mod_right %s_m _\n", pf)
	fmt.Fprintf(&sb, "  · have %s_habs : ((%s_x : Int) - (%s_y : Int)).natAbs = %s_y - %s_x := by omega\n", pf, pf, pf, pf, pf)
	fmt.Fprintf(&sb, "    rw [%s_habs]\n", pf)
	fmt.Fprintf(&sb, "    have %s_hdiv := Nat.div_le_div_right (c := %s_m) (show %s_x ≤ %s_y by omega)\n", pf, pf, pf, pf)
	fmt.Fprintf(&sb, "    have %s_hsub : %s_y - %s_x = %s_m * (%s_y / %s_m - %s_x / %s_m) := by\n", pf, pf, pf, pf, pf, pf, pf, pf)
	fmt.Fprintf(&sb, "      have %s_hmul := Nat.mul_sub_left_distrib %s_m (%s_y / %s_m) (%s_x / %s_m)\n", pf, pf, pf, pf, pf, pf)
	fmt.Fprintf(&sb, "      omega\n")
	fmt.Fprintf(&sb, "    rw [%s_hsub]\n", pf)
	fmt.Fprintf(&sb, "    exact Nat.mul_mod_right %s_m _\n", pf)

	// Per-prime-power non-divisibility + finite Fin Q constancy + CRT combination.
	rhsNatExpr := fmt.Sprintf("(%d : Nat)", targetConst)
	if isTwoPrime {
		rhsNatExpr = fmt.Sprintf("(%s ^ %d)", qVar, exp)
	}

	for i, f := range factors {
		fmt.Fprintf(&sb, "have %s_hp_nd_%d : %s %% %d ≠ 0 := fun %s_h => by rcases (%s).2 %d (Nat.dvd_of_mod_eq_zero %s_h) with %s_h1 | %s_h2 <;> omega\n",
			pf, i, pVar, f.r, pf, hpTerm, f.r, pf, pf, pf)
		if isTwoPrime {
			fmt.Fprintf(&sb, "have %s_hq_nd_%d : %s %% %d ≠ 0 := fun %s_h => by rcases (%s).2 %d (Nat.dvd_of_mod_eq_zero %s_h) with %s_h1 | %s_h2 <;> omega\n",
				pf, i, qVar, f.r, pf, hqTerm, f.r, pf, pf, pf)
		}
		fmt.Fprintf(&sb, "have %s_hc_%d : ∀ %s_u : Fin %d, %s_u.val %% %d ≠ 0 → (%s_u.val ^ %d) %% %d = %d := by decide\n",
			pf, i, pf, f.q, pf, f.r, pf, exp, f.q, f.c)
		fmt.Fprintf(&sb, "have %s_hp_mod_%d : (%s ^ %d) %% %d = %d := by\n", pf, i, pVar, exp, f.q, f.c)
		fmt.Fprintf(&sb, "  rw [%s_pow_mod %s %d %d]\n", pf, pVar, exp, f.q)
		fmt.Fprintf(&sb, "  exact %s_hc_%d ⟨%s %% %d, Nat.mod_lt %s (by decide)⟩ (%s_mod_dvd %s %d %d (by decide) %s_hp_nd_%d)\n",
			pf, i, pVar, f.q, pVar, pf, pVar, f.q, f.r, pf, i)
		if isTwoPrime {
			fmt.Fprintf(&sb, "have %s_hq_mod_%d : (%s ^ %d) %% %d = %d := by\n", pf, i, qVar, exp, f.q, f.c)
			fmt.Fprintf(&sb, "  rw [%s_pow_mod %s %d %d]\n", pf, qVar, exp, f.q)
			fmt.Fprintf(&sb, "  exact %s_hc_%d ⟨%s %% %d, Nat.mod_lt %s (by decide)⟩ (%s_mod_dvd %s %d %d (by decide) %s_hq_nd_%d)\n",
				pf, i, qVar, f.q, qVar, pf, qVar, f.q, f.r, pf, i)
			fmt.Fprintf(&sb, "have %s_hd_%d : %d ∣ (((%s ^ %d : Nat) : Int) - ((%s : Nat) : Int)).natAbs :=\n",
				pf, i, f.q, pVar, exp, rhsNatExpr)
			fmt.Fprintf(&sb, "  %s_cast_dvd %d (%s ^ %d) %s (%s_hp_mod_%d.trans %s_hq_mod_%d.symm)\n",
				pf, f.q, pVar, exp, rhsNatExpr, pf, i, pf, i)
		} else {
			fmt.Fprintf(&sb, "have %s_hc_mod_%d : (%d : Nat) %% %d = %d := by decide\n", pf, i, targetConst, f.q, f.c)
			fmt.Fprintf(&sb, "have %s_hd_%d : %d ∣ (((%s ^ %d : Nat) : Int) - ((%s : Nat) : Int)).natAbs :=\n",
				pf, i, f.q, pVar, exp, rhsNatExpr)
			fmt.Fprintf(&sb, "  %s_cast_dvd %d (%s ^ %d) %s (%s_hp_mod_%d.trans %s_hc_mod_%d.symm)\n",
				pf, f.q, pVar, exp, rhsNatExpr, pf, i, pf, i)
		}
	}

	// Combine pairwise-coprime prime-power divisibilities via Nat.Coprime.mul_dvd_of_dvd_of_dvd.
	accTerm := fmt.Sprintf("%s_hd_0", pf)
	accMod := factors[0].q
	for i := 1; i < len(factors); i++ {
		nextTerm := fmt.Sprintf("%s_hacc_%d", pf, i)
		fmt.Fprintf(&sb, "have %s : (%d * %d) ∣ (((%s ^ %d : Nat) : Int) - ((%s : Nat) : Int)).natAbs :=\n",
			nextTerm, accMod, factors[i].q, pVar, exp, rhsNatExpr)
		fmt.Fprintf(&sb, "  Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) %s %s_hd_%d\n", accTerm, pf, i)
		accMod *= factors[i].q
		accTerm = nextTerm
	}
	fmt.Fprintf(&sb, "have %s_hM_abs : %d ∣ (((%s ^ %d : Nat) : Int) - ((%s : Nat) : Int)).natAbs := by\n",
		pf, M, pVar, exp, rhsNatExpr)
	fmt.Fprintf(&sb, "  simpa using %s\n", accTerm)

	// Conclude the requested goal variant!
	switch kind {
	case crtTwoIntDvd, crtTwoIntModZero, crtTwoIntModEq:
		fmt.Fprintf(&sb, "have %s_hM_int : (%d : Int) ∣ ((%s : Int) ^ %d - (%s : Int) ^ %d) := by\n",
			pf, M, pVar, exp, qVar, exp)
		fmt.Fprintf(&sb, "  apply Int.ofNat_dvd_left.mpr\n")
		fmt.Fprintf(&sb, "  simpa [Int.natCast_pow] using %s_hM_abs\n", pf)
		switch kind {
		case crtTwoIntDvd:
			if negDivisor {
				fmt.Fprintf(&sb, "have %s_hM_neg : (-%d : Int) ∣ ((%s : Int) ^ %d - (%s : Int) ^ %d) := Int.neg_dvd.mpr %s_hM_int\n",
					pf, M, pVar, exp, qVar, exp, pf)
				fmt.Fprintf(&sb, "simpa [Int.pow_succ, Int.pow_zero, Int.one_mul] using %s_hM_neg\n", pf)
			} else {
				fmt.Fprintf(&sb, "simpa [Int.pow_succ, Int.pow_zero, Int.one_mul] using %s_hM_int\n", pf)
			}
		case crtTwoIntModZero:
			fmt.Fprintf(&sb, "have %s_hzero : ((%s : Int) ^ %d - (%s : Int) ^ %d) %% (%d : Int) = 0 := by\n",
				pf, pVar, exp, qVar, exp, M)
			fmt.Fprintf(&sb, "  rcases %s_hM_int with ⟨%s_k, %s_hk⟩\n", pf, pf, pf)
			fmt.Fprintf(&sb, "  rw [%s_hk, Int.mul_emod_right]\n", pf)
			if eqSwapped {
				fmt.Fprintf(&sb, "simpa [Int.pow_succ, Int.pow_zero, Int.one_mul] using %s_hzero.symm\n", pf)
			} else {
				fmt.Fprintf(&sb, "simpa [Int.pow_succ, Int.pow_zero, Int.one_mul] using %s_hzero\n", pf)
			}
		case crtTwoIntModEq:
			fmt.Fprintf(&sb, "have %s_heq : ((%s : Int) ^ %d) %% (%d : Int) = ((%s : Int) ^ %d) %% (%d : Int) := by\n",
				pf, pVar, exp, M, qVar, exp, M)
			fmt.Fprintf(&sb, "  rcases %s_hM_int with ⟨%s_k, %s_hk⟩\n", pf, pf, pf)
			fmt.Fprintf(&sb, "  have %s_hadd : (%s : Int) ^ %d = (%s : Int) ^ %d + (%d : Int) * %s_k := by omega\n",
				pf, pVar, exp, qVar, exp, M, pf)
			fmt.Fprintf(&sb, "  rw [%s_hadd, Int.add_mul_emod_self_left]\n", pf)
			fmt.Fprintf(&sb, "simpa [Int.pow_succ, Int.pow_zero, Int.one_mul] using %s_heq\n", pf)
		}

	case crtTwoNatDvd, crtTwoNatModZero:
		fmt.Fprintf(&sb, "have %s_hM_nat : %d ∣ (%s ^ %d - %s ^ %d) := by\n", pf, M, pVar, exp, qVar, exp)
		fmt.Fprintf(&sb, "  by_cases %s_hle : %s ^ %d ≤ %s ^ %d\n", pf, qVar, exp, pVar, exp)
		fmt.Fprintf(&sb, "  · have %s_habs : (((%s ^ %d : Nat) : Int) - ((%s ^ %d : Nat) : Int)).natAbs = %s ^ %d - %s ^ %d := by omega\n",
			pf, pVar, exp, qVar, exp, pVar, exp, qVar, exp)
		fmt.Fprintf(&sb, "    rw [%s_habs] at %s_hM_abs\n", pf, pf)
		fmt.Fprintf(&sb, "    exact %s_hM_abs\n", pf)
		fmt.Fprintf(&sb, "  · have %s_hz : %s ^ %d - %s ^ %d = 0 := by omega\n", pf, pVar, exp, qVar, exp)
		fmt.Fprintf(&sb, "    rw [%s_hz]\n", pf)
		fmt.Fprintf(&sb, "    exact Nat.dvd_zero %d\n", M)
		if kind == crtTwoNatDvd {
			fmt.Fprintf(&sb, "simpa [Nat.pow_succ, Nat.pow_zero, Nat.one_mul] using %s_hM_nat\n", pf)
		} else if eqSwapped {
			fmt.Fprintf(&sb, "simpa [Nat.pow_succ, Nat.pow_zero, Nat.one_mul] using (Nat.mod_eq_zero_of_dvd %s_hM_nat).symm\n", pf)
		} else {
			fmt.Fprintf(&sb, "simpa [Nat.pow_succ, Nat.pow_zero, Nat.one_mul] using Nat.mod_eq_zero_of_dvd %s_hM_nat\n", pf)
		}

	case crtTwoNatModEq:
		fmt.Fprintf(&sb, "have %s_hmod_eq : (%s ^ %d) %% %d = (%s ^ %d) %% %d := by\n",
			pf, pVar, exp, M, qVar, exp, M)
		fmt.Fprintf(&sb, "  by_cases %s_hle : %s ^ %d ≤ %s ^ %d\n", pf, qVar, exp, pVar, exp)
		fmt.Fprintf(&sb, "  · have %s_habs : (((%s ^ %d : Nat) : Int) - ((%s ^ %d : Nat) : Int)).natAbs = %s ^ %d - %s ^ %d := by omega\n",
			pf, pVar, exp, qVar, exp, pVar, exp, qVar, exp)
		fmt.Fprintf(&sb, "    rw [%s_habs] at %s_hM_abs\n", pf, pf)
		fmt.Fprintf(&sb, "    rcases %s_hM_abs with ⟨%s_k, %s_hk⟩\n", pf, pf, pf)
		fmt.Fprintf(&sb, "    have %s_heq : %s ^ %d = %s ^ %d + %d * %s_k := by omega\n", pf, pVar, exp, qVar, exp, M, pf)
		fmt.Fprintf(&sb, "    rw [%s_heq, Nat.add_mul_mod_self_left]\n", pf)
		fmt.Fprintf(&sb, "  · have %s_habs : (((%s ^ %d : Nat) : Int) - ((%s ^ %d : Nat) : Int)).natAbs = %s ^ %d - %s ^ %d := by omega\n",
			pf, pVar, exp, qVar, exp, qVar, exp, pVar, exp)
		fmt.Fprintf(&sb, "    rw [%s_habs] at %s_hM_abs\n", pf, pf)
		fmt.Fprintf(&sb, "    rcases %s_hM_abs with ⟨%s_k, %s_hk⟩\n", pf, pf, pf)
		fmt.Fprintf(&sb, "    have %s_heq : %s ^ %d = %s ^ %d + %d * %s_k := by omega\n", pf, qVar, exp, pVar, exp, M, pf)
		fmt.Fprintf(&sb, "    rw [%s_heq, Nat.add_mul_mod_self_left]\n", pf)
		fmt.Fprintf(&sb, "simpa [Nat.pow_succ, Nat.pow_zero, Nat.one_mul] using %s_hmod_eq\n", pf)

	case crtOneIntDvd:
		fmt.Fprintf(&sb, "have %s_hM_int : (%d : Int) ∣ ((%s : Int) ^ %d - (%d : Int)) := by\n",
			pf, M, pVar, exp, targetConst)
		fmt.Fprintf(&sb, "  apply Int.ofNat_dvd_left.mpr\n")
		fmt.Fprintf(&sb, "  simpa [Int.natCast_pow] using %s_hM_abs\n", pf)
		if negDivisor {
			fmt.Fprintf(&sb, "have %s_hM_neg : (-%d : Int) ∣ ((%s : Int) ^ %d - (%d : Int)) := Int.neg_dvd.mpr %s_hM_int\n",
				pf, M, pVar, exp, targetConst, pf)
			fmt.Fprintf(&sb, "simpa [Int.pow_succ, Int.pow_zero, Int.one_mul] using %s_hM_neg\n", pf)
		} else {
			fmt.Fprintf(&sb, "simpa [Int.pow_succ, Int.pow_zero, Int.one_mul] using %s_hM_int\n", pf)
		}

	case crtOneNatDvd, crtOneNatSubModZero:
		fmt.Fprintf(&sb, "have %s_hM_nat : %d ∣ (%s ^ %d - %d) := by\n", pf, M, pVar, exp, targetConst)
		fmt.Fprintf(&sb, "  by_cases %s_hle : %d ≤ %s ^ %d\n", pf, targetConst, pVar, exp)
		fmt.Fprintf(&sb, "  · have %s_habs : (((%s ^ %d : Nat) : Int) - ((%d : Nat) : Int)).natAbs = %s ^ %d - %d := by omega\n",
			pf, pVar, exp, targetConst, pVar, exp, targetConst)
		fmt.Fprintf(&sb, "    rw [%s_habs] at %s_hM_abs\n", pf, pf)
		fmt.Fprintf(&sb, "    exact %s_hM_abs\n", pf)
		fmt.Fprintf(&sb, "  · have %s_hz : %s ^ %d - %d = 0 := by omega\n", pf, pVar, exp, targetConst)
		fmt.Fprintf(&sb, "    rw [%s_hz]\n", pf)
		fmt.Fprintf(&sb, "    exact Nat.dvd_zero %d\n", M)
		if kind == crtOneNatDvd {
			fmt.Fprintf(&sb, "simpa [Nat.pow_succ, Nat.pow_zero, Nat.one_mul] using %s_hM_nat\n", pf)
		} else if eqSwapped {
			fmt.Fprintf(&sb, "simpa [Nat.pow_succ, Nat.pow_zero, Nat.one_mul] using (Nat.mod_eq_zero_of_dvd %s_hM_nat).symm\n", pf)
		} else {
			fmt.Fprintf(&sb, "simpa [Nat.pow_succ, Nat.pow_zero, Nat.one_mul] using Nat.mod_eq_zero_of_dvd %s_hM_nat\n", pf)
		}

	case crtOneNatModEq:
		fmt.Fprintf(&sb, "have %s_hmod_eq : (%s ^ %d) %% %d = %d := by\n", pf, pVar, exp, M, targetConst)
		fmt.Fprintf(&sb, "  by_cases %s_hle : %d ≤ %s ^ %d\n", pf, targetConst, pVar, exp)
		fmt.Fprintf(&sb, "  · have %s_habs : (((%s ^ %d : Nat) : Int) - ((%d : Nat) : Int)).natAbs = %s ^ %d - %d := by omega\n",
			pf, pVar, exp, targetConst, pVar, exp, targetConst)
		fmt.Fprintf(&sb, "    rw [%s_habs] at %s_hM_abs\n", pf, pf)
		fmt.Fprintf(&sb, "    rcases %s_hM_abs with ⟨%s_k, %s_hk⟩\n", pf, pf, pf)
		fmt.Fprintf(&sb, "    have %s_heq : %s ^ %d = %d + %d * %s_k := by omega\n", pf, pVar, exp, targetConst, M, pf)
		fmt.Fprintf(&sb, "    rw [%s_heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by decide)]\n", pf)
		fmt.Fprintf(&sb, "  · have %s_habs : (((%s ^ %d : Nat) : Int) - ((%d : Nat) : Int)).natAbs = %d - %s ^ %d := by omega\n",
			pf, pVar, exp, targetConst, targetConst, pVar, exp)
		fmt.Fprintf(&sb, "    rw [%s_habs] at %s_hM_abs\n", pf, pf)
		fmt.Fprintf(&sb, "    rcases %s_hM_abs with ⟨%s_k, %s_hk⟩\n", pf, pf, pf)
		fmt.Fprintf(&sb, "    have %s_heq : %d = %s ^ %d + %d * %s_k := by omega\n", pf, targetConst, pVar, exp, M, pf)
		fmt.Fprintf(&sb, "    have %s_h1 : (%d : Nat) %% %d = (%s ^ %d) %% %d := by rw [%s_heq, Nat.add_mul_mod_self_left]\n",
			pf, targetConst, M, pVar, exp, M, pf)
		fmt.Fprintf(&sb, "    rw [← %s_h1, Nat.mod_eq_of_lt (by decide)]\n", pf)
		if eqSwapped {
			fmt.Fprintf(&sb, "simpa [Nat.pow_succ, Nat.pow_zero, Nat.one_mul] using %s_hmod_eq.symm\n", pf)
		} else {
			fmt.Fprintf(&sb, "simpa [Nat.pow_succ, Nat.pow_zero, Nat.one_mul] using %s_hmod_eq\n", pf)
		}
	}

	return strings.TrimRight(sb.String(), "\n"), true
}

// ===========================================================================
// Wave 2: Odd-Prime LTE, Euler Criterion/QNR, Wilson Fin, Legendre & Totient
// ===========================================================================

func pnSynthWave2(stmt string) (string, bool) {
	norm := strings.TrimSpace(strings.ReplaceAll(stmt, "\r\n", "\n"))
	if strings.Contains(norm, "let rec ") {
		if p, ok := pnSynthLegendreLetRec(norm); ok {
			return p, true
		}
		if p, ok := pnSynthTotientPowSumLetRec(norm); ok {
			return p, true
		}
		return "", false
	}
	if p, ok := pnSynthOddPrimeLTE(norm); ok {
		return p, true
	}
	if p, ok := pnSynthEulerCriterionAndQNR(norm); ok {
		return p, true
	}
	if p, ok := pnSynthWilsonInvolutionFin(norm); ok {
		return p, true
	}
	return "", false
}

func pn2IsOddPrime(p int64) bool {
	if p < 3 || p%2 == 0 {
		return false
	}
	for d := int64(3); d*d <= p; d += 2 {
		if p%d == 0 {
			return false
		}
	}
	return true
}

func pn2ModPow(base, exp, mod int64) int64 {
	return new(big.Int).Exp(big.NewInt(base), big.NewInt(exp), big.NewInt(mod)).Int64()
}

func pn2StripParens(s string) string {
	s = strings.TrimSpace(s)
	for len(s) >= 2 && s[0] == '(' && s[len(s)-1] == ')' {
		d := 0
		ok := true
		for i := 0; i < len(s); i++ {
			if s[i] == '(' {
				d++
			} else if s[i] == ')' {
				d--
				if d == 0 && i < len(s)-1 {
					ok = false
					break
				}
			}
		}
		if !ok {
			break
		}
		s = strings.TrimSpace(s[1 : len(s)-1])
	}
	return s
}

func pn2SplitTopAnd(s string) []string {
	var out []string
	depth, start := 0, 0
	for i := 0; i < len(s); {
		if s[i] == '(' {
			depth++
			i++
			continue
		}
		if s[i] == ')' {
			depth--
			i++
			continue
		}
		if depth == 0 && strings.HasPrefix(s[i:], "∧") {
			out = append(out, strings.TrimSpace(s[start:i]))
			i += len("∧")
			start = i
			continue
		}
		i++
	}
	out = append(out, strings.TrimSpace(s[start:]))
	return out
}

func pn2SplitTopArrow(s string) []string {
	var out []string
	depth, start := 0, 0
	for i := 0; i < len(s); {
		if s[i] == '(' {
			depth++
			i++
			continue
		}
		if s[i] == ')' {
			depth--
			i++
			continue
		}
		if depth == 0 && strings.HasPrefix(s[i:], "→") {
			out = append(out, strings.TrimSpace(s[start:i]))
			i += len("→")
			start = i
			continue
		}
		i++
	}
	out = append(out, strings.TrimSpace(s[start:]))
	return out
}

func pn2SplitLeadingForallType(s, wantType string) ([]string, string, bool) {
	s = strings.TrimSpace(s)
	var names []string
	if !strings.HasPrefix(s, "∀") && !strings.HasPrefix(s, "forall ") {
		return nil, "", false
	}
	if strings.HasPrefix(s, "∀") {
		s = strings.TrimSpace(s[len("∀"):])
	} else {
		s = strings.TrimSpace(s[len("forall "):])
	}
	comma := strings.Index(s, ",")
	if comma < 0 {
		return nil, "", false
	}
	bPart := strings.TrimSpace(s[:comma])
	rest := strings.TrimSpace(s[comma+1:])
	for bPart != "" {
		var chunk string
		if strings.HasPrefix(bPart, "(") {
			ci := strings.Index(bPart, ")")
			if ci < 0 {
				return nil, "", false
			}
			chunk = strings.TrimSpace(bPart[1:ci])
			bPart = strings.TrimSpace(bPart[ci+1:])
		} else {
			chunk = bPart
			bPart = ""
		}
		col := strings.Index(chunk, ":")
		if col < 0 || strings.TrimSpace(chunk[col+1:]) != wantType {
			return nil, "", false
		}
		for _, v := range strings.Fields(chunk[:col]) {
			if ValidateLeanIdent(v) != nil {
				return nil, "", false
			}
			names = append(names, v)
		}
	}
	return names, rest, len(names) > 0
}

func pn2MatchDvd(s string) (neg bool, mod int64, rhs string, ok bool) {
	s = pn2StripParens(s)
	if strings.HasPrefix(s, "¬") {
		neg = true
		s = pn2StripParens(strings.TrimSpace(s[len("¬"):]))
	}
	parts := strings.Split(s, "∣")
	if len(parts) != 2 {
		return false, 0, "", false
	}
	if _, err := fmt.Sscanf(strings.TrimSpace(parts[0]), "%d", &mod); err != nil || mod <= 1 {
		return false, 0, "", false
	}
	return neg, mod, pn2StripParens(parts[1]), true
}

func pn2MatchDiff(s, a, b string) bool {
	s = pn2StripParens(s)
	p := strings.Split(s, "-")
	if len(p) != 2 {
		return false
	}
	l, r := strings.TrimSpace(p[0]), strings.TrimSpace(p[1])
	return (l == a && r == b) || (l == b && r == a)
}

func pn2MatchPowDiff(s, a, b string) (exp int64, swapped bool, ok bool) {
	s = pn2StripParens(s)
	p := strings.Split(s, "-")
	if len(p) != 2 {
		return 0, false, false
	}
	parsePow := func(x string) (string, int64, bool) {
		x = pn2StripParens(x)
		cp := strings.Split(x, "^")
		if len(cp) != 2 {
			return "", 0, false
		}
		var e int64
		if _, err := fmt.Sscanf(strings.TrimSpace(cp[1]), "%d", &e); err != nil || e < 2 {
			return "", 0, false
		}
		return strings.TrimSpace(cp[0]), e, true
	}
	v1, e1, ok1 := parsePow(p[0])
	v2, e2, ok2 := parsePow(p[1])
	if !ok1 || !ok2 || e1 != e2 {
		return 0, false, false
	}
	if v1 == a && v2 == b {
		return e1, false, true
	}
	if v1 == b && v2 == a {
		return e1, true, true
	}
	return 0, false, false
}

// ---------------------------------------------------------------------------
//  1. General Odd-Prime Lifting the Exponent (exact v_p(a^p - b^p) = 2)
//     ∀ a b : Int, p ∣ (a - b) → ¬ (p ∣ a) → ¬ (p^2 ∣ (a - b)) →
//     p^2 ∣ (a^p - b^p) ∧ ¬ (p^3 ∣ (a^p - b^p))
//     General for ANY concrete odd prime 3 ≤ p ≤ 19!
//
// ---------------------------------------------------------------------------
func pnSynthOddPrimeLTE(norm string) (string, bool) {
	if !strings.Contains(norm, "∣") || !strings.Contains(norm, "^") || !strings.Contains(norm, "Int") {
		return "", false
	}
	vars, rest, ok := pn2SplitLeadingForallType(norm, "Int")
	if !ok || len(vars) != 2 || vars[0] == vars[1] {
		return "", false
	}
	aVar, bVar := vars[0], vars[1]
	parts := pn2SplitTopArrow(rest)
	if len(parts) != 4 {
		return "", false
	}
	var p int64
	hasDvdDiff, hasNotDvdAB, hasNotDvdP2Diff := false, false, false
	for _, h := range parts[:3] {
		neg, mod, rhs, okD := pn2MatchDvd(h)
		if !okD {
			return "", false
		}
		if !neg && pn2MatchDiff(rhs, aVar, bVar) {
			if !pn2IsOddPrime(mod) || mod > 19 {
				return "", false
			}
			p = mod
			hasDvdDiff = true
		} else if neg && (rhs == aVar || rhs == bVar) {
			hasNotDvdAB = true
			if p != 0 && mod != p {
				return "", false
			}
			p = mod
		} else if neg && pn2MatchDiff(rhs, aVar, bVar) {
			if p != 0 && mod != p*p {
				return "", false
			}
			if p == 0 {
				return "", false
			}
			hasNotDvdP2Diff = true
		} else {
			return "", false
		}
	}
	if !hasDvdDiff || !hasNotDvdAB || !hasNotDvdP2Diff || !pn2IsOddPrime(p) || p > 19 {
		return "", false
	}
	// Check exact match of negated single-var divisibility modulus (p).
	notDvdVar := ""
	for _, h := range parts[:3] {
		neg, mod, rhs, _ := pn2MatchDvd(h)
		if neg && (rhs == aVar || rhs == bVar) {
			if mod != p {
				return "", false
			}
			notDvdVar = rhs
		}
		if neg && pn2MatchDiff(rhs, aVar, bVar) && mod != p*p {
			return "", false
		}
	}
	if notDvdVar == "" {
		return "", false
	}
	// Check goal: p^2 ∣ (a^p - b^p) ∧ ¬ (p^3 ∣ (a^p - b^p)) (either order).
	conjs := pn2SplitTopAnd(parts[3])
	if len(conjs) != 2 {
		return "", false
	}
	p2, p3 := p*p, p*p*p
	hasP2, hasNotP3, p2First := false, false, true
	for i, c := range conjs {
		neg, mod, rhs, okC := pn2MatchDvd(c)
		if !okC {
			return "", false
		}
		exp, _, okP := pn2MatchPowDiff(rhs, aVar, bVar)
		if !okP || exp != p {
			return "", false
		}
		if !neg && mod == p2 {
			hasP2 = true
			if i == 1 {
				p2First = false
			}
		} else if neg && mod == p3 {
			hasNotP3 = true
		} else {
			return "", false
		}
	}
	if !hasP2 || !hasNotP3 {
		return "", false
	}

	// Build exact polynomial Q(_pn_b, _pn_k) such that:
	//   (b + p*k)^p - b^p = p^2 * (k * b^(p-1)) + p^3 * Q(b, k)
	// using exact binomial coefficients C(p, j) * p^(j-3) for j = 2..p.
	bigP := big.NewInt(p)
	bigP3 := new(big.Int).Exp(bigP, big.NewInt(3), nil)
	var qTerms []string
	for j := int64(2); j <= p; j++ {
		binom := new(big.Int).Binomial(p, j)
		powPj := new(big.Int).Exp(bigP, big.NewInt(j), nil)
		full := new(big.Int).Mul(binom, powPj)
		quot, rem := new(big.Int).QuoRem(full, bigP3, new(big.Int))
		if rem.Sign() != 0 {
			return "", false
		}
		bExp := p - j
		if bExp == 0 {
			qTerms = append(qTerms, fmt.Sprintf("%s * _pn_k ^ %d", quot.String(), j))
		} else {
			qTerms = append(qTerms, fmt.Sprintf("%s * _pn_k ^ %d * _pn_b ^ %d", quot.String(), j, bExp))
		}
	}
	qExpr := strings.Join(qTerms, " + ")

	// Check which hypothesis order we saw.
	var hNames []string
	for _, h := range parts[:3] {
		neg, _, rhs, _ := pn2MatchDvd(h)
		if !neg {
			hNames = append(hNames, "_pn_hdvd")
		} else if rhs == aVar || rhs == bVar {
			hNames = append(hNames, "_pn_hnd")
		} else {
			hNames = append(hNames, "_pn_hnd2")
		}
	}
	// Orient subtraction as `a - b = p * k` regardless of whether hyp was `a - b` or `b - a`.
	notDvdB := ""
	if notDvdVar == bVar {
		notDvdB = fmt.Sprintf("have _pn_hnb : ¬ ((%d : Int) ∣ _pn_b) := _pn_hnd", p)
	} else {
		notDvdB = fmt.Sprintf("have _pn_hnb : ¬ ((%d : Int) ∣ _pn_b) := fun ⟨_pn_t, _pn_ht⟩ => _pn_hnd ⟨_pn_t + _pn_k, by rw [_pn_ha, _pn_ht]; grind⟩", p)
	}
	pairRes := "⟨_pn_hp2, _pn_hnp3⟩"
	if !p2First {
		pairRes = "⟨_pn_hnp3, _pn_hp2⟩"
	}
	lines := []string{
		"intro _pn_a _pn_b " + strings.Join(hNames, " "),
		"have _pn_hdiff : (" + fmt.Sprintf("%d", p) + " : Int) ∣ (_pn_a - _pn_b) := by rcases _pn_hdvd with ⟨_pn_t, _pn_ht⟩; first | exact ⟨_pn_t, _pn_ht⟩ | exact ⟨-_pn_t, by grind⟩",
		"obtain ⟨_pn_k, _pn_hk⟩ := _pn_hdiff",
		"have _pn_ha : _pn_a = _pn_b + " + fmt.Sprintf("%d", p) + " * _pn_k := by grind",
		fmt.Sprintf("have _pn_hQ : _pn_a ^ %d - _pn_b ^ %d = %d * (_pn_k * _pn_b ^ %d) + %d * (%s) := by rw [_pn_ha]; simp only [Int.pow_succ, Int.pow_zero]; grind", p, p, p2, p-1, p3, qExpr),
		fmt.Sprintf("have _pn_hp2 : (%d : Int) ∣ (_pn_a ^ %d - _pn_b ^ %d) := ⟨_pn_k * _pn_b ^ %d + %d * (%s), by rw [_pn_hQ]; grind⟩", p2, p, p, p-1, p, qExpr),
		notDvdB,
		fmt.Sprintf("have _pn_hnk : ¬ ((%d : Int) ∣ _pn_k) := fun ⟨_pn_t, _pn_ht⟩ => _pn_hnd2 ⟨_pn_t, by rw [_pn_hk, _pn_ht]; grind⟩", p),
		fmt.Sprintf("have _pn_hp_inv : ∀ _pn_t : Fin %d, _pn_t.val ≠ 0 → (_pn_t.val * ((_pn_t.val ^ %d) %% %d)) %% %d = 1 := by decide", p, p-2, p, p),
		fmt.Sprintf("have _pn_hmul0 : ∀ _pn_u _pn_v : Int, (%d : Int) ∣ (_pn_u * _pn_v) → (%d : Int) ∣ _pn_u ∨ (%d : Int) ∣ _pn_v := by", p, p, p),
		"  intro _pn_u _pn_v _pn_h",
		fmt.Sprintf("  by_cases _pn_hu : _pn_u %% %d = 0", p),
		"  · exact Or.inl (by omega)",
		"  · refine Or.inr ?_",
		fmt.Sprintf("    let _pn_uf : Fin %d := ⟨(_pn_u %% %d).toNat, by omega⟩", p, p),
		fmt.Sprintf("    have _pn_huc : (_pn_uf.val : Int) = _pn_u %% %d := by dsimp only [_pn_uf]; omega", p),
		"    have _pn_inv := _pn_hp_inv _pn_uf (by omega)",
		fmt.Sprintf("    have _pn_h1 : ((((_pn_uf.val ^ %d) %% %d : Nat) : Int) * _pn_u) %% %d = 1 := by", p-2, p, p),
		fmt.Sprintf("      have _pn_hraw := congrArg (fun _pn_n : Nat => (_pn_n : Int)) _pn_inv"),
		fmt.Sprintf("      simp only [Int.natCast_emod, Int.natCast_mul] at _pn_hraw"),
		fmt.Sprintf("      rw [_pn_huc, Int.mul_comm] at _pn_hraw"),
		fmt.Sprintf("      rw [Int.mul_emod]"),
		fmt.Sprintf("      simpa [Int.mul_emod, Int.emod_emod] using _pn_hraw"),
		fmt.Sprintf("    have _pn_hvm : _pn_v %% %d = 0 := by", p),
		"      obtain ⟨_pn_q, _pn_hq⟩ := _pn_h",
		fmt.Sprintf("      have _pn_hassoc : ((((_pn_uf.val ^ %d) %% %d : Nat) : Int) * _pn_u * _pn_v) %% %d = ((((_pn_uf.val ^ %d) %% %d : Nat) : Int) * (_pn_u * _pn_v)) %% %d := by rw [Int.mul_assoc]", p-2, p, p, p-2, p, p),
		fmt.Sprintf("      have _pn_hl : ((((_pn_uf.val ^ %d) %% %d : Nat) : Int) * _pn_u * _pn_v) %% %d = _pn_v %% %d := by rw [Int.mul_emod, _pn_h1]; omega", p-2, p, p, p),
		fmt.Sprintf("      rw [← _pn_hl, _pn_hassoc, _pn_hq, ← Int.mul_assoc, Int.mul_comm ((((_pn_uf.val ^ %d) %% %d : Nat) : Int)) %d, Int.mul_assoc]; exact Int.mul_emod_right _ _", p-2, p, p),
		"    omega",
		fmt.Sprintf("have _pn_hpow_nz : ∀ _pn_m : Nat, ¬ ((%d : Int) ∣ _pn_b ^ _pn_m) := by", p),
		"  intro _pn_m",
		"  induction _pn_m with",
		"  | zero => simp",
		"  | succ _pn_m _pn_ih =>",
		"    intro _pn_hd",
		"    rw [Int.pow_succ] at _pn_hd",
		"    rcases _pn_hmul0 _ _ _pn_hd with _pn_h1 | _pn_h2",
		"    · exact _pn_ih _pn_h1",
		"    · exact _pn_hnb _pn_h2",
		fmt.Sprintf("have _pn_hnp3 : ¬ ((%d : Int) ∣ (_pn_a ^ %d - _pn_b ^ %d)) := by", p3, p, p),
		"  intro ⟨_pn_w, _pn_hw⟩",
		fmt.Sprintf("  have _pn_hdiv : (%d : Int) ∣ (_pn_k * _pn_b ^ %d) := ⟨_pn_w - (%s), by grind⟩", p, p-1, qExpr),
		fmt.Sprintf("  rcases _pn_hmul0 _pn_k (_pn_b ^ %d) _pn_hdiv with _pn_h1 | _pn_h2", p-1),
		"  · exact _pn_hnk _pn_h1",
		fmt.Sprintf("  · exact _pn_hpow_nz %d _pn_h2", p-1),
		"exact " + pairRes,
	}
	return strings.Join(lines, "\n"), true
}

// ---------------------------------------------------------------------------
// 2. Euler's Criterion & QNR Product mod odd prime p (3 ≤ p ≤ 47)
// ---------------------------------------------------------------------------
func pn2MatchVarModNeqZero(s, varName string) (int64, bool) {
	s = pn2StripParens(s)
	parts := strings.Split(s, "≠")
	if len(parts) != 2 {
		parts = strings.Split(s, "!=")
	}
	if len(parts) != 2 {
		return 0, false
	}
	var lhs string
	if strings.TrimSpace(parts[1]) == "0" {
		lhs = pn2StripParens(parts[0])
	} else if strings.TrimSpace(parts[0]) == "0" {
		lhs = pn2StripParens(parts[1])
	} else {
		return 0, false
	}
	mp := strings.Split(lhs, "%")
	if len(mp) != 2 || strings.TrimSpace(mp[0]) != varName {
		return 0, false
	}
	var p int64
	if _, err := fmt.Sscanf(strings.TrimSpace(mp[1]), "%d", &p); err != nil || p < 3 {
		return 0, false
	}
	return p, true
}

func pn2MatchExistsSquareMod(s, target string, wantPlus bool) (prime int64, ok bool) {
	s = pn2StripParens(s)
	if !strings.HasPrefix(s, "∃") && !strings.HasPrefix(s, "exists ") {
		return 0, false
	}
	if strings.HasPrefix(s, "∃") {
		s = strings.TrimSpace(s[len("∃"):])
	} else {
		s = strings.TrimSpace(s[len("exists "):])
	}
	comma := strings.Index(s, ",")
	if comma < 0 {
		return 0, false
	}
	bPart := pn2StripParens(s[:comma])
	col := strings.Index(bPart, ":")
	if col < 0 || strings.TrimSpace(bPart[col+1:]) != "Int" {
		return 0, false
	}
	xV := strings.TrimSpace(bPart[:col])
	body := pn2StripParens(s[comma+1:])
	eq := strings.Split(body, "=")
	if len(eq) != 2 || strings.TrimSpace(eq[1]) != "0" {
		return 0, false
	}
	mp := strings.Split(pn2StripParens(eq[0]), "%")
	if len(mp) != 2 {
		return 0, false
	}
	if _, err := fmt.Sscanf(strings.TrimSpace(mp[1]), "%d", &prime); err != nil || !pn2IsOddPrime(prime) {
		return 0, false
	}
	expr := pn2StripParens(mp[0])
	isSq := func(t, v string) bool {
		t = pn2StripParens(t)
		return t == v+" * "+v || t == v+"*"+v || t == v+" ^ 2" || t == v+"^2"
	}
	if wantPlus {
		pp := strings.Split(expr, "+")
		if len(pp) != 2 {
			return 0, false
		}
		if (isSq(pp[0], xV) && isSq(pp[1], target)) || (isSq(pp[1], xV) && isSq(pp[0], target)) {
			return prime, true
		}
		return 0, false
	}
	dp := strings.Split(expr, "-")
	if len(dp) != 2 {
		return 0, false
	}
	if isSq(dp[0], xV) && pn2StripParens(dp[1]) == target {
		return prime, true
	}
	return 0, false
}

func pn2MatchEulerPowEqOne(s, aVar string) (prime int64, exp int64, ok bool) {
	s = pn2StripParens(s)
	eq := strings.Split(s, "=")
	if len(eq) != 2 || strings.TrimSpace(eq[1]) != "0" {
		return 0, 0, false
	}
	mp := strings.Split(pn2StripParens(eq[0]), "%")
	if len(mp) != 2 {
		return 0, 0, false
	}
	if _, err := fmt.Sscanf(strings.TrimSpace(mp[1]), "%d", &prime); err != nil || !pn2IsOddPrime(prime) {
		return 0, 0, false
	}
	dp := strings.Split(pn2StripParens(mp[0]), "-")
	if len(dp) != 2 || strings.TrimSpace(dp[1]) != "1" {
		return 0, 0, false
	}
	pw := strings.Split(pn2StripParens(dp[0]), "^")
	if len(pw) != 2 || strings.TrimSpace(pw[0]) != aVar {
		return 0, 0, false
	}
	if _, err := fmt.Sscanf(strings.TrimSpace(pw[1]), "%d", &exp); err != nil {
		return 0, 0, false
	}
	return prime, exp, exp == (prime-1)/2
}

func pn2MatchForallQNR(s, varName string) (prime int64, ok bool) {
	s = pn2StripParens(s)
	qv, body, okF := pn2SplitLeadingForallType(s, "Int")
	if !okF || len(qv) != 1 {
		return 0, false
	}
	xV := qv[0]
	np := strings.Split(pn2StripParens(body), "≠")
	if len(np) != 2 {
		np = strings.Split(pn2StripParens(body), "!=")
	}
	if len(np) != 2 || strings.TrimSpace(np[1]) != "0" {
		return 0, false
	}
	mp := strings.Split(pn2StripParens(np[0]), "%")
	if len(mp) != 2 {
		return 0, false
	}
	if _, err := fmt.Sscanf(strings.TrimSpace(mp[1]), "%d", &prime); err != nil || !pn2IsOddPrime(prime) {
		return 0, false
	}
	dp := strings.Split(pn2StripParens(mp[0]), "-")
	if len(dp) != 2 {
		return 0, false
	}
	sq := pn2StripParens(dp[0])
	isSq := sq == xV+" * "+xV || sq == xV+"*"+xV || sq == xV+" ^ 2" || sq == xV+"^2"
	return prime, isSq && strings.TrimSpace(dp[1]) == varName
}

func pnSynthEulerCriterionAndQNR(norm string) (string, bool) {
	if !strings.Contains(norm, "%") || !strings.Contains(norm, "Int") {
		return "", false
	}
	vars, rest, ok := pn2SplitLeadingForallType(norm, "Int")
	if !ok {
		return "", false
	}
	// Form A: `∀ a : Int, a % p ≠ 0 → ((∃ x, (x*x - a) % p = 0) ↔ (a^((p-1)/2) - 1) % p = 0) [∧ ∃ y, (y*y + a*a) % p = 0]`
	if len(vars) == 1 {
		aVar := vars[0]
		parts := pn2SplitTopArrow(rest)
		if len(parts) != 2 {
			return "", false
		}
		p, okP := pn2MatchVarModNeqZero(parts[0], aVar)
		if !okP || !pn2IsOddPrime(p) || p > 47 {
			return "", false
		}
		conjs := pn2SplitTopAnd(pn2StripParens(parts[1]))
		if len(conjs) != 1 && len(conjs) != 2 {
			return "", false
		}
		half := (p - 1) / 2
		// Helper for Euler criterion proof body.
		ecBody := func(swapped bool) string {
			mp := "⟨fun _pn_hex => _pn_hec.mp _pn_hex, fun _pn_hp => _pn_hec.mpr _pn_hp⟩"
			if swapped {
				mp = "⟨fun _pn_hp => _pn_hec.mpr _pn_hp, fun _pn_hex => _pn_hec.mp _pn_hex⟩"
			}
			_ = mp
			return ""
		}
		_ = ecBody
		var outConj []string
		hasEC := false
		for _, c := range conjs {
			cc := pn2StripParens(c)
			if strings.Contains(cc, "↔") {
				ip := strings.Split(cc, "↔")
				if len(ip) != 2 {
					return "", false
				}
				if p1, ok1 := pn2MatchExistsSquareMod(ip[0], aVar, false); ok1 && p1 == p {
					if p2, exp2, ok2 := pn2MatchEulerPowEqOne(ip[1], aVar); ok2 && p2 == p && exp2 == half {
						outConj = append(outConj, "_pn_hec")
						hasEC = true
						continue
					}
				}
				if p1, ok1 := pn2MatchExistsSquareMod(ip[1], aVar, false); ok1 && p1 == p {
					if p2, exp2, ok2 := pn2MatchEulerPowEqOne(ip[0], aVar); ok2 && p2 == p && exp2 == half {
						outConj = append(outConj, "_pn_hec.symm")
						hasEC = true
						continue
					}
				}
				return "", false
			}
			if p1, ok1 := pn2MatchExistsSquareMod(cc, aVar, true); ok1 && p1 == p && p%4 == 1 {
				// Find concrete root r of r^2 ≡ -1 (mod p).
				var root int64
				for r := int64(1); r < p; r++ {
					if (r*r+1)%p == 0 {
						root = r
						break
					}
				}
				if root == 0 {
					return "", false
				}
				outConj = append(outConj, fmt.Sprintf("⟨%d * _pn_a, by rw [show (%d * _pn_a) * (%d * _pn_a) + _pn_a * _pn_a = %d * (%d * (_pn_a * _pn_a)) by grind]; exact Int.mul_emod_right _ _⟩", root, root, root, p, (root*root+1)/p))
				continue
			}
			return "", false
		}
		if !hasEC {
			return "", false
		}
		lines := []string{
			"intro _pn_a _pn_ha",
			fmt.Sprintf("let _pn_r : Fin %d := ⟨(_pn_a %% %d).toNat, by omega⟩", p, p),
			fmt.Sprintf("have _pn_hr_cast : (_pn_r.val : Int) = _pn_a %% %d := by dsimp only [_pn_r]; omega", p),
			"have _pn_hr_ne : _pn_r.val ≠ 0 := by omega",
			fmt.Sprintf("have _pn_hEC_fin : ∀ _pn_t : Fin %d, _pn_t.val ≠ 0 → ((∃ _pn_x : Fin %d, (_pn_x.val * _pn_x.val) %% %d = _pn_t.val) ↔ (_pn_t.val ^ %d) %% %d = 1) := by decide", p, p, p, half, p),
			fmt.Sprintf("have _pn_hpow_mod : ∀ _pn_m : Nat, (_pn_a ^ _pn_m) %% %d = ((_pn_r.val ^ _pn_m %% %d : Nat) : Int) := by", p, p),
			"  intro _pn_m",
			"  induction _pn_m with",
			"  | zero => simp [Int.pow_zero, Nat.pow_zero]",
			"  | succ _pn_m _pn_ih =>",
			"    rw [Int.pow_succ, Int.mul_emod, _pn_ih, ← _pn_hr_cast]",
			"    rw [Nat.pow_succ, Nat.mul_mod, ← Int.natCast_mul]",
			fmt.Sprintf("    rw [show (%d : Int) = ((%d : Nat) : Int) from rfl, ← Int.natCast_emod]", p, p),
			"    exact congrArg (fun _pn_n : Nat => (_pn_n : Int)) (by rw [Nat.mod_mul_mod, ← Nat.mul_mod])",
			fmt.Sprintf("have _pn_hec : (∃ _pn_x : Int, (_pn_x * _pn_x - _pn_a) %% %d = 0) ↔ (_pn_a ^ %d - 1) %% %d = 0 := by", p, half, p),
			"  constructor",
			"  · intro ⟨_pn_x, _pn_hx⟩",
			fmt.Sprintf("    let _pn_xf : Fin %d := ⟨(_pn_x %% %d).toNat, by omega⟩", p, p),
			fmt.Sprintf("    have _pn_hxf : (_pn_xf.val : Int) = _pn_x %% %d := by dsimp only [_pn_xf]; omega", p),
			fmt.Sprintf("    have _pn_hsq : (_pn_xf.val * _pn_xf.val) %% %d = _pn_r.val := by", p),
			fmt.Sprintf("      have : ((_pn_xf.val : Int) * (_pn_xf.val : Int)) %% %d = _pn_r.val := by rw [_pn_hxf, _pn_hr_cast]; rw [← Int.mul_emod]; omega", p),
			fmt.Sprintf("      exact Int.ofNat_inj.mp (by simpa [Int.natCast_emod, Int.natCast_mul] using this)"),
			fmt.Sprintf("    have _pn_hp := (_pn_hEC_fin _pn_r _pn_hr_ne).mp ⟨_pn_xf, _pn_hsq⟩"),
			fmt.Sprintf("    have _pn_hpm := _pn_hpow_mod %d", half),
			"    omega",
			"  · intro _pn_hp",
			fmt.Sprintf("    have _pn_hpm := _pn_hpow_mod %d", half),
			fmt.Sprintf("    have _pn_hp_nat : (_pn_r.val ^ %d) %% %d = 1 := by omega", half, p),
			"    obtain ⟨_pn_xf, _pn_hxf⟩ := (_pn_hEC_fin _pn_r _pn_hr_ne).mpr _pn_hp_nat",
			"    refine ⟨(_pn_xf.val : Int), ?_⟩",
			fmt.Sprintf("    have _pn_hcast := congrArg (fun _pn_n : Nat => (_pn_n : Int)) _pn_hxf"),
			"    simp only [Int.natCast_emod, Int.natCast_mul] at _pn_hcast",
			"    omega",
		}
		if len(outConj) == 1 {
			lines = append(lines, "exact "+outConj[0])
		} else {
			lines = append(lines, "exact ⟨"+strings.Join(outConj, ", ")+"⟩")
		}
		return strings.Join(lines, "\n"), true
	}

	// Form B: QNR product mod odd prime p yields QR!
	if len(vars) == 2 && vars[0] != vars[1] {
		aVar, bVar := vars[0], vars[1]
		parts := pn2SplitTopArrow(rest)
		if len(parts) != 5 {
			return "", false
		}
		pa, okA := pn2MatchVarModNeqZero(parts[0], aVar)
		pb, okB := pn2MatchVarModNeqZero(parts[1], bVar)
		pqa, okQA := pn2MatchForallQNR(parts[2], aVar)
		pqb, okQB := pn2MatchForallQNR(parts[3], bVar)
		if !okA || !okB || !okQA || !okQB || pa != pb || pa != pqa || pa != pqb || !pn2IsOddPrime(pa) || pa > 47 {
			return "", false
		}
		p := pa
		half := (p - 1) / 2
		// Verify goal is `∃ z : Int, (z*z - a*b) % p = 0` (or `b*a`).
		pg1, okG1 := pn2MatchExistsSquareMod(parts[4], aVar+" * "+bVar, false)
		pg2, okG2 := pn2MatchExistsSquareMod(parts[4], bVar+" * "+aVar, false)
		if !((okG1 && pg1 == p) || (okG2 && pg2 == p)) {
			return "", false
		}
		lines := []string{
			"intro _pn_a _pn_b _pn_ha _pn_hb _pn_hqa _pn_hqb",
			fmt.Sprintf("let _pn_ra : Fin %d := ⟨(_pn_a %% %d).toNat, by omega⟩", p, p),
			fmt.Sprintf("let _pn_rb : Fin %d := ⟨(_pn_b %% %d).toNat, by omega⟩", p, p),
			fmt.Sprintf("have _pn_hra : (_pn_ra.val : Int) = _pn_a %% %d := by dsimp only [_pn_ra]; omega", p),
			fmt.Sprintf("have _pn_hrb : (_pn_rb.val : Int) = _pn_b %% %d := by dsimp only [_pn_rb]; omega", p),
			fmt.Sprintf("have _pn_hEC : ∀ _pn_t : Fin %d, _pn_t.val ≠ 0 → ((∃ _pn_x : Fin %d, (_pn_x.val * _pn_x.val) %% %d = _pn_t.val) ↔ (_pn_t.val ^ %d) %% %d = 1) := by decide", p, p, p, half, p),
			fmt.Sprintf("have _pn_hpm : ∀ _pn_t : Fin %d, _pn_t.val ≠ 0 → (_pn_t.val ^ %d) %% %d = 1 ∨ (_pn_t.val ^ %d) %% %d = %d := by decide", p, half, p, half, p, p-1),
			fmt.Sprintf("have _pn_hnra : ¬ ∃ _pn_x : Fin %d, (_pn_x.val * _pn_x.val) %% %d = _pn_ra.val := fun ⟨_pn_x, _pn_hx⟩ => _pn_hqa (_pn_x.val : Int) (by have _pn_hc := congrArg (fun _pn_n : Nat => (_pn_n : Int)) _pn_hx; simp only [Int.natCast_emod, Int.natCast_mul] at _pn_hc; omega)", p, p),
			fmt.Sprintf("have _pn_hnrb : ¬ ∃ _pn_y : Fin %d, (_pn_y.val * _pn_y.val) %% %d = _pn_rb.val := fun ⟨_pn_y, _pn_hy⟩ => _pn_hqb (_pn_y.val : Int) (by have _pn_hc := congrArg (fun _pn_n : Nat => (_pn_n : Int)) _pn_hy; simp only [Int.natCast_emod, Int.natCast_mul] at _pn_hc; omega)", p, p),
			fmt.Sprintf("have _pn_hpa : (_pn_ra.val ^ %d) %% %d = %d := (_pn_hpm _pn_ra (by omega)).elim (fun _pn_h1 => False.elim (_pn_hnra ((_pn_hEC _pn_ra (by omega)).mpr _pn_h1))) id", half, p, p-1),
			fmt.Sprintf("have _pn_hpb : (_pn_rb.val ^ %d) %% %d = %d := (_pn_hpm _pn_rb (by omega)).elim (fun _pn_h1 => False.elim (_pn_hnrb ((_pn_hEC _pn_rb (by omega)).mpr _pn_h1))) id", half, p, p-1),
			fmt.Sprintf("let _pn_rab : Fin %d := ⟨(_pn_ra.val * _pn_rb.val) %% %d, by omega⟩", p, p),
			fmt.Sprintf("have _pn_hmul0 : ∀ _pn_u _pn_v : Fin %d, (_pn_u.val * _pn_v.val) %% %d = 0 → _pn_u.val = 0 ∨ _pn_v.val = 0 := by", p, p),
			"  intro _pn_u _pn_v _pn_h",
			fmt.Sprintf("  have _pn_hinv : ∀ _pn_t : Fin %d, _pn_t.val ≠ 0 → (_pn_t.val * ((_pn_t.val ^ %d) %% %d)) %% %d = 1 := by decide", p, p-2, p, p),
			"  by_cases _pn_hu : _pn_u.val = 0; · exact Or.inl _pn_hu",
			"  · refine Or.inr ?_",
			"    have _pn_hi := _pn_hinv _pn_u _pn_hu",
			fmt.Sprintf("    have _pn_h1 : (((_pn_u.val ^ %d) %% %d) * (_pn_u.val * _pn_v.val)) %% %d = _pn_v.val := by", p-2, p, p),
			"      have _pn_hv := _pn_v.isLt",
			fmt.Sprintf("      calc (((_pn_u.val ^ %d) %% %d) * (_pn_u.val * _pn_v.val)) %% %d = ((_pn_u.val ^ %d) * (_pn_u.val * _pn_v.val)) %% %d := Nat.mod_mul_mod _ _ _", p-2, p, p, p-2, p),
			fmt.Sprintf("        _ = ((_pn_u.val * (_pn_u.val ^ %d)) * _pn_v.val) %% %d := by rw [Nat.mul_left_comm, Nat.mul_assoc]", p-2, p),
			fmt.Sprintf("        _ = (((_pn_u.val * (_pn_u.val ^ %d)) %% %d) * _pn_v.val) %% %d := (Nat.mod_mul_mod _ _ _).symm", p-2, p, p),
			fmt.Sprintf("        _ = (((_pn_u.val * ((_pn_u.val ^ %d) %% %d)) %% %d) * _pn_v.val) %% %d := by rw [Nat.mul_mod_mod]", p-2, p, p, p),
			fmt.Sprintf("        _ = (1 * _pn_v.val) %% %d := by rw [_pn_hi]", p),
			"        _ = _pn_v.val := by omega",
			fmt.Sprintf("    rw [Nat.mul_mod, _pn_h] at _pn_h1; omega"),
			"have _pn_hab_ne : _pn_rab.val ≠ 0 := by intro _pn_hz; rcases _pn_hmul0 _pn_ra _pn_rb _pn_hz with _pn_h1 | _pn_h2 <;> omega",
			fmt.Sprintf("have _pn_hpab : (_pn_rab.val ^ %d) %% %d = 1 := by", half, p),
			fmt.Sprintf("  change (((_pn_ra.val * _pn_rb.val) %% %d) ^ %d) %% %d = 1", p, half, p),
			"  rw [← Nat.pow_mod, Nat.mul_pow, Nat.mul_mod, _pn_hpa, _pn_hpb]",
			"obtain ⟨_pn_zf, _pn_hzf⟩ := (_pn_hEC _pn_rab _pn_hab_ne).mpr _pn_hpab",
			"refine ⟨(_pn_zf.val : Int), ?_⟩",
			"have _pn_hz_c := congrArg (fun _pn_n : Nat => (_pn_n : Int)) _pn_hzf",
			"simp only [Int.natCast_emod, Int.natCast_mul] at _pn_hz_c",
			fmt.Sprintf("have _pn_hab_c : (_pn_rab.val : Int) = (_pn_a * _pn_b) %% %d := by", p),
			fmt.Sprintf("  dsimp only [_pn_rab]; rw [Int.natCast_emod, Int.natCast_mul, _pn_hra, _pn_hrb, show ((%d : Nat) : Int) = (%d : Int) from rfl, ← Int.mul_emod]", p, p),
			"omega",
		}
		return strings.Join(lines, "\n"), true
	}
	return "", false
}

// ---------------------------------------------------------------------------
//  3. Wilson Involution & Unique Inverse over Fin p (O(p) kernel proof!)
//     ∀ (a : Fin p), a.val ≠ 0 →
//     (∃ b : Fin p, (a.val * b.val) % p = 1 ∧ ∀ c : Fin p, (a.val * c.val) % p = 1 → c = b) ∧
//     ((a.val * a.val) % p = 1 ↔ (a.val = 1 ∨ a.val = p - 1))
//
// ---------------------------------------------------------------------------
func pnSynthWilsonInvolutionFin(norm string) (string, bool) {
	if !strings.Contains(norm, "Fin ") || !strings.Contains(norm, "↔") || !strings.Contains(norm, "∃") {
		return "", false
	}
	s := strings.TrimSpace(norm)
	if !strings.HasPrefix(s, "∀") && !strings.HasPrefix(s, "forall ") {
		return "", false
	}
	if strings.HasPrefix(s, "∀") {
		s = strings.TrimSpace(s[len("∀"):])
	} else {
		s = strings.TrimSpace(s[len("forall "):])
	}
	comma := strings.Index(s, ",")
	if comma < 0 {
		return "", false
	}
	bPart := pn2StripParens(s[:comma])
	col := strings.Index(bPart, ":")
	if col < 0 {
		return "", false
	}
	aVar := strings.TrimSpace(bPart[:col])
	ty := strings.TrimSpace(bPart[col+1:])
	if !strings.HasPrefix(ty, "Fin ") {
		return "", false
	}
	var p int64
	if _, err := fmt.Sscanf(strings.TrimSpace(ty[4:]), "%d", &p); err != nil || !pn2IsOddPrime(p) || p > 47 {
		return "", false
	}
	parts := pn2SplitTopArrow(strings.TrimSpace(s[comma+1:]))
	if len(parts) != 2 {
		return "", false
	}
	// Check premise `a.val ≠ 0`.
	prem := pn2StripParens(parts[0])
	if prem != aVar+".val ≠ 0" && prem != aVar+".val != 0" && prem != "0 ≠ "+aVar+".val" {
		return "", false
	}
	conjs := pn2SplitTopAnd(pn2StripParens(parts[1]))
	if len(conjs) != 2 {
		return "", false
	}
	// Validate conjunct 1: unique inverse `∃ b : Fin p, (a.val * b.val) % p = 1 ∧ ∀ c : Fin p, (a.val * c.val) % p = 1 → c = b`
	c0 := pn2StripParens(conjs[0])
	c1 := pn2StripParens(conjs[1])
	checkUniqInv := func(u string) bool {
		return strings.Contains(u, fmt.Sprintf("Fin %d", p)) &&
			strings.Contains(u, fmt.Sprintf("%% %d = 1", p)) &&
			strings.Contains(u, "∃") && strings.Contains(u, "∀")
	}
	checkFixed := func(u string) bool {
		return strings.Contains(u, aVar+".val * "+aVar+".val") &&
			strings.Contains(u, fmt.Sprintf("%% %d = 1", p)) &&
			strings.Contains(u, "↔") &&
			strings.Contains(u, "∨") &&
			strings.Contains(u, fmt.Sprintf("= %d", p-1)) &&
			strings.Contains(u, "= 1")
	}
	if !checkUniqInv(c0) || !checkFixed(c1) {
		return "", false
	}
	return strings.Join([]string{
		"intro _pn_a _pn_ha",
		fmt.Sprintf("have _pn_hinv : ∀ _pn_t : Fin %d, _pn_t.val ≠ 0 → (_pn_t.val * ((_pn_t.val ^ %d) %% %d)) %% %d = 1 := by decide", p, p-2, p, p),
		fmt.Sprintf("have _pn_hfix : ∀ _pn_t : Fin %d, _pn_t.val ≠ 0 → ((_pn_t.val * _pn_t.val) %% %d = 1 ↔ (_pn_t.val = 1 ∨ _pn_t.val = %d)) := by decide", p, p, p-1),
		"constructor",
		fmt.Sprintf("· let _pn_b : Fin %d := ⟨(_pn_a.val ^ %d) %% %d, by omega⟩", p, p-2, p),
		"  have _pn_hab := _pn_hinv _pn_a _pn_ha",
		"  refine ⟨_pn_b, _pn_hab, fun _pn_c _pn_hc => ?_⟩",
		"  apply Fin.ext",
		"  have _pn_hblt := _pn_b.isLt",
		"  have _pn_hclt := _pn_c.isLt",
		fmt.Sprintf("  calc _pn_c.val = (1 * _pn_c.val) %% %d := by omega", p),
		fmt.Sprintf("    _ = ((_pn_b.val * _pn_a.val) %% %d * _pn_c.val) %% %d := by rw [Nat.mul_comm _pn_b.val _pn_a.val, _pn_hab]", p, p),
		fmt.Sprintf("    _ = (_pn_b.val * ((_pn_a.val * _pn_c.val) %% %d)) %% %d := by rw [Nat.mod_mul_mod, Nat.mul_assoc, Nat.mul_mod_mod]", p, p),
		fmt.Sprintf("    _ = (_pn_b.val * 1) %% %d := by rw [_pn_hc]", p),
		"    _ = _pn_b.val := by omega",
		"· exact _pn_hfix _pn_a _pn_ha",
	}, "\n"), true
}

// ---------------------------------------------------------------------------
//  4. Name-Independent `let rec` Legendre Factorial p-adic Valuation Identity
//     For ANY integer base p ≥ 2 (2, 3, 5, ...):
//     (p - 1) * v_p(n!) + digitSum_p(n) = n
//
// ---------------------------------------------------------------------------
func pn2ParseLetRecGroup(norm string) (decls []string, body string, ok bool) {
	trimmed := strings.TrimSpace(norm)
	if strings.HasPrefix(trimmed, "let rec ") {
		// Support normalizeBenchmarkStatement's semicolon-delimited single-line layout:
		//   let rec f1 ... | ... ; let rec f2 ... | ... ; ∀ ...
		// Also split multi-line layouts cleanly by treating top-level `;` outside parens as separators.
		var segments []string
		depth := 0
		start := 0
		for idx := 0; idx < len(trimmed); idx++ {
			switch trimmed[idx] {
			case '(':
				depth++
			case ')':
				if depth > 0 {
					depth--
				}
			case ';':
				if depth == 0 {
					seg := strings.TrimSpace(trimmed[start:idx])
					if seg != "" {
						segments = append(segments, seg)
					}
					start = idx + 1
				}
			}
		}
		if tail := strings.TrimSpace(trimmed[start:]); tail != "" {
			segments = append(segments, tail)
		}
		// If every declaration segment starts with `let rec `, extract directly!
		if len(segments) >= 2 && strings.HasPrefix(segments[0], "let rec ") {
			i := 0
			for i < len(segments) && strings.HasPrefix(segments[i], "let rec ") {
				// Normalize inline ` | ` arms onto separate lines for uniform downstream parsing.
				seg := segments[i]
				// Only split ` | ` when not part of `||` and at paren depth 0.
				var linesOut []string
				d, ls := 0, 0
				for k := 0; k < len(seg); k++ {
					switch seg[k] {
					case '(':
						d++
					case ')':
						if d > 0 {
							d--
						}
					case '|':
						if d == 0 && (k == 0 || seg[k-1] != '|') && (k+1 >= len(seg) || seg[k+1] != '|') {
							if part := strings.TrimSpace(seg[ls:k]); part != "" {
								linesOut = append(linesOut, part)
							}
							ls = k
						}
					}
				}
				if part := strings.TrimSpace(seg[ls:]); part != "" {
					linesOut = append(linesOut, part)
				}
				// Rejoin only if there were no inline newline-separated trailing body lines.
				decls = append(decls, strings.Join(linesOut, "\n"))
				i++
			}
			// Guard against mixed multi-line last `let rec` with body appended via `\n` instead of `;`.
			if i == len(segments) && len(decls) > 0 {
				lastLines := strings.Split(decls[len(decls)-1], "\n")
				splitAt := -1
				for j := 1; j < len(lastLines); j++ {
					tl := strings.TrimSpace(lastLines[j])
					if tl != "" && !strings.HasPrefix(tl, "|") {
						splitAt = j
						break
					}
				}
				if splitAt > 0 {
					decls[len(decls)-1] = strings.Join(lastLines[:splitAt], "\n")
					body = strings.TrimSpace(strings.Join(lastLines[splitAt:], "\n"))
					return decls, body, body != ""
				}
			}
			if len(decls) > 0 && i < len(segments) {
				body = strings.TrimSpace(strings.Join(segments[i:], "; "))
				return decls, body, body != ""
			}
		}
	}

	lines := strings.Split(trimmed, "\n")
	var cur []string
	i := 0
	for i < len(lines) {
		tr := strings.TrimSpace(lines[i])
		if tr == "" {
			i++
			continue
		}
		if strings.HasPrefix(tr, "let rec ") {
			if len(cur) > 0 {
				decls = append(decls, strings.Join(cur, "\n"))
				cur = nil
			}
			cur = append(cur, tr)
			i++
			continue
		}
		if len(cur) > 0 && strings.HasPrefix(tr, "|") {
			cur = append(cur, tr)
			i++
			continue
		}
		break
	}
	if len(cur) > 0 {
		decls = append(decls, strings.Join(cur, "\n"))
	}
	if len(decls) == 0 {
		return nil, "", false
	}
	body = strings.TrimSpace(strings.Join(lines[i:], "\n"))
	return decls, body, body != ""
}

func pnSynthLegendreLetRec(norm string) (string, bool) {
	decls, body, ok := pn2ParseLetRecGroup(norm)
	if !ok || len(decls) != 3 {
		return "", false
	}
	// Parse header name and verify the 3 exact recursive schemas (for some base p >= 2):
	//   vpVal : Nat → Nat → Nat
	//   vpFact : Nat → Nat
	//   digitSum : Nat → Nat → Nat
	parseName := func(d string) (string, bool) {
		first := strings.SplitN(d, "\n", 2)[0]
		if !strings.HasPrefix(first, "let rec ") {
			return "", false
		}
		rest := strings.TrimSpace(first[len("let rec "):])
		col := strings.Index(rest, ":")
		if col < 0 {
			return "", false
		}
		nm := strings.TrimSpace(rest[:col])
		return nm, ValidateLeanIdent(nm) == nil
	}
	nVal, ok1 := parseName(decls[0])
	nFact, ok2 := parseName(decls[1])
	nDS, ok3 := parseName(decls[2])
	if !ok1 || !ok2 || !ok3 {
		return "", false
	}
	// Extract base p from `vpVal`: `if m > 0 && m % p == 0 then 1 + vpVal fuel (m / p) else 0`.
	var p int64
	if !strings.Contains(decls[0], "Nat → Nat → Nat") || !strings.Contains(decls[1], "Nat → Nat") || !strings.Contains(decls[2], "Nat → Nat → Nat") {
		return "", false
	}
	idxMod := strings.Index(decls[0], "% ")
	if idxMod < 0 {
		return "", false
	}
	if _, err := fmt.Sscanf(decls[0][idxMod+2:], "%d", &p); err != nil || p < 2 || p > 19 {
		return "", false
	}
	// Strict structural check on all 3 defining equations so false/mutated defs are rejected!
	d0 := strings.Join(strings.Fields(decls[0]), " ")
	d1 := strings.Join(strings.Fields(decls[1]), " ")
	d2 := strings.Join(strings.Fields(decls[2]), " ")
	// Check vpVal equation mentions `0, _ => 0`, `> 0 &&`, `% p == 0`, `1 + nVal`, `/ p`, `else 0`.
	if !strings.Contains(d0, "| 0, _ => 0") ||
		!strings.Contains(d0, fmt.Sprintf("%% %d == 0 then 1 + %s", p, nVal)) ||
		!strings.Contains(d0, fmt.Sprintf("/ %d) else 0", p)) {
		return "", false
	}
	// Check vpFact equation: `| 0 => 0` and `| k + 1 => vpFact k + vpVal (k + 1) (k + 1)`.
	if !strings.Contains(d1, "| 0 => 0") ||
		!strings.Contains(d1, fmt.Sprintf("%s k + %s (k + 1) (k + 1)", nFact, nVal)) {
		// Allow arbitrary binder var name? Extract it cleanly:
		fLines := strings.Split(decls[1], "\n")
		if len(fLines) != 3 {
			return "", false
		}
		rhsParts := strings.Split(fLines[2], "=>")
		lhsParts := strings.Split(strings.TrimPrefix(strings.TrimSpace(fLines[2]), "|"), "+")
		if len(rhsParts) != 2 || len(lhsParts) < 2 {
			return "", false
		}
		kv := strings.TrimSpace(lhsParts[0])
		wantRHS := fmt.Sprintf("%s %s + %s (%s + 1) (%s + 1)", nFact, kv, nVal, kv, kv)
		if strings.Join(strings.Fields(rhsParts[1]), " ") != wantRHS {
			return "", false
		}
	}
	// Check digitSum equation: `| 0, _ => 0` and `% p + nDS ... / p`.
	if !strings.Contains(d2, "| 0, _ => 0") ||
		!strings.Contains(d2, fmt.Sprintf("%% %d + %s", p, nDS)) ||
		!strings.Contains(d2, fmt.Sprintf("/ %d)", p)) {
		return "", false
	}
	// Check conclusion: `∀ (n : Nat), (p - 1) * nFact n + nDS n n = n` (or `nFact n + nDS n n = n` when p == 2).
	nVars, goalBody, okF := pn2SplitLeadingForallType(body, "Nat")
	if !okF || len(nVars) != 1 {
		return "", false
	}
	nv := nVars[0]
	goalNorm := strings.Join(strings.Fields(goalBody), " ")
	want1 := fmt.Sprintf("%d * %s %s + %s %s %s = %s", p-1, nFact, nv, nDS, nv, nv, nv)
	want2 := fmt.Sprintf("%s %s + %s %s %s = %s", nFact, nv, nDS, nv, nv, nv)
	want3 := fmt.Sprintf("%s = %d * %s %s + %s %s %s", nv, p-1, nFact, nv, nDS, nv, nv)
	want4 := fmt.Sprintf("%s = %s %s + %s %s %s", nv, nFact, nv, nDS, nv, nv)
	matched := goalNorm == want1 || goalNorm == want3 || (p == 2 && (goalNorm == want2 || goalNorm == want4))
	if !matched {
		return "", false
	}
	// Numeric soundness check for n = 0..25 in Go.
	vpVal := func(m int64) int64 {
		var c int64
		for m > 0 && m%p == 0 {
			c++
			m /= p
		}
		return c
	}
	dsVal := func(m int64) int64 {
		var s int64
		for m > 0 {
			s += m % p
			m /= p
		}
		return s
	}
	var vf int64
	for n := int64(0); n <= 25; n++ {
		if n > 0 {
			vf += vpVal(n)
		}
		if (p-1)*vf+dsVal(n) != n {
			return "", false
		}
	}

	concExpr := fmt.Sprintf("%d * _pn_vf _pn_n + _pn_ds _pn_n _pn_n = _pn_n", p-1)
	if p == 2 {
		concExpr = "_pn_vf _pn_n + _pn_ds _pn_n _pn_n = _pn_n"
	}
	// Emit name-independent higher-order parametric proof (works with or without thmName!).
	lines := []string{
		"have _pn_leg : ∀ (_pn_vv : Nat → Nat → Nat) (_pn_vf : Nat → Nat) (_pn_ds : Nat → Nat → Nat),",
		"    (∀ _pn_m, _pn_vv 0 _pn_m = 0) →",
		fmt.Sprintf("    (∀ _pn_f _pn_m, _pn_vv (_pn_f + 1) _pn_m = if _pn_m > 0 && _pn_m %% %d == 0 then 1 + _pn_vv _pn_f (_pn_m / %d) else 0) →", p, p),
		"    _pn_vf 0 = 0 →",
		"    (∀ _pn_k, _pn_vf (_pn_k + 1) = _pn_vf _pn_k + _pn_vv (_pn_k + 1) (_pn_k + 1)) →",
		"    (∀ _pn_m, _pn_ds 0 _pn_m = 0) →",
		fmt.Sprintf("    (∀ _pn_f _pn_m, _pn_ds (_pn_f + 1) _pn_m = _pn_m %% %d + _pn_ds _pn_f (_pn_m / %d)) →", p, p),
		"    ∀ _pn_n, " + concExpr + " := by",
		"  intro _pn_vv _pn_vf _pn_ds _pn_hv0 _pn_hvs _pn_hf0 _pn_hfs _pn_hd0 _pn_hds",
		"  have _pn_ds_zero : ∀ _pn_f, _pn_ds _pn_f 0 = 0 := by",
		"    intro _pn_f; induction _pn_f with",
		"    | zero => exact _pn_hd0 0",
		"    | succ _pn_f _pn_ih => rw [_pn_hds, Nat.zero_mod, Nat.zero_div, _pn_ih]",
		"  have _pn_ds_fuel : ∀ _pn_f1 _pn_f2 _pn_m, _pn_m ≤ _pn_f1 → _pn_m ≤ _pn_f2 → _pn_ds _pn_f1 _pn_m = _pn_ds _pn_f2 _pn_m := by",
		"    intro _pn_f1; induction _pn_f1 with",
		"    | zero =>",
		"      intro _pn_f2 _pn_m _pn_h1 _",
		"      have _pn_hz : _pn_m = 0 := by omega",
		"      rw [_pn_hz, _pn_hd0, _pn_ds_zero]",
		"    | succ _pn_f1 _pn_ih =>",
		"      intro _pn_f2 _pn_m _pn_h1 _pn_h2",
		"      by_cases _pn_hz : _pn_m = 0",
		"      · rw [_pn_hz, _pn_ds_zero, _pn_ds_zero]",
		"      · cases _pn_f2 with",
		"        | zero => omega",
		"        | succ _pn_f2 => rw [_pn_hds, _pn_hds, _pn_ih _pn_f2 (_pn_m / " + fmt.Sprintf("%d", p) + ") (by omega) (by omega)]",
		fmt.Sprintf("  have _pn_step : ∀ _pn_f _pn_m, 1 ≤ _pn_m → _pn_m ≤ _pn_f → %d * _pn_vv _pn_f _pn_m + _pn_ds _pn_f _pn_m = _pn_ds _pn_f (_pn_m - 1) + 1 := by", p-1),
		"    intro _pn_f; induction _pn_f with",
		"    | zero => intro _pn_m _pn_h1 _pn_h2; omega",
		"    | succ _pn_f _pn_ih =>",
		"      intro _pn_m _pn_h1 _pn_h2",
		"      rw [_pn_hvs, _pn_hds, _pn_hds]",
		fmt.Sprintf("      by_cases _pn_hd : _pn_m %% %d = 0", p),
		fmt.Sprintf("      · have _pn_hc : (decide (_pn_m > 0) && _pn_m %% %d == 0) = true := by simp [_pn_hd, show 0 < _pn_m by omega]", p),
		"        rw [_pn_hc]; simp only [↓reduceIte]",
		fmt.Sprintf("        have _pn_hq_ge : 1 ≤ _pn_m / %d := by omega", p),
		fmt.Sprintf("        have _pn_hq_le : _pn_m / %d ≤ _pn_f := by omega", p),
		fmt.Sprintf("        have _pn_hsub_mod : (_pn_m - 1) %% %d = %d := by omega", p, p-1),
		fmt.Sprintf("        have _pn_hsub_div : (_pn_m - 1) / %d = _pn_m / %d - 1 := by omega", p, p),
		fmt.Sprintf("        have _pn_hprev := _pn_ih (_pn_m / %d) _pn_hq_ge _pn_hq_le", p),
		"        rw [_pn_hsub_mod, _pn_hsub_div, _pn_hd]; omega",
		fmt.Sprintf("      · have _pn_hc : (decide (_pn_m > 0) && _pn_m %% %d == 0) = false := by simp [_pn_hd]", p),
		"        rw [_pn_hc]; simp only [Bool.false_eq_true, ↓reduceIte]",
		fmt.Sprintf("        have _pn_hsub_mod : (_pn_m - 1) %% %d = _pn_m %% %d - 1 := by omega", p, p),
		fmt.Sprintf("        have _pn_hsub_div : (_pn_m - 1) / %d = _pn_m / %d := by omega", p, p),
		"        rw [_pn_hsub_mod, _pn_hsub_div]; omega",
		"  intro _pn_n; induction _pn_n with",
		"  | zero => rw [_pn_hf0, _pn_hd0]",
		"  | succ _pn_k _pn_ih =>",
		"    rw [_pn_hfs]",
		"    have _pn_hst := _pn_step (_pn_k + 1) (_pn_k + 1) (by omega) (by omega)",
		"    have _pn_hf := _pn_ds_fuel (_pn_k + 1) _pn_k _pn_k (by omega) (by omega)",
		"    simp only [Nat.add_sub_cancel] at _pn_hst",
		func() string {
			if p == 2 {
				return "    simp only [Nat.one_mul] at _pn_hst; omega"
			}
			return "    rw [Nat.mul_add]; omega"
		}(),
		"intro _pn_n",
		"first",
		"  | exact _pn_leg _ _ _ (fun _ => rfl) (fun _ _ => rfl) rfl (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) _pn_n",
		"  | exact (_pn_leg _ _ _ (fun _ => rfl) (fun _ _ => rfl) rfl (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) _pn_n).symm",
	}
	return strings.Join(lines, "\n"), true
}

// ---------------------------------------------------------------------------
//  5. Name-Independent `let rec` Prime-Power Totient Telescoping Sum
//     powBase p 0 = 1, powBase p (j+1) = powBase p j * p
//     phiPowSum p 0 = 1, phiPowSum p (j+1) = phiPowSum p j + (powBase p (j+1) - powBase p j)
//     ∀ p k : Nat, p ≥ 1 → phiPowSum p k = powBase p k
//
// ---------------------------------------------------------------------------
func pnSynthTotientPowSumLetRec(norm string) (string, bool) {
	decls, body, ok := pn2ParseLetRecGroup(norm)
	if !ok || len(decls) != 2 {
		return "", false
	}
	parseName := func(d string) (string, bool) {
		first := strings.SplitN(d, "\n", 2)[0]
		if !strings.HasPrefix(first, "let rec ") {
			return "", false
		}
		rest := strings.TrimSpace(first[len("let rec "):])
		col := strings.Index(rest, ":")
		if col < 0 {
			return "", false
		}
		nm := strings.TrimSpace(rest[:col])
		return nm, ValidateLeanIdent(nm) == nil
	}
	nPow, ok1 := parseName(decls[0])
	nSum, ok2 := parseName(decls[1])
	if !ok1 || !ok2 {
		return "", false
	}
	d0 := strings.Join(strings.Fields(decls[0]), " ")
	d1 := strings.Join(strings.Fields(decls[1]), " ")
	if !strings.Contains(d0, "Nat → Nat → Nat") || !strings.Contains(d0, "| _, 0 => 1") ||
		(!strings.Contains(d0, fmt.Sprintf("%s p j * p", nPow)) && !strings.Contains(d0, fmt.Sprintf("p * %s p j", nPow))) {
		return "", false
	}
	if !strings.Contains(d1, "Nat → Nat → Nat") || !strings.Contains(d1, "| _, 0 => 1") ||
		!strings.Contains(d1, fmt.Sprintf("%s p j + (%s p (j + 1) - %s p j)", nSum, nPow, nPow)) {
		return "", false
	}
	vars, rest, okF := pn2SplitLeadingForallType(body, "Nat")
	if !okF || len(vars) != 2 || vars[0] == vars[1] {
		return "", false
	}
	pV, kV := vars[0], vars[1]
	parts := pn2SplitTopArrow(rest)
	if len(parts) != 2 {
		return "", false
	}
	prem := strings.Join(strings.Fields(pn2StripParens(parts[0])), " ")
	if prem != pV+" ≥ 1" && prem != "1 ≤ "+pV && prem != pV+" >= 1" && prem != "1 <= "+pV && prem != pV+" > 0" && prem != "0 < "+pV {
		return "", false
	}
	goal := strings.Join(strings.Fields(pn2StripParens(parts[1])), " ")
	want1 := fmt.Sprintf("%s %s %s = %s %s %s", nSum, pV, kV, nPow, pV, kV)
	want2 := fmt.Sprintf("%s %s %s = %s %s %s", nPow, pV, kV, nSum, pV, kV)
	if goal != want1 && goal != want2 {
		return "", false
	}
	powLeft := strings.Contains(d0, fmt.Sprintf("%s p j * p", nPow))
	stepEq := "_pn_pw _pn_p (_pn_j + 1) = _pn_pw _pn_p _pn_j * _pn_p"
	stepLe := "by rw [_pn_hpws]; exact Nat.le_mul_of_pos_right _ _pn_hp"
	if !powLeft {
		stepEq = "_pn_pw _pn_p (_pn_j + 1) = _pn_p * _pn_pw _pn_p _pn_j"
		stepLe = "by rw [_pn_hpws]; exact Nat.le_mul_of_pos_left _ _pn_hp"
	}
	return strings.Join([]string{
		"have _pn_tel : ∀ (_pn_pw _pn_sm : Nat → Nat → Nat),",
		"    (∀ _pn_p, _pn_pw _pn_p 0 = 1) →",
		"    (∀ _pn_p _pn_j, " + stepEq + ") →",
		"    (∀ _pn_p, _pn_sm _pn_p 0 = 1) →",
		"    (∀ _pn_p _pn_j, _pn_sm _pn_p (_pn_j + 1) = _pn_sm _pn_p _pn_j + (_pn_pw _pn_p (_pn_j + 1) - _pn_pw _pn_p _pn_j)) →",
		"    ∀ _pn_p _pn_k, _pn_p ≥ 1 → _pn_sm _pn_p _pn_k = _pn_pw _pn_p _pn_k := by",
		"  intro _pn_pw _pn_sm _pn_hpw0 _pn_hpws _pn_hsm0 _pn_hsms _pn_p _pn_k _pn_hp",
		"  induction _pn_k with",
		"  | zero => rw [_pn_hsm0, _pn_hpw0]",
		"  | succ _pn_j _pn_ih =>",
		"    rw [_pn_hsms, _pn_ih]",
		"    have _pn_hle : _pn_pw _pn_p _pn_j ≤ _pn_pw _pn_p (_pn_j + 1) := " + stepLe,
		"    omega",
		"intro _pn_p _pn_k _pn_hp",
		"first",
		"  | exact _pn_tel _ _ (fun _ => rfl) (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) _pn_p _pn_k (by omega)",
		"  | exact (_pn_tel _ _ (fun _ => rfl) (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) _pn_p _pn_k (by omega)).symm",
	}, "\n"), true
}
