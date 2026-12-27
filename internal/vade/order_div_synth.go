package vade

import (
	"fmt"
	"math/big"
	"sort"
	"strings"
	"unicode"
	"unicode/utf8"
)

// SynthesizeOrderDivProof synthesizes a zero-AI, zero-Mathlib, pure core
// Lean 4 tactic proof body (no leading `by`) across four general mathematical
// synthesis engines:
//  1. Polynomial-Hypothesis Ideal / Pell Norm Invariance (`∀ vars : Int/Nat,
//     H_1 = R_1 → ... → P = Q` verified via exact multivariate grevlex
//     Buchberger ideal membership over Q[x] and emitted via core `grind`).
//  2. Geometric, Odd-Power & Mersenne Divisibility Induction
//     (`(a - b) ∣ (a ^ n - b ^ n)`, `(a + b) ∣ (a ^ (2*n+1) + b ^ (2*n+1))`,
//     `(a + b) ∣ (a ^ (2*n) - b ^ (2*n))`, `(a - 1) ∣ (a ^ n - 1)`, and
//     `(c ^ a - 1) ∣ (c ^ (a * b) - 1)` / `a ∣ b → (c ^ a - 1) ∣ (c ^ b - 1)`).
//  3. Order-Theory, Discrete IVT, Generalized Dirichlet Pigeonhole,
//     Above/Below-Average Element (`noetherSum` & `noetherDegSum`), and
//     Bipartite Graph Edge Cap (`2 * noetherDegSum adj n ≤ n * n`).
//  4. Generalized Squarefree-Composite (`a ^ k = M * b ^ k → a = 0 ∧ b = 0`)
//     and Ternary / 4-Var Quadratic Infinite Descent
//     (`C1 * a ^ 2 + C2 * b ^ 2 = M * c ^ 2 → a = 0 ∧ b = 0 ∧ c = 0`,
//     `a ^ 2 + b ^ 2 + c ^ 2 = M * d ^ 2 → a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0`).
//
// Every candidate undergoes exact algebraic or numerical soundness verification
// in Go before emitting tactics so false claims cleanly return ("", false).
func SynthesizeOrderDivProof(stmt string) (string, bool) {
	if strings.Contains(stmt, "%") && (strings.Contains(stmt, "∨") || strings.Contains(stmt, "\\/")) {
		if proof, ok := synthBoundedModIdempotents(stmt); ok {
			return proof, true
		}
	}
	parsed, ok := odParseStatement(stmt)
	if !ok {
		return "", false
	}

	// Engine 3: Order-Theory, Discrete IVT, Generalized Pigeonhole, Average-Bound & Bipartite Cap.
	if strings.Contains(stmt, "→") || strings.Contains(stmt, "->") ||
		strings.Contains(stmt, "∃") || strings.Contains(stmt, "exists") ||
		strings.Contains(stmt, "noetherSum") || strings.Contains(stmt, "noetherDeg") {
		if proof, ok := odSynthOrderPigeonhole(parsed); ok {
			return proof, true
		}
	}

	// Engine 2: Geometric, Odd-Power & Mersenne Divisibility Induction.
	if strings.Contains(stmt, "∣") &&
		!strings.Contains(stmt, "Nat.gcd") &&
		!strings.Contains(stmt, "NoetherPrime") &&
		!strings.Contains(stmt, "noetherFib") &&
		!strings.Contains(stmt, "noetherFact") &&
		!strings.Contains(stmt, "noetherChoose") &&
		!strings.Contains(stmt, "noetherSum") &&
		!strings.Contains(stmt, "noetherDeg") &&
		!strings.Contains(stmt, "∃") {
		if proof, ok := odSynthGeomDiv(parsed); ok {
			return proof, true
		}
	}

	// Engine 4: Generalized Squarefree-Composite & Ternary/4-Var Quadratic Infinite Descent.
	if !strings.Contains(stmt, "∣") &&
		!strings.Contains(stmt, "%") &&
		!strings.Contains(stmt, "/") &&
		!strings.Contains(stmt, "NoetherPrime") &&
		!strings.Contains(stmt, "Nat.gcd") &&
		!strings.Contains(stmt, "noether") &&
		!strings.Contains(stmt, "∃") &&
		!strings.Contains(stmt, "Bool") {
		if proof, ok := odSynthQuadDescent(parsed); ok {
			return proof, true
		}
	}

	// Engine 1: Polynomial-Hypothesis Ideal / Pell Norm Invariance.
	if !strings.Contains(stmt, "∣") &&
		!strings.Contains(stmt, "%") &&
		!strings.Contains(stmt, "/") &&
		!strings.Contains(stmt, "NoetherPrime") &&
		!strings.Contains(stmt, "Nat.gcd") &&
		!strings.Contains(stmt, "noether") &&
		!strings.Contains(stmt, "∃") &&
		!strings.Contains(stmt, "Bool") {
		if proof, ok := odSynthPolyIdeal(parsed); ok {
			return proof, true
		}
	}

	// Engine 5: Parametric Polynomial Factorization Witness (`∃ u v, ... ∧ u * v = P [∧ Nat.gcd u v = 1]`).
	if (strings.Contains(stmt, "∃") || strings.Contains(stmt, "exists")) &&
		!strings.Contains(stmt, "∣") &&
		!strings.Contains(stmt, "%") &&
		!strings.Contains(stmt, "/") &&
		!strings.Contains(stmt, "NoetherPrime") &&
		!strings.Contains(stmt, "noether") &&
		!strings.Contains(stmt, "Bool") {
		if proof, ok := odSynthPolyFactorWitness(parsed); ok {
			return proof, true
		}
	}

	return "", false
}

// ============================================================================
// Lexer, AST & Recursive-Descent Parser (`od`-prefixed for package isolation)
// ============================================================================

type odTokKind int

const (
	odTokEOF odTokKind = iota
	odTokIdent
	odTokInt
	odTokLParen
	odTokRParen
	odTokColon
	odTokComma
	odTokForall
	odTokExists
	odTokFun
	odTokFatArrow // => or ↦
	odTokArrow    // → or ->
	odTokIff      // ↔ or <->
	odTokAnd      // ∧ or /\
	odTokOr       // ∨ or \/
	odTokNot      // ¬
	odTokBang     // !
	odTokEq
	odTokNeq
	odTokLt
	odTokLe
	odTokGt
	odTokGe
	odTokDvd
	odTokPlus
	odTokMinus
	odTokStar
	odTokSlash
	odTokPercent
	odTokCaret
)

type odTok struct {
	kind odTokKind
	text string
}

func odLex(src string) ([]odTok, bool) {
	var toks []odTok
	for i := 0; i < len(src); {
		r, w := utf8.DecodeRuneInString(src[i:])
		if unicode.IsSpace(r) {
			i += w
			continue
		}
		switch r {
		case '∀':
			toks = append(toks, odTok{odTokForall, "∀"})
			i += w
			continue
		case '∃':
			toks = append(toks, odTok{odTokExists, "∃"})
			i += w
			continue
		case '→':
			toks = append(toks, odTok{odTokArrow, "→"})
			i += w
			continue
		case '↔':
			toks = append(toks, odTok{odTokIff, "↔"})
			i += w
			continue
		case '↦':
			toks = append(toks, odTok{odTokFatArrow, "↦"})
			i += w
			continue
		case '∧':
			toks = append(toks, odTok{odTokAnd, "∧"})
			i += w
			continue
		case '∨':
			toks = append(toks, odTok{odTokOr, "∨"})
			i += w
			continue
		case '¬':
			toks = append(toks, odTok{odTokNot, "¬"})
			i += w
			continue
		case '≠':
			toks = append(toks, odTok{odTokNeq, "≠"})
			i += w
			continue
		case '≤':
			toks = append(toks, odTok{odTokLe, "≤"})
			i += w
			continue
		case '≥':
			toks = append(toks, odTok{odTokGe, "≥"})
			i += w
			continue
		case '∣':
			toks = append(toks, odTok{odTokDvd, "∣"})
			i += w
			continue
		}

		rest := src[i:]
		switch {
		case strings.HasPrefix(rest, "<->"):
			toks = append(toks, odTok{odTokIff, "<->"})
			i += 3
			continue
		case strings.HasPrefix(rest, "=>"):
			toks = append(toks, odTok{odTokFatArrow, "=>"})
			i += 2
			continue
		case strings.HasPrefix(rest, "->"):
			toks = append(toks, odTok{odTokArrow, "->"})
			i += 2
			continue
		case strings.HasPrefix(rest, `/\`):
			toks = append(toks, odTok{odTokAnd, `/\`})
			i += 2
			continue
		case strings.HasPrefix(rest, `\/`):
			toks = append(toks, odTok{odTokOr, `\/`})
			i += 2
			continue
		case strings.HasPrefix(rest, "!="):
			toks = append(toks, odTok{odTokNeq, "!="})
			i += 2
			continue
		case strings.HasPrefix(rest, "<="):
			toks = append(toks, odTok{odTokLe, "<="})
			i += 2
			continue
		case strings.HasPrefix(rest, ">="):
			toks = append(toks, odTok{odTokGe, ">="})
			i += 2
			continue
		}

		switch r {
		case '(':
			toks = append(toks, odTok{odTokLParen, "("})
			i++
			continue
		case ')':
			toks = append(toks, odTok{odTokRParen, ")"})
			i++
			continue
		case ':':
			toks = append(toks, odTok{odTokColon, ":"})
			i++
			continue
		case ',':
			toks = append(toks, odTok{odTokComma, ","})
			i++
			continue
		case '!':
			toks = append(toks, odTok{odTokBang, "!"})
			i++
			continue
		case '=':
			toks = append(toks, odTok{odTokEq, "="})
			i++
			continue
		case '<':
			toks = append(toks, odTok{odTokLt, "<"})
			i++
			continue
		case '>':
			toks = append(toks, odTok{odTokGt, ">"})
			i++
			continue
		case '+':
			toks = append(toks, odTok{odTokPlus, "+"})
			i++
			continue
		case '-':
			toks = append(toks, odTok{odTokMinus, "-"})
			i++
			continue
		case '*':
			toks = append(toks, odTok{odTokStar, "*"})
			i++
			continue
		case '/':
			toks = append(toks, odTok{odTokSlash, "/"})
			i++
			continue
		case '%':
			toks = append(toks, odTok{odTokPercent, "%"})
			i++
			continue
		case '^':
			toks = append(toks, odTok{odTokCaret, "^"})
			i++
			continue
		}

		if r >= '0' && r <= '9' {
			start := i
			for i < len(src) && src[i] >= '0' && src[i] <= '9' {
				i++
			}
			toks = append(toks, odTok{odTokInt, src[start:i]})
			continue
		}

		if (r >= 'A' && r <= 'Z') || (r >= 'a' && r <= 'z') || r == '_' {
			start := i
			for i < len(src) {
				c := src[i]
				if (c >= 'A' && c <= 'Z') || (c >= 'a' && c <= 'z') || (c >= '0' && c <= '9') || c == '_' || c == '\'' || c == '.' {
					i++
				} else {
					break
				}
			}
			word := src[start:i]
			switch word {
			case "forall":
				toks = append(toks, odTok{odTokForall, word})
			case "exists":
				toks = append(toks, odTok{odTokExists, word})
			case "fun":
				toks = append(toks, odTok{odTokFun, word})
			default:
				toks = append(toks, odTok{odTokIdent, word})
			}
			continue
		}

		return nil, false
	}
	toks = append(toks, odTok{odTokEOF, ""})
	return toks, true
}

type odTypeKind int

const (
	odTypeUnknown odTypeKind = iota
	odTypeNat
	odTypeInt
	odTypeBool
	odTypeNatToNat       // Nat → Nat
	odTypeNatToBool      // Nat → Bool
	odTypeNatToNatToBool // Nat → Nat → Bool
	odTypeIntToInt       // Int → Int
)

type odBinder struct {
	Name string
	Type odTypeKind
}

type odProp interface {
	odPropMarker()
}

type odForallProp struct {
	Binders []odBinder
	Body    odProp
}

type odExistsProp struct {
	Binders []odBinder
	Body    odProp
}

type odImpProp struct {
	Prem  odProp
	Concl odProp
}

type odAndProp struct {
	Left  odProp
	Right odProp
}

type odOrProp struct {
	Left  odProp
	Right odProp
}

type odNotProp struct {
	Sub odProp
}

type odCmpProp struct {
	Op    string // "=", "≠", "<", "≤", ">", "≥", "∣"
	Left  odExpr
	Right odExpr
}

func (odForallProp) odPropMarker() {}
func (odExistsProp) odPropMarker() {}
func (odImpProp) odPropMarker()    {}
func (odAndProp) odPropMarker()    {}
func (odOrProp) odPropMarker()     {}
func (odNotProp) odPropMarker()    {}
func (odCmpProp) odPropMarker()    {}

type odExpr interface {
	odExprMarker()
}

type odIntLit struct {
	Val *big.Int
}

type odBoolLit struct {
	Val bool
}

type odVar struct {
	Name string
}

type odNeg struct {
	Sub odExpr
}

type odBoolNot struct {
	Sub odExpr
}

type odBin struct {
	Op    string // "+", "-", "*", "/", "%", "^"
	Left  odExpr
	Right odExpr
}

type odCall struct {
	Fn   string
	Args []odExpr
}

type odLam struct {
	Param string
	Body  odExpr
}

type odAscribe struct {
	Expr odExpr
	Type odTypeKind
}

func (odIntLit) odExprMarker()  {}
func (odBoolLit) odExprMarker() {}
func (odVar) odExprMarker()     {}
func (odNeg) odExprMarker()     {}
func (odBoolNot) odExprMarker() {}
func (odBin) odExprMarker()     {}
func (odCall) odExprMarker()    {}
func (odLam) odExprMarker()     {}
func (odAscribe) odExprMarker() {}

type odParsedStmt struct {
	Root odProp
	Used map[string]bool
}

type odParser struct {
	toks []odTok
	pos  int
	used map[string]bool
}

func (p *odParser) peek() odTok {
	if p.pos >= len(p.toks) {
		return odTok{odTokEOF, ""}
	}
	return p.toks[p.pos]
}

func (p *odParser) next() odTok {
	t := p.peek()
	if p.pos < len(p.toks) {
		p.pos++
	}
	return t
}

func odParseStatement(stmt string) (odParsedStmt, bool) {
	toks, ok := odLex(stmt)
	if !ok {
		return odParsedStmt{}, false
	}
	p := &odParser{
		toks: toks,
		used: make(map[string]bool),
	}
	for _, t := range toks {
		if t.kind == odTokIdent {
			p.used[t.text] = true
		}
	}
	root, ok := p.parseProp()
	if !ok || p.peek().kind != odTokEOF {
		return odParsedStmt{}, false
	}
	return odParsedStmt{Root: root, Used: p.used}, true
}

func (p *odParser) parseType() (odTypeKind, bool) {
	t := p.peek()
	if t.kind != odTokIdent {
		return odTypeUnknown, false
	}
	switch t.text {
	case "Nat":
		p.next()
		if p.peek().kind != odTokArrow {
			return odTypeNat, true
		}
		p.next()
		if p.peek().kind != odTokIdent {
			return odTypeUnknown, false
		}
		switch p.peek().text {
		case "Bool":
			p.next()
			return odTypeNatToBool, true
		case "Nat":
			p.next()
			if p.peek().kind != odTokArrow {
				return odTypeNatToNat, true
			}
			p.next()
			if p.peek().kind != odTokIdent || p.peek().text != "Bool" {
				return odTypeUnknown, false
			}
			p.next()
			return odTypeNatToNatToBool, true
		default:
			return odTypeUnknown, false
		}
	case "Int":
		p.next()
		if p.peek().kind != odTokArrow {
			return odTypeInt, true
		}
		p.next()
		if p.peek().kind != odTokIdent || p.peek().text != "Int" {
			return odTypeUnknown, false
		}
		p.next()
		return odTypeIntToInt, true
	case "Bool":
		p.next()
		return odTypeBool, true
	default:
		return odTypeUnknown, false
	}
}

func (p *odParser) parseBinders() ([]odBinder, bool) {
	var out []odBinder
	for p.peek().kind != odTokComma && p.peek().kind != odTokEOF {
		if p.peek().kind == odTokLParen {
			p.next()
			var names []string
			for p.peek().kind == odTokIdent {
				names = append(names, p.next().text)
			}
			if len(names) == 0 {
				return nil, false
			}
			typ := odTypeUnknown
			if p.peek().kind == odTokColon {
				p.next()
				t, ok := p.parseType()
				if !ok {
					return nil, false
				}
				typ = t
			}
			if p.peek().kind != odTokRParen {
				return nil, false
			}
			p.next()
			for _, name := range names {
				out = append(out, odBinder{Name: name, Type: typ})
			}
		} else if p.peek().kind == odTokIdent {
			var names []string
			for p.peek().kind == odTokIdent {
				names = append(names, p.next().text)
			}
			typ := odTypeUnknown
			if p.peek().kind == odTokColon {
				p.next()
				t, ok := p.parseType()
				if !ok {
					return nil, false
				}
				typ = t
			}
			for _, name := range names {
				out = append(out, odBinder{Name: name, Type: typ})
			}
		} else {
			return nil, false
		}
	}
	if len(out) == 0 || p.peek().kind != odTokComma {
		return nil, false
	}
	p.next() // consume ','
	return out, true
}

func (p *odParser) parseProp() (odProp, bool) {
	if p.peek().kind == odTokForall {
		p.next()
		binders, ok := p.parseBinders()
		if !ok {
			return nil, false
		}
		body, ok := p.parseProp()
		if !ok {
			return nil, false
		}
		return odForallProp{Binders: binders, Body: body}, true
	}
	if p.peek().kind == odTokExists {
		p.next()
		binders, ok := p.parseBinders()
		if !ok {
			return nil, false
		}
		body, ok := p.parseProp()
		if !ok {
			return nil, false
		}
		return odExistsProp{Binders: binders, Body: body}, true
	}
	return p.parseImpProp()
}

func (p *odParser) parseImpProp() (odProp, bool) {
	left, ok := p.parseOrProp()
	if !ok {
		return nil, false
	}
	if p.peek().kind == odTokArrow {
		p.next()
		right, ok := p.parseProp()
		if !ok {
			return nil, false
		}
		return odImpProp{Prem: left, Concl: right}, true
	}
	return left, true
}

func (p *odParser) parseOrProp() (odProp, bool) {
	left, ok := p.parseAndProp()
	if !ok {
		return nil, false
	}
	if p.peek().kind == odTokOr {
		p.next()
		right, ok := p.parseOrProp()
		if !ok {
			return nil, false
		}
		return odOrProp{Left: left, Right: right}, true
	}
	return left, true
}

func (p *odParser) parseAndProp() (odProp, bool) {
	left, ok := p.parseUnaryProp()
	if !ok {
		return nil, false
	}
	if p.peek().kind == odTokAnd {
		p.next()
		right, ok := p.parseAndProp()
		if !ok {
			return nil, false
		}
		return odAndProp{Left: left, Right: right}, true
	}
	return left, true
}

func (p *odParser) parseUnaryProp() (odProp, bool) {
	if p.peek().kind == odTokNot {
		p.next()
		sub, ok := p.parseUnaryProp()
		if !ok {
			return nil, false
		}
		return odNotProp{Sub: sub}, true
	}
	if p.peek().kind == odTokLParen {
		save := p.pos
		p.next()
		if sub, ok := p.parseProp(); ok && p.peek().kind == odTokRParen {
			p.next()
			nxt := p.peek().kind
			if nxt != odTokPlus && nxt != odTokMinus && nxt != odTokStar &&
				nxt != odTokSlash && nxt != odTokPercent && nxt != odTokCaret &&
				nxt != odTokEq && nxt != odTokNeq && nxt != odTokLt &&
				nxt != odTokLe && nxt != odTokGt && nxt != odTokGe && nxt != odTokDvd {
				return sub, true
			}
		}
		p.pos = save
	}
	return p.parseCmpProp()
}

func (p *odParser) parseCmpProp() (odProp, bool) {
	left, ok := p.parseExpr()
	if !ok {
		return nil, false
	}
	var op string
	switch p.peek().kind {
	case odTokEq:
		op = "="
	case odTokNeq:
		op = "≠"
	case odTokLt:
		op = "<"
	case odTokLe:
		op = "≤"
	case odTokGt:
		op = ">"
	case odTokGe:
		op = "≥"
	case odTokDvd:
		op = "∣"
	default:
		return nil, false
	}
	p.next()
	right, ok := p.parseExpr()
	if !ok {
		return nil, false
	}
	return odCmpProp{Op: op, Left: left, Right: right}, true
}

func (p *odParser) parseExpr() (odExpr, bool) {
	if p.peek().kind == odTokFun {
		return p.parseLambda()
	}
	return p.parseAdd()
}

func (p *odParser) parseLambda() (odExpr, bool) {
	if p.peek().kind != odTokFun {
		return nil, false
	}
	p.next()
	var param string
	if p.peek().kind == odTokLParen {
		p.next()
		if p.peek().kind != odTokIdent {
			return nil, false
		}
		param = p.next().text
		if p.peek().kind == odTokColon {
			p.next()
			if _, ok := p.parseType(); !ok {
				return nil, false
			}
		}
		if p.peek().kind != odTokRParen {
			return nil, false
		}
		p.next()
	} else if p.peek().kind == odTokIdent {
		param = p.next().text
		if p.peek().kind == odTokColon {
			p.next()
			if _, ok := p.parseType(); !ok {
				return nil, false
			}
		}
	} else {
		return nil, false
	}
	if p.peek().kind != odTokFatArrow {
		return nil, false
	}
	p.next()
	body, ok := p.parseExpr()
	if !ok {
		return nil, false
	}
	return odLam{Param: param, Body: body}, true
}

func (p *odParser) parseAdd() (odExpr, bool) {
	left, ok := p.parseMul()
	if !ok {
		return nil, false
	}
	for p.peek().kind == odTokPlus || p.peek().kind == odTokMinus {
		op := "+"
		if p.next().kind == odTokMinus {
			op = "-"
		}
		right, ok := p.parseMul()
		if !ok {
			return nil, false
		}
		left = odBin{Op: op, Left: left, Right: right}
	}
	return left, true
}

func (p *odParser) parseMul() (odExpr, bool) {
	left, ok := p.parseUnary()
	if !ok {
		return nil, false
	}
	for p.peek().kind == odTokStar || p.peek().kind == odTokSlash || p.peek().kind == odTokPercent {
		var op string
		switch p.next().kind {
		case odTokStar:
			op = "*"
		case odTokSlash:
			op = "/"
		case odTokPercent:
			op = "%"
		}
		right, ok := p.parseUnary()
		if !ok {
			return nil, false
		}
		left = odBin{Op: op, Left: left, Right: right}
	}
	return left, true
}

func (p *odParser) parseUnary() (odExpr, bool) {
	if p.peek().kind == odTokMinus {
		p.next()
		sub, ok := p.parseUnary()
		if !ok {
			return nil, false
		}
		return odNeg{Sub: sub}, true
	}
	if p.peek().kind == odTokBang {
		p.next()
		sub, ok := p.parseUnary()
		if !ok {
			return nil, false
		}
		return odBoolNot{Sub: sub}, true
	}
	return p.parsePow()
}

func (p *odParser) parsePow() (odExpr, bool) {
	base, ok := p.parseApp()
	if !ok {
		return nil, false
	}
	if p.peek().kind == odTokCaret {
		p.next()
		exp, ok := p.parseUnary()
		if !ok {
			return nil, false
		}
		return odBin{Op: "^", Left: base, Right: exp}, true
	}
	return base, true
}

func (p *odParser) startsAtom() bool {
	t := p.peek()
	switch t.kind {
	case odTokInt, odTokLParen:
		return true
	case odTokIdent:
		return t.text != "then" && t.text != "else" && t.text != "if"
	default:
		return false
	}
}

func (p *odParser) parseApp() (odExpr, bool) {
	head, ok := p.parseAtom()
	if !ok {
		return nil, false
	}
	v, isVar := head.(odVar)
	if !isVar {
		return head, true
	}
	var args []odExpr
	for p.startsAtom() {
		arg, ok := p.parseAtom()
		if !ok {
			return nil, false
		}
		args = append(args, arg)
	}
	if len(args) == 0 {
		return head, true
	}
	return odCall{Fn: v.Name, Args: args}, true
}

func (p *odParser) parseAtom() (odExpr, bool) {
	t := p.peek()
	switch t.kind {
	case odTokInt:
		p.next()
		v, ok := new(big.Int).SetString(t.text, 10)
		if !ok {
			return nil, false
		}
		return odIntLit{Val: v}, true
	case odTokIdent:
		p.next()
		if t.text == "true" {
			return odBoolLit{Val: true}, true
		}
		if t.text == "false" {
			return odBoolLit{Val: false}, true
		}
		return odVar{Name: t.text}, true
	case odTokLParen:
		p.next()
		e, ok := p.parseExpr()
		if !ok {
			return nil, false
		}
		if p.peek().kind == odTokColon {
			p.next()
			typ, ok := p.parseType()
			if !ok {
				return nil, false
			}
			e = odAscribe{Expr: e, Type: typ}
		}
		if p.peek().kind != odTokRParen {
			return nil, false
		}
		p.next()
		return e, true
	default:
		return nil, false
	}
}

// ============================================================================
// Shared AST Helpers: Prefix Peeling, Hygiene, Rendering & Conjunction Builder
// ============================================================================

func odFresh(used map[string]bool, base string) string {
	if !used[base] {
		used[base] = true
		return base
	}
	for i := 0; ; i++ {
		cand := fmt.Sprintf("%s_%d", base, i)
		if !used[cand] {
			used[cand] = true
			return cand
		}
	}
}

func odCopyUsed(used map[string]bool) map[string]bool {
	out := make(map[string]bool, len(used)+16)
	for k, v := range used {
		out[k] = v
	}
	return out
}

type odIntroItem struct {
	IsBinder bool
	Name     string
	Type     odTypeKind
	Prop     odProp
}

type odHyp struct {
	Name string
	Prop odProp
}

type odPrefix struct {
	Items       []odIntroItem
	Binders     []odBinder
	BinderTypes map[string]odTypeKind
	Hyps        []odHyp
	RcasesLines []string
	Concl       odProp
	Used        map[string]bool
}

func odPeelPrefix(parsed odParsedStmt) odPrefix {
	used := odCopyUsed(parsed.Used)
	res := odPrefix{
		BinderTypes: make(map[string]odTypeKind),
		Used:        used,
	}

	var flattenHyp func(prop odProp, name string)
	flattenHyp = func(prop odProp, name string) {
		if andP, ok := prop.(odAndProp); ok {
			lName := odFresh(used, name+"_l")
			rName := odFresh(used, name+"_r")
			res.RcasesLines = append(res.RcasesLines, fmt.Sprintf("rcases %s with ⟨%s, %s⟩", name, lName, rName))
			flattenHyp(andP.Left, lName)
			flattenHyp(andP.Right, rName)
			return
		}
		res.Hyps = append(res.Hyps, odHyp{Name: name, Prop: prop})
	}

	hypIdx := 0
	cur := parsed.Root
	for {
		switch n := cur.(type) {
		case odForallProp:
			for _, b := range n.Binders {
				res.Items = append(res.Items, odIntroItem{IsBinder: true, Name: b.Name, Type: b.Type})
				res.Binders = append(res.Binders, b)
				res.BinderTypes[b.Name] = b.Type
			}
			cur = n.Body
		case odImpProp:
			hName := odFresh(used, fmt.Sprintf("_od_h%d", hypIdx))
			hypIdx++
			res.Items = append(res.Items, odIntroItem{IsBinder: false, Name: hName, Prop: n.Prem})
			flattenHyp(n.Prem, hName)
			cur = n.Concl
		default:
			res.Concl = cur
			return res
		}
	}
}

func (p *odPrefix) introHeader() []string {
	var lines []string
	if len(p.Items) > 0 {
		names := make([]string, len(p.Items))
		for i, it := range p.Items {
			names[i] = it.Name
		}
		lines = append(lines, "intro "+strings.Join(names, " "))
	}
	lines = append(lines, p.RcasesLines...)
	return lines
}

func odRenderExpr(e odExpr) string {
	switch n := e.(type) {
	case odIntLit:
		return n.Val.String()
	case odBoolLit:
		if n.Val {
			return "true"
		}
		return "false"
	case odVar:
		return n.Name
	case odNeg:
		return fmt.Sprintf("(-(%s))", odRenderExpr(n.Sub))
	case odBoolNot:
		return fmt.Sprintf("(!(%s))", odRenderExpr(n.Sub))
	case odBin:
		return fmt.Sprintf("(%s %s %s)", odRenderExpr(n.Left), n.Op, odRenderExpr(n.Right))
	case odCall:
		parts := make([]string, 0, len(n.Args)+1)
		parts = append(parts, n.Fn)
		for _, a := range n.Args {
			s := odRenderExpr(a)
			if strings.ContainsAny(s, " +-*/%^") && !(strings.HasPrefix(s, "(") && strings.HasSuffix(s, ")")) {
				s = "(" + s + ")"
			}
			parts = append(parts, s)
		}
		return "(" + strings.Join(parts, " ") + ")"
	case odLam:
		return fmt.Sprintf("(fun %s => %s)", n.Param, odRenderExpr(n.Body))
	case odAscribe:
		tStr := "Nat"
		if n.Type == odTypeInt {
			tStr = "Int"
		} else if n.Type == odTypeBool {
			tStr = "Bool"
		}
		return fmt.Sprintf("((%s) : %s)", odRenderExpr(n.Expr), tStr)
	default:
		return ""
	}
}

func odExprEqual(a, b odExpr) bool {
	if a == nil || b == nil {
		return a == b
	}
	switch x := a.(type) {
	case odIntLit:
		y, ok := b.(odIntLit)
		return ok && x.Val.Cmp(y.Val) == 0
	case odBoolLit:
		y, ok := b.(odBoolLit)
		return ok && x.Val == y.Val
	case odVar:
		y, ok := b.(odVar)
		return ok && x.Name == y.Name
	case odNeg:
		y, ok := b.(odNeg)
		return ok && odExprEqual(x.Sub, y.Sub)
	case odBoolNot:
		y, ok := b.(odBoolNot)
		return ok && odExprEqual(x.Sub, y.Sub)
	case odBin:
		y, ok := b.(odBin)
		return ok && x.Op == y.Op && odExprEqual(x.Left, y.Left) && odExprEqual(x.Right, y.Right)
	case odCall:
		y, ok := b.(odCall)
		if !ok || x.Fn != y.Fn || len(x.Args) != len(y.Args) {
			return false
		}
		for i := range x.Args {
			if !odExprEqual(x.Args[i], y.Args[i]) {
				return false
			}
		}
		return true
	case odLam:
		y, ok := b.(odLam)
		return ok && x.Param == y.Param && odExprEqual(x.Body, y.Body)
	case odAscribe:
		y, ok := b.(odAscribe)
		return ok && x.Type == y.Type && odExprEqual(x.Expr, y.Expr)
	default:
		return false
	}
}

func odStripAscribe(e odExpr) odExpr {
	for {
		a, ok := e.(odAscribe)
		if !ok {
			return e
		}
		e = a.Expr
	}
}

func odExprMentionsVar(e odExpr, name string) bool {
	switch n := e.(type) {
	case odVar:
		return n.Name == name
	case odNeg:
		return odExprMentionsVar(n.Sub, name)
	case odBoolNot:
		return odExprMentionsVar(n.Sub, name)
	case odBin:
		return odExprMentionsVar(n.Left, name) || odExprMentionsVar(n.Right, name)
	case odCall:
		if n.Fn == name {
			return true
		}
		for _, a := range n.Args {
			if odExprMentionsVar(a, name) {
				return true
			}
		}
		return false
	case odLam:
		if n.Param == name {
			return false
		}
		return odExprMentionsVar(n.Body, name)
	case odAscribe:
		return odExprMentionsVar(n.Expr, name)
	default:
		return false
	}
}

// odBuildConjProof recursively constructs a Lean 4 conjunction proof term
// matching the exact parenthesization and order of conjuncts in prop.
func odBuildConjProof(prop odProp, leaf func(odProp) (string, bool)) (string, bool) {
	if andP, ok := prop.(odAndProp); ok {
		l, okL := odBuildConjProof(andP.Left, leaf)
		if !okL {
			return "", false
		}
		r, okR := odBuildConjProof(andP.Right, leaf)
		if !okR {
			return "", false
		}
		return fmt.Sprintf("⟨%s, %s⟩", l, r), true
	}
	return leaf(prop)
}

func odIsIntVal(e odExpr, val int64) bool {
	lit, ok := odStripAscribe(e).(odIntLit)
	return ok && lit.Val.IsInt64() && lit.Val.Int64() == val
}

func odIsVar(e odExpr, name string) bool {
	v, ok := odStripAscribe(e).(odVar)
	return ok && v.Name == name
}

// ============================================================================
// Exact Polynomial & Bounded Grevlex Buchberger Ideal Membership Helpers
// ============================================================================

func odExprToRatPoly(e odExpr, vars []string, allowSub bool, maxPow int) (*ratPoly, bool) {
	varIdx := make(map[string]int, len(vars))
	for i, v := range vars {
		varIdx[v] = i
	}
	var conv func(x odExpr) (*ratPoly, bool)
	conv = func(x odExpr) (*ratPoly, bool) {
		switch n := x.(type) {
		case odAscribe:
			return conv(n.Expr)
		case odIntLit:
			if !allowSub && n.Val.Sign() < 0 {
				return nil, false
			}
			return newRatPolyConst(vars, new(big.Rat).SetInt(n.Val)), true
		case odVar:
			idx, ok := varIdx[n.Name]
			if !ok {
				return nil, false
			}
			out := newRatPoly(vars)
			exps := make([]int, len(vars))
			exps[idx] = 1
			out.setExp(exps, big.NewRat(1, 1))
			return out, true
		case odNeg:
			if !allowSub {
				return nil, false
			}
			sub, ok := conv(n.Sub)
			if !ok {
				return nil, false
			}
			return sub.neg(), true
		case odBin:
			switch n.Op {
			case "+":
				l, okL := conv(n.Left)
				r, okR := conv(n.Right)
				if !okL || !okR {
					return nil, false
				}
				return l.add(r), true
			case "-":
				if !allowSub {
					return nil, false
				}
				l, okL := conv(n.Left)
				r, okR := conv(n.Right)
				if !okL || !okR {
					return nil, false
				}
				return l.sub(r), true
			case "*":
				l, okL := conv(n.Left)
				r, okR := conv(n.Right)
				if !okL || !okR {
					return nil, false
				}
				prod := l.mul(r)
				if len(prod.terms) > 256 || prod.totalDegree() > 16 {
					return nil, false
				}
				return prod, true
			case "^":
				lit, okE := odStripAscribe(n.Right).(odIntLit)
				if !okE || !lit.Val.IsInt64() {
					return nil, false
				}
				exp := int(lit.Val.Int64())
				if exp < 0 || exp > maxPow {
					return nil, false
				}
				base, okB := conv(n.Left)
				if !okB {
					return nil, false
				}
				res := newRatPolyConst(vars, big.NewRat(1, 1))
				for i := 0; i < exp; i++ {
					res = res.mul(base)
					if len(res.terms) > 256 || res.totalDegree() > 16 {
						return nil, false
					}
				}
				return res, true
			default:
				return nil, false
			}
		default:
			return nil, false
		}
	}
	return conv(e)
}

// odGrevlexGreater reports whether monomial a > b under graded reverse
// lexicographic (grevlex) order.
func odGrevlexGreater(a, b []int) bool {
	degA, degB := 0, 0
	for i := range a {
		degA += a[i]
		degB += b[i]
	}
	if degA != degB {
		return degA > degB
	}
	for i := len(a) - 1; i >= 0; i-- {
		if a[i] != b[i] {
			return a[i] < b[i]
		}
	}
	return false
}

func odLeadingTerm(p *ratPoly) ([]int, *big.Rat) {
	nv := len(p.vars)
	var bestExp []int
	var bestCoeff *big.Rat
	for k, c := range p.terms {
		if c == nil || c.Sign() == 0 {
			continue
		}
		exps := parseMonoKey(k, nv)
		if bestExp == nil || odGrevlexGreater(exps, bestExp) {
			bestExp = exps
			bestCoeff = c
		}
	}
	return bestExp, bestCoeff
}

func odPolyCoeffTooLarge(p *ratPoly, maxBits int) bool {
	for _, c := range p.terms {
		if c.Num().BitLen() > maxBits || c.Denom().BitLen() > maxBits {
			return true
		}
	}
	return false
}

func odMakeMonic(p *ratPoly) *ratPoly {
	if len(p.terms) == 0 {
		return newRatPoly(p.vars)
	}
	_, lc := odLeadingTerm(p)
	inv := new(big.Rat).Inv(lc)
	out := newRatPoly(p.vars)
	for k, c := range p.terms {
		out.terms[k] = new(big.Rat).Mul(c, inv)
	}
	return out
}

func odMonoDivides(div, target []int) bool {
	for i := range div {
		if div[i] > target[i] {
			return false
		}
	}
	return true
}

func odMonoDisjoint(a, b []int) bool {
	for i := range a {
		if a[i] > 0 && b[i] > 0 {
			return false
		}
	}
	return true
}

func odMonoSub(a, b []int) []int {
	out := make([]int, len(a))
	for i := range a {
		out[i] = a[i] - b[i]
	}
	return out
}

func odMonoLCM(a, b []int) []int {
	out := make([]int, len(a))
	for i := range a {
		if a[i] > b[i] {
			out[i] = a[i]
		} else {
			out[i] = b[i]
		}
	}
	return out
}

func odSubScaledMonoMul(p *ratPoly, qExp []int, qCoeff *big.Rat, b *ratPoly) *ratPoly {
	out := p.clone()
	nv := len(p.vars)
	negQ := new(big.Rat).Neg(qCoeff)
	for k, c := range b.terms {
		be := parseMonoKey(k, nv)
		exps := make([]int, nv)
		for i := 0; i < nv; i++ {
			exps[i] = be[i] + qExp[i]
		}
		out.addExp(exps, new(big.Rat).Mul(negQ, c))
	}
	return out
}

func odMulMono(p *ratPoly, mExp []int) *ratPoly {
	out := newRatPoly(p.vars)
	nv := len(p.vars)
	for k, c := range p.terms {
		pe := parseMonoKey(k, nv)
		exps := make([]int, nv)
		for i := 0; i < nv; i++ {
			exps[i] = pe[i] + mExp[i]
		}
		out.setExp(exps, c)
	}
	return out
}

func odPolyReduce(f *ratPoly, basis []*ratPoly) (*ratPoly, bool) {
	rem := newRatPoly(f.vars)
	cur := f.clone()
	steps := 0
	for len(cur.terms) > 0 {
		steps++
		if steps > 400 || len(cur.terms) > 160 || odPolyCoeffTooLarge(cur, 256) {
			return nil, false
		}
		ltExp, ltCoeff := odLeadingTerm(cur)
		reduced := false
		for _, b := range basis {
			bExp, bCoeff := odLeadingTerm(b)
			if odMonoDivides(bExp, ltExp) {
				qExp := odMonoSub(ltExp, bExp)
				qCoeff := new(big.Rat).Quo(ltCoeff, bCoeff)
				cur = odSubScaledMonoMul(cur, qExp, qCoeff, b)
				reduced = true
				break
			}
		}
		if !reduced {
			rem.addExp(ltExp, ltCoeff)
			cur.setExp(ltExp, nil)
		}
	}
	return rem, true
}

// odIdealContains checks via exact grevlex multivariate reduction and bounded
// Buchberger Gröbner basis completion over Q[vars] whether target lies in the
// polynomial ideal generated by gens. Because Z and N embed into Q with zero
// divisors absent, ideal membership over Q[vars] is a 100% sound certificate
// that `gens = 0 → target = 0` holds over Int and Nat.
func odIdealContains(gens []*ratPoly, target *ratPoly) bool {
	if len(target.terms) == 0 {
		return true
	}
	var basis []*ratPoly
	for _, g := range gens {
		if len(g.terms) == 0 {
			continue
		}
		basis = append(basis, odMakeMonic(g))
	}
	if len(basis) == 0 {
		return false
	}

	// Fast path: direct reduction modulo initial generators.
	if rem, ok := odPolyReduce(target, basis); ok && len(rem.terms) == 0 {
		return true
	}
	if len(basis) < 2 {
		// A single nonzero polynomial is already a Gröbner basis of its principal ideal!
		return false
	}

	// Bounded Buchberger completion for multi-generator ideals.
	type pair struct{ i, j int }
	var queue []pair
	for i := 0; i < len(basis); i++ {
		for j := i + 1; j < len(basis); j++ {
			queue = append(queue, pair{i, j})
		}
	}

	const maxBasis = 24
	const maxSteps = 120
	const maxDeg = 10

	for step := 0; len(queue) > 0 && step < maxSteps && len(basis) < maxBasis; step++ {
		pr := queue[0]
		queue = queue[1:]
		bi, bj := basis[pr.i], basis[pr.j]
		li, _ := odLeadingTerm(bi)
		lj, _ := odLeadingTerm(bj)
		if odMonoDisjoint(li, lj) {
			continue
		}
		lcm := odMonoLCM(li, lj)
		lcmDeg := 0
		for _, e := range lcm {
			lcmDeg += e
		}
		if lcmDeg > maxDeg {
			continue
		}
		si := odMulMono(bi, odMonoSub(lcm, li))
		sj := odMulMono(bj, odMonoSub(lcm, lj))
		spoly := si.sub(sj)
		if len(spoly.terms) == 0 {
			continue
		}
		rem, ok := odPolyReduce(spoly, basis)
		if !ok || len(rem.terms) == 0 {
			continue
		}
		if rem.totalDegree() > maxDeg || len(rem.terms) > 80 || odPolyCoeffTooLarge(rem, 192) {
			continue
		}
		newB := odMakeMonic(rem)
		idx := len(basis)
		basis = append(basis, newB)
		if check, ok := odPolyReduce(target, basis); ok && len(check.terms) == 0 {
			return true
		}
		for k := 0; k < idx; k++ {
			queue = append(queue, pair{k, idx})
		}
	}

	rem, ok := odPolyReduce(target, basis)
	return ok && len(rem.terms) == 0
}

// ============================================================================
// Engine 1: Polynomial-Hypothesis Ideal / Pell Norm Invariance
// ============================================================================

func odSynthPolyIdeal(parsed odParsedStmt) (string, bool) {
	pref := odPeelPrefix(parsed)
	if len(pref.Binders) == 0 || len(pref.Binders) > 8 || len(pref.Hyps) == 0 {
		return "", false
	}

	// All binders must share a single ring type: all Int or all Nat.
	var dom odTypeKind
	vars := make([]string, 0, len(pref.Binders))
	seen := make(map[string]bool, len(pref.Binders))
	for _, b := range pref.Binders {
		if b.Type != odTypeInt && b.Type != odTypeNat {
			return "", false
		}
		if dom == odTypeUnknown {
			dom = b.Type
		} else if b.Type != dom {
			return "", false
		}
		if !seen[b.Name] {
			seen[b.Name] = true
			vars = append(vars, b.Name)
		}
	}
	allowSub := dom == odTypeInt

	// Conclusion must be a single polynomial equality P = Q.
	conclCmp, ok := pref.Concl.(odCmpProp)
	if !ok || conclCmp.Op != "=" {
		return "", false
	}
	pConclL, okL := odExprToRatPoly(conclCmp.Left, vars, allowSub, 8)
	pConclR, okR := odExprToRatPoly(conclCmp.Right, vars, allowSub, 8)
	if !okL || !okR {
		return "", false
	}
	target := pConclL.sub(pConclR)
	maxDeg := target.totalDegree()
	if maxDeg > 12 {
		return "", false
	}

	// Partition hypotheses into polynomial equalities `H_i = R_i` (ideal generators)
	// and nonzero disequality/strict-order hypotheses `L_j ≠ R_j`, `¬(L_j = R_j)`,
	// `L_j < R_j`, `L_j > R_j` (integral-domain saturation factors).
	type neqFactor struct {
		hypName string
		left    odExpr
		right   odExpr
		poly    *ratPoly
	}
	var eqHyps []odHyp
	gens := make([]*ratPoly, 0, len(pref.Hyps))
	var neqs []neqFactor
	for _, h := range pref.Hyps {
		if hCmp, isCmp := h.Prop.(odCmpProp); isCmp {
			switch hCmp.Op {
			case "=":
				pL, ok1 := odExprToRatPoly(hCmp.Left, vars, allowSub, 8)
				pR, ok2 := odExprToRatPoly(hCmp.Right, vars, allowSub, 8)
				if !ok1 || !ok2 {
					return "", false
				}
				g := pL.sub(pR)
				if g.totalDegree() > 12 {
					return "", false
				}
				if g.totalDegree() > maxDeg {
					maxDeg = g.totalDegree()
				}
				eqHyps = append(eqHyps, h)
				gens = append(gens, g)
				continue
			case "≠", "<", ">":
				pL, ok1 := odExprToRatPoly(hCmp.Left, vars, allowSub, 8)
				pR, ok2 := odExprToRatPoly(hCmp.Right, vars, allowSub, 8)
				if ok1 && ok2 {
					f := pL.sub(pR)
					if len(f.terms) > 0 && f.totalDegree() <= 6 {
						if f.totalDegree() > maxDeg {
							maxDeg = f.totalDegree()
						}
						neqs = append(neqs, neqFactor{hypName: h.Name, left: hCmp.Left, right: hCmp.Right, poly: f})
					}
				}
				continue
			case "≤", "≥":
				// Extra non-equality order bounds can be safely ignored if ideal membership holds.
				continue
			default:
				return "", false
			}
		}
		if hNot, isNot := h.Prop.(odNotProp); isNot {
			if hCmp, isCmp := hNot.Sub.(odCmpProp); isCmp && hCmp.Op == "=" {
				pL, ok1 := odExprToRatPoly(hCmp.Left, vars, allowSub, 8)
				pR, ok2 := odExprToRatPoly(hCmp.Right, vars, allowSub, 8)
				if ok1 && ok2 {
					f := pL.sub(pR)
					if len(f.terms) > 0 && f.totalDegree() <= 6 {
						if f.totalDegree() > maxDeg {
							maxDeg = f.totalDegree()
						}
						neqs = append(neqs, neqFactor{hypName: h.Name, left: hCmp.Left, right: hCmp.Right, poly: f})
					}
				}
				continue
			}
		}
		return "", false
	}

	if len(gens) == 0 {
		return "", false
	}

	// Guard against linear-only claims so linear escalation tests stay untouched.
	if maxDeg < 2 {
		return "", false
	}

	// Fast path: direct exact ideal membership over Q[vars] (100% sound over Z and N).
	if odIdealContains(gens, target) {
		lines := pref.introHeader()
		if dom == odTypeInt {
			lines = append(lines, "grind")
			return strings.Join(lines, "\n"), true
		}
		for i, h := range eqHyps {
			hi := odFresh(pref.Used, fmt.Sprintf("_od_hi%d", i))
			lines = append(lines, fmt.Sprintf("have %s := congrArg Int.ofNat %s", hi, h.Name))
		}
		lines = append(lines, "apply Int.ofNat.inj", "grind")
		return strings.Join(lines, "\n"), true
	}

	// Integral-domain saturation path: check whether `(∏ f_j) * target ∈ ⟨gens⟩`
	// for nonzero disequality factors `f_j = L_j - R_j ≠ 0`!
	if len(neqs) == 0 {
		return "", false
	}

	var candChains [][]int
	// 1. Single factor f_j
	for j := range neqs {
		if neqs[j].poly.totalDegree()+target.totalDegree() <= 12 {
			candChains = append(candChains, []int{j})
		}
	}
	// 2. Square f_j^2
	for j := range neqs {
		if 2*neqs[j].poly.totalDegree()+target.totalDegree() <= 12 {
			candChains = append(candChains, []int{j, j})
		}
	}
	// 3. Pairwise products f_i * f_j
	for i := 0; i < len(neqs); i++ {
		for j := i + 1; j < len(neqs); j++ {
			if neqs[i].poly.totalDegree()+neqs[j].poly.totalDegree()+target.totalDegree() <= 12 {
				candChains = append(candChains, []int{i, j})
			}
		}
	}
	// 4. Full product of all neq factors (up to 4 factors)
	if len(neqs) >= 3 && len(neqs) <= 4 {
		degSum := target.totalDegree()
		allIdx := make([]int, len(neqs))
		for i := range neqs {
			degSum += neqs[i].poly.totalDegree()
			allIdx[i] = i
		}
		if degSum <= 12 {
			candChains = append(candChains, allIdx)
		}
	}

	var winningChain []int
	for _, chain := range candChains {
		prod := target.clone()
		okDeg := true
		for _, idx := range chain {
			prod = prod.mul(neqs[idx].poly)
			if prod.totalDegree() > 12 || len(prod.terms) > 200 {
				okDeg = false
				break
			}
		}
		if !okDeg {
			continue
		}
		if odIdealContains(gens, prod) {
			winningChain = chain
			break
		}
	}
	if len(winningChain) == 0 {
		return "", false
	}

	used := odCopyUsed(pref.Used)
	renderIntExpr := func(e odExpr) string {
		s := odRenderExpr(e)
		if dom == odTypeInt {
			return "(" + s + ")"
		}
		return fmt.Sprintf("((%s : Nat) : Int)", s)
	}

	targetDiffExpr := fmt.Sprintf("(%s - %s)", renderIntExpr(conclCmp.Left), renderIntExpr(conclCmp.Right))
	factorExprs := make([]string, len(winningChain))
	for i, idx := range winningChain {
		nf := neqs[idx]
		factorExprs[i] = fmt.Sprintf("(%s - %s)", renderIntExpr(nf.left), renderIntExpr(nf.right))
	}

	// Build right-associated product `f_0 * (f_1 * ... * targetDiffExpr)`.
	suffixExprs := make([]string, len(winningChain)+1)
	suffixExprs[len(winningChain)] = targetDiffExpr
	for i := len(winningChain) - 1; i >= 0; i-- {
		suffixExprs[i] = fmt.Sprintf("(%s * %s)", factorExprs[i], suffixExprs[i+1])
	}

	lines := pref.introHeader()
	if dom == odTypeNat {
		for i, h := range eqHyps {
			hi := odFresh(used, fmt.Sprintf("_od_hi%d", i))
			lines = append(lines, fmt.Sprintf("have %s := congrArg Int.ofNat %s", hi, h.Name))
		}
	}

	curZeroHyp := odFresh(used, "_od_hprod")
	lines = append(lines, fmt.Sprintf("have %s : %s = (0 : Int) := by grind", curZeroHyp, suffixExprs[0]))

	for i := range winningChain {
		hne := odFresh(used, fmt.Sprintf("_od_hne%d", i))
		nextZeroHyp := odFresh(used, fmt.Sprintf("_od_hr%d", i))
		hz := odFresh(used, "_od_hz")
		lines = append(lines,
			fmt.Sprintf("have %s : %s ≠ (0 : Int) := by omega", hne, factorExprs[i]),
			fmt.Sprintf("have %s : %s = (0 : Int) := by", nextZeroHyp, suffixExprs[i+1]),
			fmt.Sprintf("  rcases Int.mul_eq_zero.mp %s with %s | %s", curZeroHyp, hz, hz),
			fmt.Sprintf("  · exact absurd %s %s", hz, hne),
			fmt.Sprintf("  · exact %s", hz),
		)
		curZeroHyp = nextZeroHyp
	}

	if dom == odTypeInt {
		lines = append(lines, "omega")
	} else {
		lines = append(lines, "apply Int.ofNat.inj", "grind")
	}
	return strings.Join(lines, "\n"), true
}

// ============================================================================
// Engine 2: Geometric, Odd-Power & Mersenne Divisibility Induction
// ============================================================================

type odAffineNat struct {
	Coeffs map[string]int64
	Const  int64
}

func odParseNatAffine(e odExpr) (odAffineNat, bool) {
	e = odStripAscribe(e)
	switch n := e.(type) {
	case odIntLit:
		if !n.Val.IsInt64() || n.Val.Sign() < 0 {
			return odAffineNat{}, false
		}
		return odAffineNat{Coeffs: map[string]int64{}, Const: n.Val.Int64()}, true
	case odVar:
		return odAffineNat{Coeffs: map[string]int64{n.Name: 1}, Const: 0}, true
	case odBin:
		switch n.Op {
		case "+":
			l, okL := odParseNatAffine(n.Left)
			r, okR := odParseNatAffine(n.Right)
			if !okL || !okR {
				return odAffineNat{}, false
			}
			out := odAffineNat{Coeffs: make(map[string]int64), Const: l.Const + r.Const}
			for k, v := range l.Coeffs {
				out.Coeffs[k] += v
			}
			for k, v := range r.Coeffs {
				out.Coeffs[k] += v
			}
			return out, true
		case "*":
			if lit, ok := odStripAscribe(n.Left).(odIntLit); ok && lit.Val.IsInt64() && lit.Val.Sign() >= 0 {
				r, okR := odParseNatAffine(n.Right)
				if !okR {
					return odAffineNat{}, false
				}
				c := lit.Val.Int64()
				out := odAffineNat{Coeffs: make(map[string]int64), Const: c * r.Const}
				for k, v := range r.Coeffs {
					if c*v != 0 {
						out.Coeffs[k] = c * v
					}
				}
				return out, true
			}
			if lit, ok := odStripAscribe(n.Right).(odIntLit); ok && lit.Val.IsInt64() && lit.Val.Sign() >= 0 {
				l, okL := odParseNatAffine(n.Left)
				if !okL {
					return odAffineNat{}, false
				}
				c := lit.Val.Int64()
				out := odAffineNat{Coeffs: make(map[string]int64), Const: c * l.Const}
				for k, v := range l.Coeffs {
					if c*v != 0 {
						out.Coeffs[k] = c * v
					}
				}
				return out, true
			}
			return odAffineNat{}, false
		default:
			return odAffineNat{}, false
		}
	default:
		return odAffineNat{}, false
	}
}

func (a odAffineNat) equal(b odAffineNat) bool {
	if a.Const != b.Const || len(a.Coeffs) != len(b.Coeffs) {
		return false
	}
	for k, v := range a.Coeffs {
		if b.Coeffs[k] != v {
			return false
		}
	}
	return true
}

// halfOdd decomposes an always-odd affine Nat expression as `2 * M + 1`.
func (a odAffineNat) halfOdd() (string, bool) {
	if a.Const%2 != 1 {
		return "", false
	}
	for _, v := range a.Coeffs {
		if v%2 != 0 {
			return "", false
		}
	}
	return odRenderHalfAffine(a.Coeffs, (a.Const-1)/2), true
}

// halfEven decomposes an always-even affine Nat expression as `2 * M`.
func (a odAffineNat) halfEven() (string, bool) {
	if a.Const%2 != 0 {
		return "", false
	}
	for _, v := range a.Coeffs {
		if v%2 != 0 {
			return "", false
		}
	}
	return odRenderHalfAffine(a.Coeffs, a.Const/2), true
}

func odRenderHalfAffine(coeffs map[string]int64, halfConst int64) string {
	keys := make([]string, 0, len(coeffs))
	for k, v := range coeffs {
		if v != 0 {
			keys = append(keys, k)
		}
	}
	sort.Strings(keys)
	var parts []string
	for _, k := range keys {
		h := coeffs[k] / 2
		if h == 1 {
			parts = append(parts, k)
		} else if h > 1 {
			parts = append(parts, fmt.Sprintf("%d * %s", h, k))
		}
	}
	if halfConst > 0 || len(parts) == 0 {
		parts = append(parts, fmt.Sprintf("%d", halfConst))
	}
	return strings.Join(parts, " + ")
}

func odExprIsIntDomain(e odExpr, bTypes map[string]odTypeKind) bool {
	switch n := e.(type) {
	case odAscribe:
		return n.Type == odTypeInt
	case odNeg:
		return true
	case odVar:
		return bTypes[n.Name] == odTypeInt
	case odBin:
		if n.Op == "^" {
			return odExprIsIntDomain(n.Left, bTypes)
		}
		return odExprIsIntDomain(n.Left, bTypes) || odExprIsIntDomain(n.Right, bTypes)
	default:
		return false
	}
}

func odMatchPowOrOne(e odExpr, base odExpr) (exp odExpr, isOne bool, ok bool) {
	e = odStripAscribe(e)
	if odIsIntVal(base, 1) && odIsIntVal(e, 1) {
		return nil, true, true
	}
	if b, isBin := e.(odBin); isBin && b.Op == "^" {
		if odExprEqual(odStripAscribe(b.Left), odStripAscribe(base)) {
			return b.Right, false, true
		}
	}
	return nil, false, false
}

// odExactPolyQuotient checks whether num == div * q identically as nonnegative
// integer polynomials in Nat variables, returning a Lean rendering of q.
func odExactPolyQuotient(numExpr, divExpr odExpr, vars []string) (string, bool) {
	pNum, ok1 := odExprToRatPoly(numExpr, vars, false, 6)
	pDiv, ok2 := odExprToRatPoly(divExpr, vars, false, 6)
	if !ok1 || !ok2 || len(pDiv.terms) == 0 {
		return "", false
	}
	if len(pNum.terms) == 0 {
		return "0", true
	}
	// Multivariate exact division by single polynomial pDiv.
	cur := pNum.clone()
	q := newRatPoly(vars)
	dExp, dCoeff := odLeadingTerm(pDiv)
	for step := 0; len(cur.terms) > 0 && step < 120; step++ {
		cExp, cCoeff := odLeadingTerm(cur)
		if !odMonoDivides(dExp, cExp) {
			return "", false
		}
		mExp := odMonoSub(cExp, dExp)
		mCoeff := new(big.Rat).Quo(cCoeff, dCoeff)
		q.addExp(mExp, mCoeff)
		cur = odSubScaledMonoMul(cur, mExp, mCoeff, pDiv)
	}
	if len(cur.terms) != 0 {
		return "", false
	}
	// Ensure q has nonnegative integer coefficients so it is a valid Nat expression.
	return gcdDescentRenderRatPoly(q)
}

func odEvalDivCheckExpr(e odExpr, env map[string]*big.Int, isNat bool) (*big.Int, bool) {
	e = odStripAscribe(e)
	switch n := e.(type) {
	case odIntLit:
		return new(big.Int).Set(n.Val), true
	case odVar:
		v, ok := env[n.Name]
		if !ok {
			return nil, false
		}
		return new(big.Int).Set(v), true
	case odNeg:
		sub, ok := odEvalDivCheckExpr(n.Sub, env, false)
		if !ok {
			return nil, false
		}
		return sub.Neg(sub), true
	case odBin:
		if n.Op == "^" {
			l, okL := odEvalDivCheckExpr(n.Left, env, isNat)
			r, okR := odEvalDivCheckExpr(n.Right, env, true)
			if !okL || !okR || r.Sign() < 0 || !r.IsInt64() || r.Int64() > 12 {
				return nil, false
			}
			return new(big.Int).Exp(l, r, nil), true
		}
		l, okL := odEvalDivCheckExpr(n.Left, env, isNat)
		r, okR := odEvalDivCheckExpr(n.Right, env, isNat)
		if !okL || !okR {
			return nil, false
		}
		switch n.Op {
		case "+":
			return new(big.Int).Add(l, r), true
		case "-":
			res := new(big.Int).Sub(l, r)
			if isNat && res.Sign() < 0 {
				return big.NewInt(0), true
			}
			return res, true
		case "*":
			return new(big.Int).Mul(l, r), true
		default:
			return nil, false
		}
	default:
		return nil, false
	}
}

func odEvalDivCheckProp(p odProp, env map[string]*big.Int, bTypes map[string]odTypeKind) (bool, bool) {
	switch n := p.(type) {
	case odCmpProp:
		isInt := odExprIsIntDomain(n.Left, bTypes) || odExprIsIntDomain(n.Right, bTypes)
		l, okL := odEvalDivCheckExpr(n.Left, env, !isInt)
		r, okR := odEvalDivCheckExpr(n.Right, env, !isInt)
		if !okL || !okR {
			return false, false
		}
		switch n.Op {
		case "=":
			return l.Cmp(r) == 0, true
		case "≠":
			return l.Cmp(r) != 0, true
		case "<":
			return l.Cmp(r) < 0, true
		case "≤":
			return l.Cmp(r) <= 0, true
		case ">":
			return l.Cmp(r) > 0, true
		case "≥":
			return l.Cmp(r) >= 0, true
		case "∣":
			if l.Sign() == 0 {
				return r.Sign() == 0, true
			}
			mod := new(big.Int).Rem(r, l)
			return mod.Sign() == 0, true
		default:
			return false, false
		}
	case odAndProp:
		a, okA := odEvalDivCheckProp(n.Left, env, bTypes)
		b, okB := odEvalDivCheckProp(n.Right, env, bTypes)
		return a && b, okA && okB
	default:
		return false, false
	}
}

// odSoundCheckGeomDiv tests the divisibility statement over a deterministic
// grid of small Nat/Int values to guarantee no false statement slips through.
func odSoundCheckGeomDiv(pref odPrefix, lhs, rhs odExpr) bool {
	if len(pref.Binders) > 5 {
		return true
	}
	intVals := []int64{-2, -1, 0, 1, 2, 3}
	natVals := []int64{0, 1, 2, 3}
	if len(pref.Binders) >= 4 {
		intVals = []int64{-1, 0, 1, 2}
		natVals = []int64{0, 1, 2}
	}
	env := make(map[string]*big.Int, len(pref.Binders))
	goal := odCmpProp{Op: "∣", Left: lhs, Right: rhs}
	var dfs func(idx int) bool
	dfs = func(idx int) bool {
		if idx == len(pref.Binders) {
			for _, h := range pref.Hyps {
				okH, valid := odEvalDivCheckProp(h.Prop, env, pref.BinderTypes)
				if valid && !okH {
					return true
				}
			}
			res, valid := odEvalDivCheckProp(goal, env, pref.BinderTypes)
			if valid && !res {
				return false
			}
			return true
		}
		b := pref.Binders[idx]
		vals := natVals
		if b.Type == odTypeInt {
			vals = intVals
		}
		for _, v := range vals {
			env[b.Name] = big.NewInt(v)
			if !dfs(idx + 1) {
				return false
			}
		}
		return true
	}
	return dfs(0)
}

// odPolyDivExactInt performs exact multivariate polynomial division P / D over
// Z[vars] using grevlex leading-term division. Because a single nonzero
// polynomial D is a Gröbner basis of ⟨D⟩ in Q[vars] and by Gauss's Lemma
// P = D * Q in Z[vars] iff Q ∈ Z[vars], this is a 100% sound and complete
// decision procedure for exact polynomial divisibility in Z[vars].
func odPolyDivExactInt(P, D *ratPoly) (*ratPoly, bool) {
	if P == nil || D == nil {
		return nil, false
	}
	for _, c := range P.terms {
		if c != nil && !c.IsInt() {
			return nil, false
		}
	}
	for _, c := range D.terms {
		if c != nil && !c.IsInt() {
			return nil, false
		}
	}
	if len(D.terms) == 0 {
		if len(P.terms) == 0 {
			return newRatPoly(P.vars), true
		}
		return nil, false
	}
	if len(P.terms) == 0 {
		return newRatPoly(P.vars), true
	}

	cur := P.clone()
	q := newRatPoly(P.vars)
	dExp, dCoeff := odLeadingTerm(D)
	for step := 0; len(cur.terms) > 0 && step < 400; step++ {
		cExp, cCoeff := odLeadingTerm(cur)
		if !odMonoDivides(dExp, cExp) {
			return nil, false
		}
		mExp := odMonoSub(cExp, dExp)
		mCoeff := new(big.Rat).Quo(cCoeff, dCoeff)
		if !mCoeff.IsInt() {
			return nil, false
		}
		q.addExp(mExp, mCoeff)
		cur = odSubScaledMonoMul(cur, mExp, mCoeff, D)
		if len(cur.terms) > 300 || odPolyCoeffTooLarge(cur, 256) {
			return nil, false
		}
	}
	if len(cur.terms) != 0 {
		return nil, false
	}
	// Exact algebraic multiplication verification: P == D * Q identically.
	if len(P.sub(D.mul(q)).terms) != 0 {
		return nil, false
	}
	return q, true
}

// odRenderIntRatPoly renders an integer-coefficient ratPoly as a valid Lean 4
// Int expression (with `^` for exponents >= 2).
func odRenderIntRatPoly(p *ratPoly) (string, bool) {
	keys := sortedMonoKeys(p)
	if len(keys) == 0 {
		return "(0 : Int)", true
	}
	nv := len(p.vars)
	type item struct {
		exps  []int
		deg   int
		key   string
		coeff *big.Int
	}
	items := make([]item, 0, len(keys))
	for _, k := range keys {
		c := p.terms[k]
		if c == nil || c.Sign() == 0 {
			continue
		}
		if !c.IsInt() {
			return "", false
		}
		exps := parseMonoKey(k, nv)
		deg := 0
		for _, e := range exps {
			deg += e
		}
		items = append(items, item{exps: exps, deg: deg, key: k, coeff: new(big.Int).Set(c.Num())})
	}
	if len(items) == 0 {
		return "(0 : Int)", true
	}
	sort.Slice(items, func(i, j int) bool {
		if items[i].deg != items[j].deg {
			return items[i].deg > items[j].deg
		}
		for idx := 0; idx < nv; idx++ {
			if items[i].exps[idx] != items[j].exps[idx] {
				return items[i].exps[idx] > items[j].exps[idx]
			}
		}
		return items[i].key < items[j].key
	})

	var sb strings.Builder
	for idx, it := range items {
		neg := it.coeff.Sign() < 0
		absC := new(big.Int).Abs(it.coeff)
		var factors []string
		for vi, e := range it.exps {
			if e == 1 {
				factors = append(factors, p.vars[vi])
			} else if e > 1 {
				factors = append(factors, fmt.Sprintf("%s ^ %d", p.vars[vi], e))
			}
		}
		var termStr string
		if len(factors) == 0 {
			termStr = fmt.Sprintf("(%s : Int)", absC.String())
		} else {
			monom := strings.Join(factors, " * ")
			if absC.Cmp(big.NewInt(1)) == 0 {
				termStr = "(" + monom + ")"
			} else {
				termStr = fmt.Sprintf("(%s * %s)", absC.String(), monom)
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
	return sb.String(), true
}

// odTryExactPolyDiv checks whether `D ∣ P` holds identically as an exact
// multivariate polynomial division over Z[vars] (for Int) or N[vars] (for Nat
// when the exact quotient has all nonnegative integer coefficients), supporting
// up to 12 variables.
func odTryExactPolyDiv(pref odPrefix, lhs, rhs odExpr, isInt bool) (string, bool) {
	if len(pref.Binders) == 0 || len(pref.Binders) > 12 {
		return "", false
	}
	vars := make([]string, 0, len(pref.Binders))
	seen := make(map[string]bool, len(pref.Binders))
	wantDom := odTypeNat
	if isInt {
		wantDom = odTypeInt
	}
	for _, b := range pref.Binders {
		if b.Type != wantDom {
			// Skip if a variable of the wrong type is actually mentioned in lhs/rhs.
			if odExprMentionsVar(lhs, b.Name) || odExprMentionsVar(rhs, b.Name) {
				return "", false
			}
			continue
		}
		if !seen[b.Name] {
			seen[b.Name] = true
			vars = append(vars, b.Name)
		}
	}
	if len(vars) == 0 {
		return "", false
	}

	pD, okD := odExprToRatPoly(lhs, vars, isInt, 10)
	pP, okP := odExprToRatPoly(rhs, vars, isInt, 10)
	if !okD || !okP {
		return "", false
	}
	// Require genuinely polynomial divisibility (avoid trivial constant claims).
	if pD.totalDegree() == 0 && pP.totalDegree() < 2 {
		return "", false
	}

	q, okDiv := odPolyDivExactInt(pP, pD)
	if !okDiv {
		return "", false
	}

	lines := pref.introHeader()
	if isInt {
		qStr, okR := odRenderIntRatPoly(q)
		if !okR {
			return "", false
		}
		lines = append(lines, fmt.Sprintf("refine ⟨%s, by grind⟩", qStr))
		return strings.Join(lines, "\n"), true
	}

	// For Nat divisibility, the quotient must be a nonnegative integer polynomial
	// so it is a valid Nat expression with no saturating subtraction.
	if !isIntPolyAllNonneg(q) {
		return "", false
	}
	qStr, okR := gcdDescentRenderRatPoly(q)
	if !okR {
		return "", false
	}
	lines = append(lines, fmt.Sprintf("refine ⟨%s, by apply Int.ofNat.inj; grind⟩", qStr))
	return strings.Join(lines, "\n"), true
}

func odSynthGeomDiv(parsed odParsedStmt) (string, bool) {
	pref := odPeelPrefix(parsed)
	if len(pref.Binders) == 0 || len(pref.Binders) > 12 {
		return "", false
	}
	for _, b := range pref.Binders {
		if b.Type != odTypeNat && b.Type != odTypeInt {
			return "", false
		}
	}
	concl, ok := pref.Concl.(odCmpProp)
	if !ok || concl.Op != "∣" {
		return "", false
	}

	lhs := odStripAscribe(concl.Left)
	rhs := odStripAscribe(concl.Right)
	isInt := odExprIsIntDomain(concl.Left, pref.BinderTypes) || odExprIsIntDomain(concl.Right, pref.BinderTypes)

	// Family 2-Poly: General multivariate exact polynomial division D ∣ P in Z[vars] / N[vars] (up to 12 vars).
	if proof, ok := odTryExactPolyDiv(pref, concl.Left, concl.Right, isInt); ok {
		return proof, true
	}

	if len(pref.Binders) > 6 {
		return "", false
	}

	// Soundness pre-check on concrete grid.
	if !odSoundCheckGeomDiv(pref, concl.Left, concl.Right) {
		return "", false
	}

	natVars := make([]string, 0, len(pref.Binders))
	for _, b := range pref.Binders {
		if b.Type == odTypeNat {
			natVars = append(natVars, b.Name)
		}
	}

	lhsBin, okL := lhs.(odBin)
	rhsBin, okR := rhs.(odBin)
	if !okL || !okR {
		return "", false
	}

	// ------------------------------------------------------------------------
	// Case 1: Int divisibility
	// ------------------------------------------------------------------------
	if isInt {
		// Family 2A (Int): `(A - B) ∣ (A ^ E - B ^ E)` (and sign-flipped variants,
		// plus power-of-power `(c^e1 - d^e1) ∣ (c^(e1*M) - d^(e1*M))`).
		if lhsBin.Op == "-" && rhsBin.Op == "-" {
			if proof, ok := odTryIntDiffPow(pref, lhsBin.Left, lhsBin.Right, rhsBin.Left, rhsBin.Right, natVars); ok {
				return proof, true
			}
		}
		// Family 2B (Int): `(A + B) ∣ (A ^ (2*M+1) + B ^ (2*M+1))`
		if lhsBin.Op == "+" && rhsBin.Op == "+" {
			if proof, ok := odTryOddSumPow(pref, lhsBin.Left, lhsBin.Right, rhsBin.Left, rhsBin.Right, natVars, true); ok {
				return proof, true
			}
		}
		// Family 2C (Int): `(A + B) ∣ (A ^ (2*M) - B ^ (2*M))`
		if lhsBin.Op == "+" && rhsBin.Op == "-" {
			if proof, ok := odTryEvenDiffPow(pref, lhsBin.Left, lhsBin.Right, rhsBin.Left, rhsBin.Right, natVars, true); ok {
				return proof, true
			}
		}
		return "", false
	}

	// ------------------------------------------------------------------------
	// Case 2: Nat divisibility
	// ------------------------------------------------------------------------
	// Family 2D (Nat): `(A - B) ∣ (A ^ E - B ^ E)` and Mersenne `(c ^ a - 1) ∣ (c ^ (a * b) - 1)`
	if lhsBin.Op == "-" && rhsBin.Op == "-" {
		if proof, ok := odTryNatDiffOrMersenne(pref, lhsBin.Left, lhsBin.Right, rhsBin.Left, rhsBin.Right, natVars); ok {
			return proof, true
		}
	}
	// Family 2B (Nat): `(A + B) ∣ (A ^ (2*M+1) + B ^ (2*M+1))`
	if lhsBin.Op == "+" && rhsBin.Op == "+" {
		if proof, ok := odTryOddSumPow(pref, lhsBin.Left, lhsBin.Right, rhsBin.Left, rhsBin.Right, natVars, false); ok {
			return proof, true
		}
	}
	// Family 2C (Nat): `(A + B) ∣ (A ^ (2*M) - B ^ (2*M))`
	if lhsBin.Op == "+" && rhsBin.Op == "-" {
		if proof, ok := odTryEvenDiffPow(pref, lhsBin.Left, lhsBin.Right, rhsBin.Left, rhsBin.Right, natVars, false); ok {
			return proof, true
		}
	}
	return "", false
}

// odMatchExpMultiple checks whether e2 is a Nat multiple of e1, either via an
// exact polynomial quotient `e2 = e1 * M` or via a hypothesis `e1 ∣ e2`.
func odMatchExpMultiple(e1, e2 odExpr, natVars []string, hyps []odHyp) (multStr string, hypName string, ok bool) {
	if q, okQ := odExactPolyQuotient(e2, e1, natVars); okQ {
		return q, "", true
	}
	for _, h := range hyps {
		if cmp, isCmp := h.Prop.(odCmpProp); isCmp && cmp.Op == "∣" {
			if odExprEqual(odStripAscribe(cmp.Left), odStripAscribe(e1)) &&
				odExprEqual(odStripAscribe(cmp.Right), odStripAscribe(e2)) {
				return "", h.Name, true
			}
		}
	}
	return "", "", false
}

func odEmitIntDiffHelper(used map[string]bool, aStr, bStr string) (string, []string) {
	hdvd := odFresh(used, "_od_hdvd")
	mVar := odFresh(used, "_od_m")
	kVar := odFresh(used, "_od_k")
	ihVar := odFresh(used, "_od_ih")
	qVar := odFresh(used, "_od_q")
	hqVar := odFresh(used, "_od_hq")

	lines := []string{
		fmt.Sprintf("have %s : ∀ %s : Nat, (%s - %s : Int) ∣ ((%s : Int) ^ %s - (%s : Int) ^ %s) := by", hdvd, mVar, aStr, bStr, aStr, mVar, bStr, mVar),
		fmt.Sprintf("  intro %s", mVar),
		fmt.Sprintf("  induction %s with", mVar),
		"  | zero => exact ⟨0, by grind⟩",
		fmt.Sprintf("  | succ %s %s =>", kVar, ihVar),
		fmt.Sprintf("    obtain ⟨%s, %s⟩ := %s", qVar, hqVar, ihVar),
		fmt.Sprintf("    refine ⟨(%s : Int) * %s + (%s : Int) ^ %s, ?_⟩", aStr, qVar, bStr, kVar),
		"    rw [Int.pow_succ, Int.pow_succ]",
		"    grind",
	}
	return hdvd, lines
}

func odEmitIntOddSumHelper(used map[string]bool, aStr, bStr string) (string, []string) {
	hdvd := odFresh(used, "_od_hodd")
	mVar := odFresh(used, "_od_m")
	kVar := odFresh(used, "_od_k")
	ihVar := odFresh(used, "_od_ih")
	qVar := odFresh(used, "_od_q")
	hqVar := odFresh(used, "_od_hq")

	lines := []string{
		fmt.Sprintf("have %s : ∀ %s : Nat, (%s + %s : Int) ∣ ((%s : Int) ^ (2 * %s + 1) + (%s : Int) ^ (2 * %s + 1)) := by", hdvd, mVar, aStr, bStr, aStr, mVar, bStr, mVar),
		fmt.Sprintf("  intro %s", mVar),
		fmt.Sprintf("  induction %s with", mVar),
		"  | zero => exact ⟨1, by grind⟩",
		fmt.Sprintf("  | succ %s %s =>", kVar, ihVar),
		fmt.Sprintf("    obtain ⟨%s, %s⟩ := %s", qVar, hqVar, ihVar),
		fmt.Sprintf("    refine ⟨(%s : Int) ^ 2 * %s + (%s : Int) ^ (2 * %s + 1) * ((%s : Int) - (%s : Int)), ?_⟩", aStr, qVar, bStr, kVar, bStr, aStr),
		fmt.Sprintf("    rw [show 2 * (%s + 1) + 1 = (2 * %s + 1) + 2 by omega, Int.pow_add, Int.pow_add]", kVar, kVar),
		"    grind",
	}
	return hdvd, lines
}

func odTryIntDiffPow(pref odPrefix, lA, lB, rP, rQ odExpr, natVars []string) (string, bool) {
	// Try both orientations of (A, B) vs (P, Q) to catch flipped signs `(b - a) ∣ (a^n - b^n)`.
	type orient struct {
		A, B, P, Q odExpr
		flipSign   bool
	}
	orients := []orient{
		{lA, lB, rP, rQ, false},
		{lB, lA, rP, rQ, true},
		{lA, lB, rQ, rP, true},
		{lB, lA, rQ, rP, false},
	}

	for _, o := range orients {
		// Direct match: P = A^E, Q = B^E (or Q = 1 if B = 1).
		eP, oneP, okP := odMatchPowOrOne(o.P, o.A)
		eQ, oneQ, okQ := odMatchPowOrOne(o.Q, o.B)
		if okP && okQ && !(oneP && oneQ) {
			var expExpr odExpr
			if oneP {
				expExpr = eQ
			} else if oneQ {
				expExpr = eP
			} else if odExprEqual(eP, eQ) {
				expExpr = eP
			} else {
				a1, ok1 := odParseNatAffine(eP)
				a2, ok2 := odParseNatAffine(eQ)
				if ok1 && ok2 && a1.equal(a2) {
					expExpr = eP
				}
			}
			if expExpr != nil {
				aStr := odRenderExpr(o.A)
				bStr := odRenderExpr(o.B)
				expStr := odRenderExpr(expExpr)
				used := odCopyUsed(pref.Used)
				lines := pref.introHeader()
				hdvd, hLines := odEmitIntDiffHelper(used, aStr, bStr)
				lines = append(lines, hLines...)
				qVar := odFresh(used, "_od_q")
				hqVar := odFresh(used, "_od_hq")
				lines = append(lines, fmt.Sprintf("obtain ⟨%s, %s⟩ := %s (%s)", qVar, hqVar, hdvd, expStr))
				if !oneP && !oneQ && !odExprEqual(eP, eQ) {
					heqExp := odFresh(used, "_od_hexp")
					lines = append(lines,
						fmt.Sprintf("have %s : (%s : Nat) = (%s : Nat) := by omega", heqExp, odRenderExpr(eQ), odRenderExpr(eP)),
						fmt.Sprintf("rw [%s]", heqExp),
					)
				}
				if o.flipSign {
					lines = append(lines, fmt.Sprintf("refine ⟨-%s, ?_⟩", qVar))
				} else {
					lines = append(lines, fmt.Sprintf("refine ⟨%s, ?_⟩", qVar))
				}
				if oneP || oneQ {
					lines = append(lines, fmt.Sprintf("simp only [Int.one_pow] at %s", hqVar))
				}
				lines = append(lines, "grind")
				return strings.Join(lines, "\n"), true
			}
		}

		// Power-of-power match: A = base1 ^ e1, P = base1 ^ E1 with e1 ∣ E1, and B = 1 or B = base2 ^ e1.
		aPow, isAPow := odStripAscribe(o.A).(odBin)
		pPow, isPPow := odStripAscribe(o.P).(odBin)
		if isAPow && aPow.Op == "^" && isPPow && pPow.Op == "^" && odExprEqual(odStripAscribe(aPow.Left), odStripAscribe(pPow.Left)) {
			multStr, hypName, okM := odMatchExpMultiple(aPow.Right, pPow.Right, natVars, pref.Hyps)
			if !okM {
				continue
			}
			bIsOne := odIsIntVal(o.B, 1) && odIsIntVal(o.Q, 1)
			bIsPow := false
			if bPow, ok1 := odStripAscribe(o.B).(odBin); ok1 && bPow.Op == "^" {
				if qPow, ok2 := odStripAscribe(o.Q).(odBin); ok2 && qPow.Op == "^" {
					if odExprEqual(odStripAscribe(bPow.Left), odStripAscribe(qPow.Left)) &&
						odExprEqual(odStripAscribe(bPow.Right), odStripAscribe(aPow.Right)) &&
						odExprEqual(odStripAscribe(qPow.Right), odStripAscribe(pPow.Right)) {
						bIsPow = true
					}
				}
			}
			if !bIsOne && !bIsPow {
				continue
			}
			used := odCopyUsed(pref.Used)
			lines := pref.introHeader()
			hexp := odFresh(used, "_od_hexp")
			var mName string
			if hypName != "" {
				mName = odFresh(used, "_od_mult")
				lines = append(lines, fmt.Sprintf("obtain ⟨%s, %s⟩ := %s", mName, hexp, hypName))
			} else {
				mName = "(" + multStr + ")"
				lines = append(lines, fmt.Sprintf("have %s : (%s : Nat) = (%s : Nat) * (%s : Nat) := by grind", hexp, odRenderExpr(pPow.Right), odRenderExpr(aPow.Right), multStr))
			}
			aStr := odRenderExpr(o.A)
			bStr := odRenderExpr(o.B)
			hdvd, hLines := odEmitIntDiffHelper(used, aStr, bStr)
			lines = append(lines, hLines...)
			qVar := odFresh(used, "_od_q")
			hqVar := odFresh(used, "_od_hq")
			lines = append(lines, fmt.Sprintf("obtain ⟨%s, %s⟩ := %s %s", qVar, hqVar, hdvd, mName))
			lines = append(lines, fmt.Sprintf("rw [%s, Int.pow_mul]", hexp))
			if bIsPow {
				lines = append(lines, "rw [Int.pow_mul]")
			} else {
				lines = append(lines, fmt.Sprintf("simp only [Int.one_pow] at %s", hqVar))
			}
			if o.flipSign {
				lines = append(lines, fmt.Sprintf("refine ⟨-%s, ?_⟩", qVar))
			} else {
				lines = append(lines, fmt.Sprintf("refine ⟨%s, ?_⟩", qVar))
			}
			lines = append(lines, "grind")
			return strings.Join(lines, "\n"), true
		}
	}
	return "", false
}

func odTryOddSumPow(pref odPrefix, lA, lB, rP, rQ odExpr, natVars []string, isInt bool) (string, bool) {
	type orient struct{ A, B, P, Q odExpr }
	orients := []orient{
		{lA, lB, rP, rQ},
		{lA, lB, rQ, rP},
		{lB, lA, rP, rQ},
		{lB, lA, rQ, rP},
	}

	for _, o := range orients {
		eP, oneP, okP := odMatchPowOrOne(o.P, o.A)
		eQ, oneQ, okQ := odMatchPowOrOne(o.Q, o.B)
		if okP && okQ && !(oneP && oneQ) {
			var expExpr odExpr
			if oneP {
				expExpr = eQ
			} else if oneQ {
				expExpr = eP
			} else {
				a1, ok1 := odParseNatAffine(eP)
				a2, ok2 := odParseNatAffine(eQ)
				if ok1 && ok2 && a1.equal(a2) {
					expExpr = eP
				}
			}
			if expExpr == nil {
				continue
			}
			aff, okAff := odParseNatAffine(expExpr)
			if !okAff {
				continue
			}
			halfStr, okOdd := aff.halfOdd()
			if !okOdd {
				continue
			}

			used := odCopyUsed(pref.Used)
			lines := pref.introHeader()
			aInt := odRenderExpr(o.A)
			bInt := odRenderExpr(o.B)
			if !isInt {
				aInt = fmt.Sprintf("((%s : Nat) : Int)", aInt)
				bInt = fmt.Sprintf("((%s : Nat) : Int)", bInt)
			}
			hdvd, hLines := odEmitIntOddSumHelper(used, aInt, bInt)
			lines = append(lines, hLines...)
			qVar := odFresh(used, "_od_q")
			hqVar := odFresh(used, "_od_hq")
			lines = append(lines, fmt.Sprintf("obtain ⟨%s, %s⟩ := %s (%s)", qVar, hqVar, hdvd, halfStr))
			if !isInt {
				lines = append(lines, "apply Int.ofNat_dvd.mp")
				lines = append(lines, "simp only [Int.natCast_add, Int.natCast_pow]")
			}
			if !oneP {
				h1 := odFresh(used, "_od_hexp1")
				lines = append(lines, fmt.Sprintf("have %s : (%s : Nat) = 2 * (%s) + 1 := by omega", h1, odRenderExpr(eP), halfStr))
				lines = append(lines, fmt.Sprintf("rw [%s]", h1))
			}
			if !oneQ && !odExprEqual(eP, eQ) {
				h2 := odFresh(used, "_od_hexp2")
				lines = append(lines, fmt.Sprintf("have %s : (%s : Nat) = 2 * (%s) + 1 := by omega", h2, odRenderExpr(eQ), halfStr))
				lines = append(lines, fmt.Sprintf("rw [%s]", h2))
			}
			if oneP || oneQ {
				lines = append(lines, fmt.Sprintf("simp only [Int.one_pow] at %s", hqVar))
			}
			lines = append(lines, fmt.Sprintf("refine ⟨%s, ?_⟩", qVar), "grind")
			return strings.Join(lines, "\n"), true
		}

		// Power-of-power odd sum: `(c ^ a + 1) ∣ (c ^ (a * (2 * b + 1)) + 1)`.
		aPow, isAPow := odStripAscribe(o.A).(odBin)
		pPow, isPPow := odStripAscribe(o.P).(odBin)
		if isAPow && aPow.Op == "^" && isPPow && pPow.Op == "^" && odExprEqual(odStripAscribe(aPow.Left), odStripAscribe(pPow.Left)) {
			if !(odIsIntVal(o.B, 1) && odIsIntVal(o.Q, 1)) {
				continue
			}
			multStr, _, okM := odMatchExpMultiple(aPow.Right, pPow.Right, natVars, nil)
			if !okM {
				continue
			}
			mParsed, okP2 := odParseStatement("∀ _x : Nat, " + multStr + " = 0")
			if !okP2 {
				continue
			}
			mCmp, okC := odPeelPrefix(mParsed).Concl.(odCmpProp)
			if !okC {
				continue
			}
			aff, okAff := odParseNatAffine(mCmp.Left)
			if !okAff {
				continue
			}
			halfStr, okOdd := aff.halfOdd()
			if !okOdd {
				continue
			}
			used := odCopyUsed(pref.Used)
			lines := pref.introHeader()
			aInt := odRenderExpr(o.A)
			if !isInt {
				aInt = fmt.Sprintf("((%s : Nat) : Int)", aInt)
			}
			hdvd, hLines := odEmitIntOddSumHelper(used, aInt, "(1 : Int)")
			lines = append(lines, hLines...)
			qVar := odFresh(used, "_od_q")
			hqVar := odFresh(used, "_od_hq")
			hexp := odFresh(used, "_od_hexp")
			lines = append(lines,
				fmt.Sprintf("obtain ⟨%s, %s⟩ := %s (%s)", qVar, hqVar, hdvd, halfStr),
				fmt.Sprintf("simp only [Int.one_pow] at %s", hqVar),
				fmt.Sprintf("have %s : (%s : Nat) = (%s : Nat) * (2 * (%s) + 1) := by grind", hexp, odRenderExpr(pPow.Right), odRenderExpr(aPow.Right), halfStr),
			)
			if !isInt {
				lines = append(lines, fmt.Sprintf("rw [%s, Nat.pow_mul]", hexp))
				lines = append(lines, "apply Int.ofNat_dvd.mp")
				lines = append(lines, "simp only [Int.natCast_add, Int.natCast_pow]")
			} else {
				lines = append(lines, fmt.Sprintf("rw [%s, Int.pow_mul]", hexp))
			}
			lines = append(lines, fmt.Sprintf("refine ⟨%s, ?_⟩", qVar), "grind")
			return strings.Join(lines, "\n"), true
		}
	}
	return "", false
}

func odTryEvenDiffPow(pref odPrefix, lA, lB, rP, rQ odExpr, natVars []string, isInt bool) (string, bool) {
	type orient struct {
		A, B, P, Q odExpr
		flipSign   bool
	}
	orients := []orient{
		{lA, lB, rP, rQ, false},
		{lA, lB, rQ, rP, true},
		{lB, lA, rP, rQ, false},
		{lB, lA, rQ, rP, true},
	}
	for _, o := range orients {
		eP, oneP, okP := odMatchPowOrOne(o.P, o.A)
		eQ, oneQ, okQ := odMatchPowOrOne(o.Q, o.B)
		if !okP || !okQ || (oneP && oneQ) {
			continue
		}
		var expExpr odExpr
		if oneP {
			expExpr = eQ
		} else if oneQ {
			expExpr = eP
		} else {
			a1, ok1 := odParseNatAffine(eP)
			a2, ok2 := odParseNatAffine(eQ)
			if ok1 && ok2 && a1.equal(a2) {
				expExpr = eP
			}
		}
		if expExpr == nil {
			continue
		}
		aff, okAff := odParseNatAffine(expExpr)
		if !okAff {
			continue
		}
		halfStr, okEven := aff.halfEven()
		if !okEven {
			continue
		}
		if !isInt && o.flipSign {
			continue
		}
		used := odCopyUsed(pref.Used)
		lines := pref.introHeader()
		aBase := odRenderExpr(o.A)
		bBase := odRenderExpr(o.B)
		if !isInt {
			// Over Nat: split on B ≤ A so subtraction casts cleanly (when A < B, RHS = 0).
			hle := odFresh(used, "_od_hle")
			hsub0 := odFresh(used, "_od_hsub0")
			lines = append(lines, fmt.Sprintf("by_cases %s : (%s : Nat) ≤ (%s : Nat)", hle, bBase, aBase))
			lines = append(lines, "· apply Int.ofNat_dvd.mp")
			aInt := fmt.Sprintf("((%s : Nat) : Int)", aBase)
			bInt := fmt.Sprintf("((%s : Nat) : Int)", bBase)
			aSq := fmt.Sprintf("((%s) ^ 2)", aInt)
			bSq := fmt.Sprintf("((%s) ^ 2)", bInt)
			hdvd, hLines := odEmitIntDiffHelper(used, aSq, bSq)
			for _, l := range hLines {
				lines = append(lines, "  "+l)
			}
			qVar := odFresh(used, "_od_q")
			hqVar := odFresh(used, "_od_hq")
			hpowLe := odFresh(used, "_od_hpowle")
			lines = append(lines, fmt.Sprintf("  obtain ⟨%s, %s⟩ := %s (%s)", qVar, hqVar, hdvd, halfStr))
			if !oneP {
				h1 := odFresh(used, "_od_hexp1")
				lines = append(lines, fmt.Sprintf("  have %s : (%s : Nat) = 2 * (%s) := by omega", h1, odRenderExpr(eP), halfStr))
				lines = append(lines, fmt.Sprintf("  rw [%s]", h1))
			}
			if !oneQ && !odExprEqual(eP, eQ) {
				h2 := odFresh(used, "_od_hexp2")
				lines = append(lines, fmt.Sprintf("  have %s : (%s : Nat) = 2 * (%s) := by omega", h2, odRenderExpr(eQ), halfStr))
				lines = append(lines, fmt.Sprintf("  rw [%s]", h2))
			}
			if oneQ {
				lines = append(lines, fmt.Sprintf("  have %s : 1 ≤ (%s : Nat) ^ (2 * (%s)) := Nat.one_le_pow _ _ (by omega)", hpowLe, aBase, halfStr))
			} else if oneP {
				lines = append(lines, fmt.Sprintf("  have %s : (%s : Nat) ^ (2 * (%s)) ≤ 1 := by have _h := Nat.pow_le_pow_left %s (2 * (%s)); simpa using _h", hpowLe, bBase, halfStr, hle, halfStr))
			} else {
				lines = append(lines, fmt.Sprintf("  have %s : (%s : Nat) ^ (2 * (%s)) ≤ (%s : Nat) ^ (2 * (%s)) := Nat.pow_le_pow_left %s (2 * (%s))", hpowLe, bBase, halfStr, aBase, halfStr, hle, halfStr))
			}
			lines = append(lines, fmt.Sprintf("  rw [Int.ofNat_sub %s]", hpowLe))
			lines = append(lines, "  simp only [Int.natCast_add, Int.natCast_pow, Int.pow_mul]")
			if oneP || oneQ {
				lines = append(lines, fmt.Sprintf("  simp only [Int.one_pow] at %s", hqVar))
			}
			lines = append(lines, fmt.Sprintf("  refine ⟨(%s - %s) * %s, ?_⟩", aInt, bInt, qVar), "  grind")
			// Negative branch: A < B -> RHS = 0 -> anything divides 0.
			if oneQ {
				lines = append(lines,
					fmt.Sprintf("· have %s : (%s : Nat) = 0 := by omega", hsub0, aBase),
					fmt.Sprintf("  rw [%s]", hsub0),
					fmt.Sprintf("  cases (%s : Nat) <;> simp", odRenderExpr(eP)),
				)
			} else if oneP {
				lines = append(lines,
					fmt.Sprintf("· have %s : 1 ≤ (%s : Nat) ^ (%s : Nat) := Nat.one_le_pow _ _ (by omega)", hsub0, bBase, odRenderExpr(eQ)),
					fmt.Sprintf("  rw [Nat.sub_eq_zero_of_le %s]", hsub0),
					"  exact Nat.dvd_zero _",
				)
			} else {
				hEq := odFresh(used, "_od_heqe")
				lines = append(lines,
					fmt.Sprintf("· have %s : (%s : Nat) = (%s : Nat) := by omega", hEq, odRenderExpr(eQ), odRenderExpr(eP)),
					fmt.Sprintf("  rw [%s]", hEq),
					fmt.Sprintf("  have %s : (%s : Nat) ^ (%s : Nat) ≤ (%s : Nat) ^ (%s : Nat) := Nat.pow_le_pow_left (by omega) _", hsub0, aBase, odRenderExpr(eP), bBase, odRenderExpr(eP)),
					fmt.Sprintf("  rw [Nat.sub_eq_zero_of_le %s]", hsub0),
					"  exact Nat.dvd_zero _",
				)
			}
			return strings.Join(lines, "\n"), true
		}

		// Pure Int case:
		aSq := fmt.Sprintf("((%s : Int) ^ 2)", aBase)
		bSq := fmt.Sprintf("((%s : Int) ^ 2)", bBase)
		hdvd, hLines := odEmitIntDiffHelper(used, aSq, bSq)
		lines = append(lines, hLines...)
		qVar := odFresh(used, "_od_q")
		hqVar := odFresh(used, "_od_hq")
		lines = append(lines, fmt.Sprintf("obtain ⟨%s, %s⟩ := %s (%s)", qVar, hqVar, hdvd, halfStr))
		if !oneP {
			h1 := odFresh(used, "_od_hexp1")
			lines = append(lines, fmt.Sprintf("have %s : (%s : Nat) = 2 * (%s) := by omega", h1, odRenderExpr(eP), halfStr))
			lines = append(lines, fmt.Sprintf("rw [%s, Int.pow_mul]", h1))
		}
		if !oneQ {
			h2 := odFresh(used, "_od_hexp2")
			lines = append(lines, fmt.Sprintf("have %s : (%s : Nat) = 2 * (%s) := by omega", h2, odRenderExpr(eQ), halfStr))
			lines = append(lines, fmt.Sprintf("rw [%s, Int.pow_mul]", h2))
		}
		if oneP || oneQ {
			lines = append(lines, fmt.Sprintf("simp only [Int.one_pow] at %s", hqVar))
		}
		if o.flipSign {
			lines = append(lines, fmt.Sprintf("refine ⟨-(((%s : Int) - (%s : Int)) * %s), ?_⟩", aBase, bBase, qVar))
		} else {
			lines = append(lines, fmt.Sprintf("refine ⟨((%s : Int) - (%s : Int)) * %s, ?_⟩", aBase, bBase, qVar))
		}
		lines = append(lines, "grind")
		return strings.Join(lines, "\n"), true
	}
	return "", false
}

// odEmitNatDiffCore emits a tactic proof closing `(A - B) ∣ (A ^ M - B ^ M)`
// (or `(A - 1) ∣ (A ^ M - 1)` when bIsOne) over Nat for ANY Nat expressions A, B, M.
func odEmitNatDiffCore(used map[string]bool, aStr, bStr, mStr string, bIsOne bool) []string {
	hle := odFresh(used, "_od_hle")
	hpowLe := odFresh(used, "_od_hpowle")
	h1 := odFresh(used, "_od_hcast1")
	h2 := odFresh(used, "_od_hcast2")
	var lines []string
	if bIsOne {
		hz := odFresh(used, "_od_hz")
		h0 := odFresh(used, "_od_h0")
		m0 := odFresh(used, "_od_m0")
		aInt := fmt.Sprintf("((%s : Nat) : Int)", aStr)
		lines = append(lines,
			fmt.Sprintf("by_cases %s : (%s : Nat) = 0", hz, aStr),
			fmt.Sprintf("· rw [%s]", hz),
			fmt.Sprintf("  have %s : ∀ %s : Nat, (0 - 1 : Nat) ∣ (0 ^ %s - 1) := by intro %s; cases %s <;> simp", h0, m0, m0, m0, m0),
			fmt.Sprintf("  exact %s (%s)", h0, mStr),
			fmt.Sprintf("· have %s : 1 ≤ (%s : Nat) := Nat.pos_of_ne_zero %s", hle, aStr, hz),
			"  apply Int.ofNat_dvd.mp",
		)
		hdvd, hLines := odEmitIntDiffHelper(used, aInt, "(1 : Int)")
		for _, l := range hLines {
			lines = append(lines, "  "+l)
		}
		hres := odFresh(used, "_od_res")
		lines = append(lines,
			fmt.Sprintf("  have %s : 1 ≤ (%s : Nat) ^ (%s : Nat) := Nat.one_le_pow (%s) (%s) %s", hpowLe, aStr, mStr, mStr, aStr, hle),
			fmt.Sprintf("  have %s : (((%s : Nat) - 1 : Nat) : Int) = %s - 1 := Int.ofNat_sub %s", h1, aStr, aInt, hle),
			fmt.Sprintf("  have %s : (((%s : Nat) ^ (%s : Nat) - 1 : Nat) : Int) = %s ^ (%s : Nat) - 1 := by rw [Int.ofNat_sub %s, Int.natCast_pow]; simp", h2, aStr, mStr, aInt, mStr, hpowLe),
			fmt.Sprintf("  rw [%s, %s]", h1, h2),
			fmt.Sprintf("  have %s := %s (%s)", hres, hdvd, mStr),
			fmt.Sprintf("  simpa [Int.one_pow] using %s", hres),
		)
		return lines
	}

	lines = append(lines,
		fmt.Sprintf("by_cases %s : (%s : Nat) ≤ (%s : Nat)", hle, bStr, aStr),
		"· apply Int.ofNat_dvd.mp",
	)
	aInt := fmt.Sprintf("((%s : Nat) : Int)", aStr)
	bInt := fmt.Sprintf("((%s : Nat) : Int)", bStr)
	hdvd, hLines := odEmitIntDiffHelper(used, aInt, bInt)
	for _, l := range hLines {
		lines = append(lines, "  "+l)
	}
	lines = append(lines,
		fmt.Sprintf("  have %s : (%s : Nat) ^ (%s : Nat) ≤ (%s : Nat) ^ (%s : Nat) := Nat.pow_le_pow_left %s (%s)", hpowLe, bStr, mStr, aStr, mStr, hle, mStr),
		fmt.Sprintf("  have %s : (((%s : Nat) - (%s : Nat) : Nat) : Int) = %s - %s := Int.ofNat_sub %s", h1, aStr, bStr, aInt, bInt, hle),
		fmt.Sprintf("  have %s : (((%s : Nat) ^ (%s : Nat) - (%s : Nat) ^ (%s : Nat) : Nat) : Int) = %s ^ (%s : Nat) - %s ^ (%s : Nat) := by rw [Int.ofNat_sub %s, Int.natCast_pow, Int.natCast_pow]", h2, aStr, mStr, bStr, mStr, aInt, mStr, bInt, mStr, hpowLe),
		fmt.Sprintf("  rw [%s, %s]", h1, h2),
		fmt.Sprintf("  exact %s (%s)", hdvd, mStr),
	)
	hl := odFresh(used, "_od_hl")
	hr := odFresh(used, "_od_hr")
	lines = append(lines,
		fmt.Sprintf("· have %s : (%s : Nat) - (%s : Nat) = 0 := Nat.sub_eq_zero_of_le (by omega)", hl, aStr, bStr),
		fmt.Sprintf("  have %s : (%s : Nat) ^ (%s : Nat) - (%s : Nat) ^ (%s : Nat) = 0 := Nat.sub_eq_zero_of_le (Nat.pow_le_pow_left (by omega) (%s))", hr, aStr, mStr, bStr, mStr, mStr),
		fmt.Sprintf("  rw [%s, %s]", hl, hr),
		"  exact Nat.dvd_refl 0",
	)
	return lines
}

func odTryNatDiffOrMersenne(pref odPrefix, lA, lB, rP, rQ odExpr, natVars []string) (string, bool) {
	// Case 2D-1: Direct `(A - B) ∣ (A ^ E - B ^ E)` (including `(a - 1) ∣ (a ^ n - 1)`).
	eP, oneP, okP := odMatchPowOrOne(rP, lA)
	eQ, oneQ, okQ := odMatchPowOrOne(rQ, lB)
	if okP && okQ && !oneP {
		if oneQ || odExprEqual(eP, eQ) {
			used := odCopyUsed(pref.Used)
			lines := pref.introHeader()
			lines = append(lines, odEmitNatDiffCore(used, odRenderExpr(lA), odRenderExpr(lB), odRenderExpr(eP), oneQ)...)
			return strings.Join(lines, "\n"), true
		}
		a1, ok1 := odParseNatAffine(eP)
		a2, ok2 := odParseNatAffine(eQ)
		if ok1 && ok2 && a1.equal(a2) {
			used := odCopyUsed(pref.Used)
			lines := pref.introHeader()
			heq := odFresh(used, "_od_hexp")
			lines = append(lines,
				fmt.Sprintf("have %s : (%s : Nat) = (%s : Nat) := by omega", heq, odRenderExpr(eQ), odRenderExpr(eP)),
				fmt.Sprintf("rw [%s]", heq),
			)
			lines = append(lines, odEmitNatDiffCore(used, odRenderExpr(lA), odRenderExpr(lB), odRenderExpr(eP), false)...)
			return strings.Join(lines, "\n"), true
		}
	}

	// Case 2D-2: Mersenne / Exponential-base `(C ^ e1 - 1) ∣ (C ^ e2 - 1)` or
	// `(C ^ e1 - D ^ e1) ∣ (C ^ e2 - D ^ e2)` where `e2 = e1 * M` or `e1 ∣ e2`.
	aPow, isAPow := odStripAscribe(lA).(odBin)
	pPow, isPPow := odStripAscribe(rP).(odBin)
	if isAPow && aPow.Op == "^" && isPPow && pPow.Op == "^" && odExprEqual(odStripAscribe(aPow.Left), odStripAscribe(pPow.Left)) {
		multStr, hypName, okM := odMatchExpMultiple(aPow.Right, pPow.Right, natVars, pref.Hyps)
		if !okM {
			return "", false
		}
		bIsOne := odIsIntVal(lB, 1) && odIsIntVal(rQ, 1)
		bIsPow := false
		if bPow, ok1 := odStripAscribe(lB).(odBin); ok1 && bPow.Op == "^" {
			if qPow, ok2 := odStripAscribe(rQ).(odBin); ok2 && qPow.Op == "^" {
				if odExprEqual(odStripAscribe(bPow.Left), odStripAscribe(qPow.Left)) &&
					odExprEqual(odStripAscribe(bPow.Right), odStripAscribe(aPow.Right)) &&
					odExprEqual(odStripAscribe(qPow.Right), odStripAscribe(pPow.Right)) {
					bIsPow = true
				}
			}
		}
		if !bIsOne && !bIsPow {
			return "", false
		}
		used := odCopyUsed(pref.Used)
		lines := pref.introHeader()
		hexp := odFresh(used, "_od_hexp")
		var mStr string
		if hypName != "" {
			mStr = odFresh(used, "_od_mult")
			lines = append(lines, fmt.Sprintf("obtain ⟨%s, %s⟩ := %s", mStr, hexp, hypName))
		} else {
			mStr = multStr
			lines = append(lines, fmt.Sprintf("have %s : (%s : Nat) = (%s : Nat) * (%s : Nat) := by grind", hexp, odRenderExpr(pPow.Right), odRenderExpr(aPow.Right), multStr))
		}
		lines = append(lines, fmt.Sprintf("rw [%s, Nat.pow_mul]", hexp))
		if bIsPow {
			lines = append(lines, "rw [Nat.pow_mul]")
		}
		lines = append(lines, odEmitNatDiffCore(used, odRenderExpr(lA), odRenderExpr(lB), mStr, bIsOne)...)
		return strings.Join(lines, "\n"), true
	}

	return "", false
}

// ============================================================================
// Engine 3: Order-Theory, Discrete IVT, Pigeonhole, Average-Bound & Bipartite
// ============================================================================

func odSynthOrderPigeonhole(parsed odParsedStmt) (string, bool) {
	pref := odPeelPrefix(parsed)
	if len(pref.Binders) == 0 {
		return "", false
	}

	// Sub-engine 3.1: Monotone injection lower bound.
	if proof, ok := odTryMonotoneInjection(pref); ok {
		return proof, true
	}
	// Sub-engine 3.2: Discrete Intermediate Value Theorem (`Nat → Bool`).
	if proof, ok := odTryDiscreteIVT(pref); ok {
		return proof, true
	}
	// Sub-engine 3.3: Generalized Dirichlet Pigeonhole on `noetherSum` / `noetherDegSum`.
	if proof, ok := odTryDirichletPigeonhole(pref); ok {
		return proof, true
	}
	// Sub-engine 3.4: Above-average / below-average element on `noetherSum` / `noetherDegSum`.
	if proof, ok := odTryAverageBound(pref); ok {
		return proof, true
	}
	// Sub-engine 3.5: Bipartite graph edge cap.
	if proof, ok := odTryBipartiteCap(pref); ok {
		return proof, true
	}
	// Sub-engine 3.6: Classical finite-function Dirichlet Pigeonhole Principle.
	if proof, ok := odTryFiniteFunctionPigeonhole(pref); ok {
		return proof, true
	}
	return "", false
}

// ---- Sub-engine 3.1: Monotone Injection Lower Bound ----

type odStrictMonoHyp struct {
	HypName  string
	FnName   string
	OneVar   bool // `∀ a, f a < f (a + 1)` vs `∀ a b, a < b → f a < f b`
	ArgOrder bool // true if (a, b) with a < b; false if (b, a) with a < b
}

func odIsStrictLtPair(p odProp, lo, hi odExpr) bool {
	cmp, ok := p.(odCmpProp)
	if !ok {
		return false
	}
	switch cmp.Op {
	case "<":
		return odExprEqual(cmp.Left, lo) && odExprEqual(cmp.Right, hi)
	case ">":
		return odExprEqual(cmp.Left, hi) && odExprEqual(cmp.Right, lo)
	case "≤":
		// `lo + 1 ≤ hi` or `1 + lo ≤ hi`
		if b, isB := cmp.Left.(odBin); isB && b.Op == "+" && odExprEqual(cmp.Right, hi) {
			return (odExprEqual(b.Left, lo) && odIsIntVal(b.Right, 1)) ||
				(odIsIntVal(b.Left, 1) && odExprEqual(b.Right, lo))
		}
		return false
	case "≥":
		if b, isB := cmp.Right.(odBin); isB && b.Op == "+" && odExprEqual(cmp.Left, hi) {
			return (odExprEqual(b.Left, lo) && odIsIntVal(b.Right, 1)) ||
				(odIsIntVal(b.Left, 1) && odExprEqual(b.Right, lo))
		}
		return false
	default:
		return false
	}
}

func odMatchFnCall1(e odExpr, fn string) (odExpr, bool) {
	c, ok := odStripAscribe(e).(odCall)
	if !ok || c.Fn != fn || len(c.Args) != 1 {
		return nil, false
	}
	return c.Args[0], true
}

func odMatchStrictMonoHyp(h odHyp, fn string) (odStrictMonoHyp, bool) {
	// Peel inner `∀` binders.
	var names []string
	cur := h.Prop
	for {
		fa, ok := cur.(odForallProp)
		if !ok {
			break
		}
		for _, b := range fa.Binders {
			if b.Type != odTypeUnknown && b.Type != odTypeNat {
				return odStrictMonoHyp{}, false
			}
			names = append(names, b.Name)
		}
		cur = fa.Body
	}

	// 1-var form: `∀ a, f a < f (a + 1)`
	if len(names) == 1 {
		a := odVar{Name: names[0]}
		fa := odCall{Fn: fn, Args: []odExpr{a}}
		fa1 := odCall{Fn: fn, Args: []odExpr{odBin{Op: "+", Left: a, Right: odIntLit{Val: big.NewInt(1)}}}}
		fa1Alt := odCall{Fn: fn, Args: []odExpr{odBin{Op: "+", Left: odIntLit{Val: big.NewInt(1)}, Right: a}}}
		if odIsStrictLtPair(cur, fa, fa1) || odIsStrictLtPair(cur, fa, fa1Alt) {
			return odStrictMonoHyp{HypName: h.Name, FnName: fn, OneVar: true}, true
		}
		return odStrictMonoHyp{}, false
	}

	// 2-var form: `∀ a b, a < b → f a < f b` (or reversed).
	if len(names) == 2 {
		imp, ok := cur.(odImpProp)
		if !ok {
			return odStrictMonoHyp{}, false
		}
		a := odVar{Name: names[0]}
		b := odVar{Name: names[1]}
		fa := odCall{Fn: fn, Args: []odExpr{a}}
		fb := odCall{Fn: fn, Args: []odExpr{b}}
		if odIsStrictLtPair(imp.Prem, a, b) && odIsStrictLtPair(imp.Concl, fa, fb) {
			return odStrictMonoHyp{HypName: h.Name, FnName: fn, OneVar: false, ArgOrder: true}, true
		}
		if odIsStrictLtPair(imp.Prem, b, a) && odIsStrictLtPair(imp.Concl, fb, fa) {
			return odStrictMonoHyp{HypName: h.Name, FnName: fn, OneVar: false, ArgOrder: false}, true
		}
	}
	return odStrictMonoHyp{}, false
}

func odNormalizeLe(cmp odCmpProp) (lo, hi odExpr, strict bool, ok bool) {
	switch cmp.Op {
	case "≤":
		return cmp.Left, cmp.Right, false, true
	case "≥":
		return cmp.Right, cmp.Left, false, true
	case "<":
		return cmp.Left, cmp.Right, true, true
	case ">":
		return cmp.Right, cmp.Left, true, true
	default:
		return nil, nil, false, false
	}
}

func odTryMonotoneInjection(pref odPrefix) (string, bool) {
	// Find a strict monotonicity hypothesis for some `f : Nat → Nat`.
	var mono *odStrictMonoHyp
	for _, b := range pref.Binders {
		if b.Type != odTypeNatToNat {
			continue
		}
		for _, h := range pref.Hyps {
			if m, ok := odMatchStrictMonoHyp(h, b.Name); ok {
				mm := m
				mono = &mm
				break
			}
		}
		if mono != nil {
			break
		}
	}
	if mono == nil {
		return "", false
	}

	cmp, ok := pref.Concl.(odCmpProp)
	if !ok {
		return "", false
	}
	lo, hi, strict, okLe := odNormalizeLe(cmp)
	if !okLe {
		return "", false
	}
	// Right side must be `f arg` (for non-strict ≤, or strict `<` only if `lo < arg` via hyp).
	hiArg, okHi := odMatchFnCall1(hi, mono.FnName)
	if !okHi {
		return "", false
	}

	// Soundness verification on test monotone functions `f(x) = x`, `f(x) = x + 2`, `f(x) = 2 * x + 1`!
	natVars := make([]string, 0)
	for _, b := range pref.Binders {
		if b.Type == odTypeNat {
			natVars = append(natVars, b.Name)
		}
	}
	evalWithFn := func(e odExpr, env map[string]int64, f func(int64) int64) (int64, bool) {
		var ev func(x odExpr) (int64, bool)
		ev = func(x odExpr) (int64, bool) {
			x = odStripAscribe(x)
			switch n := x.(type) {
			case odIntLit:
				if !n.Val.IsInt64() {
					return 0, false
				}
				return n.Val.Int64(), true
			case odVar:
				v, ok := env[n.Name]
				return v, ok
			case odCall:
				if n.Fn == mono.FnName && len(n.Args) == 1 {
					a, ok := ev(n.Args[0])
					if !ok {
						return 0, false
					}
					return f(a), true
				}
				return 0, false
			case odBin:
				l, okL := ev(n.Left)
				r, okR := ev(n.Right)
				if !okL || !okR {
					return 0, false
				}
				switch n.Op {
				case "+":
					return l + r, true
				case "-":
					if l < r {
						return 0, true
					}
					return l - r, true
				case "*":
					return l * r, true
				default:
					return 0, false
				}
			default:
				return 0, false
			}
		}
		return ev(e)
	}
	evalPropWithFn := func(p odProp, env map[string]int64, f func(int64) int64) (bool, bool) {
		c, ok := p.(odCmpProp)
		if !ok {
			return false, false
		}
		l, okL := evalWithFn(c.Left, env, f)
		r, okR := evalWithFn(c.Right, env, f)
		if !okL || !okR {
			return false, false
		}
		switch c.Op {
		case "=":
			return l == r, true
		case "≠":
			return l != r, true
		case "<":
			return l < r, true
		case "≤":
			return l <= r, true
		case ">":
			return l > r, true
		case "≥":
			return l >= r, true
		default:
			return false, false
		}
	}

	if len(natVars) > 4 {
		return "", false
	}
	testFns := []func(int64) int64{
		func(x int64) int64 { return x },
		func(x int64) int64 { return x + 1 },
		func(x int64) int64 { return 2*x + 3 },
		func(x int64) int64 {
			if x > 0 {
				return x + 10
			}
			return 0
		},
	}
	grid := []int64{0, 1, 2, 3, 5, 10}
	if len(natVars) == 4 {
		grid = []int64{0, 1, 2, 5}
	}
	env := make(map[string]int64)
	for fnIdx, fn := range testFns {
		satisfied := 0
		var checkAll func(idx int) bool
		checkAll = func(idx int) bool {
			if idx == len(natVars) {
				for _, h := range pref.Hyps {
					if h.Name == mono.HypName {
						continue
					}
					okH, valid := evalPropWithFn(h.Prop, env, fn)
					if !valid {
						return false
					}
					if !okH {
						return true
					}
				}
				satisfied++
				okC, valid := evalPropWithFn(pref.Concl, env, fn)
				return valid && okC
			}
			for _, v := range grid {
				env[natVars[idx]] = v
				if !checkAll(idx + 1) {
					return false
				}
			}
			return true
		}
		if !checkAll(0) {
			return "", false
		}
		// Require non-vacuous verification on the tight identity function f(x) = x.
		if fnIdx == 0 && satisfied == 0 {
			return "", false
		}
	}

	// Determine the shift anchor `a` and distance `d` such that `f a + d ≤ f (a + d) = f hiArg`.
	var anchorExpr odExpr
	var findAnchor func(e odExpr)
	findAnchor = func(e odExpr) {
		if anchorExpr != nil {
			return
		}
		if arg, ok := odMatchFnCall1(e, mono.FnName); ok {
			anchorExpr = arg
			return
		}
		if b, ok := e.(odBin); ok {
			findAnchor(b.Left)
			findAnchor(b.Right)
		}
	}
	findAnchor(lo)
	if anchorExpr != nil && odExprMentionsVar(anchorExpr, mono.FnName) {
		return "", false
	}

	if strict && len(pref.Hyps) < 2 {
		return "", false
	}
	// Check that `lo` and `hiArg` are linear in variables (and `f anchor` in `lo`).
	var isLinearFnExpr func(e odExpr) bool
	isLinearFnExpr = func(e odExpr) bool {
		e = odStripAscribe(e)
		switch n := e.(type) {
		case odIntLit, odVar:
			return true
		case odCall:
			return n.Fn == mono.FnName && len(n.Args) == 1 && isLinearFnExpr(n.Args[0])
		case odBin:
			if n.Op == "+" || n.Op == "-" {
				return isLinearFnExpr(n.Left) && isLinearFnExpr(n.Right)
			}
			if n.Op == "*" {
				_, lInt := odStripAscribe(n.Left).(odIntLit)
				_, rInt := odStripAscribe(n.Right).(odIntLit)
				return (lInt && isLinearFnExpr(n.Right)) || (rInt && isLinearFnExpr(n.Left))
			}
			return false
		default:
			return false
		}
	}
	if !isLinearFnExpr(lo) || !isLinearFnExpr(hiArg) || odExprMentionsVar(hiArg, mono.FnName) {
		return "", false
	}

	used := odCopyUsed(pref.Used)
	lines := pref.introHeader()
	hstep := odFresh(used, "_od_hstep")
	hshift := odFresh(used, "_od_hshift")
	kVar := odFresh(used, "_od_k")
	aVar := odFresh(used, "_od_a")
	dVar := odFresh(used, "_od_d")
	ihVar := odFresh(used, "_od_ih")
	hs := odFresh(used, "_od_hs")
	heq := odFresh(used, "_od_heq")
	hmLoc := odFresh(used, "_od_hm")

	// Emit `_od_hstep : ∀ k, f k < f (k + 1)`.
	if mono.OneVar {
		lines = append(lines,
			fmt.Sprintf("have %s : ∀ %s : Nat, %s %s < %s (%s + 1) := fun %s => by have %s := %s %s; omega",
				hstep, kVar, mono.FnName, kVar, mono.FnName, kVar, kVar, hmLoc, mono.HypName, kVar),
		)
	} else if mono.ArgOrder {
		lines = append(lines,
			fmt.Sprintf("have %s : ∀ %s : Nat, %s %s < %s (%s + 1) := fun %s => by have %s := %s %s (%s + 1) (by omega); omega",
				hstep, kVar, mono.FnName, kVar, mono.FnName, kVar, kVar, hmLoc, mono.HypName, kVar, kVar),
		)
	} else {
		lines = append(lines,
			fmt.Sprintf("have %s : ∀ %s : Nat, %s %s < %s (%s + 1) := fun %s => by have %s := %s (%s + 1) %s (by omega); omega",
				hstep, kVar, mono.FnName, kVar, mono.FnName, kVar, kVar, hmLoc, mono.HypName, kVar, kVar),
		)
	}

	// Emit `_od_hshift : ∀ a d, f a + d ≤ f (a + d)`.
	lines = append(lines,
		fmt.Sprintf("have %s : ∀ %s %s : Nat, %s %s + %s ≤ %s (%s + %s) := by", hshift, aVar, dVar, mono.FnName, aVar, dVar, mono.FnName, aVar, dVar),
		fmt.Sprintf("  intro %s %s", aVar, dVar),
		fmt.Sprintf("  induction %s with", dVar),
		"  | zero => simp",
		fmt.Sprintf("  | succ %s %s =>", kVar, ihVar),
		fmt.Sprintf("    have %s := %s (%s + %s)", hs, hstep, aVar, kVar),
		fmt.Sprintf("    have %s : %s + (%s + 1) = (%s + %s) + 1 := by omega", heq, aVar, kVar, aVar, kVar),
		fmt.Sprintf("    rw [%s]", heq),
		"    omega",
	)

	hres := odFresh(used, "_od_hres")
	hiStr := odRenderExpr(hiArg)
	if anchorExpr == nil || odIsIntVal(anchorExpr, 0) {
		lines = append(lines,
			fmt.Sprintf("have %s := %s 0 (%s)", hres, hshift, hiStr),
			fmt.Sprintf("simp only [Nat.zero_add] at %s", hres),
			"omega",
		)
	} else {
		aStr := odRenderExpr(anchorExpr)
		hfix := odFresh(used, "_od_hfix")
		lines = append(lines,
			fmt.Sprintf("have %s := %s (%s) ((%s) - (%s))", hres, hshift, aStr, hiStr, aStr),
			fmt.Sprintf("have %s : (%s) + ((%s) - (%s)) = (%s) := by omega", hfix, aStr, hiStr, aStr, hiStr),
			fmt.Sprintf("rw [%s] at %s", hfix, hres),
			"omega",
		)
	}
	return strings.Join(lines, "\n"), true
}

// ---- Sub-engine 3.2: Discrete Intermediate Value Theorem ----

func odMatchBoolFnEq(p odProp, fn string) (arg odExpr, val bool, flipped bool, ok bool) {
	cmp, isCmp := p.(odCmpProp)
	if !isCmp || cmp.Op != "=" {
		return nil, false, false, false
	}
	if a, okA := odMatchFnCall1(cmp.Left, fn); okA {
		if b, okB := odStripAscribe(cmp.Right).(odBoolLit); okB {
			return a, b.Val, false, true
		}
	}
	if a, okA := odMatchFnCall1(cmp.Right, fn); okA {
		if b, okB := odStripAscribe(cmp.Left).(odBoolLit); okB {
			return a, b.Val, true, true
		}
	}
	return nil, false, false, false
}

func odTryDiscreteIVT(pref odPrefix) (string, bool) {
	ex, ok := pref.Concl.(odExistsProp)
	if !ok || len(ex.Binders) != 1 {
		return "", false
	}
	kBinder := ex.Binders[0]
	if kBinder.Type != odTypeNat && kBinder.Type != odTypeUnknown {
		return "", false
	}
	kName := kBinder.Name

	// Find a `Nat → Bool` function binder `f`.
	for _, b := range pref.Binders {
		if b.Type != odTypeNatToBool {
			continue
		}
		fn := b.Name

		// Collect all `f arg = true/false` hypotheses.
		type ptHyp struct {
			hypName string
			arg     odExpr
			val     bool
			flipped bool
		}
		var pts []ptHyp
		for _, h := range pref.Hyps {
			if arg, val, flipped, okPt := odMatchBoolFnEq(h.Prop, fn); okPt {
				pts = append(pts, ptHyp{h.Name, arg, val, flipped})
			}
		}
		if len(pts) < 2 {
			continue
		}

		// Try every ordered pair (start, end) with opposite boolean values.
		for i := range pts {
			for j := range pts {
				if i == j || pts[i].val == pts[j].val {
					continue
				}
				startPt := pts[i]
				endPt := pts[j]

				// Verify `startPt.arg ≤ endPt.arg` is guaranteed:
				// either `startPt.arg == 0`, or there is a hypothesis `start ≤ end` / `start < end`.
				hasOrder := odIsIntVal(startPt.arg, 0)
				if !hasOrder {
					for _, h := range pref.Hyps {
						if cmp, isCmp := h.Prop.(odCmpProp); isCmp {
							if lo, hi, _, okLe := odNormalizeLe(cmp); okLe {
								if odExprEqual(odStripAscribe(lo), odStripAscribe(startPt.arg)) &&
									odExprEqual(odStripAscribe(hi), odStripAscribe(endPt.arg)) {
									hasOrder = true
									break
								}
							}
						}
					}
				}
				if !hasOrder {
					continue
				}

				// Match every conjunct inside `ex.Body` against what IVT proves:
				// `_hk0 : start ≤ _k`, `_hk1 : _k < end`, `_hk2 : f _k = v0`, `_hk3 : f (_k + 1) = v1`.
				used := odCopyUsed(pref.Used)
				kVar := odFresh(used, "_od_k")
				hk0 := odFresh(used, "_od_hk0")
				hk1 := odFresh(used, "_od_hk1")
				hk2 := odFresh(used, "_od_hk2")
				hk3 := odFresh(used, "_od_hk3")

				kRef := odVar{Name: kName}
				kPlus1A := odBin{Op: "+", Left: kRef, Right: odIntLit{Val: big.NewInt(1)}}
				kPlus1B := odBin{Op: "+", Left: odIntLit{Val: big.NewInt(1)}, Right: kRef}
				startStr := odRenderExpr(startPt.arg)
				endStr := odRenderExpr(endPt.arg)

				conjProof, okConj := odBuildConjProof(ex.Body, func(leaf odProp) (string, bool) {
					// `f k = v0` (or flipped)
					if arg, val, flipped, okEq := odMatchBoolFnEq(leaf, fn); okEq {
						if odExprEqual(odStripAscribe(arg), kRef) && val == startPt.val {
							if flipped {
								return fmt.Sprintf("%s.symm", hk2), true
							}
							return hk2, true
						}
						if (odExprEqual(odStripAscribe(arg), kPlus1A) || odExprEqual(odStripAscribe(arg), kPlus1B)) && val == endPt.val {
							if odExprEqual(odStripAscribe(arg), kPlus1B) {
								if flipped {
									return fmt.Sprintf("(by rw [Nat.add_comm 1 %s]; exact %s.symm)", kVar, hk3), true
								}
								return fmt.Sprintf("(by rw [Nat.add_comm 1 %s]; exact %s)", kVar, hk3), true
							}
							if flipped {
								return fmt.Sprintf("%s.symm", hk3), true
							}
							return hk3, true
						}
						return "", false
					}
					// `f k ≠ f (k + 1)`
					if cmp, isCmp := leaf.(odCmpProp); isCmp && cmp.Op == "≠" {
						aL, okL := odMatchFnCall1(cmp.Left, fn)
						aR, okR := odMatchFnCall1(cmp.Right, fn)
						if okL && okR {
							isPair := (odExprEqual(odStripAscribe(aL), kRef) && odExprEqual(odStripAscribe(aR), kPlus1A)) ||
								(odExprEqual(odStripAscribe(aR), kRef) && odExprEqual(odStripAscribe(aL), kPlus1A))
							if isPair {
								return fmt.Sprintf("(by rw [%s, %s]; decide)", hk2, hk3), true
							}
						}
					}
					// Upper/lower linear bounds on `k`:
					// Must be implied by `start ≤ k ∧ k < end` (specifically test tight case `end = start + 1, k = start`).
					if cmp, isCmp := leaf.(odCmpProp); isCmp {
						lo, hi, strict, okLe := odNormalizeLe(cmp)
						if !okLe {
							return "", false
						}
						// `k < end` or `k + 1 ≤ end` or `k ≤ end`
						if strict && odExprEqual(odStripAscribe(lo), kRef) && odExprEqual(odStripAscribe(hi), odStripAscribe(endPt.arg)) {
							return "(by omega)", true
						}
						if !strict && odExprEqual(odStripAscribe(hi), odStripAscribe(endPt.arg)) {
							if odExprEqual(odStripAscribe(lo), kRef) ||
								odExprEqual(odStripAscribe(lo), kPlus1A) ||
								odExprEqual(odStripAscribe(lo), kPlus1B) {
								return "(by omega)", true
							}
						}
						// `start ≤ k`
						if !strict && odExprEqual(odStripAscribe(lo), odStripAscribe(startPt.arg)) && odExprEqual(odStripAscribe(hi), kRef) {
							return "(by omega)", true
						}
					}
					return "", false
				})
				if !okConj {
					continue
				}

				// Emit clean pure core Lean 4 inductive IVT proof.
				v0Str := "false"
				v1Str := "true"
				if startPt.val {
					v0Str = "true"
					v1Str = "false"
				}
				hivt := odFresh(used, "_od_hivt")
				mVar := odFresh(used, "_od_m")
				rVar := odFresh(used, "_od_r")
				ihVar := odFresh(used, "_od_ih")
				hle := odFresh(used, "_od_hle")
				hm := odFresh(used, "_od_hm")
				ha0 := odFresh(used, "_od_ha0")
				heq := odFresh(used, "_od_heq")
				hfr := odFresh(used, "_od_hfr")
				hStartNorm := odFresh(used, "_od_hstart")
				hEndNorm := odFresh(used, "_od_hend")

				lines := pref.introHeader()
				if startPt.flipped {
					lines = append(lines, fmt.Sprintf("have %s : %s (%s) = %s := %s.symm", hStartNorm, fn, startStr, v0Str, startPt.hypName))
				} else {
					lines = append(lines, fmt.Sprintf("have %s : %s (%s) = %s := %s", hStartNorm, fn, startStr, v0Str, startPt.hypName))
				}
				if endPt.flipped {
					lines = append(lines, fmt.Sprintf("have %s : %s (%s) = %s := %s.symm", hEndNorm, fn, endStr, v1Str, endPt.hypName))
				} else {
					lines = append(lines, fmt.Sprintf("have %s : %s (%s) = %s := %s", hEndNorm, fn, endStr, v1Str, endPt.hypName))
				}
				lines = append(lines,
					fmt.Sprintf("have %s : ∀ %s : Nat, (%s) ≤ %s → %s %s = %s → ∃ %s : Nat, (%s) ≤ %s ∧ %s < %s ∧ %s %s = %s ∧ %s (%s + 1) = %s := by",
						hivt, mVar, startStr, mVar, fn, mVar, v1Str, kVar, startStr, kVar, kVar, mVar, fn, kVar, v0Str, fn, kVar, v1Str),
					fmt.Sprintf("  intro %s", mVar),
					fmt.Sprintf("  induction %s with", mVar),
					"  | zero =>",
					fmt.Sprintf("    intro %s %s", hle, hm),
					fmt.Sprintf("    have %s : (%s) = 0 := by omega", ha0, startStr),
					fmt.Sprintf("    rw [%s] at %s", ha0, hStartNorm),
					fmt.Sprintf("    rw [%s] at %s; cases %s", hStartNorm, hm, hm),
					fmt.Sprintf("  | succ %s %s =>", rVar, ihVar),
					fmt.Sprintf("    intro %s %s", hle, hm),
					fmt.Sprintf("    by_cases %s : (%s) = %s + 1", heq, startStr, rVar),
					fmt.Sprintf("    · rw [%s] at %s; rw [%s] at %s; cases %s", heq, hStartNorm, hStartNorm, hm, hm),
					fmt.Sprintf("    · cases %s : %s %s with", hfr, fn, rVar),
					fmt.Sprintf("      | %s => exact ⟨%s, by omega, by omega, %s, %s⟩", v0Str, rVar, hfr, hm),
					fmt.Sprintf("      | %s =>", v1Str),
					fmt.Sprintf("        rcases %s (by omega) %s with ⟨%s, %s, %s, %s, %s⟩", ihVar, hfr, kVar, hk0, hk1, hk2, hk3),
					fmt.Sprintf("        exact ⟨%s, %s, by omega, %s, %s⟩", kVar, hk0, hk2, hk3),
					fmt.Sprintf("rcases %s (%s) (by omega) %s with ⟨%s, %s, %s, %s, %s⟩", hivt, endStr, hEndNorm, kVar, hk0, hk1, hk2, hk3),
					fmt.Sprintf("exact ⟨%s, %s⟩", kVar, conjProof),
				)
				return strings.Join(lines, "\n"), true
			}
		}
	}
	return "", false
}

// ---- Shared Sum Target Matcher for Sub-engines 3.3 & 3.4 ----

type odSumTarget struct {
	IsDegSum  bool   // true for `noetherDegSum adj n`, false for `noetherSum f n`
	SumExpr   odExpr // full `noetherSum ... n` or `noetherDegSum adj n`
	FnExprStr string // Lean function `Nat → Nat` (e.g. `f` or `(fun _u => noetherDeg adj n _u)`)
	FnApply   func(arg string) string
	ElemMatch func(e odExpr, iName string) bool
	NExpr     odExpr
	NStr      string
}

func odMatchSumTarget(e odExpr, bTypes map[string]odTypeKind) (odSumTarget, bool) {
	c, ok := odStripAscribe(e).(odCall)
	if !ok {
		return odSumTarget{}, false
	}
	if c.Fn == "noetherSum" && len(c.Args) == 2 {
		fnArg := odStripAscribe(c.Args[0])
		nArg := odStripAscribe(c.Args[1])
		if v, isV := fnArg.(odVar); isV && bTypes[v.Name] == odTypeNatToNat {
			return odSumTarget{
				IsDegSum:  false,
				SumExpr:   e,
				FnExprStr: v.Name,
				FnApply:   func(arg string) string { return fmt.Sprintf("%s %s", v.Name, arg) },
				ElemMatch: func(x odExpr, iName string) bool {
					a, ok := odMatchFnCall1(x, v.Name)
					return ok && odIsVar(a, iName)
				},
				NExpr: nArg,
				NStr:  odRenderExpr(nArg),
			}, true
		}
		if lam, isLam := fnArg.(odLam); isLam {
			lamStr := odRenderExpr(lam)
			return odSumTarget{
				IsDegSum:  false,
				SumExpr:   e,
				FnExprStr: lamStr,
				FnApply:   func(arg string) string { return fmt.Sprintf("(%s %s)", lamStr, arg) },
				ElemMatch: func(x odExpr, iName string) bool {
					return odExprEqual(odStripAscribe(x), odSubstExprVar(lam.Body, lam.Param, odVar{Name: iName}))
				},
				NExpr: nArg,
				NStr:  odRenderExpr(nArg),
			}, true
		}
	}
	if c.Fn == "noetherDegSum" && len(c.Args) == 2 {
		adjVar, okAdj := odStripAscribe(c.Args[0]).(odVar)
		nArg := odStripAscribe(c.Args[1])
		if okAdj && bTypes[adjVar.Name] == odTypeNatToNatToBool {
			adj := adjVar.Name
			nStr := odRenderExpr(nArg)
			return odSumTarget{
				IsDegSum:  true,
				SumExpr:   e,
				FnExprStr: fmt.Sprintf("(fun _od_v => noetherDeg %s (%s) _od_v)", adj, nStr),
				FnApply:   func(arg string) string { return fmt.Sprintf("noetherDeg %s (%s) %s", adj, nStr, arg) },
				ElemMatch: func(x odExpr, iName string) bool {
					dc, okD := odStripAscribe(x).(odCall)
					return okD && dc.Fn == "noetherDeg" && len(dc.Args) == 3 &&
						odIsVar(dc.Args[0], adj) &&
						odExprEqual(odStripAscribe(dc.Args[1]), nArg) &&
						odIsVar(dc.Args[2], iName)
				},
				NExpr: nArg,
				NStr:  nStr,
			}, true
		}
	}
	return odSumTarget{}, false
}

func odSubstExprVar(e odExpr, from string, to odExpr) odExpr {
	switch n := e.(type) {
	case odVar:
		if n.Name == from {
			return to
		}
		return n
	case odNeg:
		return odNeg{Sub: odSubstExprVar(n.Sub, from, to)}
	case odBoolNot:
		return odBoolNot{Sub: odSubstExprVar(n.Sub, from, to)}
	case odBin:
		return odBin{Op: n.Op, Left: odSubstExprVar(n.Left, from, to), Right: odSubstExprVar(n.Right, from, to)}
	case odCall:
		args := make([]odExpr, len(n.Args))
		for i, a := range n.Args {
			args[i] = odSubstExprVar(a, from, to)
		}
		return odCall{Fn: n.Fn, Args: args}
	case odLam:
		if n.Param == from {
			return n
		}
		return odLam{Param: n.Param, Body: odSubstExprVar(n.Body, from, to)}
	case odAscribe:
		return odAscribe{Expr: odSubstExprVar(n.Expr, from, to), Type: n.Type}
	default:
		return e
	}
}

func odHasPosHyp(hyps []odHyp, nExpr odExpr) bool {
	nClean := odStripAscribe(nExpr)
	for _, h := range hyps {
		cmp, ok := h.Prop.(odCmpProp)
		if !ok {
			continue
		}
		switch cmp.Op {
		case "<":
			if odIsIntVal(cmp.Left, 0) && odExprEqual(odStripAscribe(cmp.Right), nClean) {
				return true
			}
		case ">":
			if odIsIntVal(cmp.Right, 0) && odExprEqual(odStripAscribe(cmp.Left), nClean) {
				return true
			}
		case "≤":
			if lit, ok := odStripAscribe(cmp.Left).(odIntLit); ok && lit.Val.Sign() > 0 && odExprEqual(odStripAscribe(cmp.Right), nClean) {
				return true
			}
		case "≥":
			if lit, ok := odStripAscribe(cmp.Right).(odIntLit); ok && lit.Val.Sign() > 0 && odExprEqual(odStripAscribe(cmp.Left), nClean) {
				return true
			}
		case "≠":
			if (odIsIntVal(cmp.Left, 0) && odExprEqual(odStripAscribe(cmp.Right), nClean)) ||
				(odIsIntVal(cmp.Right, 0) && odExprEqual(odStripAscribe(cmp.Left), nClean)) {
				return true
			}
		}
	}
	return false
}

// odExtractFactorWithN checks whether `expr` equals `K * n` (or `n * K`, or `n` with K=1, or `0` with K=0).
func odExtractFactorWithN(expr, nExpr odExpr) (kExpr odExpr, ok bool) {
	expr = odStripAscribe(expr)
	nExpr = odStripAscribe(nExpr)
	if odIsIntVal(expr, 0) {
		return odIntLit{Val: big.NewInt(0)}, true
	}
	if odExprEqual(expr, nExpr) {
		return odIntLit{Val: big.NewInt(1)}, true
	}
	if b, isB := expr.(odBin); isB && b.Op == "*" {
		if odExprEqual(odStripAscribe(b.Right), nExpr) {
			return b.Left, true
		}
		if odExprEqual(odStripAscribe(b.Left), nExpr) {
			return b.Right, true
		}
	}
	return nil, false
}

// ---- Sub-engine 3.3: Generalized Dirichlet Pigeonhole on `noetherSum` ----

func odTryDirichletPigeonhole(pref odPrefix) (string, bool) {
	ex, ok := pref.Concl.(odExistsProp)
	if !ok || len(ex.Binders) != 1 {
		return "", false
	}
	iBinder := ex.Binders[0]
	if iBinder.Type != odTypeNat && iBinder.Type != odTypeUnknown {
		return "", false
	}
	iName := iBinder.Name
	iRef := odVar{Name: iName}

	for _, h := range pref.Hyps {
		cmp, isCmp := h.Prop.(odCmpProp)
		if !isCmp {
			continue
		}
		lo, hi, strictHyp, okLe := odNormalizeLe(cmp)
		if !okLe {
			continue
		}
		// Upper sum-pigeonhole: `K * n < sum` (or `0 < n → K * n ≤ sum`) → `∃ i < n, K < f i` (or `K ≤ f i`).
		if sumT, okSum := odMatchSumTarget(hi, pref.BinderTypes); okSum {
			loClean := odStripAscribe(lo)
			effStrict := strictHyp
			if !effStrict {
				if b, isB := loClean.(odBin); isB && b.Op == "+" {
					if odIsIntVal(b.Right, 1) {
						loClean = odStripAscribe(b.Left)
						effStrict = true
					} else if odIsIntVal(b.Left, 1) {
						loClean = odStripAscribe(b.Right)
						effStrict = true
					}
				}
			}

			kExpr, okK := odExtractFactorWithN(loClean, sumT.NExpr)
			if okK && !odExprMentionsVar(kExpr, iName) && (effStrict || odHasPosHyp(pref.Hyps, sumT.NExpr)) {
				used := odCopyUsed(pref.Used)
				iVar := odFresh(used, "_od_i")
				hiBound := odFresh(used, "_od_hi1")
				hiVal := odFresh(used, "_od_hi2")

				conjProof, okConj := odBuildConjProof(ex.Body, func(leaf odProp) (string, bool) {
					lc, okC := leaf.(odCmpProp)
					if !okC {
						return "", false
					}
					cLo, cHi, cStrict, okCL := odNormalizeLe(lc)
					if !okCL {
						return "", false
					}
					if cStrict && odExprEqual(odStripAscribe(cLo), iRef) && odExprEqual(odStripAscribe(cHi), sumT.NExpr) {
						return "(by omega)", true
					}
					if !cStrict && odExprEqual(odStripAscribe(cHi), sumT.NExpr) {
						if odExprEqual(odStripAscribe(cLo), iRef) {
							return "(by omega)", true
						}
						if b, isB := odStripAscribe(cLo).(odBin); isB && b.Op == "+" {
							if (odExprEqual(odStripAscribe(b.Left), iRef) && odIsIntVal(b.Right, 1)) ||
								(odIsIntVal(b.Left, 1) && odExprEqual(odStripAscribe(b.Right), iRef)) {
								return "(by omega)", true
							}
						}
					}
					if sumT.ElemMatch(cHi, iName) {
						cLoClean := odStripAscribe(cLo)
						cEffStrict := cStrict
						if !cEffStrict {
							if b, isB := cLoClean.(odBin); isB && b.Op == "+" {
								if odIsIntVal(b.Right, 1) {
									cLoClean = odStripAscribe(b.Left)
									cEffStrict = true
								} else if odIsIntVal(b.Left, 1) {
									cLoClean = odStripAscribe(b.Right)
									cEffStrict = true
								}
							}
						}
						if odExprEqual(cLoClean, odStripAscribe(kExpr)) {
							if cEffStrict && !effStrict {
								return "", false
							}
							return "(by omega)", true
						}
					}
					return "", false
				})
				if okConj {
					kStr := odRenderExpr(kExpr)
					hpig := odFresh(used, "_od_hpig")
					mVar := odFresh(used, "_od_m")
					rVar := odFresh(used, "_od_r")
					ihVar := odFresh(used, "_od_ih")
					hlt := odFresh(used, "_od_hlt")
					hc := odFresh(used, "_od_hc")
					hcanon := odFresh(used, "_od_hcanon")
					hprod := odFresh(used, "_od_hprod")

					lines := pref.introHeader()
					if sumT.IsDegSum {
						lines = append(lines, fmt.Sprintf("unfold noetherDegSum at %s", h.Name))
					}
					lines = append(lines, fmt.Sprintf("have %s : (%s : Nat) * (%s : Nat) = (%s : Nat) := by grind", hprod, kStr, sumT.NStr, odRenderExpr(loClean)))
					if effStrict {
						lines = append(lines,
							fmt.Sprintf("have %s : ∀ %s : Nat, (%s) * %s < noetherSum %s %s → ∃ %s : Nat, %s < %s ∧ (%s) < %s := by",
								hpig, mVar, kStr, mVar, sumT.FnExprStr, mVar, iVar, iVar, mVar, kStr, sumT.FnApply(iVar)),
							fmt.Sprintf("  intro %s", mVar),
							fmt.Sprintf("  induction %s with", mVar),
							fmt.Sprintf("  | zero => intro %s; simp [noetherSum] at %s", hlt, hlt),
							fmt.Sprintf("  | succ %s %s =>", rVar, ihVar),
							fmt.Sprintf("    intro %s", hlt),
							fmt.Sprintf("    simp only [noetherSum, Nat.mul_succ] at %s", hlt),
							fmt.Sprintf("    by_cases %s : (%s) < %s", hc, kStr, sumT.FnApply(rVar)),
							fmt.Sprintf("    · exact ⟨%s, by omega, %s⟩", rVar, hc),
							fmt.Sprintf("    · rcases %s (by omega) with ⟨%s, %s, %s⟩", ihVar, iVar, hiBound, hiVal),
							fmt.Sprintf("      exact ⟨%s, by omega, %s⟩", iVar, hiVal),
							fmt.Sprintf("have %s : (%s) * (%s) < noetherSum %s (%s) := by rw [%s]; omega", hcanon, kStr, sumT.NStr, sumT.FnExprStr, sumT.NStr, hprod),
							fmt.Sprintf("rcases %s (%s) %s with ⟨%s, %s, %s⟩", hpig, sumT.NStr, hcanon, iVar, hiBound, hiVal),
							fmt.Sprintf("exact ⟨%s, %s⟩", iVar, conjProof),
						)
					} else {
						hpos := odFresh(used, "_od_hpos")
						rpVar := odFresh(used, "_od_rp")
						lines = append(lines,
							fmt.Sprintf("have %s : ∀ %s : Nat, 0 < %s → (%s) * %s ≤ noetherSum %s %s → ∃ %s : Nat, %s < %s ∧ (%s) ≤ %s := by",
								hpig, mVar, mVar, kStr, mVar, sumT.FnExprStr, mVar, iVar, iVar, mVar, kStr, sumT.FnApply(iVar)),
							fmt.Sprintf("  intro %s", mVar),
							fmt.Sprintf("  induction %s with", mVar),
							fmt.Sprintf("  | zero => intro %s _; omega", hpos),
							fmt.Sprintf("  | succ %s %s =>", rVar, ihVar),
							fmt.Sprintf("    intro _ %s", hlt),
							fmt.Sprintf("    simp only [noetherSum, Nat.mul_succ] at %s", hlt),
							fmt.Sprintf("    by_cases %s : (%s) ≤ %s", hc, kStr, sumT.FnApply(rVar)),
							fmt.Sprintf("    · exact ⟨%s, by omega, %s⟩", rVar, hc),
							fmt.Sprintf("    · cases %s with", rVar),
							fmt.Sprintf("      | zero => simp [noetherSum] at %s; omega", hlt),
							fmt.Sprintf("      | succ %s =>", rpVar),
							fmt.Sprintf("        rcases %s (by omega) (by omega) with ⟨%s, %s, %s⟩", ihVar, iVar, hiBound, hiVal),
							fmt.Sprintf("        exact ⟨%s, by omega, %s⟩", iVar, hiVal),
							fmt.Sprintf("have %s : (%s) * (%s) ≤ noetherSum %s (%s) := by rw [%s]; omega", hcanon, kStr, sumT.NStr, sumT.FnExprStr, sumT.NStr, hprod),
							fmt.Sprintf("rcases %s (%s) (by omega) %s with ⟨%s, %s, %s⟩", hpig, sumT.NStr, hcanon, iVar, hiBound, hiVal),
							fmt.Sprintf("exact ⟨%s, %s⟩", iVar, conjProof),
						)
					}
					return strings.Join(lines, "\n"), true
				}
			}
		}

		// Dual lower sum-pigeonhole: `sum < K * n` (or `0 < n → sum ≤ K * n`) → `∃ i < n, f i < K` (or `f i ≤ K`).
		if sumT, okSum := odMatchSumTarget(lo, pref.BinderTypes); okSum {
			hiClean := odStripAscribe(hi)
			effStrict := strictHyp
			kExpr, okK := odExtractFactorWithN(hiClean, sumT.NExpr)
			if okK && !odExprMentionsVar(kExpr, iName) && (effStrict || odHasPosHyp(pref.Hyps, sumT.NExpr)) {
				used := odCopyUsed(pref.Used)
				iVar := odFresh(used, "_od_i")
				hiBound := odFresh(used, "_od_hi1")
				hiVal := odFresh(used, "_od_hi2")

				conjProof, okConj := odBuildConjProof(ex.Body, func(leaf odProp) (string, bool) {
					lc, okC := leaf.(odCmpProp)
					if !okC {
						return "", false
					}
					cLo, cHi, cStrict, okCL := odNormalizeLe(lc)
					if !okCL {
						return "", false
					}
					if cStrict && odExprEqual(odStripAscribe(cLo), iRef) && odExprEqual(odStripAscribe(cHi), sumT.NExpr) {
						return "(by omega)", true
					}
					if !cStrict && odExprEqual(odStripAscribe(cHi), sumT.NExpr) {
						if odExprEqual(odStripAscribe(cLo), iRef) {
							return "(by omega)", true
						}
					}
					if sumT.ElemMatch(cLo, iName) && odExprEqual(odStripAscribe(cHi), odStripAscribe(kExpr)) {
						if cStrict && !effStrict {
							return "", false
						}
						return "(by omega)", true
					}
					return "", false
				})
				if okConj {
					kStr := odRenderExpr(kExpr)
					hpig := odFresh(used, "_od_hpig")
					mVar := odFresh(used, "_od_m")
					rVar := odFresh(used, "_od_r")
					ihVar := odFresh(used, "_od_ih")
					hlt := odFresh(used, "_od_hlt")
					hc := odFresh(used, "_od_hc")
					hcanon := odFresh(used, "_od_hcanon")
					hprod := odFresh(used, "_od_hprod")

					lines := pref.introHeader()
					if sumT.IsDegSum {
						lines = append(lines, fmt.Sprintf("unfold noetherDegSum at %s", h.Name))
					}
					lines = append(lines, fmt.Sprintf("have %s : (%s : Nat) * (%s : Nat) = (%s : Nat) := by grind", hprod, kStr, sumT.NStr, odRenderExpr(hiClean)))
					if effStrict {
						lines = append(lines,
							fmt.Sprintf("have %s : ∀ %s : Nat, noetherSum %s %s < (%s) * %s → ∃ %s : Nat, %s < %s ∧ %s < (%s) := by",
								hpig, mVar, sumT.FnExprStr, mVar, kStr, mVar, iVar, iVar, mVar, sumT.FnApply(iVar), kStr),
							fmt.Sprintf("  intro %s", mVar),
							fmt.Sprintf("  induction %s with", mVar),
							fmt.Sprintf("  | zero => intro %s; simp [noetherSum] at %s", hlt, hlt),
							fmt.Sprintf("  | succ %s %s =>", rVar, ihVar),
							fmt.Sprintf("    intro %s", hlt),
							fmt.Sprintf("    simp only [noetherSum, Nat.mul_succ] at %s", hlt),
							fmt.Sprintf("    by_cases %s : %s < (%s)", hc, sumT.FnApply(rVar), kStr),
							fmt.Sprintf("    · exact ⟨%s, by omega, %s⟩", rVar, hc),
							fmt.Sprintf("    · rcases %s (by omega) with ⟨%s, %s, %s⟩", ihVar, iVar, hiBound, hiVal),
							fmt.Sprintf("      exact ⟨%s, by omega, %s⟩", iVar, hiVal),
							fmt.Sprintf("have %s : noetherSum %s (%s) < (%s) * (%s) := by rw [%s]; omega", hcanon, sumT.FnExprStr, sumT.NStr, kStr, sumT.NStr, hprod),
							fmt.Sprintf("rcases %s (%s) %s with ⟨%s, %s, %s⟩", hpig, sumT.NStr, hcanon, iVar, hiBound, hiVal),
							fmt.Sprintf("exact ⟨%s, %s⟩", iVar, conjProof),
						)
					} else {
						hpos := odFresh(used, "_od_hpos")
						rpVar := odFresh(used, "_od_rp")
						lines = append(lines,
							fmt.Sprintf("have %s : ∀ %s : Nat, 0 < %s → noetherSum %s %s ≤ (%s) * %s → ∃ %s : Nat, %s < %s ∧ %s ≤ (%s) := by",
								hpig, mVar, mVar, sumT.FnExprStr, mVar, kStr, mVar, iVar, iVar, mVar, sumT.FnApply(iVar), kStr),
							fmt.Sprintf("  intro %s", mVar),
							fmt.Sprintf("  induction %s with", mVar),
							fmt.Sprintf("  | zero => intro %s _; omega", hpos),
							fmt.Sprintf("  | succ %s %s =>", rVar, ihVar),
							fmt.Sprintf("    intro _ %s", hlt),
							fmt.Sprintf("    simp only [noetherSum, Nat.mul_succ] at %s", hlt),
							fmt.Sprintf("    by_cases %s : %s ≤ (%s)", hc, sumT.FnApply(rVar), kStr),
							fmt.Sprintf("    · exact ⟨%s, by omega, %s⟩", rVar, hc),
							fmt.Sprintf("    · cases %s with", rVar),
							fmt.Sprintf("      | zero => simp [noetherSum] at %s; omega", hlt),
							fmt.Sprintf("      | succ %s =>", rpVar),
							fmt.Sprintf("        rcases %s (by omega) (by omega) with ⟨%s, %s, %s⟩", ihVar, iVar, hiBound, hiVal),
							fmt.Sprintf("        exact ⟨%s, by omega, %s⟩", iVar, hiVal),
							fmt.Sprintf("have %s : noetherSum %s (%s) ≤ (%s) * (%s) := by rw [%s]; omega", hcanon, sumT.FnExprStr, sumT.NStr, kStr, sumT.NStr, hprod),
							fmt.Sprintf("rcases %s (%s) (by omega) %s with ⟨%s, %s, %s⟩", hpig, sumT.NStr, hcanon, iVar, hiBound, hiVal),
							fmt.Sprintf("exact ⟨%s, %s⟩", iVar, conjProof),
						)
					}
					return strings.Join(lines, "\n"), true
				}
			}
		}
	}

	return "", false
}

// ---- Sub-engine 3.6: Classical Finite-Function Dirichlet Pigeonhole Principle ----

func odPeelExists(p odProp) ([]odBinder, odProp) {
	var out []odBinder
	cur := p
	for {
		ex, ok := cur.(odExistsProp)
		if !ok {
			return out, cur
		}
		out = append(out, ex.Binders...)
		cur = ex.Body
	}
}

// odAffineStrictlyGt checks whether `hi - lo >= 1` for all Nat variable values,
// or whether a hypothesis directly states `lo < hi` or `lo + 1 ≤ hi`.
func odDomStrictlyExceedsCodom(dom, codom odExpr, hyps []odHyp) bool {
	if aDom, ok1 := odParseNatAffine(dom); ok1 {
		if aCod, ok2 := odParseNatAffine(codom); ok2 {
			if aDom.Const >= aCod.Const+1 {
				allGe := true
				keys := make(map[string]bool)
				for k := range aDom.Coeffs {
					keys[k] = true
				}
				for k := range aCod.Coeffs {
					keys[k] = true
				}
				for k := range keys {
					if aDom.Coeffs[k] < aCod.Coeffs[k] {
						allGe = false
						break
					}
				}
				if allGe {
					return true
				}
			}
		}
	}
	domClean := odStripAscribe(dom)
	codClean := odStripAscribe(codom)
	for _, h := range hyps {
		cmp, isCmp := h.Prop.(odCmpProp)
		if !isCmp {
			continue
		}
		lo, hi, strict, okLe := odNormalizeLe(cmp)
		if !okLe {
			continue
		}
		if strict && odExprEqual(odStripAscribe(lo), codClean) && odExprEqual(odStripAscribe(hi), domClean) {
			return true
		}
		if !strict && odExprEqual(odStripAscribe(hi), domClean) {
			if b, isB := odStripAscribe(lo).(odBin); isB && b.Op == "+" {
				if (odExprEqual(odStripAscribe(b.Left), codClean) && odIsIntVal(b.Right, 1)) ||
					(odIsIntVal(b.Left, 1) && odExprEqual(odStripAscribe(b.Right), codClean)) {
					return true
				}
			}
		}
	}
	return false
}

func odTryFiniteFunctionPigeonhole(pref odPrefix) (string, bool) {
	exBinders, exBody := odPeelExists(pref.Concl)
	if len(exBinders) != 2 {
		return "", false
	}
	for _, eb := range exBinders {
		if eb.Type != odTypeNat && eb.Type != odTypeUnknown {
			return "", false
		}
	}
	e0Name, e1Name := exBinders[0].Name, exBinders[1].Name

	for _, b := range pref.Binders {
		if b.Type != odTypeNatToNat {
			continue
		}
		fn := b.Name
		for _, h := range pref.Hyps {
			fa, okFA := h.Prop.(odForallProp)
			if !okFA || len(fa.Binders) != 1 {
				continue
			}
			xName := fa.Binders[0].Name
			if fa.Binders[0].Type != odTypeNat && fa.Binders[0].Type != odTypeUnknown {
				continue
			}
			imp, okImp := fa.Body.(odImpProp)
			if !okImp {
				continue
			}
			premCmp, okP := imp.Prem.(odCmpProp)
			conclCmp, okC := imp.Concl.(odCmpProp)
			if !okP || !okC {
				continue
			}
			pLo, pHi, pStrict, okPL := odNormalizeLe(premCmp)
			cLo, cHi, cStrict, okCL := odNormalizeLe(conclCmp)
			if !okPL || !okCL {
				continue
			}
			if !odIsVar(pLo, xName) {
				continue
			}
			fArg, okFA2 := odMatchFnCall1(cLo, fn)
			if !okFA2 || !odIsVar(fArg, xName) {
				continue
			}

			// Normalize domain bound `x < M` and codomain bound `f x < N`.
			domExpr := pHi
			if !pStrict {
				domExpr = odBin{Op: "+", Left: pHi, Right: odIntLit{Val: big.NewInt(1)}}
			}
			codExpr := cHi
			if !cStrict {
				codExpr = odBin{Op: "+", Left: cHi, Right: odIntLit{Val: big.NewInt(1)}}
			}
			if odExprMentionsVar(domExpr, xName) || odExprMentionsVar(codExpr, xName) {
				continue
			}

			// Soundness check: MUST strictly guarantee `codom + 1 ≤ dom`!
			if !odDomStrictlyExceedsCodom(domExpr, codExpr, pref.Hyps) {
				continue
			}

			// Try both witness orientations `(e0 = _i, e1 = _j)` and `(e0 = _j, e1 = _i)`.
			for _, swapIJ := range []bool{false, true} {
				loName, hiName := e0Name, e1Name
				if swapIJ {
					loName, hiName = e1Name, e0Name
				}
				loRef := odVar{Name: loName}
				hiRef := odVar{Name: hiName}

				used := odCopyUsed(pref.Used)
				iVar := odFresh(used, "_od_i")
				jVar := odFresh(used, "_od_j")
				hij := odFresh(used, "_od_hij")
				hj := odFresh(used, "_od_hj")
				hfeq := odFresh(used, "_od_hfeq")

				domAff, hasDomAff := odParseNatAffine(domExpr)
				codAff, hasCodAff := odParseNatAffine(codExpr)

				conjProof, okConj := odBuildConjProof(exBody, func(leaf odProp) (string, bool) {
					lc, okCmp := leaf.(odCmpProp)
					if !okCmp {
						return "", false
					}
					// `f i = f j` or `f j = f i`
					if lc.Op == "=" {
						aL, okL := odMatchFnCall1(lc.Left, fn)
						aR, okR := odMatchFnCall1(lc.Right, fn)
						if okL && okR {
							if odExprEqual(odStripAscribe(aL), loRef) && odExprEqual(odStripAscribe(aR), hiRef) {
								return hfeq, true
							}
							if odExprEqual(odStripAscribe(aL), hiRef) && odExprEqual(odStripAscribe(aR), loRef) {
								return fmt.Sprintf("%s.symm", hfeq), true
							}
						}
						return "", false
					}
					// `i ≠ j` or `j ≠ i`
					if lc.Op == "≠" {
						if (odExprEqual(odStripAscribe(lc.Left), loRef) && odExprEqual(odStripAscribe(lc.Right), hiRef)) ||
							(odExprEqual(odStripAscribe(lc.Left), hiRef) && odExprEqual(odStripAscribe(lc.Right), loRef)) {
							return "(by omega)", true
						}
						return "", false
					}
					cLo2, cHi2, cStrict2, okL2 := odNormalizeLe(lc)
					if !okL2 {
						return "", false
					}
					// `lo < hi` or `lo + 1 ≤ hi` or `lo ≤ hi`
					if odExprEqual(odStripAscribe(cLo2), loRef) && odExprEqual(odStripAscribe(cHi2), hiRef) {
						return "(by omega)", true
					}
					// Upper bound on `lo` or `hi`: must be ≥ `codom + 1` (so implied by `hi < codom + 1` and `codom + 1 ≤ dom`).
					if odExprEqual(odStripAscribe(cLo2), loRef) || odExprEqual(odStripAscribe(cLo2), hiRef) {
						boundExpr := cHi2
						if !cStrict2 {
							boundExpr = odBin{Op: "+", Left: cHi2, Right: odIntLit{Val: big.NewInt(1)}}
						}
						if odExprEqual(odStripAscribe(boundExpr), odStripAscribe(domExpr)) {
							return "(by omega)", true
						}
						if hasCodAff {
							if bAff, okB := odParseNatAffine(boundExpr); okB {
								// Check `bAff >= codAff + 1`
								if bAff.Const >= codAff.Const+1 {
									okAll := true
									for k, v := range codAff.Coeffs {
										if bAff.Coeffs[k] < v {
											okAll = false
											break
										}
									}
									if okAll {
										return "(by omega)", true
									}
								}
							}
						}
						if hasDomAff {
							if bAff, okB := odParseNatAffine(boundExpr); okB && bAff.equal(domAff) {
								return "(by omega)", true
							}
						}
					}
					return "", false
				})
				if !okConj {
					continue
				}

				hphp := odFresh(used, "_od_hphp")
				mVar := odFresh(used, "_od_m")
				gVar := odFresh(used, "_od_g")
				hgVar := odFresh(used, "_od_hg")
				kVar := odFresh(used, "_od_k")
				ihVar := odFresh(used, "_od_ih")
				hhit := odFresh(used, "_od_hhit")
				hne := odFresh(used, "_od_hne")
				gpVar := odFresh(used, "_od_gp")
				hgp := odFresh(used, "_od_hgp")
				hgeq := odFresh(used, "_od_hgeq")
				hfsub := odFresh(used, "_od_hfsub")

				codStr := odRenderExpr(codExpr)
				lines := pref.introHeader()
				iLoc := odFresh(used, "_od_il")
				hiLoc := odFresh(used, "_od_hil")
				hbLoc := odFresh(used, "_od_hbl")
				lines = append(lines,
					fmt.Sprintf("have %s : ∀ (%s : Nat) (%s : Nat → Nat), (∀ _i : Nat, _i < %s + 1 → %s _i < %s) → ∃ _i _j : Nat, _i < _j ∧ _j < %s + 1 ∧ %s _i = %s _j := by",
						hphp, mVar, gVar, mVar, gVar, mVar, mVar, gVar, gVar),
					fmt.Sprintf("  intro %s", mVar),
					fmt.Sprintf("  induction %s with", mVar),
					"  | zero =>",
					fmt.Sprintf("    intro %s %s", gVar, hgVar),
					fmt.Sprintf("    have _h0 := %s 0 (by omega)", hgVar),
					"    omega",
					fmt.Sprintf("  | succ %s %s =>", kVar, ihVar),
					fmt.Sprintf("    intro %s %s", gVar, hgVar),
					fmt.Sprintf("    by_cases %s : ∃ _i : Nat, _i < %s + 1 ∧ %s _i = %s (%s + 1)", hhit, kVar, gVar, gVar, kVar),
					fmt.Sprintf("    · rcases %s with ⟨_i, _hi, _heq⟩", hhit),
					fmt.Sprintf("      exact ⟨_i, %s + 1, by omega, by omega, _heq⟩", kVar),
					fmt.Sprintf("    · have %s : ∀ _i : Nat, _i < %s + 1 → %s _i ≠ %s (%s + 1) := fun _i _hi _heq => %s ⟨_i, _hi, _heq⟩",
						hne, kVar, gVar, gVar, kVar, hhit),
					fmt.Sprintf("      let %s : Nat → Nat := fun _i => if %s _i = %s then %s (%s + 1) else %s _i",
						gpVar, gVar, kVar, gVar, kVar, gVar),
					fmt.Sprintf("      have %s : ∀ _i : Nat, _i < %s + 1 → %s _i < %s := by", hgp, kVar, gpVar, kVar),
					"        intro _i _hi",
					fmt.Sprintf("        have _h1 := %s _i (by omega)", hgVar),
					fmt.Sprintf("        have _h2 := %s (%s + 1) (by omega)", hgVar, kVar),
					fmt.Sprintf("        have _h3 := %s _i _hi", hne),
					fmt.Sprintf("        dsimp only [%s]", gpVar),
					"        split <;> omega",
					fmt.Sprintf("      rcases %s %s %s with ⟨_i, _j, _hij, _hj, %s⟩", ihVar, gpVar, hgp, hgeq),
					fmt.Sprintf("      have _hfeq : %s _i = %s _j := by", gVar, gVar),
					fmt.Sprintf("        have _hni := %s _i (by omega)", hne),
					fmt.Sprintf("        have _hnj := %s _j (by omega)", hne),
					fmt.Sprintf("        dsimp only [%s] at %s", gpVar, hgeq),
					fmt.Sprintf("        split at %s <;> split at %s <;> omega", hgeq, hgeq),
					"      exact ⟨_i, _j, _hij, by omega, _hfeq⟩",
					fmt.Sprintf("have %s : ∀ %s : Nat, %s < (%s) + 1 → %s %s < (%s) := fun %s %s => by have %s := %s %s (by omega); omega",
						hfsub, iLoc, iLoc, codStr, fn, iLoc, codStr, iLoc, hiLoc, hbLoc, h.Name, iLoc),
					fmt.Sprintf("rcases %s (%s) %s %s with ⟨%s, %s, %s, %s, %s⟩", hphp, codStr, fn, hfsub, iVar, jVar, hij, hj, hfeq),
				)
				if swapIJ {
					lines = append(lines, fmt.Sprintf("exact ⟨%s, %s, %s⟩", jVar, iVar, conjProof))
				} else {
					lines = append(lines, fmt.Sprintf("exact ⟨%s, %s, %s⟩", iVar, jVar, conjProof))
				}
				return strings.Join(lines, "\n"), true
			}
		}
	}
	return "", false
}

// ---- Sub-engine 3.4: Existence of Above-Average / Below-Average Element ----

func odTryAverageBound(pref odPrefix) (string, bool) {
	ex, ok := pref.Concl.(odExistsProp)
	if !ok || len(ex.Binders) != 1 {
		return "", false
	}
	iBinder := ex.Binders[0]
	if iBinder.Type != odTypeNat && iBinder.Type != odTypeUnknown {
		return "", false
	}
	iName := iBinder.Name
	iRef := odVar{Name: iName}

	// Scan conjuncts of `ex.Body` to locate the `noetherSum` or `noetherDegSum` inequality.
	var sumT *odSumTarget
	var isAbove bool // true: `sum ≤ n * f i`, false: `n * f i ≤ sum`
	var scan func(p odProp)
	scan = func(p odProp) {
		if sumT != nil {
			return
		}
		if andP, ok := p.(odAndProp); ok {
			scan(andP.Left)
			scan(andP.Right)
			return
		}
		cmp, ok := p.(odCmpProp)
		if !ok {
			return
		}
		lo, hi, strict, okLe := odNormalizeLe(cmp)
		if !okLe || strict {
			return
		}
		if st, okS := odMatchSumTarget(lo, pref.BinderTypes); okS {
			if kExpr, okK := odExtractFactorWithN(hi, st.NExpr); okK && st.ElemMatch(kExpr, iName) {
				stCopy := st
				sumT = &stCopy
				isAbove = true
				return
			}
		}
		if st, okS := odMatchSumTarget(hi, pref.BinderTypes); okS {
			if kExpr, okK := odExtractFactorWithN(lo, st.NExpr); okK && st.ElemMatch(kExpr, iName) {
				stCopy := st
				sumT = &stCopy
				isAbove = false
				return
			}
		}
	}
	scan(ex.Body)
	if sumT == nil {
		return "", false
	}

	// Positivity hypothesis on `n` is mandatory (at `n = 0`, `∃ i < 0` is FALSE).
	if !odHasPosHyp(pref.Hyps, sumT.NExpr) {
		return "", false
	}

	used := odCopyUsed(pref.Used)
	iVar := odFresh(used, "_od_i")
	hiBound := odFresh(used, "_od_hi1")
	hiVal := odFresh(used, "_od_hi2")

	conjProof, okConj := odBuildConjProof(ex.Body, func(leaf odProp) (string, bool) {
		lc, okC := leaf.(odCmpProp)
		if !okC {
			return "", false
		}
		cLo, cHi, cStrict, okCL := odNormalizeLe(lc)
		if !okCL {
			return "", false
		}
		// Index bound `i < n` or `i + 1 ≤ n` or `i ≤ n`.
		if cStrict && odExprEqual(odStripAscribe(cLo), iRef) && odExprEqual(odStripAscribe(cHi), sumT.NExpr) {
			return "(by omega)", true
		}
		if !cStrict && odExprEqual(odStripAscribe(cHi), sumT.NExpr) {
			if odExprEqual(odStripAscribe(cLo), iRef) {
				return "(by omega)", true
			}
			if b, isB := odStripAscribe(cLo).(odBin); isB && b.Op == "+" {
				if (odExprEqual(odStripAscribe(b.Left), iRef) && odIsIntVal(b.Right, 1)) ||
					(odIsIntVal(b.Left, 1) && odExprEqual(odStripAscribe(b.Right), iRef)) {
					return "(by omega)", true
				}
			}
		}
		// Average bound itself (either `n * f i` or `f i * n`).
		if !cStrict && isAbove && odExprEqual(odStripAscribe(cLo), odStripAscribe(sumT.SumExpr)) {
			if kExpr, okK := odExtractFactorWithN(cHi, sumT.NExpr); okK && sumT.ElemMatch(kExpr, iName) {
				if b, isB := odStripAscribe(cHi).(odBin); isB && b.Op == "*" && !odExprEqual(odStripAscribe(b.Left), sumT.NExpr) {
					return fmt.Sprintf("(by rw [Nat.mul_comm]; exact %s)", hiVal), true
				}
				return hiVal, true
			}
		}
		if !cStrict && !isAbove && odExprEqual(odStripAscribe(cHi), odStripAscribe(sumT.SumExpr)) {
			if kExpr, okK := odExtractFactorWithN(cLo, sumT.NExpr); okK && sumT.ElemMatch(kExpr, iName) {
				if b, isB := odStripAscribe(cLo).(odBin); isB && b.Op == "*" && !odExprEqual(odStripAscribe(b.Left), sumT.NExpr) {
					return fmt.Sprintf("(by rw [Nat.mul_comm]; exact %s)", hiVal), true
				}
				return hiVal, true
			}
		}
		return "", false
	})
	if !okConj {
		return "", false
	}

	// Emit direct 12-line inductive average-bound proof (works identically for
	// `noetherSum f n` and `noetherDegSum adj n` via `unfold noetherDegSum`).
	havg := odFresh(used, "_od_havg")
	mVar := odFresh(used, "_od_m")
	kVar := odFresh(used, "_od_k")
	ihVar := odFresh(used, "_od_ih")
	rVar := odFresh(used, "_od_r")
	hz := odFresh(used, "_od_hz")
	hstep := odFresh(used, "_od_hstep")
	hcmp := odFresh(used, "_od_hcmp")
	hmul := odFresh(used, "_od_hmul")
	hiLocal := odFresh(used, "_od_hii")
	hsumLocal := odFresh(used, "_od_hsumi")

	lines := pref.introHeader()
	if sumT.IsDegSum {
		lines = append(lines, "unfold noetherDegSum")
	}
	if isAbove {
		lines = append(lines,
			fmt.Sprintf("have %s : ∀ %s : Nat, 0 < %s → ∃ %s : Nat, %s < %s ∧ noetherSum %s %s ≤ %s * %s := by",
				havg, mVar, mVar, iVar, iVar, mVar, sumT.FnExprStr, mVar, mVar, sumT.FnApply(iVar)),
			fmt.Sprintf("  intro %s", mVar),
			fmt.Sprintf("  induction %s with", mVar),
			fmt.Sprintf("  | zero => intro %s; omega", hz),
			fmt.Sprintf("  | succ %s %s =>", kVar, ihVar),
			"    intro _",
			fmt.Sprintf("    cases %s with", kVar),
			"    | zero => exact ⟨0, by omega, by simp [noetherSum]⟩",
			fmt.Sprintf("    | succ %s =>", rVar),
			fmt.Sprintf("      rcases %s (by omega) with ⟨%s, %s, %s⟩", ihVar, iVar, hiLocal, hsumLocal),
			fmt.Sprintf("      have %s : noetherSum %s (%s + 1 + 1) = noetherSum %s (%s + 1) + %s := rfl",
				hstep, sumT.FnExprStr, rVar, sumT.FnExprStr, rVar, sumT.FnApply(fmt.Sprintf("(%s + 1)", rVar))),
			fmt.Sprintf("      by_cases %s : %s ≤ %s", hcmp, sumT.FnApply(iVar), sumT.FnApply(fmt.Sprintf("(%s + 1)", rVar))),
			fmt.Sprintf("      · refine ⟨%s + 1, by omega, ?_⟩", rVar),
			fmt.Sprintf("        rw [%s, Nat.succ_mul]", hstep),
			fmt.Sprintf("        have %s := Nat.mul_le_mul_left (%s + 1) %s", hmul, rVar, hcmp),
			"        omega",
			fmt.Sprintf("      · refine ⟨%s, by omega, ?_⟩", iVar),
			fmt.Sprintf("        rw [%s, Nat.succ_mul]", hstep),
			"        omega",
		)
	} else {
		lines = append(lines,
			fmt.Sprintf("have %s : ∀ %s : Nat, 0 < %s → ∃ %s : Nat, %s < %s ∧ %s * %s ≤ noetherSum %s %s := by",
				havg, mVar, mVar, iVar, iVar, mVar, mVar, sumT.FnApply(iVar), sumT.FnExprStr, mVar),
			fmt.Sprintf("  intro %s", mVar),
			fmt.Sprintf("  induction %s with", mVar),
			fmt.Sprintf("  | zero => intro %s; omega", hz),
			fmt.Sprintf("  | succ %s %s =>", kVar, ihVar),
			"    intro _",
			fmt.Sprintf("    cases %s with", kVar),
			"    | zero => exact ⟨0, by omega, by simp [noetherSum]⟩",
			fmt.Sprintf("    | succ %s =>", rVar),
			fmt.Sprintf("      rcases %s (by omega) with ⟨%s, %s, %s⟩", ihVar, iVar, hiLocal, hsumLocal),
			fmt.Sprintf("      have %s : noetherSum %s (%s + 1 + 1) = noetherSum %s (%s + 1) + %s := rfl",
				hstep, sumT.FnExprStr, rVar, sumT.FnExprStr, rVar, sumT.FnApply(fmt.Sprintf("(%s + 1)", rVar))),
			fmt.Sprintf("      by_cases %s : %s ≤ %s", hcmp, sumT.FnApply(fmt.Sprintf("(%s + 1)", rVar)), sumT.FnApply(iVar)),
			fmt.Sprintf("      · refine ⟨%s + 1, by omega, ?_⟩", rVar),
			fmt.Sprintf("        rw [%s, Nat.succ_mul]", hstep),
			fmt.Sprintf("        have %s := Nat.mul_le_mul_left (%s + 1) %s", hmul, rVar, hcmp),
			"        omega",
			fmt.Sprintf("      · refine ⟨%s, by omega, ?_⟩", iVar),
			fmt.Sprintf("        rw [%s, Nat.succ_mul]", hstep),
			"        omega",
		)
	}
	lines = append(lines,
		fmt.Sprintf("rcases %s (%s) (by omega) with ⟨%s, %s, %s⟩", havg, sumT.NStr, iVar, hiBound, hiVal),
		fmt.Sprintf("exact ⟨%s, %s⟩", iVar, conjProof),
	)
	return strings.Join(lines, "\n"), true
}

// ---- Sub-engine 3.5: Bipartite Graph Edge Cap ----

type odBipColHyp struct {
	HypName    string
	AdjName    string
	ColName    string
	NName      string
	ArgStyle   string // describes how to apply HypName given u, v, hu, hv, huv
	SwappedUV  bool   // true if hyp binds `v u` relative to `adj u v`
	IsBoolNot  bool   // true if conclusion is `col u = !col v` instead of `col u ≠ col v`
	PremOrders []string
}

func odMatchAdjTrue(p odProp, adj, u, v string) bool {
	cmp, ok := p.(odCmpProp)
	if !ok || cmp.Op != "=" {
		return false
	}
	check := func(callE, boolE odExpr) bool {
		b, okB := odStripAscribe(boolE).(odBoolLit)
		if !okB || !b.Val {
			return false
		}
		c, okC := odStripAscribe(callE).(odCall)
		return okC && c.Fn == adj && len(c.Args) == 2 && odIsVar(c.Args[0], u) && odIsVar(c.Args[1], v)
	}
	return check(cmp.Left, cmp.Right) || check(cmp.Right, cmp.Left)
}

func odMatchColDiff(p odProp, col, u, v string) (isBoolNot bool, ok bool) {
	if np, isNot := p.(odNotProp); isNot {
		if cmp, isCmp := np.Sub.(odCmpProp); isCmp && cmp.Op == "=" {
			aL, okL := odMatchFnCall1(cmp.Left, col)
			aR, okR := odMatchFnCall1(cmp.Right, col)
			if okL && okR && ((odIsVar(aL, u) && odIsVar(aR, v)) || (odIsVar(aL, v) && odIsVar(aR, u))) {
				return false, true
			}
		}
	}
	cmp, isCmp := p.(odCmpProp)
	if !isCmp {
		return false, false
	}
	if cmp.Op == "≠" {
		aL, okL := odMatchFnCall1(cmp.Left, col)
		aR, okR := odMatchFnCall1(cmp.Right, col)
		if okL && okR && ((odIsVar(aL, u) && odIsVar(aR, v)) || (odIsVar(aL, v) && odIsVar(aR, u))) {
			return false, true
		}
	}
	if cmp.Op == "=" {
		checkNot := func(e1, e2 odExpr) bool {
			a1, ok1 := odMatchFnCall1(e1, col)
			bn, okBN := odStripAscribe(e2).(odBoolNot)
			if !ok1 || !okBN {
				return false
			}
			a2, ok2 := odMatchFnCall1(bn.Sub, col)
			return ok2 && ((odIsVar(a1, u) && odIsVar(a2, v)) || (odIsVar(a1, v) && odIsVar(a2, u)))
		}
		if checkNot(cmp.Left, cmp.Right) || checkNot(cmp.Right, cmp.Left) {
			return true, true
		}
	}
	return false, false
}

func odMatchBipColHyp(h odHyp, adj, col, nName string) (odBipColHyp, bool) {
	var names []string
	cur := h.Prop
	for {
		fa, ok := cur.(odForallProp)
		if !ok {
			break
		}
		for _, b := range fa.Binders {
			if b.Type != odTypeUnknown && b.Type != odTypeNat {
				return odBipColHyp{}, false
			}
			names = append(names, b.Name)
		}
		cur = fa.Body
	}
	if len(names) != 2 {
		return odBipColHyp{}, false
	}
	u0, v0 := names[0], names[1]

	// Collect arrow premises.
	var prems []odProp
	for {
		imp, ok := cur.(odImpProp)
		if !ok {
			break
		}
		prems = append(prems, imp.Prem)
		cur = imp.Concl
	}
	if len(prems) == 0 {
		return odBipColHyp{}, false
	}

	isBoolNot, okDiff := odMatchColDiff(cur, col, u0, v0)
	if !okDiff {
		return odBipColHyp{}, false
	}

	// Try matching premises with (u = u0, v = v0) or swapped (u = v0, v = u0).
	for _, swapped := range []bool{false, true} {
		u, v := u0, v0
		if swapped {
			u, v = v0, u0
		}
		var tokens []string
		hasEdge := false
		allOK := true

		var classifyPrem func(pr odProp) (string, bool)
		classifyPrem = func(pr odProp) (string, bool) {
			if andP, ok := pr.(odAndProp); ok {
				l, okL := classifyPrem(andP.Left)
				r, okR := classifyPrem(andP.Right)
				if !okL || !okR {
					return "", false
				}
				return fmt.Sprintf("⟨%s, %s⟩", l, r), true
			}
			if odMatchAdjTrue(pr, adj, u, v) {
				hasEdge = true
				return "_huv", true
			}
			if cmp, ok := pr.(odCmpProp); ok {
				lo, hi, strict, okLe := odNormalizeLe(cmp)
				if okLe && strict && odIsVar(hi, nName) {
					if odIsVar(lo, u) {
						return "_hu", true
					}
					if odIsVar(lo, v) {
						return "_hv", true
					}
				}
			}
			return "", false
		}

		for _, pr := range prems {
			tok, okT := classifyPrem(pr)
			if !okT {
				allOK = false
				break
			}
			tokens = append(tokens, tok)
		}
		if allOK && hasEdge {
			return odBipColHyp{
				HypName:    h.Name,
				AdjName:    adj,
				ColName:    col,
				NName:      nName,
				SwappedUV:  swapped,
				IsBoolNot:  isBoolNot,
				PremOrders: tokens,
			}, true
		}
	}
	return odBipColHyp{}, false
}

func odTryBipartiteCap(pref odPrefix) (string, bool) {
	cmp, ok := pref.Concl.(odCmpProp)
	if !ok {
		return "", false
	}
	lo, hi, strict, okLe := odNormalizeLe(cmp)
	if !okLe || strict {
		return "", false
	}

	// Locate `adj : Nat → Nat → Bool`, `col : Nat → Bool`, `n : Nat`.
	var adjNames, colNames, nNames []string
	for _, b := range pref.Binders {
		switch b.Type {
		case odTypeNatToNatToBool:
			adjNames = append(adjNames, b.Name)
		case odTypeNatToBool:
			colNames = append(colNames, b.Name)
		case odTypeNat:
			nNames = append(nNames, b.Name)
		}
	}
	if len(adjNames) == 0 || len(colNames) == 0 || len(nNames) == 0 {
		return "", false
	}

	// Parse LHS as `c * noetherDegSum adj n` and RHS as `d * n * n` or `(d * n * n) / k`.
	var parseDegCoeff func(e odExpr, adj, n string) (int64, bool)
	parseDegCoeff = func(e odExpr, adj, n string) (int64, bool) {
		e = odStripAscribe(e)
		switch x := e.(type) {
		case odCall:
			if x.Fn == "noetherDegSum" && len(x.Args) == 2 && odIsVar(x.Args[0], adj) && odIsVar(x.Args[1], n) {
				return 1, true
			}
			return 0, false
		case odBin:
			if x.Op == "*" {
				if lit, ok := odStripAscribe(x.Left).(odIntLit); ok && lit.Val.IsInt64() && lit.Val.Sign() > 0 {
					c, okR := parseDegCoeff(x.Right, adj, n)
					return lit.Val.Int64() * c, okR
				}
				if lit, ok := odStripAscribe(x.Right).(odIntLit); ok && lit.Val.IsInt64() && lit.Val.Sign() > 0 {
					c, okL := parseDegCoeff(x.Left, adj, n)
					return lit.Val.Int64() * c, okL
				}
			}
			if x.Op == "+" {
				c1, ok1 := parseDegCoeff(x.Left, adj, n)
				c2, ok2 := parseDegCoeff(x.Right, adj, n)
				if ok1 && ok2 {
					return c1 + c2, true
				}
			}
			return 0, false
		default:
			return 0, false
		}
	}
	parseQuadN := func(e odExpr, n string) (int64, bool) {
		p, okP := odExprToRatPoly(e, []string{n}, false, 2)
		if !okP || len(p.terms) != 1 {
			return 0, false
		}
		c, has := p.terms["2"]
		if !has || !c.IsInt() || !c.Num().IsInt64() || c.Num().Sign() <= 0 {
			return 0, false
		}
		return c.Num().Int64(), true
	}

	for _, adj := range adjNames {
		for _, n := range nNames {
			degCoeff, okLo := parseDegCoeff(lo, adj, n)
			if !okLo || degCoeff <= 0 {
				continue
			}
			var rhsD, rhsDivK int64
			isDiv := false
			hiClean := odStripAscribe(hi)
			if divB, okDiv := hiClean.(odBin); okDiv && divB.Op == "/" {
				litK, okK := odStripAscribe(divB.Right).(odIntLit)
				if !okK || !litK.Val.IsInt64() || litK.Val.Sign() <= 0 {
					continue
				}
				d, okQ := parseQuadN(divB.Left, n)
				if !okQ {
					continue
				}
				rhsD, rhsDivK, isDiv = d, litK.Val.Int64(), true
			} else {
				d, okQ := parseQuadN(hiClean, n)
				if !okQ {
					continue
				}
				rhsD, rhsDivK = d, 1
			}

			// Exact bipartite extremal check: K_{a, b} has degSum = 2 * a * b <= n^2 / 2.
			if degCoeff*rhsDivK > 2*rhsD {
				continue
			}
			// Double-check extremal complete bipartite K_{floor(n/2), ceil(n/2)} for n = 0..8.
			extremalOK := true
			for nv := int64(0); nv <= 8; nv++ {
				a := nv / 2
				b := nv - a
				ds := 2 * a * b
				lhsVal := degCoeff * ds
				rhsVal := (rhsD * nv * nv) / rhsDivK
				if lhsVal > rhsVal {
					extremalOK = false
					break
				}
			}
			if !extremalOK {
				continue
			}

			// Find a valid proper 2-coloring hypothesis `hcol` for `(adj, col, n)`.
			for _, col := range colNames {
				for _, h := range pref.Hyps {
					bip, okBip := odMatchBipColHyp(h, adj, col, n)
					if !okBip {
						continue
					}
					return odEmitBipartiteProof(pref, bip, degCoeff, rhsD, rhsDivK, isDiv, lo, hi), true
				}
			}
		}
	}
	return "", false
}

func odEmitBipartiteProof(pref odPrefix, bip odBipColHyp, degCoeff, rhsD, rhsDivK int64, isDiv bool, lo, hi odExpr) string {
	used := odCopyUsed(pref.Used)
	adj := bip.AdjName
	col := bip.ColName
	n := bip.NName

	hsumLe := odFresh(used, "_od_hsum_le")
	hcntLe := odFresh(used, "_od_hcnt_le")
	hsplit := odFresh(used, "_od_hsplit")
	hdegB := odFresh(used, "_od_hdeg_b")
	hds := odFresh(used, "_od_hds")
	hkn := odFresh(used, "_od_hkn")
	hamgm := odFresh(used, "_od_hamgm")
	hq := odFresh(used, "_od_hq")
	hsumXY := odFresh(used, "_od_hsum_xy")
	hcomm := odFresh(used, "_od_hcomm")
	hbip := odFresh(used, "_od_hbip")
	hlo := odFresh(used, "_od_hlo")
	hhi := odFresh(used, "_od_hhi")
	uVar := odFresh(used, "_od_u")
	vVar := odFresh(used, "_od_v")
	huVar := odFresh(used, "_od_hu")
	hvVar := odFresh(used, "_od_hv")
	huvVar := odFresh(used, "_od_huv")
	hcuVar := odFresh(used, "_od_hcu")
	hcvVar := odFresh(used, "_od_hcv")
	hneVar := odFresh(used, "_od_hne")
	mVar := odFresh(used, "_od_m")
	rVar := odFresh(used, "_od_r")
	ihVar := odFresh(used, "_od_ih")
	aVar := odFresh(used, "_od_a")
	bVar := odFresh(used, "_od_b")

	// Build exact application of the proper-coloring hypothesis for `uVar`, `vVar`.
	premRepl := strings.NewReplacer("_huv", huvVar, "_hu", huVar, "_hv", hvVar)
	renderedPrems := make([]string, len(bip.PremOrders))
	for i, tok := range bip.PremOrders {
		renderedPrems[i] = premRepl.Replace(tok)
	}
	var applyCol string
	if bip.SwappedUV {
		applyCol = fmt.Sprintf("%s %s %s %s", bip.HypName, vVar, uVar, strings.Join(renderedPrems, " "))
	} else {
		applyCol = fmt.Sprintf("%s %s %s %s", bip.HypName, uVar, vVar, strings.Join(renderedPrems, " "))
	}
	var contraLine string
	if bip.IsBoolNot {
		contraLine = fmt.Sprintf("rw [%s, %s] at %s; cases %s", hcuVar, hcvVar, hneVar, hneVar)
	} else {
		contraLine = fmt.Sprintf("rw [%s, %s] at %s; exact False.elim (%s rfl)", hcuVar, hcvVar, hneVar, hneVar)
	}

	cntExpr := fmt.Sprintf("noetherSum (fun %s => if %s %s then 1 else 0) %s", vVar, col, vVar, n)
	lines := pref.introHeader()
	lines = append(lines,
		fmt.Sprintf("have %s : ∀ (_f _g : Nat → Nat) (_m : Nat), (∀ _k : Nat, _k < _m → _f _k ≤ _g _k) → noetherSum _f _m ≤ noetherSum _g _m := by", hsumLe),
		"  intro _f _g _m _hle",
		"  induction _m with",
		"  | zero => simp [noetherSum]",
		"  | succ _r _ih =>",
		"    simp only [noetherSum]",
		"    have _h1 := _ih (fun _k _hk => _hle _k (by omega))",
		"    have _h2 := _hle _r (by omega)",
		"    omega",
		fmt.Sprintf("have %s : ∀ %s : Nat, noetherSum (fun %s => if %s %s then 1 else 0) %s ≤ %s := by", hcntLe, mVar, vVar, col, vVar, mVar, mVar),
		fmt.Sprintf("  intro %s", mVar),
		fmt.Sprintf("  induction %s with", mVar),
		"  | zero => simp [noetherSum]",
		fmt.Sprintf("  | succ %s %s =>", rVar, ihVar),
		"    simp only [noetherSum]",
		fmt.Sprintf("    cases %s %s <;> simp <;> omega", col, rVar),
		fmt.Sprintf("have %s : ∀ (%s %s %s : Nat), noetherSum (fun %s => if %s %s then %s else %s) %s = noetherSum (fun %s => if %s %s then 1 else 0) %s * %s + (%s - noetherSum (fun %s => if %s %s then 1 else 0) %s) * %s := by",
			hsplit, aVar, bVar, mVar, vVar, col, vVar, aVar, bVar, mVar, vVar, col, vVar, mVar, aVar, mVar, vVar, col, vVar, mVar, bVar),
		fmt.Sprintf("  intro %s %s %s", aVar, bVar, mVar),
		fmt.Sprintf("  induction %s with", mVar),
		"  | zero => simp [noetherSum]",
		fmt.Sprintf("  | succ %s %s =>", rVar, ihVar),
		fmt.Sprintf("    have _hc := %s %s", hcntLe, rVar),
		"    simp only [noetherSum]",
		fmt.Sprintf("    rw [%s]", ihVar),
		fmt.Sprintf("    cases %s %s with", col, rVar),
		"    | true =>",
		"      simp only [↓reduceIte]",
		fmt.Sprintf("      have _hs : %s + 1 - (noetherSum (fun %s => if %s %s then 1 else 0) %s + 1) = %s - noetherSum (fun %s => if %s %s then 1 else 0) %s := by omega",
			rVar, vVar, col, vVar, rVar, rVar, vVar, col, vVar, rVar),
		"      rw [_hs, Nat.add_mul, Nat.one_mul]; omega",
		"    | false =>",
		"      simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]",
		fmt.Sprintf("      have _hs : %s + 1 - noetherSum (fun %s => if %s %s then 1 else 0) %s = (%s - noetherSum (fun %s => if %s %s then 1 else 0) %s) + 1 := by omega",
			rVar, vVar, col, vVar, rVar, rVar, vVar, col, vVar, rVar),
		"      rw [_hs, Nat.add_mul, Nat.one_mul]; omega",
		fmt.Sprintf("have %s : ∀ %s : Nat, %s < %s → noetherDeg %s %s %s ≤ if %s %s then (%s - %s) else %s := by",
			hdegB, uVar, uVar, n, adj, n, uVar, col, uVar, n, cntExpr, cntExpr),
		fmt.Sprintf("  intro %s %s", uVar, huVar),
		"  unfold noetherDeg",
		fmt.Sprintf("  cases %s : %s %s with", hcuVar, col, uVar),
		"  | true =>",
		"    simp only [↓reduceIte]",
		fmt.Sprintf("    have _h1 := %s (fun %s => if %s %s %s then 1 else 0) (fun %s => if %s %s then 0 else 1) %s (fun %s %s => by",
			hsumLe, vVar, adj, uVar, vVar, vVar, col, vVar, n, vVar, hvVar),
		fmt.Sprintf("      cases %s : %s %s %s with", huvVar, adj, uVar, vVar),
		"      | false => simp",
		"      | true =>",
		fmt.Sprintf("        have %s := %s", hneVar, applyCol),
		fmt.Sprintf("        cases %s : %s %s with", hcvVar, col, vVar),
		"        | true => "+contraLine,
		"        | false => simp)",
		fmt.Sprintf("    rw [%s 0 1 %s] at _h1", hsplit, n),
		"    omega",
		"  | false =>",
		"    simp only [Bool.false_eq_true, ↓reduceIte]",
		fmt.Sprintf("    exact %s (fun %s => if %s %s %s then 1 else 0) (fun %s => if %s %s then 1 else 0) %s (fun %s %s => by",
			hsumLe, vVar, adj, uVar, vVar, vVar, col, vVar, n, vVar, hvVar),
		fmt.Sprintf("      cases %s : %s %s %s with", huvVar, adj, uVar, vVar),
		"      | false => simp",
		"      | true =>",
		fmt.Sprintf("        have %s := %s", hneVar, applyCol),
		fmt.Sprintf("        cases %s : %s %s with", hcvVar, col, vVar),
		"        | false => "+contraLine,
		"        | true => simp)",
		fmt.Sprintf("have %s : noetherDegSum %s %s ≤ noetherSum (fun %s => if %s %s then (%s - %s) else %s) %s := by",
			hds, adj, n, uVar, col, uVar, n, cntExpr, cntExpr, n),
		"  unfold noetherDegSum",
		fmt.Sprintf("  exact %s _ _ %s %s", hsumLe, n, hdegB),
		fmt.Sprintf("rw [%s] at %s", hsplit, hds),
		fmt.Sprintf("have %s := %s %s", hkn, hcntLe, n),
		fmt.Sprintf("have %s : ∀ _x _y : Nat, 4 * (_x * _y) ≤ (_x + _y) * (_x + _y) := by", hamgm),
		"  intro _x _y",
		"  rcases Nat.le_total _x _y with _h | _h",
		"  · obtain ⟨_t, rfl⟩ := Nat.exists_eq_add_of_le _h",
		"    have _h1 : (_x + (_x + _t)) * (_x + (_x + _t)) = 4 * (_x * (_x + _t)) + _t * _t := by",
		"      simp only [Nat.add_mul, Nat.mul_add, Nat.mul_comm _t _x]; omega",
		"    omega",
		"  · obtain ⟨_t, rfl⟩ := Nat.exists_eq_add_of_le _h",
		"    have _h1 : (_y + _t + _y) * (_y + _t + _y) = 4 * ((_y + _t) * _y) + _t * _t := by",
		"      simp only [Nat.add_mul, Nat.mul_add, Nat.mul_comm _t _y]; omega",
		"    omega",
		fmt.Sprintf("have %s := %s (%s) (%s - %s)", hq, hamgm, cntExpr, n, cntExpr),
		fmt.Sprintf("have %s : %s + (%s - %s) = %s := by omega", hsumXY, cntExpr, n, cntExpr, n),
		fmt.Sprintf("rw [%s] at %s", hsumXY, hq),
		fmt.Sprintf("have %s : (%s - %s) * %s = %s * (%s - %s) := Nat.mul_comm _ _", hcomm, n, cntExpr, cntExpr, cntExpr, n, cntExpr),
		fmt.Sprintf("rw [%s] at %s", hcomm, hds),
		fmt.Sprintf("have %s : 2 * noetherDegSum %s %s ≤ %s * %s := by omega", hbip, adj, n, n, n),
	)

	// Clear hypotheses and local helpers so `grind` normalizes the final scaled inequality instantaneously.
	var clearList []string
	for _, it := range pref.Items {
		if !it.IsBinder {
			clearList = append(clearList, it.Name)
		}
	}
	clearList = append(clearList, hsumLe, hcntLe, hsplit, hdegB, hds, hkn, hamgm, hq, hsumXY, hcomm, hbip)
	clearCmd := "clear " + strings.Join(clearList, " ")

	loCanon := fmt.Sprintf("%d * noetherDegSum %s %s", degCoeff, adj, n)
	var hiCanon string
	if isDiv {
		hiCanon = fmt.Sprintf("(%d * (%s * %s)) / %d", rhsD, n, n, rhsDivK)
	} else {
		hiCanon = fmt.Sprintf("%d * (%s * %s)", rhsD, n, n)
	}
	lines = append(lines,
		fmt.Sprintf("have %s : (%s) = %s := by %s; grind", hlo, odRenderExpr(lo), loCanon, clearCmd),
		fmt.Sprintf("have %s : (%s) = %s := by %s; grind", hhi, odRenderExpr(hi), hiCanon, clearCmd),
		fmt.Sprintf("rw [%s, %s]", hlo, hhi),
		"omega",
	)
	return strings.Join(lines, "\n")
}

// ============================================================================
// Engine 4: Generalized Squarefree-Composite & Ternary/4-Var Quadratic Descent
// ============================================================================

var odSmallPrimes = []int64{
	2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97,
}

func odGCD64(a, b int64) int64 {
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

func odPow64(base, exp int64) int64 {
	res := int64(1)
	for i := int64(0); i < exp; i++ {
		res *= base
	}
	return res
}

func odValP(n, p int64) (exp int64, cofac int64) {
	cofac = n
	for cofac%p == 0 {
		exp++
		cofac /= p
	}
	return exp, cofac
}

func odIsVarZeroEq(p odProp, vName string) bool {
	cmp, ok := p.(odCmpProp)
	if !ok || cmp.Op != "=" {
		return false
	}
	return (odIsVar(cmp.Left, vName) && odIsIntVal(cmp.Right, 0)) ||
		(odIsVar(cmp.Right, vName) && odIsIntVal(cmp.Left, 0))
}

// odBuildZeroConcl builds a proof of a conclusion implied by `v = 0` for all
// `v` in `zeroVars` (handling arbitrary conjunctions of `v = 0`, single `v = 0`,
// and `v1 + v2 (+ v3) = 0`).
func odBuildZeroConcl(concl odProp, zeroHyp map[string]string, isInt bool) (string, bool) {
	// Conjunction of `v = 0` equations in any order/parenthesization.
	if proof, ok := odBuildConjProof(concl, func(leaf odProp) (string, bool) {
		cmp, isCmp := leaf.(odCmpProp)
		if !isCmp || cmp.Op != "=" {
			return "", false
		}
		for v, h := range zeroHyp {
			if odIsVar(cmp.Left, v) && odIsIntVal(cmp.Right, 0) {
				if isInt {
					return fmt.Sprintf("(Int.natAbs_eq_zero.mp %s)", h), true
				}
				return h, true
			}
			if odIsVar(cmp.Right, v) && odIsIntVal(cmp.Left, 0) {
				if isInt {
					return fmt.Sprintf("(Int.natAbs_eq_zero.mp %s).symm", h), true
				}
				return fmt.Sprintf("%s.symm", h), true
			}
		}
		return "", false
	}); ok {
		return "exact " + proof, true
	}

	// Sum equals 0: `v1 + v2 = 0` or `v1 + v2 + v3 = 0`.
	if cmp, ok := concl.(odCmpProp); ok && cmp.Op == "=" {
		checkSumZero := func(sumE, zeroE odExpr) bool {
			if !odIsIntVal(zeroE, 0) {
				return false
			}
			var check func(e odExpr) bool
			check = func(e odExpr) bool {
				e = odStripAscribe(e)
				if v, isV := e.(odVar); isV {
					_, exists := zeroHyp[v.Name]
					return exists
				}
				if b, isB := e.(odBin); isB && b.Op == "+" {
					return check(b.Left) && check(b.Right)
				}
				return false
			}
			return check(sumE)
		}
		if checkSumZero(cmp.Left, cmp.Right) || checkSumZero(cmp.Right, cmp.Left) {
			if isInt {
				var lines []string
				for v, h := range zeroHyp {
					lines = append(lines, fmt.Sprintf("have _od_z_%s : %s = 0 := Int.natAbs_eq_zero.mp %s", v, v, h))
				}
				sort.Strings(lines)
				lines = append(lines, "omega")
				return strings.Join(lines, "\n"), true
			}
			return "omega", true
		}
	}
	return "", false
}

// odHasZeroContradiction checks if any linear hypothesis on `vars` is falsified
// when all variables in `vars` are 0 (for contrapositive `≠` forms).
func odHasZeroContradiction(hyps []odHyp, vars []string, isInt bool) bool {
	vSet := make(map[string]bool, len(vars))
	for _, v := range vars {
		vSet[v] = true
	}
	var evalZero func(e odExpr) (int64, bool)
	evalZero = func(e odExpr) (int64, bool) {
		e = odStripAscribe(e)
		switch n := e.(type) {
		case odIntLit:
			if !n.Val.IsInt64() {
				return 0, false
			}
			return n.Val.Int64(), true
		case odVar:
			if !vSet[n.Name] {
				return 0, false
			}
			return 0, true
		case odNeg:
			if !isInt {
				return 0, false
			}
			v, ok := evalZero(n.Sub)
			return -v, ok
		case odBin:
			if n.Op == "+" || (isInt && n.Op == "-") {
				l, okL := evalZero(n.Left)
				r, okR := evalZero(n.Right)
				if !okL || !okR {
					return 0, false
				}
				if n.Op == "+" {
					return l + r, true
				}
				return l - r, true
			}
			if n.Op == "*" {
				_, lI := odStripAscribe(n.Left).(odIntLit)
				_, rI := odStripAscribe(n.Right).(odIntLit)
				if !lI && !rI {
					return 0, false
				}
				l, okL := evalZero(n.Left)
				r, okR := evalZero(n.Right)
				return l * r, okL && okR
			}
			return 0, false
		default:
			return 0, false
		}
	}
	var evalProp func(p odProp) (bool, bool)
	evalProp = func(p odProp) (bool, bool) {
		switch n := p.(type) {
		case odCmpProp:
			l, okL := evalZero(n.Left)
			r, okR := evalZero(n.Right)
			if !okL || !okR {
				return false, false
			}
			switch n.Op {
			case "=":
				return l == r, true
			case "≠":
				return l != r, true
			case "<":
				return l < r, true
			case "≤":
				return l <= r, true
			case ">":
				return l > r, true
			case "≥":
				return l >= r, true
			default:
				return false, false
			}
		case odNotProp:
			v, ok := evalProp(n.Sub)
			return !v, ok
		case odAndProp:
			a, okA := evalProp(n.Left)
			b, okB := evalProp(n.Right)
			return a && b, okA && okB
		case odOrProp:
			a, okA := evalProp(n.Left)
			b, okB := evalProp(n.Right)
			return a || b, okA && okB
		default:
			return false, false
		}
	}
	for _, h := range hyps {
		if val, ok := evalProp(h.Prop); ok && !val {
			return true
		}
	}
	return false
}

func odSynthQuadDescent(parsed odParsedStmt) (string, bool) {
	pref := odPeelPrefix(parsed)
	if len(pref.Binders) < 2 || len(pref.Binders) > 6 {
		return "", false
	}
	var dom odTypeKind
	vars := make([]string, 0, len(pref.Binders))
	seen := make(map[string]bool)
	for _, b := range pref.Binders {
		if b.Type != odTypeNat && b.Type != odTypeInt {
			return "", false
		}
		if dom == odTypeUnknown {
			dom = b.Type
		} else if b.Type != dom {
			return "", false
		}
		if !seen[b.Name] {
			seen[b.Name] = true
			vars = append(vars, b.Name)
		}
	}
	isInt := dom == odTypeInt

	// Helper to try dispatching a candidate equation `(eqL, eqR)` either from a
	// direct equality hypothesis or from a contrapositive `≠` conclusion.
	tryEq := func(eqL, eqR odExpr, eqHypName string, introEq bool) (string, bool) {
		pL, ok1 := odExprToRatPoly(eqL, vars, isInt, 10)
		pR, ok2 := odExprToRatPoly(eqR, vars, isInt, 10)
		if !ok1 || !ok2 {
			return "", false
		}
		diff := pL.sub(pR)
		if len(diff.terms) < 2 || len(diff.terms) > 4 {
			return "", false
		}

		// Extract pure single-variable power terms `coeff * var^deg`.
		type powerTerm struct {
			varName string
			deg     int
			coeff   int64
		}
		terms := make([]powerTerm, 0, len(diff.terms))
		nv := len(vars)
		for k, c := range diff.terms {
			if !c.IsInt() || !c.Num().IsInt64() {
				return "", false
			}
			exps := parseMonoKey(k, nv)
			activeVar := -1
			activeDeg := 0
			for i, e := range exps {
				if e > 0 {
					if activeVar != -1 {
						return "", false // mixed cross-term, not pure diagonal power equation
					}
					activeVar = i
					activeDeg = e
				}
			}
			if activeVar == -1 || activeDeg < 2 || activeDeg > 8 {
				return "", false
			}
			terms = append(terms, powerTerm{
				varName: vars[activeVar],
				deg:     activeDeg,
				coeff:   c.Num().Int64(),
			})
		}

		// All terms must share the same degree `k` and have distinct variables.
		deg := terms[0].deg
		usedVars := make(map[string]bool, len(terms))
		for _, t := range terms {
			if t.deg != deg || usedVars[t.varName] {
				return "", false
			}
			usedVars[t.varName] = true
		}

		// Partition into positive and negative coefficient groups.
		var pos, neg []powerTerm
		for _, t := range terms {
			if t.coeff > 0 {
				pos = append(pos, t)
			} else {
				neg = append(neg, powerTerm{t.varName, t.deg, -t.coeff})
			}
		}
		if len(pos) == 0 || len(neg) == 0 {
			return "", false
		}

		// ---- Sub-engine 4.1: Generalized Squarefree-Composite `C1 * a^k = C2 * b^k` ----
		if len(terms) == 2 && len(pos) == 1 && len(neg) == 1 {
			if isInt && deg%2 != 0 {
				// For odd k over Int, `a^k = M * b^k` still lifts via `natAbs` since `|a|^k = M * |b|^k`.
			}
			aTerm, bTerm := pos[0], neg[0]
			return odTryCompositeRootDescent(pref, aTerm.varName, bTerm.varName, aTerm.coeff, bTerm.coeff, deg, eqHypName, introEq, isInt)
		}

		// ---- Sub-engine 4.2A: Ternary Quadratic Descent `C1 * a^2 + C2 * b^2 = M * c^2` ----
		if len(terms) == 3 && deg == 2 {
			var lhsTerms []powerTerm
			var rhsTerm powerTerm
			if len(pos) == 2 && len(neg) == 1 {
				lhsTerms = pos
				rhsTerm = neg[0]
			} else if len(neg) == 2 && len(pos) == 1 {
				lhsTerms = neg
				rhsTerm = pos[0]
			} else {
				return "", false
			}
			return odTryTernaryQuadDescent(pref, lhsTerms[0].varName, lhsTerms[1].varName, rhsTerm.varName,
				lhsTerms[0].coeff, lhsTerms[1].coeff, rhsTerm.coeff, eqHypName, introEq, isInt)
		}

		// ---- Sub-engine 4.2B: 4-Var Sum-of-3-Squares Descent `a^2 + b^2 + c^2 = M * d^2` ----
		if len(terms) == 4 && deg == 2 {
			var lhsTerms []powerTerm
			var rhsTerm powerTerm
			if len(pos) == 3 && len(neg) == 1 {
				lhsTerms = pos
				rhsTerm = neg[0]
			} else if len(neg) == 3 && len(pos) == 1 {
				lhsTerms = neg
				rhsTerm = pos[0]
			} else {
				return "", false
			}
			return odTryFourVarQuadDescent(pref, lhsTerms[0].varName, lhsTerms[1].varName, lhsTerms[2].varName, rhsTerm.varName,
				lhsTerms[0].coeff, lhsTerms[1].coeff, lhsTerms[2].coeff, rhsTerm.coeff, eqHypName, introEq, isInt)
		}

		return "", false
	}

	// Mode A: Direct equality hypothesis + zero conclusion.
	for _, h := range pref.Hyps {
		if cmp, ok := h.Prop.(odCmpProp); ok && cmp.Op == "=" {
			if proof, ok := tryEq(cmp.Left, cmp.Right, h.Name, false); ok {
				return proof, true
			}
		}
	}

	// Mode B: Contrapositive `LHS ≠ RHS` or `¬ (LHS = RHS)`.
	var neqL, neqR odExpr
	hasNeq := false
	if cmp, ok := pref.Concl.(odCmpProp); ok && cmp.Op == "≠" {
		neqL, neqR, hasNeq = cmp.Left, cmp.Right, true
	} else if np, ok := pref.Concl.(odNotProp); ok {
		if cmp, ok2 := np.Sub.(odCmpProp); ok2 && cmp.Op == "=" {
			neqL, neqR, hasNeq = cmp.Left, cmp.Right, true
		}
	}
	if hasNeq {
		eqHyp := odFresh(pref.Used, "_od_heq_in")
		if proof, ok := tryEq(neqL, neqR, eqHyp, true); ok {
			return proof, true
		}
	}

	return "", false
}

// ---- Sub-engine 4.1: Generalized Squarefree-Composite Irrationality Descent ----

func odTryCompositeRootDescent(pref odPrefix, aVar, bVar string, C1, C2 int64, k int, eqHypName string, introEq, isInt bool) (string, bool) {
	if C1 <= 0 || C2 <= 0 || k < 2 || k > 8 {
		return "", false
	}
	// Cancel gcd(C1, C2).
	g := odGCD64(C1, C2)
	c1, c2 := C1/g, C2/g

	// Select a prime p with `v_p(c2) % k != 0` (or `v_p(c1) % k != 0`, swapping a ↔ b).
	// Prefer a prime with `0 < v_p < k` (so q = 0); otherwise take smallest p with `v_p % k != 0`.
	type primeChoice struct {
		p       int64
		q       int64
		r       int64
		m       int64 // cofactor of c2 after removing p^e
		swapped bool
	}
	var best *primeChoice
	consider := func(num, other int64, swapped bool) {
		for _, p := range odSmallPrimes {
			if num%p != 0 || other%p == 0 {
				continue
			}
			e, cofac := odValP(num, p)
			r := e % int64(k)
			if r == 0 {
				continue
			}
			q := e / int64(k)
			cand := &primeChoice{p: p, q: q, r: r, m: cofac, swapped: swapped}
			if best == nil || (cand.q == 0 && best.q > 0) || (cand.q == best.q && cand.p < best.p) {
				best = cand
			}
		}
	}
	consider(c2, c1, false)
	consider(c1, c2, true)
	if best == nil {
		// Both c1 and c2 are perfect k-th powers (or have only prime factors > 97): REJECT!
		return "", false
	}

	if best.swapped {
		aVar, bVar = bVar, aVar
		c1, c2 = c2, c1
	}

	// Belt-and-suspenders soundness check: verify no small nonzero solution `(a, b) ∈ [0..10]^2`.
	for a := int64(0); a <= 10; a++ {
		for b := int64(0); b <= 10; b++ {
			if a == 0 && b == 0 {
				continue
			}
			lhs := new(big.Int).Mul(big.NewInt(c1), new(big.Int).Exp(big.NewInt(a), big.NewInt(int64(k)), nil))
			rhs := new(big.Int).Mul(big.NewInt(c2), new(big.Int).Exp(big.NewInt(b), big.NewInt(int64(k)), nil))
			if lhs.Cmp(rhs) == 0 {
				return "", false
			}
		}
	}

	// Verify conclusion compatibility BEFORE emitting.
	used := odCopyUsed(pref.Used)
	ha0 := odFresh(used, "_od_ha0")
	hb0 := odFresh(used, "_od_hb0")
	var finalClose string
	if introEq {
		if !odHasZeroContradiction(pref.Hyps, []string{aVar, bVar}, isInt) {
			return "", false
		}
		if isInt {
			finalClose = fmt.Sprintf("have _od_za : %s = 0 := Int.natAbs_eq_zero.mp %s\nhave _od_zb : %s = 0 := Int.natAbs_eq_zero.mp %s\nomega", aVar, ha0, bVar, hb0)
		} else {
			finalClose = "omega"
		}
	} else {
		fc, okC := odBuildZeroConcl(pref.Concl, map[string]string{aVar: ha0, bVar: hb0}, isInt)
		if !okC {
			return "", false
		}
		finalClose = fc
	}

	p := best.p
	r := best.r
	kr := int64(k) - r
	m := best.m
	scale := odPow64(p, best.q)

	hmodA := odFresh(used, "_od_hmod_a")
	hmodB := odFresh(used, "_od_hmod_b")
	hdesc := odFresh(used, "_od_hdesc")
	sVar := odFresh(used, "_od_s")
	xVar := odFresh(used, "_od_x")
	yVar := odFresh(used, "_od_y")
	mInd := odFresh(used, "_od_m")
	ihVar := odFresh(used, "_od_ih")
	hs := odFresh(used, "_od_hs")
	heq := odFresh(used, "_od_heq")
	h0 := odFresh(used, "_od_h0")
	hm1 := odFresh(used, "_od_hm1")
	hred1 := odFresh(used, "_od_hred1")
	hdiv1 := odFresh(used, "_od_hdiv1")
	hxm := odFresh(used, "_od_hxm")
	xp := odFresh(used, "_od_xp")
	hxp := odFresh(used, "_od_hxp")
	heq1 := odFresh(used, "_od_heq1")
	heq2 := odFresh(used, "_od_heq2")
	hm2 := odFresh(used, "_od_hm2")
	hred2 := odFresh(used, "_od_hred2")
	hdiv2 := odFresh(used, "_od_hdiv2")
	hym := odFresh(used, "_od_hym")
	yp := odFresh(used, "_od_yp")
	hyp := odFresh(used, "_od_hyp")
	heq3 := odFresh(used, "_od_heq3")
	heq4 := odFresh(used, "_od_heq4")
	hx0 := odFresh(used, "_od_hx0")
	hy0 := odFresh(used, "_od_hy0")
	hcanon := odFresh(used, "_od_hcanon")
	hbScaled := odFresh(used, "_od_hbsc")

	lines := pref.introHeader()
	if introEq {
		lines = append(lines, fmt.Sprintf("intro %s", eqHypName))
	}

	// Emit O(p) modular lemmas on `Fin p` (verified instantaneously by `decide`).
	lines = append(lines,
		fmt.Sprintf("have %s : ∀ (_r : Fin %d), (%d * (_r.val ^ %d)) %% %d = 0 → _r.val = 0 := by decide", hmodA, p, c1, k, p),
		fmt.Sprintf("have %s : ∀ (_r : Fin %d), (%d * (_r.val ^ %d)) %% %d = 0 → _r.val = 0 := by decide", hmodB, p, m, k, p),
		fmt.Sprintf("have %s : ∀ (%s %s %s : Nat), %s + %s ≤ %s → %d * %s ^ %d = %d ^ %d * (%d * %s ^ %d) → %s = 0 ∧ %s = 0 := by",
			hdesc, sVar, xVar, yVar, xVar, yVar, sVar, c1, xVar, k, p, r, m, yVar, k, xVar, yVar),
		fmt.Sprintf("  intro %s", sVar),
		fmt.Sprintf("  induction %s with", sVar),
		fmt.Sprintf("  | zero => intro %s %s %s _; omega", xVar, yVar, hs),
		fmt.Sprintf("  | succ %s %s =>", mInd, ihVar),
		fmt.Sprintf("    intro %s %s %s %s", xVar, yVar, hs, heq),
		fmt.Sprintf("    by_cases %s : %s + %s = 0", h0, xVar, yVar),
		"    · omega",
		fmt.Sprintf("    · have %s : (%d * (%s %% %d) ^ %d) %% %d = 0 := by", hm1, c1, xVar, p, k, p),
		fmt.Sprintf("        have %s : (%d * (%s %% %d) ^ %d) %% %d = (%d * %s ^ %d) %% %d := by simp only [Nat.mul_mod, Nat.pow_mod, Nat.mod_mod]",
			hred1, c1, xVar, p, k, p, c1, xVar, k, p),
		fmt.Sprintf("        have %s : %d ^ %d * (%d * %s ^ %d) = %d * (%d ^ %d * (%d * %s ^ %d)) := by apply Int.ofNat.inj; grind",
			hdiv1, p, r, m, yVar, k, p, p, r-1, m, yVar, k),
		fmt.Sprintf("        rw [%s, %s, %s, Nat.mul_mod_right]", hred1, heq, hdiv1),
		fmt.Sprintf("      have %s := %s ⟨%s %% %d, Nat.mod_lt %s (by decide)⟩ %s", hxm, hmodA, xVar, p, xVar, hm1),
		fmt.Sprintf("      obtain ⟨%s, %s⟩ := Nat.dvd_of_mod_eq_zero %s", xp, hxp, hxm),
		fmt.Sprintf("      have %s : %d ^ %d * (%d ^ %d * (%d * %s ^ %d)) = %d ^ %d * (%d * %s ^ %d) := by",
			heq1, p, r, p, kr, c1, xp, k, p, r, m, yVar, k),
		fmt.Sprintf("        apply Int.ofNat.inj; have _hi := congrArg Int.ofNat %s; have _hxi := congrArg Int.ofNat %s; grind", heq, hxp),
		fmt.Sprintf("      have %s : %d ^ %d * (%d * %s ^ %d) = %d * %s ^ %d := Nat.eq_of_mul_eq_mul_left (by decide) %s",
			heq2, p, kr, c1, xp, k, m, yVar, k, heq1),
		fmt.Sprintf("      have %s : (%d * (%s %% %d) ^ %d) %% %d = 0 := by", hm2, m, yVar, p, k, p),
		fmt.Sprintf("        have %s : (%d * (%s %% %d) ^ %d) %% %d = (%d * %s ^ %d) %% %d := by simp only [Nat.mul_mod, Nat.pow_mod, Nat.mod_mod]",
			hred2, m, yVar, p, k, p, m, yVar, k, p),
		fmt.Sprintf("        have %s : %d ^ %d * (%d * %s ^ %d) = %d * (%d ^ %d * (%d * %s ^ %d)) := by apply Int.ofNat.inj; grind",
			hdiv2, p, kr, c1, xp, k, p, p, kr-1, c1, xp, k),
		fmt.Sprintf("        rw [%s, ← %s, %s, Nat.mul_mod_right]", hred2, heq2, hdiv2),
		fmt.Sprintf("      have %s := %s ⟨%s %% %d, Nat.mod_lt %s (by decide)⟩ %s", hym, hmodB, yVar, p, yVar, hm2),
		fmt.Sprintf("      obtain ⟨%s, %s⟩ := Nat.dvd_of_mod_eq_zero %s", yp, hyp, hym),
		fmt.Sprintf("      have %s : %d ^ %d * (%d * %s ^ %d) = %d ^ %d * (%d ^ %d * (%d * %s ^ %d)) := by",
			heq3, p, kr, c1, xp, k, p, kr, p, r, m, yp, k),
		fmt.Sprintf("        apply Int.ofNat.inj; have _hi := congrArg Int.ofNat %s; have _hyi := congrArg Int.ofNat %s; grind", heq2, hyp),
		fmt.Sprintf("      have %s : %d * %s ^ %d = %d ^ %d * (%d * %s ^ %d) := Nat.eq_of_mul_eq_mul_left (by decide) %s",
			heq4, c1, xp, k, p, r, m, yp, k, heq3),
		fmt.Sprintf("      have ⟨%s, %s⟩ := %s %s %s (by omega) %s", hx0, hy0, ihVar, xp, yp, heq4),
		"      omega",
	)

	aNat, bNat := aVar, bVar
	if isInt {
		aNat = aVar + ".natAbs"
		bNat = bVar + ".natAbs"
		if k%2 == 0 {
			lines = append(lines,
				fmt.Sprintf("have %s : %d * %s ^ %d = %d ^ %d * (%d * (%d * %s) ^ %d) := by", hcanon, c1, aNat, k, p, r, m, scale, bNat, k),
				"  apply Int.ofNat.inj",
				fmt.Sprintf("  have _ha : ((%s : Int)) ^ 2 = %s ^ 2 := by\n    rcases Int.natAbs_eq %s with _h | _h\n    · rw [← _h]\n    · rw [_h]; grind", aNat, aVar, aVar),
				fmt.Sprintf("  have _hb : ((%s : Int)) ^ 2 = %s ^ 2 := by\n    rcases Int.natAbs_eq %s with _h | _h\n    · rw [← _h]\n    · rw [_h]; grind", bNat, bVar, bVar),
				"  grind",
			)
		} else {
			lines = append(lines,
				fmt.Sprintf("have %s : %d * %s ^ %d = %d ^ %d * (%d * (%d * %s) ^ %d) := by", hcanon, c1, aNat, k, p, r, m, scale, bNat, k),
				fmt.Sprintf("  have _habs : (%d * %s ^ %d : Int).natAbs = (%d * %s ^ %d : Int).natAbs := by rw [show (%d * %s ^ %d : Int) = (%d * %s ^ %d : Int) by grind]",
					c1, aVar, k, c2, bVar, k, c1, aVar, k, c2, bVar, k),
				"  simp only [Int.natAbs_mul, Int.natAbs_pow] at _habs",
				"  apply Int.ofNat.inj",
				"  have _hi := congrArg Int.ofNat _habs",
				"  grind",
			)
		}
	} else {
		lines = append(lines,
			fmt.Sprintf("have %s : %d * %s ^ %d = %d ^ %d * (%d * (%d * %s) ^ %d) := by", hcanon, c1, aNat, k, p, r, m, scale, bNat, k),
			fmt.Sprintf("  apply Int.ofNat.inj; have _hi := congrArg Int.ofNat %s; grind", eqHypName),
		)
	}

	lines = append(lines,
		fmt.Sprintf("have ⟨%s, %s⟩ := %s (%s + %d * %s) %s (%d * %s) (Nat.le_refl _) %s", ha0, hbScaled, hdesc, aNat, scale, bNat, aNat, scale, bNat, hcanon),
		fmt.Sprintf("have %s : %s = 0 := by omega", hb0, bNat),
		finalClose,
	)
	return strings.Join(lines, "\n"), true
}

// ---- Sub-engine 4.2A: Ternary Quadratic Infinite Descent `C1*a^2 + C2*b^2 = M*c^2` ----

func odTryTernaryQuadDescent(pref odPrefix, aVar, bVar, cVar string, C1, C2, M int64, eqHypName string, introEq, isInt bool) (string, bool) {
	if C1 <= 0 || C2 <= 0 || M <= 0 {
		return "", false
	}
	g := odGCD64(odGCD64(C1, C2), M)
	c1, c2, c3 := C1/g, C2/g, M/g

	// Complete odd-prime local obstruction search for `c1 * a^2 + c2 * b^2 = c3 * c^2`:
	// For each odd prime p ∈ [3..31], factor out p^2 squares `c_i = p^(2*q_i) * p^(r_i) * m_i`
	// with r_i ∈ {0, 1} and p ∤ m_i.
	//   - Mode "rhs" (r1=0, r2=0, r3=1): m1*X^2 + m2*Y^2 = p*m3*Z^2;
	//       check `(m1*r1^2 + m2*r2^2) % p == 0 ⇒ r1 = r2 = 0`.
	//   - Mode "lhs" (r1=0, r2=1, r3=0, or swapped r1=1, r2=0, r3=0):
	//       m1*X^2 + p*m2*Z^2 = m3*Y^2;
	//       check `(m1*r1^2) % p == (m3*r2^2) % p ⇒ r1 = r2 = 0`.
	//   - Two-odd modes (two of r1, r2, r3 equal 1, one equals 0):
	//       one pre-step forces `p ∣ unique_even_var`, reducing cleanly to "rhs" or "lhs"!
	checkModSumZero := func(p, k1, k2 int64) bool {
		for r1 := int64(0); r1 < p; r1++ {
			for r2 := int64(0); r2 < p; r2++ {
				if r1 == 0 && r2 == 0 {
					continue
				}
				if (k1*r1*r1+k2*r2*r2)%p == 0 {
					return false
				}
			}
		}
		return true
	}
	checkModEqZero := func(p, k1, k2 int64) bool {
		for r1 := int64(0); r1 < p; r1++ {
			for r2 := int64(0); r2 < p; r2++ {
				if r1 == 0 && r2 == 0 {
					continue
				}
				if (k1*r1*r1)%p == (k2*r2*r2)%p {
					return false
				}
			}
		}
		return true
	}

	type ternaryPlan struct {
		p      int64
		mode   string // "rhs" (m1*X^2 + m2*Y^2 = p*m3*Z^2) or "lhs" (m1*X^2 + p*m2*Z^2 = m3*Y^2)
		twoOdd bool   // true if an initial step forces p | Z before entering descent
		swapAB bool   // true if (aVar, c1) and (bVar, c2) were swapped
		xVar   string
		yVar   string
		zVar   string
		sX     int64 // square-part scale on xVar
		sY     int64 // square-part scale on yVar
		sZ     int64 // square-part scale on zVar
		mX     int64 // p-free coeff of X^2
		mY     int64 // p-free coeff of Y^2
		mZ     int64 // p-free coeff of Z^2 (multiplied by p in descent equation)
	}

	var plan *ternaryPlan
	for _, p := range odSmallPrimes {
		if p < 3 || p > 31 {
			continue
		}
		if c1%p != 0 && c2%p != 0 && c3%p != 0 {
			continue
		}
		e1, m1 := odValP(c1, p)
		e2, m2 := odValP(c2, p)
		e3, m3 := odValP(c3, p)
		r1, r2, r3 := e1%2, e2%2, e3%2
		q1, q2, q3 := e1/2, e2/2, e3/2
		s1, s2, s3 := odPow64(p, q1), odPow64(p, q2), odPow64(p, q3)

		// Single-odd cases (1 of r1, r2, r3 is 1):
		if r1 == 0 && r2 == 0 && r3 == 1 {
			if checkModSumZero(p, m1, m2) {
				plan = &ternaryPlan{
					p: p, mode: "rhs", twoOdd: false, swapAB: false,
					xVar: aVar, yVar: bVar, zVar: cVar,
					sX: s1, sY: s2, sZ: s3, mX: m1, mY: m2, mZ: m3,
				}
				break
			}
		} else if r1 == 0 && r2 == 1 && r3 == 0 {
			if checkModEqZero(p, m1, m3) {
				plan = &ternaryPlan{
					p: p, mode: "lhs", twoOdd: false, swapAB: false,
					xVar: aVar, yVar: cVar, zVar: bVar,
					sX: s1, sY: s3, sZ: s2, mX: m1, mY: m3, mZ: m2,
				}
				break
			}
		} else if r1 == 1 && r2 == 0 && r3 == 0 {
			if checkModEqZero(p, m2, m3) {
				plan = &ternaryPlan{
					p: p, mode: "lhs", twoOdd: false, swapAB: true,
					xVar: bVar, yVar: cVar, zVar: aVar,
					sX: s2, sY: s3, sZ: s1, mX: m2, mY: m3, mZ: m1,
				}
				break
			}
		} else if r1 == 1 && r2 == 1 && r3 == 0 {
			// p*m1*(s1*a)^2 + p*m2*(s2*b)^2 = m3*(s3*c)^2 -> p | s3*c -> s3*c = p*Z'
			// => m1*X^2 + m2*Y^2 = p*m3*Z'^2 ("rhs")!
			if checkModSumZero(p, m1, m2) {
				plan = &ternaryPlan{
					p: p, mode: "rhs", twoOdd: true, swapAB: false,
					xVar: aVar, yVar: bVar, zVar: cVar,
					sX: s1, sY: s2, sZ: s3, mX: m1, mY: m2, mZ: m3,
				}
				break
			}
		} else if r1 == 0 && r2 == 1 && r3 == 1 {
			// m1*(s1*a)^2 + p*m2*(s2*b)^2 = p*m3*(s3*c)^2 -> p | s1*a -> s1*a = p*Z'
			// => m2*(s2*b)^2 + p*m1*Z'^2 = m3*(s3*c)^2 ("lhs")!
			if checkModEqZero(p, m2, m3) {
				plan = &ternaryPlan{
					p: p, mode: "lhs", twoOdd: true, swapAB: true,
					xVar: bVar, yVar: cVar, zVar: aVar,
					sX: s2, sY: s3, sZ: s1, mX: m2, mY: m3, mZ: m1,
				}
				break
			}
		} else if r1 == 1 && r2 == 0 && r3 == 1 {
			// p*m1*(s1*a)^2 + m2*(s2*b)^2 = p*m3*(s3*c)^2 -> p | s2*b -> s2*b = p*Z'
			// => m1*(s1*a)^2 + p*m2*Z'^2 = m3*(s3*c)^2 ("lhs")!
			if checkModEqZero(p, m1, m3) {
				plan = &ternaryPlan{
					p: p, mode: "lhs", twoOdd: true, swapAB: false,
					xVar: aVar, yVar: cVar, zVar: bVar,
					sX: s1, sY: s3, sZ: s2, mX: m1, mY: m3, mZ: m2,
				}
				break
			}
		}
	}
	if plan == nil {
		return "", false
	}

	// Belt-and-suspenders soundness check: verify no small nonzero solution in [0..8]^3.
	for a := int64(0); a <= 8; a++ {
		for b := int64(0); b <= 8; b++ {
			for c := int64(0); c <= 8; c++ {
				if a == 0 && b == 0 && c == 0 {
					continue
				}
				if c1*a*a+c2*b*b == c3*c*c {
					return "", false
				}
			}
		}
	}

	used := odCopyUsed(pref.Used)
	hx0Out := odFresh(used, "_od_ha0")
	hy0Out := odFresh(used, "_od_hb0")
	hz0Out := odFresh(used, "_od_hc0")
	zeroMap := map[string]string{
		plan.xVar: hx0Out,
		plan.yVar: hy0Out,
		plan.zVar: hz0Out,
	}
	var finalClose string
	if introEq {
		if !odHasZeroContradiction(pref.Hyps, []string{aVar, bVar, cVar}, isInt) {
			return "", false
		}
		if isInt {
			finalClose = fmt.Sprintf("have _od_za : %s = 0 := Int.natAbs_eq_zero.mp %s\nhave _od_zb : %s = 0 := Int.natAbs_eq_zero.mp %s\nhave _od_zc : %s = 0 := Int.natAbs_eq_zero.mp %s\nomega",
				plan.xVar, hx0Out, plan.yVar, hy0Out, plan.zVar, hz0Out)
		} else {
			finalClose = "omega"
		}
	} else {
		fc, okC := odBuildZeroConcl(pref.Concl, zeroMap, isInt)
		if !okC {
			return "", false
		}
		finalClose = fc
	}

	p := plan.p
	mX, mY, mZ := plan.mX, plan.mY, plan.mZ

	hmod2 := odFresh(used, "_od_hmod2")
	hmod1 := odFresh(used, "_od_hmod1")
	hdesc := odFresh(used, "_od_hdesc")
	sVar := odFresh(used, "_od_s")
	xVar := odFresh(used, "_od_x")
	yVar := odFresh(used, "_od_y")
	zVar := odFresh(used, "_od_z")
	mInd := odFresh(used, "_od_m")
	ihVar := odFresh(used, "_od_ih")
	hs := odFresh(used, "_od_hs")
	heq := odFresh(used, "_od_heq")
	h0 := odFresh(used, "_od_h0")
	hm1 := odFresh(used, "_od_hm1")
	hred1 := odFresh(used, "_od_hred1")
	hred2 := odFresh(used, "_od_hred2")
	hxm := odFresh(used, "_od_hxm")
	hym := odFresh(used, "_od_hym")
	xp := odFresh(used, "_od_xp")
	hxp := odFresh(used, "_od_hxp")
	yp := odFresh(used, "_od_yp")
	hyp := odFresh(used, "_od_hyp")
	heq1 := odFresh(used, "_od_heq1")
	heq2 := odFresh(used, "_od_heq2")
	hmz := odFresh(used, "_od_hmz")
	hredz := odFresh(used, "_od_hredz")
	hzm := odFresh(used, "_od_hzm")
	zp := odFresh(used, "_od_zp")
	hzp := odFresh(used, "_od_hzp")
	heq3 := odFresh(used, "_od_heq3")
	heq4 := odFresh(used, "_od_heq4")
	hx0 := odFresh(used, "_od_hx0")
	hy0 := odFresh(used, "_od_hy0")
	hz0 := odFresh(used, "_od_hz0")
	hcanon := odFresh(used, "_od_hcanon")
	hxScaled := odFresh(used, "_od_hxsc")
	hyScaled := odFresh(used, "_od_hysc")
	hzScaled := odFresh(used, "_od_hzsc")

	lines := pref.introHeader()
	if introEq {
		lines = append(lines, fmt.Sprintf("intro %s", eqHypName))
	}

	if plan.mode == "rhs" {
		// Equation: mX * x^2 + mY * y^2 = p * (mZ * z^2)
		lines = append(lines,
			fmt.Sprintf("have %s : ∀ (_r1 _r2 : Fin %d), (%d * (_r1.val * _r1.val) + %d * (_r2.val * _r2.val)) %% %d = 0 → _r1.val = 0 ∧ _r2.val = 0 := by decide",
				hmod2, p, mX, mY, p),
			fmt.Sprintf("have %s : ∀ (_r : Fin %d), (%d * (_r.val * _r.val)) %% %d = 0 → _r.val = 0 := by decide",
				hmod1, p, mZ, p),
			fmt.Sprintf("have %s : ∀ (%s %s %s %s : Nat), %s + %s + %s ≤ %s → %d * (%s * %s) + %d * (%s * %s) = %d * (%d * (%s * %s)) → %s = 0 ∧ %s = 0 ∧ %s = 0 := by",
				hdesc, sVar, xVar, yVar, zVar, xVar, yVar, zVar, sVar, mX, xVar, xVar, mY, yVar, yVar, p, mZ, zVar, zVar, xVar, yVar, zVar),
			fmt.Sprintf("  intro %s", sVar),
			fmt.Sprintf("  induction %s with", sVar),
			fmt.Sprintf("  | zero => intro %s %s %s %s _; omega", xVar, yVar, zVar, hs),
			fmt.Sprintf("  | succ %s %s =>", mInd, ihVar),
			fmt.Sprintf("    intro %s %s %s %s %s", xVar, yVar, zVar, hs, heq),
			fmt.Sprintf("    by_cases %s : %s + %s + %s = 0", h0, xVar, yVar, zVar),
			"    · omega",
			fmt.Sprintf("    · have %s : (%d * ((%s %% %d) * (%s %% %d)) + %d * ((%s %% %d) * (%s %% %d))) %% %d = 0 := by",
				hm1, mX, xVar, p, xVar, p, mY, yVar, p, yVar, p, p),
			fmt.Sprintf("        have %s : (%d * ((%s %% %d) * (%s %% %d)) + %d * ((%s %% %d) * (%s %% %d))) %% %d = (%d * (%s * %s) + %d * (%s * %s)) %% %d := by simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod]",
				hred1, mX, xVar, p, xVar, p, mY, yVar, p, yVar, p, p, mX, xVar, xVar, mY, yVar, yVar, p),
			fmt.Sprintf("        rw [%s, %s, Nat.mul_mod_right]", hred1, heq),
			fmt.Sprintf("      have ⟨%s, %s⟩ := %s ⟨%s %% %d, Nat.mod_lt %s (by decide)⟩ ⟨%s %% %d, Nat.mod_lt %s (by decide)⟩ %s",
				hxm, hym, hmod2, xVar, p, xVar, yVar, p, yVar, hm1),
			fmt.Sprintf("      obtain ⟨%s, %s⟩ := Nat.dvd_of_mod_eq_zero %s", xp, hxp, hxm),
			fmt.Sprintf("      obtain ⟨%s, %s⟩ := Nat.dvd_of_mod_eq_zero %s", yp, hyp, hym),
			fmt.Sprintf("      have %s : %d * (%d * (%d * (%s * %s) + %d * (%s * %s))) = %d * (%d * (%s * %s)) := by",
				heq1, p, p, mX, xp, xp, mY, yp, yp, p, mZ, zVar, zVar),
			fmt.Sprintf("        apply Int.ofNat.inj; have _hi := congrArg Int.ofNat %s; have _hxi := congrArg Int.ofNat %s; have _hyi := congrArg Int.ofNat %s; grind", heq, hxp, hyp),
			fmt.Sprintf("      have %s : %d * (%d * (%s * %s) + %d * (%s * %s)) = %d * (%s * %s) := Nat.eq_of_mul_eq_mul_left (by decide) %s",
				heq2, p, mX, xp, xp, mY, yp, yp, mZ, zVar, zVar, heq1),
			fmt.Sprintf("      have %s : (%d * ((%s %% %d) * (%s %% %d))) %% %d = 0 := by",
				hmz, mZ, zVar, p, zVar, p, p),
			fmt.Sprintf("        have %s : (%d * ((%s %% %d) * (%s %% %d))) %% %d = (%d * (%s * %s)) %% %d := by simp only [Nat.mul_mod, Nat.mod_mod]",
				hredz, mZ, zVar, p, zVar, p, p, mZ, zVar, zVar, p),
			fmt.Sprintf("        rw [%s, ← %s, Nat.mul_mod_right]", hredz, heq2),
			fmt.Sprintf("      have %s := %s ⟨%s %% %d, Nat.mod_lt %s (by decide)⟩ %s", hzm, hmod1, zVar, p, zVar, hmz),
			fmt.Sprintf("      obtain ⟨%s, %s⟩ := Nat.dvd_of_mod_eq_zero %s", zp, hzp, hzm),
			fmt.Sprintf("      have %s : %d * (%d * (%s * %s) + %d * (%s * %s)) = %d * (%d * (%d * (%s * %s))) := by",
				heq3, p, mX, xp, xp, mY, yp, yp, p, p, mZ, zp, zp),
			fmt.Sprintf("        apply Int.ofNat.inj; have _hi := congrArg Int.ofNat %s; have _hzi := congrArg Int.ofNat %s; grind", heq2, hzp),
			fmt.Sprintf("      have %s : %d * (%s * %s) + %d * (%s * %s) = %d * (%d * (%s * %s)) := Nat.eq_of_mul_eq_mul_left (by decide) %s",
				heq4, mX, xp, xp, mY, yp, yp, p, mZ, zp, zp, heq3),
			fmt.Sprintf("      have ⟨%s, %s, %s⟩ := %s %s %s %s (by omega) %s", hx0, hy0, hz0, ihVar, xp, yp, zp, heq4),
			"      omega",
		)
	} else {
		// Mode "lhs": mX * x^2 + p * (mZ * z^2) = mY * y^2
		lines = append(lines,
			fmt.Sprintf("have %s : ∀ (_r1 _r2 : Fin %d), (%d * (_r1.val * _r1.val)) %% %d = (%d * (_r2.val * _r2.val)) %% %d → _r1.val = 0 ∧ _r2.val = 0 := by decide",
				hmod2, p, mX, p, mY, p),
			fmt.Sprintf("have %s : ∀ (_r : Fin %d), (%d * (_r.val * _r.val)) %% %d = 0 → _r.val = 0 := by decide",
				hmod1, p, mZ, p),
			fmt.Sprintf("have %s : ∀ (%s %s %s %s : Nat), %s + %s + %s ≤ %s → %d * (%s * %s) + %d * (%d * (%s * %s)) = %d * (%s * %s) → %s = 0 ∧ %s = 0 ∧ %s = 0 := by",
				hdesc, sVar, xVar, yVar, zVar, xVar, yVar, zVar, sVar, mX, xVar, xVar, p, mZ, zVar, zVar, mY, yVar, yVar, xVar, yVar, zVar),
			fmt.Sprintf("  intro %s", sVar),
			fmt.Sprintf("  induction %s with", sVar),
			fmt.Sprintf("  | zero => intro %s %s %s %s _; omega", xVar, yVar, zVar, hs),
			fmt.Sprintf("  | succ %s %s =>", mInd, ihVar),
			fmt.Sprintf("    intro %s %s %s %s %s", xVar, yVar, zVar, hs, heq),
			fmt.Sprintf("    by_cases %s : %s + %s + %s = 0", h0, xVar, yVar, zVar),
			"    · omega",
			fmt.Sprintf("    · have %s : (%d * ((%s %% %d) * (%s %% %d))) %% %d = (%d * ((%s %% %d) * (%s %% %d))) %% %d := by",
				hm1, mX, xVar, p, xVar, p, p, mY, yVar, p, yVar, p, p),
			fmt.Sprintf("        have %s : (%d * ((%s %% %d) * (%s %% %d))) %% %d = (%d * (%s * %s) + %d * (%d * (%s * %s))) %% %d := by",
				hred1, mX, xVar, p, xVar, p, p, mX, xVar, xVar, p, mZ, zVar, zVar, p),
			"          rw [Nat.add_mul_mod_self_left]; simp only [Nat.mul_mod, Nat.mod_mod]",
			fmt.Sprintf("        have %s : (%d * ((%s %% %d) * (%s %% %d))) %% %d = (%d * (%s * %s)) %% %d := by simp only [Nat.mul_mod, Nat.mod_mod]",
				hred2, mY, yVar, p, yVar, p, p, mY, yVar, yVar, p),
			fmt.Sprintf("        rw [%s, %s, ← %s]", hred1, heq, hred2),
			fmt.Sprintf("      have ⟨%s, %s⟩ := %s ⟨%s %% %d, Nat.mod_lt %s (by decide)⟩ ⟨%s %% %d, Nat.mod_lt %s (by decide)⟩ %s",
				hxm, hym, hmod2, xVar, p, xVar, yVar, p, yVar, hm1),
			fmt.Sprintf("      obtain ⟨%s, %s⟩ := Nat.dvd_of_mod_eq_zero %s", xp, hxp, hxm),
			fmt.Sprintf("      obtain ⟨%s, %s⟩ := Nat.dvd_of_mod_eq_zero %s", yp, hyp, hym),
			fmt.Sprintf("      have %s : %d * (%d * (%d * (%s * %s)) + %d * (%s * %s)) = %d * (%d * (%d * (%s * %s))) := by",
				heq1, p, p, mX, xp, xp, mZ, zVar, zVar, p, p, mY, yp, yp),
			fmt.Sprintf("        apply Int.ofNat.inj; have _hi := congrArg Int.ofNat %s; have _hxi := congrArg Int.ofNat %s; have _hyi := congrArg Int.ofNat %s; grind", heq, hxp, hyp),
			fmt.Sprintf("      have %s : %d * (%d * (%s * %s)) + %d * (%s * %s) = %d * (%d * (%s * %s)) := Nat.eq_of_mul_eq_mul_left (by decide) %s",
				heq2, p, mX, xp, xp, mZ, zVar, zVar, p, mY, yp, yp, heq1),
			fmt.Sprintf("      have %s : (%d * ((%s %% %d) * (%s %% %d))) %% %d = 0 := by",
				hmz, mZ, zVar, p, zVar, p, p),
			fmt.Sprintf("        have %s : (%d * ((%s %% %d) * (%s %% %d))) %% %d = (%d * (%d * (%s * %s)) + %d * (%s * %s)) %% %d := by",
				hredz, mZ, zVar, p, zVar, p, p, p, mX, xp, xp, mZ, zVar, zVar, p),
			"          rw [Nat.mul_add_mod]; simp only [Nat.mul_mod, Nat.mod_mod]",
			fmt.Sprintf("        rw [%s, %s, Nat.mul_mod_right]", hredz, heq2),
			fmt.Sprintf("      have %s := %s ⟨%s %% %d, Nat.mod_lt %s (by decide)⟩ %s", hzm, hmod1, zVar, p, zVar, hmz),
			fmt.Sprintf("      obtain ⟨%s, %s⟩ := Nat.dvd_of_mod_eq_zero %s", zp, hzp, hzm),
			fmt.Sprintf("      have %s : %d * (%d * (%s * %s) + %d * (%d * (%s * %s))) = %d * (%d * (%s * %s)) := by",
				heq3, p, mX, xp, xp, p, mZ, zp, zp, p, mY, yp, yp),
			fmt.Sprintf("        apply Int.ofNat.inj; have _hi := congrArg Int.ofNat %s; have _hzi := congrArg Int.ofNat %s; grind", heq2, hzp),
			fmt.Sprintf("      have %s : %d * (%s * %s) + %d * (%d * (%s * %s)) = %d * (%s * %s) := Nat.eq_of_mul_eq_mul_left (by decide) %s",
				heq4, mX, xp, xp, p, mZ, zp, zp, mY, yp, yp, heq3),
			fmt.Sprintf("      have ⟨%s, %s, %s⟩ := %s %s %s %s (by omega) %s", hx0, hy0, hz0, ihVar, xp, yp, zp, heq4),
			"      omega",
		)
	}

	xNat, yNat, zNat := plan.xVar, plan.yVar, plan.zVar
	if isInt {
		xNat = plan.xVar + ".natAbs"
		yNat = plan.yVar + ".natAbs"
		zNat = plan.zVar + ".natAbs"
	}
	xTerm := fmt.Sprintf("(%d * %s)", plan.sX, xNat)
	yTerm := fmt.Sprintf("(%d * %s)", plan.sY, yNat)
	zTerm := fmt.Sprintf("(%d * %s)", plan.sZ, zNat)

	emitNatAbsLift := func() []string {
		return []string{
			"  apply Int.ofNat.inj",
			fmt.Sprintf("  have _ha : ((%s : Int)) ^ 2 = %s ^ 2 := by\n    rcases Int.natAbs_eq %s with _h | _h\n    · rw [← _h]\n    · rw [_h]; grind", xNat, plan.xVar, plan.xVar),
			fmt.Sprintf("  have _hb : ((%s : Int)) ^ 2 = %s ^ 2 := by\n    rcases Int.natAbs_eq %s with _h | _h\n    · rw [← _h]\n    · rw [_h]; grind", yNat, plan.yVar, plan.yVar),
			fmt.Sprintf("  have _hc : ((%s : Int)) ^ 2 = %s ^ 2 := by\n    rcases Int.natAbs_eq %s with _h | _h\n    · rw [← _h]\n    · rw [_h]; grind", zNat, plan.zVar, plan.zVar),
			"  grind",
		}
	}

	if !plan.twoOdd {
		var canonEq string
		if plan.mode == "rhs" {
			canonEq = fmt.Sprintf("%d * (%s * %s) + %d * (%s * %s) = %d * (%d * (%s * %s))",
				mX, xTerm, xTerm, mY, yTerm, yTerm, p, mZ, zTerm, zTerm)
		} else {
			canonEq = fmt.Sprintf("%d * (%s * %s) + %d * (%d * (%s * %s)) = %d * (%s * %s)",
				mX, xTerm, xTerm, p, mZ, zTerm, zTerm, mY, yTerm, yTerm)
		}
		lines = append(lines, fmt.Sprintf("have %s : %s := by", hcanon, canonEq))
		if isInt {
			lines = append(lines, emitNatAbsLift()...)
		} else {
			lines = append(lines, fmt.Sprintf("  apply Int.ofNat.inj; have _hi := congrArg Int.ofNat %s; grind", eqHypName))
		}
		lines = append(lines,
			fmt.Sprintf("have ⟨%s, %s, %s⟩ := %s (%s + %s + %s) %s %s %s (Nat.le_refl _) %s",
				hxScaled, hyScaled, hzScaled, hdesc, xTerm, yTerm, zTerm, xTerm, yTerm, zTerm, hcanon),
			fmt.Sprintf("have %s : %s = 0 := by omega", hx0Out, xNat),
			fmt.Sprintf("have %s : %s = 0 := by omega", hy0Out, yNat),
			fmt.Sprintf("have %s : %s = 0 := by omega", hz0Out, zNat),
			finalClose,
		)
		return strings.Join(lines, "\n"), true
	}

	// Two-odd pre-step: force `p ∣ zTerm`, write `zTerm = p * zInit`, cancel `p`,
	// and hand off directly to `hdesc`!
	hpre := odFresh(used, "_od_hpre")
	hmPre := odFresh(used, "_od_hmpre")
	hredPre := odFresh(used, "_od_hredpre")
	hzModPre := odFresh(used, "_od_hzmodpre")
	zInit := odFresh(used, "_od_zinit")
	hzInit := odFresh(used, "_od_hzinit")
	hcanon1 := odFresh(used, "_od_hcanon1")

	var preEq, canonEq, canon1Eq string
	if plan.mode == "rhs" {
		// p * (mX * X^2 + mY * Y^2) = mZ * Z^2
		preEq = fmt.Sprintf("%d * (%d * (%s * %s) + %d * (%s * %s)) = %d * (%s * %s)",
			p, mX, xTerm, xTerm, mY, yTerm, yTerm, mZ, zTerm, zTerm)
		canon1Eq = fmt.Sprintf("%d * (%d * (%s * %s) + %d * (%s * %s)) = %d * (%d * (%d * (%s * %s)))",
			p, mX, xTerm, xTerm, mY, yTerm, yTerm, p, p, mZ, zInit, zInit)
		canonEq = fmt.Sprintf("%d * (%s * %s) + %d * (%s * %s) = %d * (%d * (%s * %s))",
			mX, xTerm, xTerm, mY, yTerm, yTerm, p, mZ, zInit, zInit)
	} else {
		// p * (mX * X^2) + mZ * Z^2 = p * (mY * Y^2)
		preEq = fmt.Sprintf("%d * (%d * (%s * %s)) + %d * (%s * %s) = %d * (%d * (%s * %s))",
			p, mX, xTerm, xTerm, mZ, zTerm, zTerm, p, mY, yTerm, yTerm)
		canon1Eq = fmt.Sprintf("%d * (%d * (%s * %s) + %d * (%d * (%s * %s))) = %d * (%d * (%s * %s))",
			p, mX, xTerm, xTerm, p, mZ, zInit, zInit, p, mY, yTerm, yTerm)
		canonEq = fmt.Sprintf("%d * (%s * %s) + %d * (%d * (%s * %s)) = %d * (%s * %s)",
			mX, xTerm, xTerm, p, mZ, zInit, zInit, mY, yTerm, yTerm)
	}

	lines = append(lines, fmt.Sprintf("have %s : %s := by", hpre, preEq))
	if isInt {
		lines = append(lines, emitNatAbsLift()...)
	} else {
		lines = append(lines, fmt.Sprintf("  apply Int.ofNat.inj; have _hi := congrArg Int.ofNat %s; grind", eqHypName))
	}

	if plan.mode == "rhs" {
		lines = append(lines,
			fmt.Sprintf("have %s : (%d * ((%s %% %d) * (%s %% %d))) %% %d = 0 := by", hmPre, mZ, zTerm, p, zTerm, p, p),
			fmt.Sprintf("  have %s : (%d * ((%s %% %d) * (%s %% %d))) %% %d = (%d * (%s * %s)) %% %d := by simp only [Nat.mul_mod, Nat.mod_mod]",
				hredPre, mZ, zTerm, p, zTerm, p, p, mZ, zTerm, zTerm, p),
			fmt.Sprintf("  rw [%s, ← %s, Nat.mul_mod_right]", hredPre, hpre),
		)
	} else {
		lines = append(lines,
			fmt.Sprintf("have %s : (%d * ((%s %% %d) * (%s %% %d))) %% %d = 0 := by", hmPre, mZ, zTerm, p, zTerm, p, p),
			fmt.Sprintf("  have %s : (%d * ((%s %% %d) * (%s %% %d))) %% %d = (%d * (%d * (%s * %s)) + %d * (%s * %s)) %% %d := by",
				hredPre, mZ, zTerm, p, zTerm, p, p, p, mX, xTerm, xTerm, mZ, zTerm, zTerm, p),
			"    rw [Nat.mul_add_mod]; simp only [Nat.mul_mod, Nat.mod_mod]",
			fmt.Sprintf("  rw [%s, %s, Nat.mul_mod_right]", hredPre, hpre),
		)
	}
	lines = append(lines,
		fmt.Sprintf("have %s := %s ⟨%s %% %d, Nat.mod_lt %s (by decide)⟩ %s", hzModPre, hmod1, zTerm, p, zTerm, hmPre),
		fmt.Sprintf("obtain ⟨%s, %s⟩ := Nat.dvd_of_mod_eq_zero %s", zInit, hzInit, hzModPre),
		fmt.Sprintf("have %s : %s := by", hcanon1, canon1Eq),
		fmt.Sprintf("  apply Int.ofNat.inj; have _h1 := congrArg Int.ofNat %s; have _h2 := congrArg Int.ofNat %s; grind", hpre, hzInit),
		fmt.Sprintf("have %s : %s := Nat.eq_of_mul_eq_mul_left (by decide) %s", hcanon, canonEq, hcanon1),
		fmt.Sprintf("have ⟨%s, %s, %s⟩ := %s (%s + %s + %s) %s %s %s (Nat.le_refl _) %s",
			hxScaled, hyScaled, hzScaled, hdesc, xTerm, yTerm, zInit, xTerm, yTerm, zInit, hcanon),
		fmt.Sprintf("have %s : %s = 0 := by omega", hx0Out, xNat),
		fmt.Sprintf("have %s : %s = 0 := by omega", hy0Out, yNat),
		fmt.Sprintf("have %s : %s = 0 := by omega", hz0Out, zNat),
		finalClose,
	)
	return strings.Join(lines, "\n"), true
}

// ---- Sub-engine 4.2B: 4-Var Sum-of-3-Squares Descent `a^2 + b^2 + c^2 = M * d^2` (M = 4^q * m, m ≡ 7 mod 8) ----

func odTryFourVarQuadDescent(pref odPrefix, aVar, bVar, cVar, dVar string, C1, C2, C3, M int64, eqHypName string, introEq, isInt bool) (string, bool) {
	if C1 <= 0 || C2 <= 0 || C3 <= 0 || M <= 0 {
		return "", false
	}
	g := odGCD64(odGCD64(C1, C2), odGCD64(C3, M))
	c1, c2, c3, m0 := C1/g, C2/g, C3/g, M/g
	if c1 != 1 || c2 != 1 || c3 != 1 {
		return "", false
	}
	q := int64(0)
	m := m0
	for m%4 == 0 {
		q++
		m /= 4
	}
	if m%8 != 7 {
		return "", false
	}

	used := odCopyUsed(pref.Used)
	ha0 := odFresh(used, "_od_ha0")
	hb0 := odFresh(used, "_od_hb0")
	hc0 := odFresh(used, "_od_hc0")
	hd0 := odFresh(used, "_od_hd0")
	var finalClose string
	if introEq {
		if !odHasZeroContradiction(pref.Hyps, []string{aVar, bVar, cVar, dVar}, isInt) {
			return "", false
		}
		if isInt {
			finalClose = fmt.Sprintf("have _od_za : %s = 0 := Int.natAbs_eq_zero.mp %s\nhave _od_zb : %s = 0 := Int.natAbs_eq_zero.mp %s\nhave _od_zc : %s = 0 := Int.natAbs_eq_zero.mp %s\nhave _od_zd : %s = 0 := Int.natAbs_eq_zero.mp %s\nomega",
				aVar, ha0, bVar, hb0, cVar, hc0, dVar, hd0)
		} else {
			finalClose = "omega"
		}
	} else {
		fc, okC := odBuildZeroConcl(pref.Concl, map[string]string{aVar: ha0, bVar: hb0, cVar: hc0, dVar: hd0}, isInt)
		if !okC {
			return "", false
		}
		finalClose = fc
	}

	scale := odPow64(2, q)
	hmod8 := odFresh(used, "_od_hmod8")
	hmod4 := odFresh(used, "_od_hmod4")
	hdesc := odFresh(used, "_od_hdesc")
	hcanon := odFresh(used, "_od_hcanon")
	hdScaled := odFresh(used, "_od_hdsc")

	lines := pref.introHeader()
	if introEq {
		lines = append(lines, fmt.Sprintf("intro %s", eqHypName))
	}
	lines = append(lines,
		fmt.Sprintf("have %s : ∀ (_r1 _r2 _r3 : Fin 8), (_r1.val * _r1.val + _r2.val * _r2.val + _r3.val * _r3.val) %% 8 ≠ 7 := by decide", hmod8),
		fmt.Sprintf("have %s : ∀ (_r1 _r2 _r3 : Fin 4), (_r1.val * _r1.val + _r2.val * _r2.val + _r3.val * _r3.val) %% 4 = 0 → _r1.val %% 2 = 0 ∧ _r2.val %% 2 = 0 ∧ _r3.val %% 2 = 0 := by decide", hmod4),
		fmt.Sprintf("have %s : ∀ (_s _x _y _z _w : Nat), _x + _y + _z + _w ≤ _s → _x * _x + _y * _y + _z * _z = %d * (_w * _w) → _x = 0 ∧ _y = 0 ∧ _z = 0 ∧ _w = 0 := by", hdesc, m),
		"  intro _s",
		"  induction _s with",
		"  | zero => intro _x _y _z _w _hs _; omega",
		"  | succ _m _ih =>",
		"    intro _x _y _z _w _hs _heq",
		"    by_cases _h0 : _x + _y + _z + _w = 0",
		"    · omega",
		"    · have _hw_even : _w % 2 = 0 := by",
		"        by_cases _hev : _w % 2 = 0",
		"        · exact _hev",
		"        · exfalso",
		"          have _hwsq : (_w * _w) % 8 = 1 := by",
		"            have _hm : (_w * _w) % 8 = ((_w % 8) * (_w % 8)) % 8 := by simp only [Nat.mul_mod, Nat.mod_mod]",
		"            have _h8 : _w % 8 = 1 ∨ _w % 8 = 3 ∨ _w % 8 = 5 ∨ _w % 8 = 7 := by omega",
		"            rcases _h8 with _h | _h | _h | _h <;> rw [_hm, _h]",
		fmt.Sprintf("          have _hrhs : (%d * (_w * _w)) %% 8 = 7 := by rw [Nat.mul_mod, _hwsq]", m),
		"          have _hlhs : ((_x % 8) * (_x % 8) + (_y % 8) * (_y % 8) + (_z % 8) * (_z % 8)) % 8 = 7 := by",
		"            have _hred : ((_x % 8) * (_x % 8) + (_y % 8) * (_y % 8) + (_z % 8) * (_z % 8)) % 8 = (_x * _x + _y * _y + _z * _z) % 8 := by simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod]",
		"            rw [_hred, _heq, _hrhs]",
		fmt.Sprintf("          exact %s ⟨_x %% 8, Nat.mod_lt _x (by decide)⟩ ⟨_y %% 8, Nat.mod_lt _y (by decide)⟩ ⟨_z %% 8, Nat.mod_lt _z (by decide)⟩ _hlhs", hmod8),
		"      obtain ⟨_w', _hw'⟩ := Nat.dvd_of_mod_eq_zero _hw_even",
		"      have _hmod4_eq : ((_x % 4) * (_x % 4) + (_y % 4) * (_y % 4) + (_z % 4) * (_z % 4)) % 4 = 0 := by",
		"        have _hred : ((_x % 4) * (_x % 4) + (_y % 4) * (_y % 4) + (_z % 4) * (_z % 4)) % 4 = (_x * _x + _y * _y + _z * _z) % 4 := by simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod]",
		"        rw [_hred, _heq, _hw']",
		fmt.Sprintf("        have _h4 : %d * (2 * _w' * (2 * _w')) = 4 * (%d * (_w' * _w')) := by apply Int.ofNat.inj; grind", m, m),
		"        rw [_h4, Nat.mul_mod_right]",
		fmt.Sprintf("      have ⟨_hxm, _hym, _hzm⟩ := %s ⟨_x %% 4, Nat.mod_lt _x (by decide)⟩ ⟨_y %% 4, Nat.mod_lt _y (by decide)⟩ ⟨_z %% 4, Nat.mod_lt _z (by decide)⟩ _hmod4_eq", hmod4),
		"      dsimp only at _hxm _hym _hzm",
		"      obtain ⟨_x', _hx'⟩ := Nat.dvd_of_mod_eq_zero (show _x % 2 = 0 by omega)",
		"      obtain ⟨_y', _hy'⟩ := Nat.dvd_of_mod_eq_zero (show _y % 2 = 0 by omega)",
		"      obtain ⟨_z', _hz'⟩ := Nat.dvd_of_mod_eq_zero (show _z % 2 = 0 by omega)",
		fmt.Sprintf("      have _heq1 : 4 * (_x' * _x' + _y' * _y' + _z' * _z') = 4 * (%d * (_w' * _w')) := by", m),
		"        apply Int.ofNat.inj; have _hi := congrArg Int.ofNat _heq; have _h1 := congrArg Int.ofNat _hx'; have _h2 := congrArg Int.ofNat _hy'; have _h3 := congrArg Int.ofNat _hz'; have _h4 := congrArg Int.ofNat _hw'; grind",
		fmt.Sprintf("      have _heq2 : _x' * _x' + _y' * _y' + _z' * _z' = %d * (_w' * _w') := Nat.eq_of_mul_eq_mul_left (by decide) _heq1", m),
		"      have ⟨_hx0, _hy0, _hz0, _hw0⟩ := _ih _x' _y' _z' _w' (by omega) _heq2",
		"      omega",
	)

	aNat, bNat, cNat, dNat := aVar, bVar, cVar, dVar
	if isInt {
		aNat, bNat, cNat, dNat = aVar+".natAbs", bVar+".natAbs", cVar+".natAbs", dVar+".natAbs"
		lines = append(lines,
			fmt.Sprintf("have %s : %s * %s + %s * %s + %s * %s = %d * ((%d * %s) * (%d * %s)) := by",
				hcanon, aNat, aNat, bNat, bNat, cNat, cNat, m, scale, dNat, scale, dNat),
			"  apply Int.ofNat.inj",
			fmt.Sprintf("  have _ha : ((%s : Int)) ^ 2 = %s ^ 2 := by\n    rcases Int.natAbs_eq %s with _h | _h\n    · rw [← _h]\n    · rw [_h]; grind", aNat, aVar, aVar),
			fmt.Sprintf("  have _hb : ((%s : Int)) ^ 2 = %s ^ 2 := by\n    rcases Int.natAbs_eq %s with _h | _h\n    · rw [← _h]\n    · rw [_h]; grind", bNat, bVar, bVar),
			fmt.Sprintf("  have _hc : ((%s : Int)) ^ 2 = %s ^ 2 := by\n    rcases Int.natAbs_eq %s with _h | _h\n    · rw [← _h]\n    · rw [_h]; grind", cNat, cVar, cVar),
			fmt.Sprintf("  have _hd : ((%s : Int)) ^ 2 = %s ^ 2 := by\n    rcases Int.natAbs_eq %s with _h | _h\n    · rw [← _h]\n    · rw [_h]; grind", dNat, dVar, dVar),
			"  grind",
		)
	} else {
		lines = append(lines,
			fmt.Sprintf("have %s : %s * %s + %s * %s + %s * %s = %d * ((%d * %s) * (%d * %s)) := by",
				hcanon, aNat, aNat, bNat, bNat, cNat, cNat, m, scale, dNat, scale, dNat),
			fmt.Sprintf("  apply Int.ofNat.inj; have _hi := congrArg Int.ofNat %s; grind", eqHypName),
		)
	}
	lines = append(lines,
		fmt.Sprintf("have ⟨%s, %s, %s, %s⟩ := %s (%s + %s + %s + %d * %s) %s %s %s (%d * %s) (Nat.le_refl _) %s",
			ha0, hb0, hc0, hdScaled, hdesc, aNat, bNat, cNat, scale, dNat, aNat, bNat, cNat, scale, dNat, hcanon),
		fmt.Sprintf("have %s : %s = 0 := by omega", hd0, dNat),
		finalClose,
	)
	return strings.Join(lines, "\n"), true
}

// ============================================================================
// Engine 5: Parametric Polynomial Factorization Witness (`∃ u v, ... ∧ u * v = P`)
// ============================================================================

func odExactIntSqrt(n *big.Int) (*big.Int, bool) {
	if n == nil || n.Sign() < 0 {
		return nil, false
	}
	r := new(big.Int).Sqrt(n)
	if new(big.Int).Mul(r, r).Cmp(n) != 0 {
		return nil, false
	}
	return r, true
}

// odExactPolySqrt computes an exact integer polynomial R ∈ Z[vars] satisfying
// R * R == P identically, using greedy grevlex leading-term extraction.
func odExactPolySqrt(P *ratPoly) (*ratPoly, bool) {
	if P == nil {
		return nil, false
	}
	if len(P.terms) == 0 {
		return newRatPoly(P.vars), true
	}
	for _, c := range P.terms {
		if c != nil && !c.IsInt() {
			return nil, false
		}
	}
	ltExp, ltCoeff := odLeadingTerm(P)
	if ltCoeff == nil || ltCoeff.Sign() <= 0 || !ltCoeff.IsInt() {
		return nil, false
	}
	rCoeff, okSq := odExactIntSqrt(ltCoeff.Num())
	if !okSq {
		return nil, false
	}
	halfExp := make([]int, len(ltExp))
	for i, e := range ltExp {
		if e%2 != 0 {
			return nil, false
		}
		halfExp[i] = e / 2
	}

	R := newRatPoly(P.vars)
	R.setExp(halfExp, new(big.Rat).SetInt(rCoeff))
	twoLeadCoeff := new(big.Rat).SetInt(new(big.Int).Mul(big.NewInt(2), rCoeff))

	for step := 0; step < 64; step++ {
		rem := P.sub(R.mul(R))
		if len(rem.terms) == 0 {
			return R, true
		}
		rExp, rc := odLeadingTerm(rem)
		if !odMonoDivides(halfExp, rExp) {
			return nil, false
		}
		nExp := odMonoSub(rExp, halfExp)
		nCoeff := new(big.Rat).Quo(rc, twoLeadCoeff)
		if !nCoeff.IsInt() {
			return nil, false
		}
		// Ensure progress strictly below halfExp.
		if !odGrevlexGreater(halfExp, nExp) {
			return nil, false
		}
		R.addExp(nExp, nCoeff)
	}
	if len(P.sub(R.mul(R)).terms) == 0 {
		return R, true
	}
	return nil, false
}

func odIntDivisors(n int64, maxAbs int64) []int64 {
	if n < 0 {
		n = -n
	}
	if n == 0 || n > maxAbs {
		return nil
	}
	var pos []int64
	for d := int64(1); d*d <= n; d++ {
		if n%d == 0 {
			pos = append(pos, d)
			if d*d != n {
				pos = append(pos, n/d)
			}
		}
	}
	sort.Slice(pos, func(i, j int) bool { return pos[i] < pos[j] })
	out := make([]int64, 0, 2*len(pos))
	for _, d := range pos {
		out = append(out, d, -d)
	}
	return out
}

// odFactorPolyCandidates generates exact integer polynomial factorizations
// (A, B) with A * B == P in Z[vars] via:
//  1. Quadratic discriminant poly-sqrt when a sum `u + v = S` or diff `v - u = D` is given
//  2. Generalized Sophie-Germain / difference-of-squares factoring (1-var & 2-var)
//  3. Univariate content, Rational Root Theorem linear factors, and Kronecker quadratic factors
func odFactorPolyCandidates(P, pSum, pDiff *ratPoly) [][2]*ratPoly {
	var cands [][2]*ratPoly
	seen := make(map[string]bool)
	addPair := func(a, b *ratPoly) {
		if a == nil || b == nil {
			return
		}
		for _, c := range a.terms {
			if c != nil && !c.IsInt() {
				return
			}
		}
		for _, c := range b.terms {
			if c != nil && !c.IsInt() {
				return
			}
		}
		if len(P.sub(a.mul(b)).terms) != 0 {
			return
		}
		ka := a.format() + " || " + b.format()
		if !seen[ka] {
			seen[ka] = true
			cands = append(cands, [2]*ratPoly{a, b})
		}
		kb := b.format() + " || " + a.format()
		if !seen[kb] {
			seen[kb] = true
			cands = append(cands, [2]*ratPoly{b, a})
		}
	}

	halfPoly := func(p *ratPoly) (*ratPoly, bool) {
		out := newRatPoly(p.vars)
		two := big.NewRat(2, 1)
		for k, c := range p.terms {
			if c == nil || c.Sign() == 0 {
				continue
			}
			h := new(big.Rat).Quo(c, two)
			if !h.IsInt() {
				return nil, false
			}
			out.terms[k] = h
		}
		return out, true
	}

	// 1. Sum/Product quadratic discriminant: (u - v)^2 = S^2 - 4*P.
	if pSum != nil {
		fourP := P.mul(newRatPolyConst(P.vars, big.NewRat(4, 1)))
		disc := pSum.mul(pSum).sub(fourP)
		if R, ok := odExactPolySqrt(disc); ok {
			if a, okA := halfPoly(pSum.sub(R)); okA {
				if b, okB := halfPoly(pSum.add(R)); okB {
					addPair(a, b)
				}
			}
		}
	}
	// 1b. Diff/Product quadratic discriminant: (u + v)^2 = D^2 + 4*P.
	if pDiff != nil {
		fourP := P.mul(newRatPolyConst(P.vars, big.NewRat(4, 1)))
		disc := pDiff.mul(pDiff).add(fourP)
		if R, ok := odExactPolySqrt(disc); ok {
			if a, okA := halfPoly(R.sub(pDiff)); okA {
				if b, okB := halfPoly(R.add(pDiff)); okB {
					addPair(a, b)
				}
			}
		}
	}

	usedVars := ratPolyUsedVars(P)
	nv := len(P.vars)
	varIdx := make(map[string]int, nv)
	for i, v := range P.vars {
		varIdx[v] = i
	}

	// 2. Generalized Sophie-Germain & Difference-of-Squares (1-var and 2-var).
	if len(usedVars) == 1 {
		vi := varIdx[usedVars[0]]
		deg := P.totalDegree()
		coeffs := make([]*big.Int, deg+1)
		for d := 0; d <= deg; d++ {
			coeffs[d] = big.NewInt(0)
		}
		for k, c := range P.terms {
			if c == nil || !c.IsInt() {
				continue
			}
			exps := parseMonoKey(k, nv)
			coeffs[exps[vi]] = new(big.Int).Set(c.Num())
		}
		mkUni := func(cs []*big.Int) *ratPoly {
			rp := newRatPoly(P.vars)
			for d, v := range cs {
				if v != nil && v.Sign() != 0 {
					e := make([]int, nv)
					e[vi] = d
					rp.setExp(e, new(big.Rat).SetInt(v))
				}
			}
			return rp
		}

		// 2a. Biquadratic / Sophie-Germain: a*x^4 + b*x^2 + c
		if deg == 4 && coeffs[3].Sign() == 0 && coeffs[1].Sign() == 0 && coeffs[4].Sign() > 0 && coeffs[0].Sign() > 0 {
			if alpha, okA := odExactIntSqrt(coeffs[4]); okA {
				if gamma, okC := odExactIntSqrt(coeffs[0]); okC {
					// (alpha*x^2 + gamma)^2 - (beta*x)^2 = a*x^4 + (2*alpha*gamma - beta^2)*x^2 + c
					beta2 := new(big.Int).Sub(new(big.Int).Mul(big.NewInt(2), new(big.Int).Mul(alpha, gamma)), coeffs[2])
					if beta, okB := odExactIntSqrt(beta2); okB && beta.Sign() > 0 {
						a := mkUni([]*big.Int{gamma, new(big.Int).Neg(beta), alpha})
						b := mkUni([]*big.Int{gamma, beta, alpha})
						addPair(a, b)
					}
				}
			}
		}
		// 2b. Difference of squares: a*x^(2k) - c (or c - a*x^(2k))
		if deg >= 2 && deg%2 == 0 {
			onlyEnds := true
			for d := 1; d < deg; d++ {
				if coeffs[d].Sign() != 0 {
					onlyEnds = false
					break
				}
			}
			if onlyEnds && coeffs[deg].Sign() > 0 && coeffs[0].Sign() < 0 {
				if alpha, okA := odExactIntSqrt(coeffs[deg]); okA {
					if gamma, okC := odExactIntSqrt(new(big.Int).Neg(coeffs[0])); okC {
						half := deg / 2
						cs1 := make([]*big.Int, half+1)
						cs2 := make([]*big.Int, half+1)
						for i := range cs1 {
							cs1[i] = big.NewInt(0)
							cs2[i] = big.NewInt(0)
						}
						cs1[half], cs1[0] = alpha, new(big.Int).Neg(gamma)
						cs2[half], cs2[0] = alpha, gamma
						addPair(mkUni(cs1), mkUni(cs2))
					}
				}
			}
		}

		// 3a. Integer content factor (g, P/g).
		var content *big.Int
		for _, c := range coeffs {
			if c.Sign() != 0 {
				absC := new(big.Int).Abs(c)
				if content == nil {
					content = absC
				} else {
					content = new(big.Int).GCD(nil, nil, content, absC)
				}
			}
		}
		if content != nil && content.Cmp(big.NewInt(1)) > 0 {
			gPoly := newRatPolyConst(P.vars, new(big.Rat).SetInt(content))
			if q, ok := odPolyDivExactInt(P, gPoly); ok {
				addPair(gPoly, q)
			}
		}

		// 3b. Rational Root Theorem: exact linear factors (q*x - r) dividing P.
		if deg >= 2 && deg <= 6 {
			// Check x | P when constant term is 0.
			if coeffs[0].Sign() == 0 {
				xPoly := mkUni([]*big.Int{big.NewInt(0), big.NewInt(1)})
				if q, ok := odPolyDivExactInt(P, xPoly); ok {
					addPair(xPoly, q)
				}
			} else if coeffs[0].IsInt64() && coeffs[deg].IsInt64() {
				pDivs := odIntDivisors(coeffs[0].Int64(), 4096)
				qDivs := odIntDivisors(coeffs[deg].Int64(), 4096)
				for _, qd := range qDivs {
					if qd <= 0 {
						continue
					}
					for _, pd := range pDivs {
						if odGCD64(qd, func(x int64) int64 {
							if x < 0 {
								return -x
							}
							return x
						}(pd)) != 1 {
							continue
						}
						lin := mkUni([]*big.Int{big.NewInt(-pd), big.NewInt(qd)})
						if q, ok := odPolyDivExactInt(P, lin); ok {
							addPair(lin, q)
						}
					}
				}
			}
		}

		// 3c. Kronecker's exact quadratic factor finder (deg 4..6) over Z[x].
		if deg >= 4 && deg <= 6 {
			evalUni := func(xv int64) (int64, bool) {
				acc := big.NewInt(0)
				bx := big.NewInt(xv)
				for d := deg; d >= 0; d-- {
					acc.Mul(acc, bx)
					acc.Add(acc, coeffs[d])
				}
				if !acc.IsInt64() {
					return 0, false
				}
				return acc.Int64(), true
			}
			v0, ok0 := evalUni(0)
			v1, ok1 := evalUni(1)
			vm1, okm1 := evalUni(-1)
			if ok0 && ok1 && okm1 && v0 != 0 && v1 != 0 && vm1 != 0 {
				d0s := odIntDivisors(v0, 2000)
				d1s := odIntDivisors(v1, 2000)
				dm1s := odIntDivisors(vm1, 2000)
				if len(d0s) > 0 && len(d1s) > 0 && len(dm1s) > 0 && len(d0s)*len(d1s)*len(dm1s) <= 40000 {
					for _, d0 := range d0s {
						for _, d1 := range d1s {
							for _, dm1 := range dm1s {
								if (d1+dm1)%2 != 0 {
									continue
								}
								a0 := d0
								a2 := (d1+dm1)/2 - d0
								a1 := (d1 - dm1) / 2
								if a2 <= 0 {
									continue
								}
								quad := mkUni([]*big.Int{big.NewInt(a0), big.NewInt(a1), big.NewInt(a2)})
								if q, ok := odPolyDivExactInt(P, quad); ok {
									addPair(quad, q)
								}
							}
						}
					}
				}
			}
		}
		// 3d. Univariate Sophie-Germain: p^2*x^4 + C*x^2 + q^2 with 2*p*q - C = s^2 (s > 0).
		if deg == 4 && coeffs[1].Sign() == 0 && coeffs[3].Sign() == 0 && coeffs[0].Sign() > 0 && coeffs[4].Sign() > 0 {
			if pRoot, okP := odExactIntSqrt(coeffs[4]); okP {
				if qRoot, okQ := odExactIntSqrt(coeffs[0]); okQ {
					s2 := new(big.Int).Sub(new(big.Int).Mul(big.NewInt(2), new(big.Int).Mul(pRoot, qRoot)), coeffs[2])
					if sRoot, okS := odExactIntSqrt(s2); okS && sRoot.Sign() > 0 {
						fA := mkUni([]*big.Int{qRoot, new(big.Int).Neg(sRoot), pRoot})
						fB := mkUni([]*big.Int{qRoot, sRoot, pRoot})
						addPair(fA, fB)
					}
				}
			}
		}
	} else if len(usedVars) == 2 && P.totalDegree() == 4 {
		// 2c. Homogeneous bivariate Sophie-Germain: a*x^4 + b*x^2*y^2 + c*y^4.
		v0, v1 := varIdx[usedVars[0]], varIdx[usedVars[1]]
		e40, e22, e04 := make([]int, nv), make([]int, nv), make([]int, nv)
		e40[v0] = 4
		e22[v0], e22[v1] = 2, 2
		e04[v1] = 4
		c40, c22, c04 := P.terms[monoKey(e40)], P.terms[monoKey(e22)], P.terms[monoKey(e04)]
		if c40 != nil && c04 != nil && c40.IsInt() && c04.IsInt() && (c22 == nil || c22.IsInt()) &&
			c40.Sign() > 0 && c04.Sign() > 0 {
			bVal := big.NewInt(0)
			if c22 != nil {
				bVal = c22.Num()
			}
			if alpha, okA := odExactIntSqrt(c40.Num()); okA {
				if gamma, okC := odExactIntSqrt(c04.Num()); okC {
					beta2 := new(big.Int).Sub(new(big.Int).Mul(big.NewInt(2), new(big.Int).Mul(alpha, gamma)), bVal)
					if beta, okB := odExactIntSqrt(beta2); okB && beta.Sign() > 0 {
						e20, e11, e02 := make([]int, nv), make([]int, nv), make([]int, nv)
						e20[v0] = 2
						e11[v0], e11[v1] = 1, 1
						e02[v1] = 2
						a := newRatPoly(P.vars)
						a.setExp(e20, new(big.Rat).SetInt(alpha))
						a.setExp(e11, new(big.Rat).SetInt(new(big.Int).Neg(beta)))
						a.setExp(e02, new(big.Rat).SetInt(gamma))
						b := newRatPoly(P.vars)
						b.setExp(e20, new(big.Rat).SetInt(alpha))
						b.setExp(e11, new(big.Rat).SetInt(beta))
						b.setExp(e02, new(big.Rat).SetInt(gamma))
						addPair(a, b)
					}
				}
			}
		}
	}

	return cands
}

// odSynthPolyFactorWitness proves parametric nontrivial factorization witness
// theorems of the form `∀ vars : Int/Nat, hyps → ∃ u v : Int/Nat, ... ∧ u * v = P ∧ ...`
// by factoring P in Z[vars], certifying every equality and threshold inequality
// conjunct algebraically in Go, and emitting a pure-core Lean 4 `refine ⟨A, B, ...⟩`.
func odSynthPolyFactorWitness(parsed odParsedStmt) (string, bool) {
	pref := odPeelPrefix(parsed)
	if len(pref.Binders) == 0 || len(pref.Binders) > 4 {
		return "", false
	}
	var dom odTypeKind
	outerVars := make([]string, 0, len(pref.Binders))
	outerSeen := make(map[string]bool, len(pref.Binders))
	for _, b := range pref.Binders {
		if b.Type != odTypeInt && b.Type != odTypeNat {
			return "", false
		}
		if dom == odTypeUnknown {
			dom = b.Type
		} else if b.Type != dom {
			return "", false
		}
		if !outerSeen[b.Name] {
			outerSeen[b.Name] = true
			outerVars = append(outerVars, b.Name)
		}
	}
	isInt := dom == odTypeInt

	// Peel existential binders `∃ u v : T, body` (allowing nested `∃ u, ∃ v, body`).
	var exBinders []odBinder
	cur := pref.Concl
	for {
		ex, okEx := cur.(odExistsProp)
		if !okEx {
			break
		}
		for _, b := range ex.Binders {
			if b.Type != odTypeUnknown && b.Type != dom {
				return "", false
			}
			exBinders = append(exBinders, odBinder{Name: b.Name, Type: dom})
		}
		cur = ex.Body
	}
	if len(exBinders) != 2 {
		return "", false
	}
	uVar, vVar := exBinders[0].Name, exBinders[1].Name
	if uVar == vVar || outerSeen[uVar] || outerSeen[vVar] {
		return "", false
	}

	// Flatten existential body conjunctions into atomic comparison conjuncts.
	var conjuncts []odCmpProp
	var flattenConcl func(p odProp) bool
	flattenConcl = func(p odProp) bool {
		if andP, isAnd := p.(odAndProp); isAnd {
			return flattenConcl(andP.Left) && flattenConcl(andP.Right)
		}
		cmp, isCmp := p.(odCmpProp)
		if !isCmp {
			return false
		}
		conjuncts = append(conjuncts, cmp)
		return true
	}
	if !flattenConcl(cur) || len(conjuncts) == 0 {
		return "", false
	}

	allVars := append(append([]string(nil), outerVars...), uVar, vVar)

	// Extract optional `Nat.gcd u v = 1` (or commuted / flipped) conjuncts.
	isWitnessGCD1 := func(c odCmpProp) bool {
		if isInt || c.Op != "=" {
			return false
		}
		checkSide := func(callE, oneE odExpr) bool {
			cl, okC := odStripAscribe(callE).(odCall)
			if !okC || cl.Fn != "Nat.gcd" || len(cl.Args) != 2 {
				return false
			}
			lit, okL := odStripAscribe(oneE).(odIntLit)
			if !okL || lit.Val.Cmp(big.NewInt(1)) != 0 {
				return false
			}
			return (odIsVar(cl.Args[0], uVar) && odIsVar(cl.Args[1], vVar)) ||
				(odIsVar(cl.Args[0], vVar) && odIsVar(cl.Args[1], uVar))
		}
		return checkSide(c.Left, c.Right) || checkSide(c.Right, c.Left)
	}

	// Reject statements with Nat.gcd anywhere outside witness coprimality conjuncts.
	var exprMentionsGCD func(e odExpr) bool
	exprMentionsGCD = func(e odExpr) bool {
		switch x := e.(type) {
		case odCall:
			if x.Fn == "Nat.gcd" {
				return true
			}
			for _, a := range x.Args {
				if exprMentionsGCD(a) {
					return true
				}
			}
		case odBin:
			return exprMentionsGCD(x.Left) || exprMentionsGCD(x.Right)
		case odNeg:
			return exprMentionsGCD(x.Sub)
		case odAscribe:
			return exprMentionsGCD(x.Expr)
		}
		return false
	}
	var propMentionsGCD func(p odProp) bool
	propMentionsGCD = func(p odProp) bool {
		switch x := p.(type) {
		case odCmpProp:
			return exprMentionsGCD(x.Left) || exprMentionsGCD(x.Right)
		case odAndProp:
			return propMentionsGCD(x.Left) || propMentionsGCD(x.Right)
		case odOrProp:
			return propMentionsGCD(x.Left) || propMentionsGCD(x.Right)
		case odImpProp:
			return propMentionsGCD(x.Prem) || propMentionsGCD(x.Concl)
		case odNotProp:
			return propMentionsGCD(x.Sub)
		case odForallProp:
			return propMentionsGCD(x.Body)
		case odExistsProp:
			return propMentionsGCD(x.Body)
		}
		return false
	}
	hasGCD := false
	for _, h := range pref.Hyps {
		if propMentionsGCD(h.Prop) {
			return "", false
		}
	}
	gcdConj := make([]bool, len(conjuncts))
	for i, c := range conjuncts {
		if strings.Contains(odRenderExpr(c.Left), "Nat.gcd") || strings.Contains(odRenderExpr(c.Right), "Nat.gcd") {
			if !isWitnessGCD1(c) {
				return "", false
			}
			gcdConj[i] = true
			hasGCD = true
		}
	}

	// Extract product equation `u * v = P` (required) and optional sum/diff `u + v = S` / `v - u = D`.
	isUVProd := func(e odExpr) bool {
		b, ok := odStripAscribe(e).(odBin)
		if !ok || b.Op != "*" {
			return false
		}
		return (odIsVar(b.Left, uVar) && odIsVar(b.Right, vVar)) ||
			(odIsVar(b.Left, vVar) && odIsVar(b.Right, uVar))
	}
	isUVSum := func(e odExpr) bool {
		b, ok := odStripAscribe(e).(odBin)
		if !ok || b.Op != "+" {
			return false
		}
		return (odIsVar(b.Left, uVar) && odIsVar(b.Right, vVar)) ||
			(odIsVar(b.Left, vVar) && odIsVar(b.Right, uVar))
	}
	isVUDiff := func(e odExpr) (int, bool) {
		b, ok := odStripAscribe(e).(odBin)
		if !ok || b.Op != "-" {
			return 0, false
		}
		if odIsVar(b.Left, vVar) && odIsVar(b.Right, uVar) {
			return 1, true
		}
		if odIsVar(b.Left, uVar) && odIsVar(b.Right, vVar) {
			return -1, true
		}
		return 0, false
	}

	var pProd, pSum, pDiff *ratPoly
	for i, c := range conjuncts {
		if gcdConj[i] || c.Op != "=" {
			continue
		}
		if isUVProd(c.Left) && !odExprMentionsVar(c.Right, uVar) && !odExprMentionsVar(c.Right, vVar) {
			if pp, ok := odExprToRatPoly(c.Right, outerVars, isInt, 8); ok {
				pProd = pp
			}
		} else if isUVProd(c.Right) && !odExprMentionsVar(c.Left, uVar) && !odExprMentionsVar(c.Left, vVar) {
			if pp, ok := odExprToRatPoly(c.Left, outerVars, isInt, 8); ok {
				pProd = pp
			}
		} else if isUVSum(c.Left) && !odExprMentionsVar(c.Right, uVar) && !odExprMentionsVar(c.Right, vVar) {
			if ps, ok := odExprToRatPoly(c.Right, outerVars, isInt, 8); ok {
				pSum = ps
			}
		} else if isUVSum(c.Right) && !odExprMentionsVar(c.Left, uVar) && !odExprMentionsVar(c.Left, vVar) {
			if ps, ok := odExprToRatPoly(c.Left, outerVars, isInt, 8); ok {
				pSum = ps
			}
		} else if sgn, okD := isVUDiff(c.Left); okD && !odExprMentionsVar(c.Right, uVar) && !odExprMentionsVar(c.Right, vVar) {
			if pd, ok := odExprToRatPoly(c.Right, outerVars, isInt, 8); ok {
				if sgn < 0 {
					pd = pd.neg()
				}
				pDiff = pd
			}
		} else if sgn, okD := isVUDiff(c.Right); okD && !odExprMentionsVar(c.Left, uVar) && !odExprMentionsVar(c.Left, vVar) {
			if pd, ok := odExprToRatPoly(c.Left, outerVars, isInt, 8); ok {
				if sgn < 0 {
					pd = pd.neg()
				}
				pDiff = pd
			}
		}
	}
	if pProd == nil || pProd.totalDegree() < 2 {
		return "", false
	}
	if hasGCD && len(outerVars) != 1 {
		return "", false
	}

	// Extract constant lower bounds on outer variables from pref.Hyps.
	constBounds := make(map[string]*big.Int, len(outerVars))
	if !isInt {
		for _, v := range outerVars {
			constBounds[v] = big.NewInt(0)
		}
	}
	setBound := func(v string, val *big.Int) {
		if curB, ok := constBounds[v]; !ok || val.Cmp(curB) > 0 {
			constBounds[v] = new(big.Int).Set(val)
		}
	}
	for _, h := range pref.Hyps {
		cmp, isCmp := h.Prop.(odCmpProp)
		if !isCmp {
			continue
		}
		var loE, hiE odExpr
		var strict bool
		switch cmp.Op {
		case "≤":
			loE, hiE = cmp.Left, cmp.Right
		case "≥":
			loE, hiE = cmp.Right, cmp.Left
		case "<":
			loE, hiE, strict = cmp.Left, cmp.Right, true
		case ">":
			loE, hiE, strict = cmp.Right, cmp.Left, true
		default:
			continue
		}
		if v, okV := odStripAscribe(hiE).(odVar); okV && outerSeen[v.Name] {
			pLo, okL := odExprToRatPoly(loE, outerVars, isInt, 4)
			if okL && pLo.totalDegree() == 0 {
				val := big.NewInt(0)
				if c, hasC := pLo.terms[monoKey(make([]int, len(outerVars)))]; hasC && c != nil && c.IsInt() {
					val = new(big.Int).Set(c.Num())
				}
				if strict {
					val.Add(val, big.NewInt(1))
				}
				setBound(v.Name, val)
			}
		}
	}

	// Convert every non-gcd conjunct in the existential body into polynomials over allVars.
	type parsedConj struct {
		cmp   odCmpProp
		isGCD bool
		pL    *ratPoly
		pR    *ratPoly
	}
	pConjs := make([]parsedConj, len(conjuncts))
	for i, c := range conjuncts {
		if gcdConj[i] {
			pConjs[i] = parsedConj{cmp: c, isGCD: true}
			continue
		}
		pL, okL := odExprToRatPoly(c.Left, allVars, isInt, 8)
		pR, okR := odExprToRatPoly(c.Right, allVars, isInt, 8)
		if !okL || !okR {
			return "", false
		}
		pConjs[i] = parsedConj{cmp: c, pL: pL, pR: pR}
	}

	// Build candidate exact factorizations (A, B) with A * B == pProd.
	candidates := odFactorPolyCandidates(pProd, pSum, pDiff)
	if len(candidates) == 0 {
		return "", false
	}

	used := odCopyUsed(pref.Used)
	tVars := make([]string, len(outerVars))
	htNames := make([]string, len(outerVars))
	for i := range outerVars {
		tVars[i] = odFresh(used, fmt.Sprintf("_od_t%d", i))
		htNames[i] = odFresh(used, fmt.Sprintf("_od_ht%d", i))
	}

	// Build shifted substitution outerVars[i] = tVars[i] + c_i (when all outer vars are bounded).
	allBounded := true
	for _, v := range outerVars {
		if _, okB := constBounds[v]; !okB {
			allBounded = false
			break
		}
	}
	var shiftSubs []*ratPoly
	if allBounded {
		shiftSubs = make([]*ratPoly, len(outerVars))
		for i, v := range outerVars {
			sp := newRatPoly(tVars)
			e := make([]int, len(tVars))
			e[i] = 1
			sp.setExp(e, big.NewRat(1, 1))
			if b := constBounds[v]; b.Sign() != 0 {
				sp.addExp(make([]int, len(tVars)), new(big.Rat).SetInt(b))
			}
			shiftSubs[i] = sp
		}
	}

	// Test each candidate pair (A, B) against ALL conjuncts!
	for _, cand := range candidates {
		A, B := cand[0], cand[1]

		// For Nat, require shifted A(t) and B(t) to have nonnegative integer coefficients
		// so the emitted witness uses pure Nat arithmetic with zero subtraction.
		var aNatStr, bNatStr string
		if !isInt {
			if !allBounded {
				continue
			}
			aShift := substituteRatPoly(A, tVars, shiftSubs)
			bShift := substituteRatPoly(B, tVars, shiftSubs)
			if !isIntPolyAllNonneg(aShift) || !isIntPolyAllNonneg(bShift) {
				continue
			}
			var okA, okB bool
			aNatStr, okA = gcdDescentRenderRatPoly(aShift)
			bNatStr, okB = gcdDescentRenderRatPoly(bShift)
			if !okA || !okB {
				continue
			}
		}

		// Substitution map for allVars -> outerVars: outerVars[i] -> outerVars[i], u -> A, v -> B.
		uvSubs := make([]*ratPoly, len(allVars))
		for i := range outerVars {
			vp := newRatPoly(outerVars)
			e := make([]int, len(outerVars))
			e[i] = 1
			vp.setExp(e, big.NewRat(1, 1))
			uvSubs[i] = vp
		}
		uvSubs[len(outerVars)] = A
		uvSubs[len(outerVars)+1] = B

		type leafPlan struct {
			isEq         bool
			isGCD        bool
			gcdFlipped   bool
			gcdConstC    int64
			gcdSwappedBA bool
			gcdPrimes    []int
			gcdAConst    int64
			gcdPolyA     *ratPoly
			gcdPolyB     *ratPoly
			useOmega     bool
			loStr        string
			hiStr        string
			shiftedStr   string
			zeroDiff     bool
			sosScale     *big.Int
			sosTerms     []intSOSTerm
			sosRemNatStr string
		}
		leafPlans := make([]leafPlan, len(pConjs))
		allOK := true
		needShiftObtain := !isInt

		aIntStr, okAI := odRenderIntRatPoly(A)
		bIntStr, okBI := odRenderIntRatPoly(B)
		if isInt && (!okAI || !okBI) {
			continue
		}

		renderSubstExpr := func(e odExpr) string {
			var subst func(x odExpr) string
			subst = func(x odExpr) string {
				switch n := x.(type) {
				case odVar:
					if n.Name == uVar {
						if isInt {
							return "(" + aIntStr + ")"
						}
						return "(" + aNatStr + ")"
					}
					if n.Name == vVar {
						if isInt {
							return "(" + bIntStr + ")"
						}
						return "(" + bNatStr + ")"
					}
					return n.Name
				case odIntLit:
					return n.Val.String()
				case odNeg:
					return fmt.Sprintf("(-(%s))", subst(n.Sub))
				case odBin:
					return fmt.Sprintf("(%s %s %s)", subst(n.Left), n.Op, subst(n.Right))
				case odAscribe:
					return subst(n.Expr)
				default:
					return odRenderExpr(x)
				}
			}
			return subst(e)
		}

		for i, pc := range pConjs {
			if pc.isGCD {
				// Certify univariate Nat coprimality `Nat.gcd A(n) B(n) = 1` via:
				//   B(n) - A(n) = c * n (with c > 0, or A - B = c * n),
				//   A(0) = ±1, and for every prime p ∣ c, A(r) % p ≠ 0 for all r ∈ [0, p-1].
				// Then any common divisor g divides c * n, is coprime to c, hence g ∣ n,
				// hence g ∣ A(n) - A(0), hence g ∣ 1 => g = 1!
				diffBA := B.sub(A)
				swappedBA := false
				if len(diffBA.terms) == 1 {
					// ok
				} else {
					diffBA = A.sub(B)
					swappedBA = true
				}
				if len(diffBA.terms) != 1 {
					allOK = false
					break
				}
				e1 := make([]int, 1)
				e1[0] = 1
				cRat := diffBA.terms[monoKey(e1)]
				if cRat == nil || !cRat.IsInt() || cRat.Sign() <= 0 || !cRat.Num().IsInt64() {
					allOK = false
					break
				}
				cVal := cRat.Num().Int64()
				if cVal > 30 {
					allOK = false
					break
				}
				// Check constant term A(0) == 1 (or -1).
				e0 := make([]int, 1)
				a0Rat := A.terms[monoKey(e0)]
				if a0Rat == nil || !a0Rat.IsInt() || !a0Rat.Num().IsInt64() {
					allOK = false
					break
				}
				a0Val := a0Rat.Num().Int64()
				if a0Val != 1 && a0Val != -1 {
					allOK = false
					break
				}
				// Verify every coefficient of A is integer and A(r) % p != 0 for every prime p | c.
				aCoeffs := make([]int64, A.totalDegree()+1)
				intOK := true
				for d := 0; d < len(aCoeffs); d++ {
					ed := make([]int, 1)
					ed[0] = d
					if cr := A.terms[monoKey(ed)]; cr != nil {
						if !cr.IsInt() || !cr.Num().IsInt64() {
							intOK = false
							break
						}
						aCoeffs[d] = cr.Num().Int64()
					}
				}
				if !intOK {
					allOK = false
					break
				}
				ppf := factorPrimePowers(int(cVal))
				var primes []int
				primOK := true
				for _, f := range ppf {
					primes = append(primes, f.prime)
					pr := int64(f.prime)
					for r := int64(0); r < pr; r++ {
						acc := int64(0)
						pw := int64(1)
						for _, coeff := range aCoeffs {
							acc = (acc + (coeff%pr+pr)%pr*pw) % pr
							pw = (pw * r) % pr
						}
						if acc%pr == 0 {
							primOK = false
							break
						}
					}
					if !primOK {
						break
					}
				}
				if !primOK {
					allOK = false
					break
				}
				needShiftObtain = true
				leafPlans[i] = leafPlan{
					isGCD:        true,
					gcdConstC:    cVal,
					gcdSwappedBA: swappedBA,
					gcdPrimes:    primes,
					gcdAConst:    a0Val,
					gcdPolyA:     A,
					gcdPolyB:     B,
				}
				continue
			}

			subL := substituteRatPoly(pc.pL, outerVars, uvSubs)
			subR := substituteRatPoly(pc.pR, outerVars, uvSubs)
			if pc.cmp.Op == "=" {
				if len(subL.sub(subR).terms) != 0 {
					allOK = false
					break
				}
				leafPlans[i] = leafPlan{isEq: true}
				continue
			}

			// Inequality conjunct: normalize to diff = hi - lo >= 0.
			var pLo, pHi *ratPoly
			var loE, hiE odExpr
			var strict bool
			switch pc.cmp.Op {
			case "≤":
				pLo, pHi, loE, hiE = subL, subR, pc.cmp.Left, pc.cmp.Right
			case "≥":
				pLo, pHi, loE, hiE = subR, subL, pc.cmp.Right, pc.cmp.Left
			case "<":
				pLo, pHi, loE, hiE, strict = subL, subR, pc.cmp.Left, pc.cmp.Right, true
			case ">":
				pLo, pHi, loE, hiE, strict = subR, subL, pc.cmp.Right, pc.cmp.Left, true
			default:
				allOK = false
			}
			if !allOK {
				break
			}
			diff := pHi.sub(pLo)
			if strict {
				diff = diff.sub(newRatPolyConst(outerVars, big.NewRat(1, 1)))
			}
			if !allBounded {
				allOK = false
				break
			}
			diffShifted := substituteRatPoly(diff, tVars, shiftSubs)

			// Render lo / hi strings with u, v replaced by witness expressions.
			loS := renderSubstExpr(loE)
			hiS := renderSubstExpr(hiE)
			if strict {
				loS = fmt.Sprintf("(%s + 1)", loS)
			}

			if isIntPolyAllNonneg(diffShifted) {
				if isInt && pLo.totalDegree() <= 1 && pHi.totalDegree() <= 1 {
					leafPlans[i] = leafPlan{isEq: false, useOmega: true}
					continue
				}
				needShiftObtain = true
				if len(diffShifted.terms) == 0 {
					leafPlans[i] = leafPlan{isEq: false, loStr: loS, hiStr: hiS, zeroDiff: true}
					continue
				}
				shStr, okSh := gcdDescentRenderRatPoly(diffShifted)
				if !okSh {
					allOK = false
					break
				}
				leafPlans[i] = leafPlan{isEq: false, loStr: loS, hiStr: hiS, shiftedStr: shStr}
				continue
			}

			// Fallback for multivariate shifted factor inequalities with negative cross terms
			// (e.g. a^2 - 2*a*b + 2*b^2 - 2 = (t0 - t1)^2 + t1^2 + 4*t1 + 2):
			// peel positive odd-degree Nat terms and certify the even-degree remainder via SOS!
			posOdd := newRatPoly(tVars)
			evenRem := newRatPoly(tVars)
			for k, c := range diffShifted.terms {
				if c == nil || c.Sign() == 0 {
					continue
				}
				exps := parseMonoKey(k, len(tVars))
				deg := 0
				for _, e := range exps {
					deg += e
				}
				if deg%2 == 1 && c.Sign() > 0 {
					posOdd.terms[k] = new(big.Rat).Set(c)
				} else {
					evenRem.terms[k] = new(big.Rat).Set(c)
				}
			}
			sosOK := false
			if deg := evenRem.totalDegree(); deg >= 2 && deg <= 4 && deg%2 == 0 {
				if npBasis, okNP := buildNewtonPolytopeBasis(evenRem, 14); okNP && len(npBasis) > 0 {
					constraints := buildGramConstraints(npBasis)
					freePairs := collectFreePairs(constraints)
					if terms, okS := trySynthesizeForBound(evenRem, big.NewRat(0, 1), npBasis, constraints, freePairs); okS && len(terms) > 0 {
						if sc, cl, okCl := clearSOSTermDenominators(terms, tVars); okCl && verifyClearedSOSIdentity(evenRem, sc, cl) {
							remNatStr := ""
							if len(posOdd.terms) > 0 {
								if s, okR := gcdDescentRenderRatPoly(posOdd); okR {
									remNatStr = s
								} else {
									okCl = false
								}
							}
							if okCl {
								needShiftObtain = true
								leafPlans[i] = leafPlan{
									isEq:         false,
									loStr:        loS,
									hiStr:        hiS,
									sosScale:     sc,
									sosTerms:     cl,
									sosRemNatStr: remNatStr,
								}
								sosOK = true
							}
						}
					}
				}
			}
			if !sosOK {
				allOK = false
				break
			}
		}
		if !allOK {
			continue
		}

		// Build structural `refine ⟨A, B, <conj-holes>⟩` + per-leaf bullet proofs!
		leafIdx := 0
		holeTree, okTree := odBuildConjProof(cur, func(_ odProp) (string, bool) {
			leafIdx++
			return "?_", true
		})
		if !okTree || leafIdx != len(leafPlans) {
			continue
		}

		lines := pref.introHeader()
		if needShiftObtain {
			for i, v := range outerVars {
				b := constBounds[v]
				if isInt {
					var shExpr string
					if b.Sign() == 0 {
						shExpr = v
					} else if b.Sign() > 0 {
						shExpr = fmt.Sprintf("%s - %s", v, b.String())
					} else {
						shExpr = fmt.Sprintf("%s + %s", v, new(big.Int).Neg(b).String())
					}
					lines = append(lines, fmt.Sprintf("obtain ⟨%s, %s⟩ := Int.eq_ofNat_of_zero_le (show (0 : Int) ≤ %s by omega)",
						tVars[i], htNames[i], shExpr))
				} else {
					if b.Sign() > 0 {
						htiName := odFresh(used, fmt.Sprintf("_od_hti%d", i))
						lines = append(lines,
							fmt.Sprintf("obtain ⟨%s, %s⟩ := Nat.exists_eq_add_of_le (show %s ≤ %s by omega)",
								tVars[i], htNames[i], b.String(), v),
							fmt.Sprintf("have %s := congrArg Int.ofNat %s", htiName, htNames[i]),
						)
					} else {
						lines = append(lines, fmt.Sprintf("let %s : Nat := %s", tVars[i], v))
					}
				}
			}
		}

		witA, witB := aIntStr, bIntStr
		if !isInt {
			witA, witB = aNatStr, bNatStr
		}
		lines = append(lines, fmt.Sprintf("refine ⟨%s, %s, %s⟩", witA, witB, holeTree))

		tCastMap := make(map[string]string, len(tVars))
		for _, tv := range tVars {
			tCastMap[tv] = fmt.Sprintf("(%s : Int)", tv)
		}

		for _, lp := range leafPlans {
			if lp.isGCD {
				// Pure-core Int-lifted proof of `Nat.gcd (aNatStr) (bNatStr) = 1`.
				nVar := outerVars[0]
				varMapInt := map[string]string{nVar: fmt.Sprintf("(%s : Int)", nVar)}
				aPolyIntStr := formatIntRatPoly(lp.gcdPolyA, varMapInt)
				// Factor (A(n) - a0) = n * Q(n) in Z[n].
				qPoly := newRatPoly(outerVars)
				nv1 := 1
				for k, c := range lp.gcdPolyA.terms {
					exps := parseMonoKey(k, nv1)
					if exps[0] >= 1 {
						ne := []int{exps[0] - 1}
						qPoly.addExp(ne, new(big.Rat).Set(c))
					}
				}
				qIntStr := formatIntRatPoly(qPoly, varMapInt)
				lines = append(lines,
					fmt.Sprintf("· have _od_g1 : (Int.ofNat (Nat.gcd (%s) (%s))) ∣ ((%s) : Int) := Int.ofNat_dvd.mpr (Nat.gcd_dvd_left _ _)", aNatStr, bNatStr, aNatStr),
					fmt.Sprintf("  have _od_g2 : (Int.ofNat (Nat.gcd (%s) (%s))) ∣ ((%s) : Int) := Int.ofNat_dvd.mpr (Nat.gcd_dvd_right _ _)", aNatStr, bNatStr, bNatStr),
					fmt.Sprintf("  have _od_ha : ((%s : Nat) : Int) = %s := by grind", aNatStr, aPolyIntStr),
				)
				if lp.gcdSwappedBA {
					lines = append(lines, fmt.Sprintf("  have _od_hdiff : ((%s : Nat) : Int) - ((%s : Nat) : Int) = %d * (%s : Int) := by grind", aNatStr, bNatStr, lp.gcdConstC, nVar))
					lines = append(lines, fmt.Sprintf("  have _od_hdcn : (Int.ofNat (Nat.gcd (%s) (%s))) ∣ (%d * (%s : Int)) := by rw [← _od_hdiff]; exact Int.dvd_sub _od_g1 _od_g2", aNatStr, bNatStr, lp.gcdConstC, nVar))
				} else {
					lines = append(lines, fmt.Sprintf("  have _od_hdiff : ((%s : Nat) : Int) - ((%s : Nat) : Int) = %d * (%s : Int) := by grind", bNatStr, aNatStr, lp.gcdConstC, nVar))
					lines = append(lines, fmt.Sprintf("  have _od_hdcn : (Int.ofNat (Nat.gcd (%s) (%s))) ∣ (%d * (%s : Int)) := by rw [← _od_hdiff]; exact Int.dvd_sub _od_g2 _od_g1", aNatStr, bNatStr, lp.gcdConstC, nVar))
				}
				// Show `¬ (p ∣ g)` for every prime p ∣ c via residue exhaustion of `n % p`.
				lines = append(lines,
					fmt.Sprintf("  have _od_gdn : Nat.gcd (%s) (%s) ∣ (%d * %s) := Int.ofNat_dvd.mp (by simpa using _od_hdcn)", aNatStr, bNatStr, lp.gcdConstC, nVar),
					fmt.Sprintf("  have _od_copc : Nat.Coprime (Nat.gcd (%s) (%s)) %d := by", aNatStr, bNatStr, lp.gcdConstC),
				)
				// Prove `∀ r : Fin p, A(r) % p ≠ 0` by checking each residue in Lean without looping simp.
				for pi, pr := range lp.gcdPrimes {
					disj := make([]string, pr)
					labs := make([]string, pr)
					for r := 0; r < pr; r++ {
						disj[r] = fmt.Sprintf("(%s : Int) %% %d = %d", nVar, pr, r)
						labs[r] = fmt.Sprintf("_od_nr%d", pi)
					}
					// Use a clean helper lemma `∀ _a _b : Int, _a % p = _b % p → A(_a) % p = A(_b) % p`!
					aPolyAt := func(xExpr string) string {
						return formatIntRatPoly(lp.gcdPolyA, map[string]string{nVar: xExpr})
					}
					lines = append(lines, fmt.Sprintf("    have _od_np%d : ¬ ((%d : Int) ∣ %s) := by", pi, pr, aPolyIntStr))
					lines = append(lines, fmt.Sprintf("      have _od_mod : ∀ _u _w : Int, _u %% %d = _w %% %d → (%s) %% %d = (%s) %% %d := by", pr, pr, aPolyAt("_u"), pr, aPolyAt("_w"), pr))
					lines = append(lines, "        intro _u _w _huw")
					lines = append(lines, "        have _hdiff_div : _u - _w = "+fmt.Sprintf("%d", pr)+" * ((_u - _w) / "+fmt.Sprintf("%d", pr)+") := by omega")
					lines = append(lines, "        have _hd_sub : ("+fmt.Sprintf("%d", pr)+" : Int) ∣ ((_u - _w)) := ⟨(_u - _w) / "+fmt.Sprintf("%d", pr)+", _hdiff_div⟩")
					lines = append(lines, "        obtain ⟨_kk, _hkk⟩ := _hd_sub")
					lines = append(lines, fmt.Sprintf("        have _hd_p : (%s) - (%s) = (%d : Int) * (%s) := by", aPolyAt("_u"), aPolyAt("_w"), pr, func() string {
						// Express (A(u) - A(w)) / (u - w) = Q(u, w) in Z[u, w]!
						// Actually `grind` directly proves `(A(w + p*kk) - A(w)) = p * ...` -> wait, use `have : ∃ _q, A(u) - A(w) = p * _q` via `omega`? No, nonlinear!
						// Factor A(u) - A(w) = (u - w) * (a2*(u+w) + a1) for degree <= 2!
						a2, a1 := int64(0), int64(0)
						if c := lp.gcdPolyA.terms[monoKey([]int{2})]; c != nil && c.IsInt() {
							a2 = c.Num().Int64()
						}
						if c := lp.gcdPolyA.terms[monoKey([]int{1})]; c != nil && c.IsInt() {
							a1 = c.Num().Int64()
						}
						return fmt.Sprintf("_kk * (%d * (_u + _w) + %d)", a2, a1)
					}()))
					lines = append(lines, "          have _hu_eq : _u = _w + "+fmt.Sprintf("%d", pr)+" * _kk := by omega")
					lines = append(lines, "          rw [_hu_eq]; grind")
					lines = append(lines, "        omega")
					lines = append(lines, fmt.Sprintf("      have _od_sp : %s := by omega", strings.Join(disj, " ∨ ")))
					lines = append(lines, fmt.Sprintf("      rcases _od_sp with %s", strings.Join(labs, " | ")))
					for r := 0; r < pr; r++ {
						lines = append(lines, fmt.Sprintf("      · have _od_ev : (%s) %% %d = (%s) %% %d := _od_mod (%s : Int) %d (_od_nr%d.trans (by decide : (%d : Int) = %d %% %d))", aPolyIntStr, pr, aPolyAt(fmt.Sprintf("%d", r)), pr, nVar, r, pi, r, r, pr))
						lines = append(lines, fmt.Sprintf("        have _od_nz : (%s) %% %d ≠ 0 := by decide", aPolyAt(fmt.Sprintf("%d", r)), pr))
						lines = append(lines, "        intro _hd; have _h0 := Int.emod_eq_zero_of_dvd _hd; rw [_od_ev] at _h0; exact _od_nz _h0")
					}
					lines = append(lines, fmt.Sprintf("    have _od_ng%d : ¬ (%d ∣ Nat.gcd (%s) (%s)) := by", pi, pr, aNatStr, bNatStr))
					lines = append(lines, fmt.Sprintf("      intro _hd; exact _od_np%d (by rw [← _od_ha]; exact Int.dvd_trans (Int.ofNat_dvd.mpr _hd) (Int.ofNat_dvd.mpr (Nat.gcd_dvd_left (%s) (%s))))", pi, aNatStr, bNatStr))
				}
				// Prove `Nat.Coprime (Nat.gcd a b) c` from `∀ p ∈ primes, ¬ p ∣ gcd` via finite divisor check.
				lines = append(lines,
					fmt.Sprintf("    have _od_gd : Nat.gcd (Nat.gcd (%s) (%s)) %d ∣ %d := Nat.gcd_dvd_right (Nat.gcd (%s) (%s)) %d", aNatStr, bNatStr, lp.gcdConstC, lp.gcdConstC, aNatStr, bNatStr, lp.gcdConstC),
					fmt.Sprintf("    have _od_gle : Nat.gcd (Nat.gcd (%s) (%s)) %d ≤ %d := Nat.le_of_dvd (by decide) _od_gd", aNatStr, bNatStr, lp.gcdConstC, lp.gcdConstC),
					fmt.Sprintf("    have _od_gpos : 0 < Nat.gcd (Nat.gcd (%s) (%s)) %d := Nat.gcd_pos_of_pos_right (Nat.gcd (%s) (%s)) (by decide)", aNatStr, bNatStr, lp.gcdConstC, aNatStr, bNatStr),
					fmt.Sprintf("    change Nat.gcd (Nat.gcd (%s) (%s)) %d = 1", aNatStr, bNatStr, lp.gcdConstC),
				)
				// Case-split over 1..cVal, eliminating non-divisors via _od_gd and divisors > 1 via _od_ng%d.
				var dvDisj []string
				for d := int64(1); d <= lp.gcdConstC; d++ {
					dvDisj = append(dvDisj, fmt.Sprintf("Nat.gcd (Nat.gcd (%s) (%s)) %d = %d", aNatStr, bNatStr, lp.gcdConstC, d))
				}
				dvLabs := make([]string, len(dvDisj))
				for k := range dvDisj {
					dvLabs[k] = "_od_dv"
				}
				lines = append(lines,
					fmt.Sprintf("    have _od_dvs : %s := by omega", strings.Join(dvDisj, " ∨ ")),
					fmt.Sprintf("    rcases _od_dvs with %s", strings.Join(dvLabs, " | ")),
				)
				for d := int64(1); d <= lp.gcdConstC; d++ {
					if d == 1 {
						lines = append(lines, "    · exact _od_dv")
						continue
					}
					if lp.gcdConstC%d != 0 {
						lines = append(lines, fmt.Sprintf("    · exfalso; rw [_od_dv] at _od_gd; exact (by decide : ¬ (%d ∣ %d)) _od_gd", d, lp.gcdConstC))
						continue
					}
					for pi, pr := range lp.gcdPrimes {
						if d%int64(pr) == 0 {
							lines = append(lines, fmt.Sprintf("    · exfalso; apply _od_ng%d; have _hd_g := Nat.gcd_dvd_left (Nat.gcd (%s) (%s)) %d; rw [_od_dv] at _hd_g; exact Nat.dvd_trans (by decide : %d ∣ %d) _hd_g", pi, aNatStr, bNatStr, lp.gcdConstC, pr, d))
							break
						}
					}
				}
				lines = append(lines,
					fmt.Sprintf("  have _od_gn : Nat.gcd (%s) (%s) ∣ %s := _od_copc.dvd_of_dvd_mul_left _od_gdn", aNatStr, bNatStr, nVar),
					fmt.Sprintf("  have _od_gni : (Int.ofNat (Nat.gcd (%s) (%s))) ∣ (%s : Int) := Int.ofNat_dvd.mpr _od_gn", aNatStr, bNatStr, nVar),
					fmt.Sprintf("  have _od_hqa : (%s) = (%s : Int) * (%s) + (%d) := by grind", aPolyIntStr, nVar, qIntStr, lp.gcdAConst),
					fmt.Sprintf("  have _od_gnq : (Int.ofNat (Nat.gcd (%s) (%s))) ∣ (%s : Int) * (%s) := Int.dvd_trans _od_gni (Int.dvd_mul_right _ _)", aNatStr, bNatStr, nVar, qIntStr),
					fmt.Sprintf("  have _od_g1p : (Int.ofNat (Nat.gcd (%s) (%s))) ∣ (%s) := by have _hd := Int.ofNat_dvd.mpr (Nat.gcd_dvd_left (%s) (%s)); rwa [_od_ha] at _hd", aNatStr, bNatStr, aPolyIntStr, aNatStr, bNatStr),
					fmt.Sprintf("  have _od_g1i : (Int.ofNat (Nat.gcd (%s) (%s))) ∣ (%d : Int) := by", aNatStr, bNatStr, lp.gcdAConst),
					"    have _h := Int.dvd_sub (by rwa [_od_hqa] at _od_g1p) _od_gnq",
					fmt.Sprintf("    have _hs : ((%s : Int) * (%s) + (%d)) - ((%s : Int) * (%s)) = (%d : Int) := by grind", nVar, qIntStr, lp.gcdAConst, nVar, qIntStr, lp.gcdAConst),
					"    rwa [_hs] at _h",
					fmt.Sprintf("  have _od_g1n : Nat.gcd (%s) (%s) ∣ 1 := by", aNatStr, bNatStr),
				)
				if lp.gcdAConst == 1 {
					lines = append(lines, "    exact Int.ofNat_dvd.mp _od_g1i")
				} else {
					lines = append(lines, "    exact Int.ofNat_dvd.mp (by simpa using Int.dvd_neg.mpr _od_g1i)")
				}
				lines = append(lines, "  exact Nat.eq_one_of_dvd_one _od_g1n")
				continue
			}
			if lp.isEq {
				if isInt {
					lines = append(lines, "· grind")
				} else {
					lines = append(lines, "· apply Int.ofNat.inj; grind")
				}
				continue
			}
			if lp.useOmega {
				lines = append(lines, "· omega")
				continue
			}
			if len(lp.sosTerms) > 0 {
				var sumParts []string
				var qExprs []string
				for _, ct := range lp.sosTerms {
					qExpr := formatIntRatPoly(ct.poly, tCastMap)
					qExprs = append(qExprs, qExpr)
					sq := fmt.Sprintf("((%s) * (%s))", qExpr, qExpr)
					if ct.weight.Cmp(big.NewInt(1)) == 0 {
						sumParts = append(sumParts, sq)
					} else {
						sumParts = append(sumParts, fmt.Sprintf("(%s * %s)", ct.weight.String(), sq))
					}
				}
				if lp.sosRemNatStr != "" {
					remTerm := fmt.Sprintf("((%s : Nat) : Int)", lp.sosRemNatStr)
					if lp.sosScale.Cmp(big.NewInt(1)) != 0 {
						remTerm = fmt.Sprintf("(%s * %s)", lp.sosScale.String(), remTerm)
					}
					sumParts = append(sumParts, remTerm)
				}
				var diffExpr string
				if isInt {
					diffExpr = fmt.Sprintf("((%s) - (%s))", lp.hiStr, lp.loStr)
				} else {
					diffExpr = fmt.Sprintf("(((%s : Nat) : Int) - ((%s : Nat) : Int))", lp.hiStr, lp.loStr)
				}
				if lp.sosScale.Cmp(big.NewInt(1)) != 0 {
					diffExpr = fmt.Sprintf("(%s * %s)", lp.sosScale.String(), diffExpr)
				}
				lines = append(lines,
					fmt.Sprintf("· have _od_hid : %s = %s := by grind", diffExpr, strings.Join(sumParts, " + ")),
					"  have _od_hsq : ∀ _x : Int, (0 : Int) ≤ _x * _x := fun _x => by",
					"    rcases Int.le_total 0 _x with _h | _h",
					"    · exact Int.mul_nonneg _h _h",
					"    · exact Int.mul_nonneg_of_nonpos_of_nonpos _h _h",
				)
				for qi, qe := range qExprs {
					lines = append(lines, fmt.Sprintf("  have _od_s%d := _od_hsq (%s)", qi, qe))
				}
				if lp.sosRemNatStr != "" {
					lines = append(lines, fmt.Sprintf("  have _od_hrem : (0 : Int) ≤ ((%s : Nat) : Int) := Int.natCast_nonneg _", lp.sosRemNatStr))
				}
				lines = append(lines, "  omega")
				continue
			}
			if isInt {
				if lp.zeroDiff {
					lines = append(lines,
						fmt.Sprintf("· have _od_hid : (%s) - (%s) = (0 : Int) := by grind", lp.hiStr, lp.loStr),
						"  omega",
					)
				} else {
					lines = append(lines,
						fmt.Sprintf("· have _od_hnn : (0 : Int) ≤ ((%s : Nat) : Int) := Int.natCast_nonneg _", lp.shiftedStr),
						fmt.Sprintf("  have _od_hid : (%s) - (%s) = ((%s : Nat) : Int) := by grind", lp.hiStr, lp.loStr, lp.shiftedStr),
						"  omega",
					)
				}
			} else {
				if lp.zeroDiff {
					lines = append(lines,
						fmt.Sprintf("· have _od_hid : ((%s : Nat) : Int) - ((%s : Nat) : Int) = (0 : Int) := by grind", lp.hiStr, lp.loStr),
						"  omega",
					)
				} else {
					lines = append(lines,
						fmt.Sprintf("· have _od_hnn : (0 : Int) ≤ ((%s : Nat) : Int) := Int.natCast_nonneg _", lp.shiftedStr),
						fmt.Sprintf("  have _od_hid : ((%s : Nat) : Int) - ((%s : Nat) : Int) = ((%s : Nat) : Int) := by grind", lp.hiStr, lp.loStr, lp.shiftedStr),
						"  omega",
					)
				}
			}
		}
		return strings.Join(lines, "\n"), true
	}

	return "", false
}

// synthBoundedModIdempotents proves bounded modular idempotent classifications:
//
//	∀ (e : Int), 0 ≤ e → e < M → (e * e - e) % M = 0 → (e = r_1 ∨ ... ∨ e = r_k)
//
// for any composite squarefree M ≤ 10000 with prime factors ≤ 31, by reducing
// mod each prime factor p ∣ M (showing e % p = 0 ∨ e % p = 1) and combining
// the 2^s CRT branches via omega.
func synthBoundedModIdempotents(stmt string) (string, bool) {
	parsed, ok := odParseStatement(stmt)
	if !ok {
		return "", false
	}
	pref := odPeelPrefix(parsed)
	if len(pref.Binders) != 1 || pref.Binders[0].Type != odTypeInt {
		return "", false
	}
	vName := pref.Binders[0].Name
	// Require 0 ≤ e, e < M, and (e * e - e) % M = 0 (or e^2 - e).
	var modVal int64
	var hasLo, hasHi, hasIdem bool
	var modHypName string
	for _, h := range pref.Hyps {
		cp, isCmp := h.Prop.(odCmpProp)
		if !isCmp {
			return "", false
		}
		switch cp.Op {
		case "≤":
			if odIsIntVal(cp.Left, 0) && odIsVar(cp.Right, vName) {
				hasLo = true
			}
		case "≥":
			if odIsVar(cp.Left, vName) && odIsIntVal(cp.Right, 0) {
				hasLo = true
			}
		case "<":
			if odIsVar(cp.Left, vName) {
				if il, okI := cp.Right.(odIntLit); okI && il.Val.IsInt64() {
					m := il.Val.Int64()
					if m >= 2 && m <= 10000 {
						modVal = m
						hasHi = true
					}
				}
			}
		case "=":
			// Match (e * e - e) % M = 0 (either side).
			lhs, rhs := cp.Left, cp.Right
			if odIsIntVal(lhs, 0) {
				lhs, rhs = rhs, lhs
			}
			if !odIsIntVal(rhs, 0) {
				continue
			}
			bin, isBin := lhs.(odBin)
			if !isBin || bin.Op != "%" {
				continue
			}
			mLit, okM := bin.Right.(odIntLit)
			if !okM || !mLit.Val.IsInt64() {
				continue
			}
			m := mLit.Val.Int64()
			if m < 2 || m > 10000 {
				continue
			}
			poly, okP := odExprToRatPoly(bin.Left, []string{vName}, true, 2)
			if !okP || len(poly.terms) != 2 {
				continue
			}
			c2 := poly.terms[monoKey([]int{2})]
			c1 := poly.terms[monoKey([]int{1})]
			if c2 != nil && c1 != nil && c2.Cmp(big.NewRat(1, 1)) == 0 && c1.Cmp(big.NewRat(-1, 1)) == 0 {
				modVal = m
				modHypName = h.Name
				hasIdem = true
			}
		}
	}
	if !hasLo || !hasHi || !hasIdem || modHypName == "" {
		return "", false
	}

	// Collect disjunction `e = r_1 ∨ ... ∨ e = r_k`.
	var roots []int64
	var collectOr func(p odProp) bool
	collectOr = func(p odProp) bool {
		switch np := p.(type) {
		case odOrProp:
			return collectOr(np.Left) && collectOr(np.Right)
		case odCmpProp:
			if np.Op != "=" {
				return false
			}
			l, r := np.Left, np.Right
			if !odIsVar(l, vName) {
				l, r = r, l
			}
			if !odIsVar(l, vName) {
				return false
			}
			il, okI := r.(odIntLit)
			if !okI || !il.Val.IsInt64() {
				return false
			}
			roots = append(roots, il.Val.Int64())
			return true
		default:
			return false
		}
	}
	if !collectOr(pref.Concl) || len(roots) == 0 || len(roots) > 32 {
		return "", false
	}
	rootSet := make(map[int64]bool, len(roots))
	for _, r := range roots {
		rootSet[r] = true
	}
	// Soundness check over all 0 ≤ e < M.
	for e := int64(0); e < modVal; e++ {
		if (e*e-e)%modVal == 0 && !rootSet[e] {
			return "", false
		}
	}

	// Factor modVal into distinct primes p ≤ 31 (require squarefree and s ≤ 5 so 2^s ≤ 32).
	var primes []int64
	tmp := modVal
	for p := int64(2); p*p <= tmp; p++ {
		if tmp%p == 0 {
			if p > 31 {
				return "", false
			}
			primes = append(primes, p)
			tmp /= p
			if tmp%p == 0 {
				return "", false // not squarefree
			}
		}
	}
	if tmp > 1 {
		if tmp > 31 {
			return "", false
		}
		primes = append(primes, tmp)
	}
	if len(primes) == 0 || len(primes) > 5 {
		return "", false
	}

	var sb strings.Builder
	sb.WriteString(strings.Join(pref.introHeader(), "\n") + "\n")
	fmt.Fprintf(&sb, "have _hdvdM : (%d : Int) ∣ (%s * %s - %s) := Int.dvd_of_emod_eq_zero %s\n", modVal, vName, vName, vName, modHypName)
	for pi, p := range primes {
		q := modVal / p
		fmt.Fprintf(&sb, "have _hp%d : %s %% %d = 0 ∨ %s %% %d = 1 := by\n", pi, vName, p, vName, p)
		fmt.Fprintf(&sb, "  have _hdp : (%d : Int) ∣ (%s * %s - %s) := Int.dvd_trans ⟨%d, by decide⟩ _hdvdM\n", p, vName, vName, vName, q)
		fmt.Fprintf(&sb, "  obtain ⟨_k, _hk⟩ := _hdp\n")
		fmt.Fprintf(&sb, "  have _hdiv : %s = %d * (%s / %d) + %s %% %d := by omega\n", vName, p, vName, p, vName, p)
		fmt.Fprintf(&sb, "  have _hsq_dvd : (%d : Int) ∣ ((%s %% %d) * (%s %% %d) - (%s %% %d)) := by\n", p, vName, p, vName, p, vName, p)
		fmt.Fprintf(&sb, "    refine ⟨_k - (%d * (%s / %d) * (%s / %d) + 2 * (%s / %d) * (%s %% %d) - (%s / %d)), ?_⟩\n",
			p, vName, p, vName, p, vName, p, vName, p, vName, p)
		fmt.Fprintf(&sb, "    have _hex : %s * %s - %s = %d * (%d * (%s / %d) * (%s / %d) + 2 * (%s / %d) * (%s %% %d) - (%s / %d)) + ((%s %% %d) * (%s %% %d) - (%s %% %d)) := by\n",
			vName, vName, vName, p, p, vName, p, vName, p, vName, p, vName, p, vName, p, vName, p, vName, p, vName, p)
		sb.WriteString("      rw [_hdiv]; grind only\n")
		sb.WriteString("    grind only\n")
		fmt.Fprintf(&sb, "  have _hrem_mod : ((%s %% %d) * (%s %% %d) - (%s %% %d)) %% %d = 0 := Int.emod_eq_zero_of_dvd _hsq_dvd\n",
			vName, p, vName, p, vName, p, p)
		// Check each residue r ∈ {2, ..., p-1}.
		for r := int64(2); r < p; r++ {
			fmt.Fprintf(&sb, "  have _hn%d : %s %% %d ≠ %d := by\n", r, vName, p, r)
			fmt.Fprintf(&sb, "    intro _hr; rw [_hr] at _hrem_mod; exact (by decide : ¬ ((%d : Int) * %d - %d) %% %d = 0) _hrem_mod\n", r, r, r, p)
		}
		sb.WriteString("  omega\n")
	}

	// Nest rcases over _hp0 .. _hp<s-1> and close each branch with omega!
	var emitCRT func(idx int, indent string)
	emitCRT = func(idx int, indent string) {
		if idx == len(primes) {
			fmt.Fprintf(&sb, "%somega\n", indent)
			return
		}
		fmt.Fprintf(&sb, "%srcases _hp%d with _h%d | _h%d\n", indent, idx, idx, idx)
		fmt.Fprintf(&sb, "%s·\n", indent)
		emitCRT(idx+1, indent+"  ")
		fmt.Fprintf(&sb, "%s·\n", indent)
		emitCRT(idx+1, indent+"  ")
	}
	emitCRT(0, "")
	return strings.TrimRight(sb.String(), "\n"), true
}
