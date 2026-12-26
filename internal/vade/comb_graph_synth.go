package vade

import (
	"fmt"
	"math/big"
	"sort"
	"strconv"
	"strings"
	"unicode"
	"unicode/utf8"
)

// SynthesizeCombGraphProof synthesizes a zero-AI, zero-Mathlib, pure core
// Lean 4 tactic proof body (no leading `by`) across four general symbolic
// combinatorics, recurrence, binomial, and extremal graph engines:
//  1. Automated inductive telescoping `noetherSum` synthesizer (polynomials,
//     `noetherFib`, `noetherFact`, constant-base powers, optional thresholds
//     and Nat subtraction).
//  2. Fibonacci addition-law, d'Ocagne-type identities, and divisibility
//     synthesizer (`noetherFib A ∣ noetherFib B`, `a ∣ b → noetherFib a ∣ noetherFib b`,
//     and addition/doubling/shift recurrences).
//  3. Binomial / Pascal / Vandermonde convolution, row-sum (`2 ^ n`), symmetry,
//     and Hockey-Stick / diagonal Pascal sum synthesizer (`noetherChoose`).
//  4. Extremal triangle-free and simple graph degree / degree-sum synthesizer
//     (Mantel's theorem and valid scalings via the max-degree vertex proof,
//     triangle-free edge-degree sum bounds, and simple-graph degree bounds).
//
// Every candidate is numerically and/or algebraically checked for soundness in
// Go before emitting tactics so false claims cleanly return ("", false).
func SynthesizeCombGraphProof(stmt string) (string, bool) {
	// Fast reject constructs outside pure Nat/Bool combinatorics & graphs.
	if strings.Contains(stmt, ": Int") || strings.Contains(stmt, "∃") ||
		strings.Contains(stmt, "NoetherPrime") || strings.Contains(stmt, "Nat.gcd") {
		return "", false
	}
	hasSum := strings.Contains(stmt, "noetherSum")
	hasFib := strings.Contains(stmt, "noetherFib")
	hasChoose := strings.Contains(stmt, "noetherChoose")
	hasDeg := strings.Contains(stmt, "noetherDeg") // covers noetherDeg and noetherDegSum
	if !hasSum && !hasFib && !hasChoose && !hasDeg {
		return "", false
	}

	parsed, ok := cgParseStatement(stmt)
	if !ok {
		return "", false
	}

	// Engine 4: Extremal triangle-free / simple graph bounds.
	if hasDeg {
		if proof, ok := cgSynthGraph(parsed); ok {
			return proof, true
		}
		return "", false
	}

	// Engine 3: Binomial / Pascal / Vandermonde convolution & row/column sums.
	if hasChoose {
		if proof, ok := cgSynthBinomial(parsed); ok {
			return proof, true
		}
		return "", false
	}

	// Engine 2: Fibonacci divisibility & addition-law identities (non-sum).
	if hasFib && !hasSum {
		if proof, ok := cgSynthFib(parsed); ok {
			return proof, true
		}
		return "", false
	}

	// Engine 1: Automated inductive telescoping `noetherSum` identities.
	if hasSum {
		if proof, ok := cgSynthTelescopingSum(parsed); ok {
			return proof, true
		}
		return "", false
	}

	return "", false
}

// ============================================================================
// Lexer & Recursive-Descent Parser (cg-prefixed for package isolation)
// ============================================================================

type cgTokKind int

const (
	cgTokEOF cgTokKind = iota
	cgTokIdent
	cgTokInt
	cgTokLParen
	cgTokRParen
	cgTokColon
	cgTokComma
	cgTokForall
	cgTokFun
	cgTokFatArrow // => or ↦
	cgTokArrow    // → or ->
	cgTokAnd      // ∧ or /\
	cgTokOr       // ∨ or \/
	cgTokNot      // ¬ or !
	cgTokEq
	cgTokNeq
	cgTokLt
	cgTokLe
	cgTokGt
	cgTokGe
	cgTokDvd
	cgTokPlus
	cgTokMinus
	cgTokStar
	cgTokSlash
	cgTokPercent
	cgTokCaret
)

type cgTok struct {
	kind cgTokKind
	text string
}

func cgLex(src string) ([]cgTok, bool) {
	var toks []cgTok
	for i := 0; i < len(src); {
		r, w := utf8.DecodeRuneInString(src[i:])
		if unicode.IsSpace(r) {
			i += w
			continue
		}
		switch r {
		case '∀':
			toks = append(toks, cgTok{cgTokForall, "∀"})
			i += w
			continue
		case '→':
			toks = append(toks, cgTok{cgTokArrow, "→"})
			i += w
			continue
		case '↦':
			toks = append(toks, cgTok{cgTokFatArrow, "↦"})
			i += w
			continue
		case '∧':
			toks = append(toks, cgTok{cgTokAnd, "∧"})
			i += w
			continue
		case '∨':
			toks = append(toks, cgTok{cgTokOr, "∨"})
			i += w
			continue
		case '¬':
			toks = append(toks, cgTok{cgTokNot, "¬"})
			i += w
			continue
		case '≠':
			toks = append(toks, cgTok{cgTokNeq, "≠"})
			i += w
			continue
		case '≤':
			toks = append(toks, cgTok{cgTokLe, "≤"})
			i += w
			continue
		case '≥':
			toks = append(toks, cgTok{cgTokGe, "≥"})
			i += w
			continue
		case '∣':
			toks = append(toks, cgTok{cgTokDvd, "∣"})
			i += w
			continue
		}

		rest := src[i:]
		switch {
		case strings.HasPrefix(rest, "=>"):
			toks = append(toks, cgTok{cgTokFatArrow, "=>"})
			i += 2
			continue
		case strings.HasPrefix(rest, "->"):
			toks = append(toks, cgTok{cgTokArrow, "->"})
			i += 2
			continue
		case strings.HasPrefix(rest, `/\`):
			toks = append(toks, cgTok{cgTokAnd, `/\`})
			i += 2
			continue
		case strings.HasPrefix(rest, `\/`):
			toks = append(toks, cgTok{cgTokOr, `\/`})
			i += 2
			continue
		case strings.HasPrefix(rest, "!="):
			toks = append(toks, cgTok{cgTokNeq, "!="})
			i += 2
			continue
		case strings.HasPrefix(rest, "<="):
			toks = append(toks, cgTok{cgTokLe, "<="})
			i += 2
			continue
		case strings.HasPrefix(rest, ">="):
			toks = append(toks, cgTok{cgTokGe, ">="})
			i += 2
			continue
		}

		switch r {
		case '(':
			toks = append(toks, cgTok{cgTokLParen, "("})
			i++
			continue
		case ')':
			toks = append(toks, cgTok{cgTokRParen, ")"})
			i++
			continue
		case ':':
			toks = append(toks, cgTok{cgTokColon, ":"})
			i++
			continue
		case ',':
			toks = append(toks, cgTok{cgTokComma, ","})
			i++
			continue
		case '!':
			toks = append(toks, cgTok{cgTokNot, "!"})
			i++
			continue
		case '=':
			toks = append(toks, cgTok{cgTokEq, "="})
			i++
			continue
		case '<':
			toks = append(toks, cgTok{cgTokLt, "<"})
			i++
			continue
		case '>':
			toks = append(toks, cgTok{cgTokGt, ">"})
			i++
			continue
		case '+':
			toks = append(toks, cgTok{cgTokPlus, "+"})
			i++
			continue
		case '-':
			toks = append(toks, cgTok{cgTokMinus, "-"})
			i++
			continue
		case '*':
			toks = append(toks, cgTok{cgTokStar, "*"})
			i++
			continue
		case '/':
			toks = append(toks, cgTok{cgTokSlash, "/"})
			i++
			continue
		case '%':
			toks = append(toks, cgTok{cgTokPercent, "%"})
			i++
			continue
		case '^':
			toks = append(toks, cgTok{cgTokCaret, "^"})
			i++
			continue
		}

		if r >= '0' && r <= '9' {
			start := i
			for i < len(src) && src[i] >= '0' && src[i] <= '9' {
				i++
			}
			toks = append(toks, cgTok{cgTokInt, src[start:i]})
			continue
		}

		if (r >= 'A' && r <= 'Z') || (r >= 'a' && r <= 'z') || r == '_' {
			start := i
			for i < len(src) {
				c := src[i]
				if (c >= 'A' && c <= 'Z') || (c >= 'a' && c <= 'z') || (c >= '0' && c <= '9') || c == '_' || c == '\'' {
					i++
				} else {
					break
				}
			}
			word := src[start:i]
			switch word {
			case "forall":
				toks = append(toks, cgTok{cgTokForall, word})
			case "fun":
				toks = append(toks, cgTok{cgTokFun, word})
			default:
				toks = append(toks, cgTok{cgTokIdent, word})
			}
			continue
		}

		return nil, false
	}
	toks = append(toks, cgTok{cgTokEOF, ""})
	return toks, true
}

type cgTypeKind int

const (
	cgTypeNat   cgTypeKind = iota
	cgTypeAdj              // Nat → Nat → Bool
	cgTypeNatFn            // Nat → Nat
)

type cgBinder struct {
	Name string
	Type cgTypeKind
}

type cgProp interface {
	cgPropMarker()
}

type cgForallProp struct {
	Binders []cgBinder
	Body    cgProp
}

type cgImpProp struct {
	Prem  cgProp
	Concl cgProp
}

type cgAndProp struct {
	Left  cgProp
	Right cgProp
}

type cgNotProp struct {
	Sub cgProp
}

type cgCmpProp struct {
	Op    string // "=", "≠", "≤", "≥", "<", ">", "∣"
	Left  cgExpr
	Right cgExpr
}

func (cgForallProp) cgPropMarker() {}
func (cgImpProp) cgPropMarker()    {}
func (cgAndProp) cgPropMarker()    {}
func (cgNotProp) cgPropMarker()    {}
func (cgCmpProp) cgPropMarker()    {}

type cgExpr interface {
	cgExprMarker()
}

type cgIntLit struct {
	Val *big.Int
}

type cgBoolLit struct {
	Val bool
}

type cgVar struct {
	Name string
}

type cgBin struct {
	Op    string // "+", "-", "*", "/", "%", "^"
	Left  cgExpr
	Right cgExpr
}

type cgCall struct {
	Fn   string
	Args []cgExpr
}

type cgLam struct {
	Param string
	Body  cgExpr
}

func (cgIntLit) cgExprMarker()  {}
func (cgBoolLit) cgExprMarker() {}
func (cgVar) cgExprMarker()     {}
func (cgBin) cgExprMarker()     {}
func (cgCall) cgExprMarker()    {}
func (cgLam) cgExprMarker()     {}

type cgParsedStmt struct {
	Root cgProp
	Used map[string]bool
}

type cgParser struct {
	toks []cgTok
	pos  int
	used map[string]bool
}

func (p *cgParser) peek() cgTok {
	if p.pos >= len(p.toks) {
		return cgTok{cgTokEOF, ""}
	}
	return p.toks[p.pos]
}

func (p *cgParser) next() cgTok {
	t := p.peek()
	if p.pos < len(p.toks) {
		p.pos++
	}
	return t
}

func cgParseStatement(stmt string) (cgParsedStmt, bool) {
	toks, ok := cgLex(stmt)
	if !ok {
		return cgParsedStmt{}, false
	}
	p := &cgParser{
		toks: toks,
		used: make(map[string]bool),
	}
	for _, t := range toks {
		if t.kind == cgTokIdent {
			p.used[t.text] = true
		}
	}
	root, ok := p.parseProp()
	if !ok || p.peek().kind != cgTokEOF {
		return cgParsedStmt{}, false
	}
	return cgParsedStmt{Root: root, Used: p.used}, true
}

func (p *cgParser) parseType() (cgTypeKind, bool) {
	if p.peek().kind != cgTokIdent || p.peek().text != "Nat" {
		return cgTypeNat, false
	}
	p.next()
	if p.peek().kind != cgTokArrow {
		return cgTypeNat, true
	}
	p.next()
	if p.peek().kind != cgTokIdent || p.peek().text != "Nat" {
		return cgTypeNat, false
	}
	p.next()
	if p.peek().kind != cgTokArrow {
		return cgTypeNatFn, true
	}
	p.next()
	if p.peek().kind != cgTokIdent || p.peek().text != "Bool" {
		return cgTypeNat, false
	}
	p.next()
	return cgTypeAdj, true
}

func (p *cgParser) parseBinders() ([]cgBinder, bool) {
	var out []cgBinder
	for p.peek().kind != cgTokComma && p.peek().kind != cgTokEOF {
		if p.peek().kind == cgTokLParen {
			p.next()
			var names []string
			for p.peek().kind == cgTokIdent {
				names = append(names, p.next().text)
			}
			if len(names) == 0 {
				return nil, false
			}
			typ := cgTypeNat
			if p.peek().kind == cgTokColon {
				p.next()
				t, ok := p.parseType()
				if !ok {
					return nil, false
				}
				typ = t
			}
			if p.peek().kind != cgTokRParen {
				return nil, false
			}
			p.next()
			for _, name := range names {
				out = append(out, cgBinder{Name: name, Type: typ})
			}
		} else if p.peek().kind == cgTokIdent {
			var names []string
			for p.peek().kind == cgTokIdent {
				names = append(names, p.next().text)
			}
			typ := cgTypeNat
			if p.peek().kind == cgTokColon {
				p.next()
				t, ok := p.parseType()
				if !ok {
					return nil, false
				}
				typ = t
			}
			for _, name := range names {
				out = append(out, cgBinder{Name: name, Type: typ})
			}
		} else {
			return nil, false
		}
	}
	if len(out) == 0 || p.peek().kind != cgTokComma {
		return nil, false
	}
	p.next() // consume ','
	return out, true
}

func (p *cgParser) parseProp() (cgProp, bool) {
	if p.peek().kind == cgTokForall {
		p.next()
		binders, ok := p.parseBinders()
		if !ok {
			return nil, false
		}
		body, ok := p.parseProp()
		if !ok {
			return nil, false
		}
		return cgForallProp{Binders: binders, Body: body}, true
	}
	return p.parseImpProp()
}

func (p *cgParser) parseImpProp() (cgProp, bool) {
	left, ok := p.parseAndProp()
	if !ok {
		return nil, false
	}
	if p.peek().kind == cgTokArrow {
		p.next()
		right, ok := p.parseProp()
		if !ok {
			return nil, false
		}
		return cgImpProp{Prem: left, Concl: right}, true
	}
	return left, true
}

func (p *cgParser) parseAndProp() (cgProp, bool) {
	left, ok := p.parseUnaryProp()
	if !ok {
		return nil, false
	}
	for p.peek().kind == cgTokAnd {
		p.next()
		right, ok := p.parseUnaryProp()
		if !ok {
			return nil, false
		}
		left = cgAndProp{Left: left, Right: right}
	}
	return left, true
}

func (p *cgParser) parseUnaryProp() (cgProp, bool) {
	if p.peek().kind == cgTokNot {
		p.next()
		sub, ok := p.parseUnaryProp()
		if !ok {
			return nil, false
		}
		return cgNotProp{Sub: sub}, true
	}
	if p.peek().kind == cgTokLParen {
		save := p.pos
		p.next()
		if sub, ok := p.parseProp(); ok && p.peek().kind == cgTokRParen {
			p.next()
			// Only accept parenthesized prop if it is NOT immediately followed
			// by an arithmetic operator (which would mean parens wrapped an expr).
			nxt := p.peek().kind
			if nxt != cgTokPlus && nxt != cgTokMinus && nxt != cgTokStar &&
				nxt != cgTokSlash && nxt != cgTokPercent && nxt != cgTokCaret &&
				nxt != cgTokEq && nxt != cgTokNeq && nxt != cgTokLt &&
				nxt != cgTokLe && nxt != cgTokGt && nxt != cgTokGe && nxt != cgTokDvd {
				return sub, true
			}
		}
		p.pos = save
	}
	return p.parseCmpProp()
}

func (p *cgParser) parseCmpProp() (cgProp, bool) {
	left, ok := p.parseExpr()
	if !ok {
		return nil, false
	}
	var op string
	switch p.peek().kind {
	case cgTokEq:
		op = "="
	case cgTokNeq:
		op = "≠"
	case cgTokLe:
		op = "≤"
	case cgTokGe:
		op = "≥"
	case cgTokLt:
		op = "<"
	case cgTokGt:
		op = ">"
	case cgTokDvd:
		op = "∣"
	default:
		return nil, false
	}
	p.next()
	right, ok := p.parseExpr()
	if !ok {
		return nil, false
	}
	return cgCmpProp{Op: op, Left: left, Right: right}, true
}

func (p *cgParser) parseExpr() (cgExpr, bool) {
	if p.peek().kind == cgTokFun {
		return p.parseLambda()
	}
	return p.parseAdd()
}

func (p *cgParser) parseLambda() (cgExpr, bool) {
	if p.peek().kind != cgTokFun {
		return nil, false
	}
	p.next()
	var param string
	if p.peek().kind == cgTokLParen {
		p.next()
		if p.peek().kind != cgTokIdent {
			return nil, false
		}
		param = p.next().text
		if p.peek().kind == cgTokColon {
			p.next()
			if _, ok := p.parseType(); !ok {
				return nil, false
			}
		}
		if p.peek().kind != cgTokRParen {
			return nil, false
		}
		p.next()
	} else if p.peek().kind == cgTokIdent {
		param = p.next().text
		if p.peek().kind == cgTokColon {
			p.next()
			if _, ok := p.parseType(); !ok {
				return nil, false
			}
		}
	} else {
		return nil, false
	}
	if p.peek().kind != cgTokFatArrow {
		return nil, false
	}
	p.next()
	body, ok := p.parseExpr()
	if !ok {
		return nil, false
	}
	return cgLam{Param: param, Body: body}, true
}

func (p *cgParser) parseAdd() (cgExpr, bool) {
	left, ok := p.parseMul()
	if !ok {
		return nil, false
	}
	for p.peek().kind == cgTokPlus || p.peek().kind == cgTokMinus {
		op := "+"
		if p.next().kind == cgTokMinus {
			op = "-"
		}
		right, ok := p.parseMul()
		if !ok {
			return nil, false
		}
		left = cgBin{Op: op, Left: left, Right: right}
	}
	return left, true
}

func (p *cgParser) parseMul() (cgExpr, bool) {
	left, ok := p.parsePow()
	if !ok {
		return nil, false
	}
	for p.peek().kind == cgTokStar || p.peek().kind == cgTokSlash || p.peek().kind == cgTokPercent {
		var op string
		switch p.next().kind {
		case cgTokStar:
			op = "*"
		case cgTokSlash:
			op = "/"
		case cgTokPercent:
			op = "%"
		}
		right, ok := p.parsePow()
		if !ok {
			return nil, false
		}
		left = cgBin{Op: op, Left: left, Right: right}
	}
	return left, true
}

func (p *cgParser) parsePow() (cgExpr, bool) {
	base, ok := p.parseApp()
	if !ok {
		return nil, false
	}
	if p.peek().kind == cgTokCaret {
		p.next()
		exp, ok := p.parsePow()
		if !ok {
			return nil, false
		}
		return cgBin{Op: "^", Left: base, Right: exp}, true
	}
	return base, true
}

func (p *cgParser) startsAtom() bool {
	t := p.peek()
	switch t.kind {
	case cgTokInt, cgTokLParen:
		return true
	case cgTokIdent:
		return t.text != "then" && t.text != "else" && t.text != "if"
	default:
		return false
	}
}

func (p *cgParser) parseApp() (cgExpr, bool) {
	head, ok := p.parseAtom()
	if !ok {
		return nil, false
	}
	v, isVar := head.(cgVar)
	if !isVar {
		return head, true
	}
	var args []cgExpr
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
	return cgCall{Fn: v.Name, Args: args}, true
}

func (p *cgParser) parseAtom() (cgExpr, bool) {
	t := p.peek()
	switch t.kind {
	case cgTokInt:
		p.next()
		v, ok := new(big.Int).SetString(t.text, 10)
		if !ok {
			return nil, false
		}
		return cgIntLit{Val: v}, true
	case cgTokIdent:
		p.next()
		if t.text == "true" {
			return cgBoolLit{Val: true}, true
		}
		if t.text == "false" {
			return cgBoolLit{Val: false}, true
		}
		return cgVar{Name: t.text}, true
	case cgTokLParen:
		p.next()
		e, ok := p.parseExpr()
		if !ok {
			return nil, false
		}
		if p.peek().kind == cgTokColon {
			p.next()
			if p.peek().kind != cgTokIdent || p.peek().text != "Nat" {
				return nil, false
			}
			p.next()
		}
		if p.peek().kind != cgTokRParen {
			return nil, false
		}
		p.next()
		return e, true
	default:
		return nil, false
	}
}

// ============================================================================
// AST Utilities: Rendering, Substitution, Hygiene, Exact Evaluation & Algebra
// ============================================================================

func cgFresh(used map[string]bool, base string) string {
	cand := base
	for idx := 1; used[cand] || forbiddenProofTokens[cand]; idx++ {
		cand = fmt.Sprintf("%s_%d", base, idx)
	}
	used[cand] = true
	return cand
}

func cgCloneUsed(used map[string]bool) map[string]bool {
	out := make(map[string]bool, len(used)+32)
	for k, v := range used {
		out[k] = v
	}
	for _, kw := range []string{
		"in", "by", "with", "fun", "match", "let", "have", "show", "from",
		"if", "then", "else", "true", "false", "Nat", "Bool", "Int", "rfl",
	} {
		out[kw] = true
	}
	return out
}

func cgOpPrec(op string) int {
	switch op {
	case "+", "-":
		return 1
	case "*", "/", "%":
		return 2
	case "^":
		return 3
	default:
		return 4
	}
}

func cgRenderExpr(e cgExpr) string {
	return cgRenderExprPrec(e, 0)
}

func cgRenderAtom(e cgExpr) string {
	switch n := e.(type) {
	case cgIntLit:
		return n.Val.String()
	case cgBoolLit:
		if n.Val {
			return "true"
		}
		return "false"
	case cgVar:
		return n.Name
	default:
		return "(" + cgRenderExpr(e) + ")"
	}
}

func cgRenderExprPrec(e cgExpr, parentPrec int) string {
	switch n := e.(type) {
	case cgIntLit:
		return n.Val.String()
	case cgBoolLit:
		if n.Val {
			return "true"
		}
		return "false"
	case cgVar:
		return n.Name
	case cgLam:
		s := fmt.Sprintf("fun %s => %s", n.Param, cgRenderExpr(n.Body))
		if parentPrec > 0 {
			return "(" + s + ")"
		}
		return s
	case cgCall:
		var sb strings.Builder
		sb.WriteString(n.Fn)
		for _, a := range n.Args {
			sb.WriteByte(' ')
			sb.WriteString(cgRenderAtom(a))
		}
		s := sb.String()
		if parentPrec >= 4 {
			return "(" + s + ")"
		}
		return s
	case cgBin:
		p := cgOpPrec(n.Op)
		lPrec := p
		rPrec := p + 1
		if n.Op == "^" {
			lPrec = p + 1
			rPrec = p
		}
		s := fmt.Sprintf("%s %s %s", cgRenderExprPrec(n.Left, lPrec), n.Op, cgRenderExprPrec(n.Right, rPrec))
		if p < parentPrec {
			return "(" + s + ")"
		}
		return s
	default:
		return "0"
	}
}

func cgSubstExpr(e cgExpr, varName string, repl cgExpr) cgExpr {
	switch n := e.(type) {
	case cgIntLit, cgBoolLit:
		return n
	case cgVar:
		if n.Name == varName {
			return repl
		}
		return n
	case cgBin:
		return cgBin{
			Op:    n.Op,
			Left:  cgSubstExpr(n.Left, varName, repl),
			Right: cgSubstExpr(n.Right, varName, repl),
		}
	case cgCall:
		args := make([]cgExpr, len(n.Args))
		for i, a := range n.Args {
			args[i] = cgSubstExpr(a, varName, repl)
		}
		return cgCall{Fn: n.Fn, Args: args}
	case cgLam:
		if n.Param == varName {
			return n // shadowed
		}
		return cgLam{Param: n.Param, Body: cgSubstExpr(n.Body, varName, repl)}
	default:
		return e
	}
}

func cgFreeVarInExpr(e cgExpr, varName string) bool {
	switch n := e.(type) {
	case cgIntLit, cgBoolLit:
		return false
	case cgVar:
		return n.Name == varName
	case cgBin:
		return cgFreeVarInExpr(n.Left, varName) || cgFreeVarInExpr(n.Right, varName)
	case cgCall:
		for _, a := range n.Args {
			if cgFreeVarInExpr(a, varName) {
				return true
			}
		}
		return false
	case cgLam:
		if n.Param == varName {
			return false
		}
		return cgFreeVarInExpr(n.Body, varName)
	default:
		return false
	}
}

func cgExprHasOp(e cgExpr, op string) bool {
	switch n := e.(type) {
	case cgBin:
		if n.Op == op {
			return true
		}
		return cgExprHasOp(n.Left, op) || cgExprHasOp(n.Right, op)
	case cgCall:
		for _, a := range n.Args {
			if cgExprHasOp(a, op) {
				return true
			}
		}
		return false
	case cgLam:
		return cgExprHasOp(n.Body, op)
	default:
		return false
	}
}

func cgExprHasCall(e cgExpr, fn string) bool {
	switch n := e.(type) {
	case cgVar:
		return n.Name == fn
	case cgBin:
		return cgExprHasCall(n.Left, fn) || cgExprHasCall(n.Right, fn)
	case cgCall:
		if n.Fn == fn {
			return true
		}
		for _, a := range n.Args {
			if cgExprHasCall(a, fn) {
				return true
			}
		}
		return false
	case cgLam:
		return cgExprHasCall(n.Body, fn)
	default:
		return false
	}
}

func cgEvalExpr(e cgExpr, env map[string]*big.Int) (*big.Int, bool) {
	switch n := e.(type) {
	case cgIntLit:
		return new(big.Int).Set(n.Val), true
	case cgVar:
		v, ok := env[n.Name]
		if !ok {
			return nil, false
		}
		return new(big.Int).Set(v), true
	case cgBin:
		lv, ok := cgEvalExpr(n.Left, env)
		if !ok {
			return nil, false
		}
		rv, ok := cgEvalExpr(n.Right, env)
		if !ok {
			return nil, false
		}
		switch n.Op {
		case "+":
			return new(big.Int).Add(lv, rv), true
		case "-":
			diff := new(big.Int).Sub(lv, rv)
			if diff.Sign() < 0 {
				return big.NewInt(0), true
			}
			return diff, true
		case "*":
			return new(big.Int).Mul(lv, rv), true
		case "/":
			if rv.Sign() == 0 {
				return big.NewInt(0), true
			}
			return new(big.Int).Quo(lv, rv), true
		case "%":
			if rv.Sign() == 0 {
				return lv, true
			}
			return new(big.Int).Rem(lv, rv), true
		case "^":
			if !rv.IsInt64() || rv.Sign() < 0 || rv.Int64() > 64 {
				return nil, false
			}
			return new(big.Int).Exp(lv, rv, nil), true
		default:
			return nil, false
		}
	case cgCall:
		switch n.Fn {
		case "noetherFib":
			if len(n.Args) != 1 {
				return nil, false
			}
			av, ok := cgEvalExpr(n.Args[0], env)
			if !ok || !av.IsInt64() || av.Sign() < 0 || av.Int64() > 400 {
				return nil, false
			}
			return evalNoetherFib(av.Int64()), true
		case "noetherFact":
			if len(n.Args) != 1 {
				return nil, false
			}
			av, ok := cgEvalExpr(n.Args[0], env)
			if !ok || !av.IsInt64() || av.Sign() < 0 || av.Int64() > 25 {
				return nil, false
			}
			return evalNoetherFact(av.Int64()), true
		case "noetherChoose":
			if len(n.Args) != 2 {
				return nil, false
			}
			av, ok := cgEvalExpr(n.Args[0], env)
			if !ok || !av.IsInt64() || av.Sign() < 0 || av.Int64() > 40 {
				return nil, false
			}
			bv, ok := cgEvalExpr(n.Args[1], env)
			if !ok || !bv.IsInt64() || bv.Sign() < 0 || bv.Int64() > 40 {
				return nil, false
			}
			return evalNoetherChoose(av.Int64(), bv.Int64()), true
		case "noetherSum":
			if len(n.Args) != 2 {
				return nil, false
			}
			limV, ok := cgEvalExpr(n.Args[1], env)
			if !ok || !limV.IsInt64() || limV.Sign() < 0 || limV.Int64() > 200 {
				return nil, false
			}
			lim := limV.Int64()
			acc := big.NewInt(0)
			fnArg := n.Args[0]
			switch fn := fnArg.(type) {
			case cgLam:
				prev, hadPrev := env[fn.Param]
				for k := int64(0); k < lim; k++ {
					if fn.Param != "_" {
						env[fn.Param] = big.NewInt(k)
					}
					tv, ok := cgEvalExpr(fn.Body, env)
					if !ok {
						if fn.Param != "_" {
							if hadPrev {
								env[fn.Param] = prev
							} else {
								delete(env, fn.Param)
							}
						}
						return nil, false
					}
					acc.Add(acc, tv)
				}
				if fn.Param != "_" {
					if hadPrev {
						env[fn.Param] = prev
					} else {
						delete(env, fn.Param)
					}
				}
				return acc, true
			case cgVar:
				for k := int64(0); k < lim; k++ {
					tv, ok := cgEvalExpr(cgCall{Fn: fn.Name, Args: []cgExpr{cgIntLit{Val: big.NewInt(k)}}}, env)
					if !ok {
						return nil, false
					}
					acc.Add(acc, tv)
				}
				return acc, true
			default:
				return nil, false
			}
		default:
			return nil, false
		}
	default:
		return nil, false
	}
}

func cgEvalNatDvd(d, x *big.Int) bool {
	if d.Sign() == 0 {
		return x.Sign() == 0
	}
	return new(big.Int).Rem(x, d).Sign() == 0
}

func cgEvalProp(p cgProp, env map[string]*big.Int) (bool, bool) {
	switch n := p.(type) {
	case cgAndProp:
		l, ok := cgEvalProp(n.Left, env)
		if !ok {
			return false, false
		}
		r, ok := cgEvalProp(n.Right, env)
		if !ok {
			return false, false
		}
		return l && r, true
	case cgImpProp:
		l, ok := cgEvalProp(n.Prem, env)
		if !ok {
			return false, false
		}
		if !l {
			return true, true
		}
		return cgEvalProp(n.Concl, env)
	case cgNotProp:
		s, ok := cgEvalProp(n.Sub, env)
		if !ok {
			return false, false
		}
		return !s, true
	case cgCmpProp:
		lv, ok := cgEvalExpr(n.Left, env)
		if !ok {
			return false, false
		}
		rv, ok := cgEvalExpr(n.Right, env)
		if !ok {
			return false, false
		}
		c := lv.Cmp(rv)
		switch n.Op {
		case "=":
			return c == 0, true
		case "≠":
			return c != 0, true
		case "≤":
			return c <= 0, true
		case "≥":
			return c >= 0, true
		case "<":
			return c < 0, true
		case ">":
			return c > 0, true
		case "∣":
			return cgEvalNatDvd(lv, rv), true
		default:
			return false, false
		}
	default:
		return false, false
	}
}

// cgMultiAffine represents `Const + sum_v Coeffs[v] * v`.
type cgMultiAffine struct {
	Const  int64
	Coeffs map[string]int64
}

func cgParseMultiAffine(e cgExpr) (cgMultiAffine, bool) {
	switch n := e.(type) {
	case cgIntLit:
		if !n.Val.IsInt64() {
			return cgMultiAffine{}, false
		}
		return cgMultiAffine{Const: n.Val.Int64(), Coeffs: map[string]int64{}}, true
	case cgVar:
		return cgMultiAffine{Const: 0, Coeffs: map[string]int64{n.Name: 1}}, true
	case cgBin:
		switch n.Op {
		case "+":
			l, ok := cgParseMultiAffine(n.Left)
			if !ok {
				return cgMultiAffine{}, false
			}
			r, ok := cgParseMultiAffine(n.Right)
			if !ok {
				return cgMultiAffine{}, false
			}
			out := cgMultiAffine{Const: l.Const + r.Const, Coeffs: make(map[string]int64)}
			for k, v := range l.Coeffs {
				out.Coeffs[k] += v
			}
			for k, v := range r.Coeffs {
				out.Coeffs[k] += v
				if out.Coeffs[k] == 0 {
					delete(out.Coeffs, k)
				}
			}
			return out, true
		case "-":
			l, ok := cgParseMultiAffine(n.Left)
			if !ok {
				return cgMultiAffine{}, false
			}
			r, ok := cgParseMultiAffine(n.Right)
			if !ok {
				return cgMultiAffine{}, false
			}
			out := cgMultiAffine{Const: l.Const - r.Const, Coeffs: make(map[string]int64)}
			for k, v := range l.Coeffs {
				out.Coeffs[k] += v
			}
			for k, v := range r.Coeffs {
				out.Coeffs[k] -= v
				if out.Coeffs[k] == 0 {
					delete(out.Coeffs, k)
				}
			}
			return out, true
		case "*":
			l, ok := cgParseMultiAffine(n.Left)
			if !ok {
				return cgMultiAffine{}, false
			}
			r, ok := cgParseMultiAffine(n.Right)
			if !ok {
				return cgMultiAffine{}, false
			}
			if len(l.Coeffs) == 0 {
				out := cgMultiAffine{Const: l.Const * r.Const, Coeffs: make(map[string]int64)}
				for k, v := range r.Coeffs {
					if l.Const*v != 0 {
						out.Coeffs[k] = l.Const * v
					}
				}
				return out, true
			}
			if len(r.Coeffs) == 0 {
				out := cgMultiAffine{Const: l.Const * r.Const, Coeffs: make(map[string]int64)}
				for k, v := range l.Coeffs {
					if v*r.Const != 0 {
						out.Coeffs[k] = v * r.Const
					}
				}
				return out, true
			}
			return cgMultiAffine{}, false
		default:
			return cgMultiAffine{}, false
		}
	default:
		return cgMultiAffine{}, false
	}
}

func (a cgMultiAffine) equal(b cgMultiAffine) bool {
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

func (a cgMultiAffine) addConst(d int64) cgMultiAffine {
	out := cgMultiAffine{Const: a.Const + d, Coeffs: make(map[string]int64, len(a.Coeffs))}
	for k, v := range a.Coeffs {
		out.Coeffs[k] = v
	}
	return out
}

func (a cgMultiAffine) add(b cgMultiAffine) cgMultiAffine {
	out := cgMultiAffine{Const: a.Const + b.Const, Coeffs: make(map[string]int64)}
	for k, v := range a.Coeffs {
		out.Coeffs[k] += v
	}
	for k, v := range b.Coeffs {
		out.Coeffs[k] += v
		if out.Coeffs[k] == 0 {
			delete(out.Coeffs, k)
		}
	}
	return out
}

func (a cgMultiAffine) render() string {
	var keys []string
	for k, v := range a.Coeffs {
		if v != 0 {
			keys = append(keys, k)
		}
	}
	sort.Strings(keys)
	var posParts []string
	for _, k := range keys {
		c := a.Coeffs[k]
		if c < 0 {
			return ""
		}
		if c == 1 {
			posParts = append(posParts, k)
		} else {
			posParts = append(posParts, fmt.Sprintf("%d * %s", c, k))
		}
	}
	if a.Const > 0 || len(posParts) == 0 {
		if a.Const < 0 {
			return ""
		}
		posParts = append(posParts, strconv.FormatInt(a.Const, 10))
	} else if a.Const < 0 {
		return fmt.Sprintf("(%s) - %d", strings.Join(posParts, " + "), -a.Const)
	}
	return strings.Join(posParts, " + ")
}

func cgAffineExprOf(varName string, slope, offset int64) string {
	if slope == 0 {
		return strconv.FormatInt(offset, 10)
	}
	var base string
	if slope == 1 {
		base = varName
	} else {
		base = fmt.Sprintf("%d * %s", slope, varName)
	}
	if offset == 0 {
		return base
	}
	return fmt.Sprintf("%s + %d", base, offset)
}

// cgPoly represents a multivariate polynomial over Z with monomial keys.
type cgPoly struct {
	terms map[string]*big.Int // key: "a^2*b^1" or "" for constant
}

func cgZeroPoly() cgPoly {
	return cgPoly{terms: map[string]*big.Int{}}
}

func cgConstPoly(c *big.Int) cgPoly {
	p := cgZeroPoly()
	if c.Sign() != 0 {
		p.terms[""] = new(big.Int).Set(c)
	}
	return p
}

func cgVarPoly(v string) cgPoly {
	return cgPoly{terms: map[string]*big.Int{v + "^1": big.NewInt(1)}}
}

func cgParseMonKey(key string) map[string]int {
	res := make(map[string]int)
	if key == "" {
		return res
	}
	for _, part := range strings.Split(key, "*") {
		idx := strings.LastIndexByte(part, '^')
		if idx <= 0 {
			continue
		}
		exp, err := strconv.Atoi(part[idx+1:])
		if err == nil && exp > 0 {
			res[part[:idx]] = exp
		}
	}
	return res
}

func cgFormatMonKey(m map[string]int) string {
	var vars []string
	for k, e := range m {
		if e > 0 {
			vars = append(vars, k)
		}
	}
	sort.Strings(vars)
	parts := make([]string, len(vars))
	for i, v := range vars {
		parts[i] = fmt.Sprintf("%s^%d", v, m[v])
	}
	return strings.Join(parts, "*")
}

func cgMulMonKeys(k1, k2 string) string {
	m := cgParseMonKey(k1)
	for v, e := range cgParseMonKey(k2) {
		m[v] += e
	}
	return cgFormatMonKey(m)
}

func cgDivMonKeys(k1, k2 string) (string, bool) {
	m1 := cgParseMonKey(k1)
	m2 := cgParseMonKey(k2)
	for v, e2 := range m2 {
		if m1[v] < e2 {
			return "", false
		}
		m1[v] -= e2
		if m1[v] == 0 {
			delete(m1, v)
		}
	}
	return cgFormatMonKey(m1), true
}

func cgMonDegree(key string) int {
	deg := 0
	for _, e := range cgParseMonKey(key) {
		deg += e
	}
	return deg
}

func cgCmpMonKeys(k1, k2 string) int {
	d1, d2 := cgMonDegree(k1), cgMonDegree(k2)
	if d1 != d2 {
		if d1 > d2 {
			return 1
		}
		return -1
	}
	m1, m2 := cgParseMonKey(k1), cgParseMonKey(k2)
	var all []string
	seen := make(map[string]bool)
	for v := range m1 {
		if !seen[v] {
			seen[v] = true
			all = append(all, v)
		}
	}
	for v := range m2 {
		if !seen[v] {
			seen[v] = true
			all = append(all, v)
		}
	}
	sort.Strings(all)
	for _, v := range all {
		if m1[v] != m2[v] {
			if m1[v] > m2[v] {
				return 1
			}
			return -1
		}
	}
	return 0
}

func (p cgPoly) leadingTerm() (string, *big.Int, bool) {
	bestKey := ""
	var bestCoeff *big.Int
	found := false
	for k, c := range p.terms {
		if c.Sign() == 0 {
			continue
		}
		if !found || cgCmpMonKeys(k, bestKey) > 0 {
			bestKey = k
			bestCoeff = c
			found = true
		}
	}
	return bestKey, bestCoeff, found
}

func (p cgPoly) clone() cgPoly {
	out := cgZeroPoly()
	for k, c := range p.terms {
		if c.Sign() != 0 {
			out.terms[k] = new(big.Int).Set(c)
		}
	}
	return out
}

func cgPolyAdd(a, b cgPoly) cgPoly {
	out := a.clone()
	for k, c := range b.terms {
		if cur, ok := out.terms[k]; ok {
			cur.Add(cur, c)
			if cur.Sign() == 0 {
				delete(out.terms, k)
			}
		} else if c.Sign() != 0 {
			out.terms[k] = new(big.Int).Set(c)
		}
	}
	return out
}

func cgPolySub(a, b cgPoly) cgPoly {
	out := a.clone()
	for k, c := range b.terms {
		if cur, ok := out.terms[k]; ok {
			cur.Sub(cur, c)
			if cur.Sign() == 0 {
				delete(out.terms, k)
			}
		} else if c.Sign() != 0 {
			out.terms[k] = new(big.Int).Neg(c)
		}
	}
	return out
}

func cgPolyMul(a, b cgPoly) cgPoly {
	out := cgZeroPoly()
	for k1, c1 := range a.terms {
		for k2, c2 := range b.terms {
			mk := cgMulMonKeys(k1, k2)
			prod := new(big.Int).Mul(c1, c2)
			if cur, ok := out.terms[mk]; ok {
				cur.Add(cur, prod)
				if cur.Sign() == 0 {
					delete(out.terms, mk)
				}
			} else if prod.Sign() != 0 {
				out.terms[mk] = prod
			}
		}
	}
	return out
}

func cgExprToPoly(e cgExpr) (cgPoly, bool) {
	switch n := e.(type) {
	case cgIntLit:
		return cgConstPoly(n.Val), true
	case cgVar:
		return cgVarPoly(n.Name), true
	case cgBin:
		switch n.Op {
		case "+":
			l, ok := cgExprToPoly(n.Left)
			if !ok {
				return cgZeroPoly(), false
			}
			r, ok := cgExprToPoly(n.Right)
			if !ok {
				return cgZeroPoly(), false
			}
			return cgPolyAdd(l, r), true
		case "*":
			l, ok := cgExprToPoly(n.Left)
			if !ok {
				return cgZeroPoly(), false
			}
			r, ok := cgExprToPoly(n.Right)
			if !ok {
				return cgZeroPoly(), false
			}
			return cgPolyMul(l, r), true
		case "^":
			expLit, ok := n.Right.(cgIntLit)
			if !ok || !expLit.Val.IsInt64() || expLit.Val.Sign() < 0 || expLit.Val.Int64() > 8 {
				return cgZeroPoly(), false
			}
			base, ok := cgExprToPoly(n.Left)
			if !ok {
				return cgZeroPoly(), false
			}
			res := cgConstPoly(big.NewInt(1))
			for i := int64(0); i < expLit.Val.Int64(); i++ {
				res = cgPolyMul(res, base)
			}
			return res, true
		default:
			return cgZeroPoly(), false
		}
	default:
		return cgZeroPoly(), false
	}
}

// cgPolyDivExactNat returns exact quotient Q = num / den over Nat (every coeff >= 0, zero remainder).
func cgPolyDivExactNat(num, den cgPoly) (cgPoly, bool) {
	denKey, denCoeff, ok := den.leadingTerm()
	if !ok {
		return cgZeroPoly(), false
	}
	rem := num.clone()
	quot := cgZeroPoly()
	for step := 0; step < 256; step++ {
		rKey, rCoeff, hasTerm := rem.leadingTerm()
		if !hasTerm {
			for _, qc := range quot.terms {
				if qc.Sign() < 0 {
					return cgZeroPoly(), false
				}
			}
			return quot, true
		}
		qKey, divOk := cgDivMonKeys(rKey, denKey)
		if !divOk {
			return cgZeroPoly(), false
		}
		qCoeff, mod := new(big.Int).QuoRem(rCoeff, denCoeff, new(big.Int))
		if mod.Sign() != 0 {
			return cgZeroPoly(), false
		}
		termPoly := cgPoly{terms: map[string]*big.Int{qKey: qCoeff}}
		quot = cgPolyAdd(quot, termPoly)
		rem = cgPolySub(rem, cgPolyMul(termPoly, den))
	}
	return cgZeroPoly(), false
}

func (p cgPoly) renderNat() (string, bool) {
	if len(p.terms) == 0 {
		return "0", true
	}
	var keys []string
	for k, c := range p.terms {
		if c.Sign() < 0 {
			return "", false
		}
		if c.Sign() > 0 {
			keys = append(keys, k)
		}
	}
	if len(keys) == 0 {
		return "0", true
	}
	sort.Slice(keys, func(i, j int) bool {
		return cgCmpMonKeys(keys[i], keys[j]) > 0
	})
	var parts []string
	for _, k := range keys {
		c := p.terms[k]
		m := cgParseMonKey(k)
		var vars []string
		for v := range m {
			vars = append(vars, v)
		}
		sort.Strings(vars)
		var factors []string
		if len(vars) == 0 || c.Cmp(big.NewInt(1)) != 0 {
			factors = append(factors, c.String())
		}
		for _, v := range vars {
			for e := 0; e < m[v]; e++ {
				factors = append(factors, v)
			}
		}
		parts = append(parts, strings.Join(factors, " * "))
	}
	return strings.Join(parts, " + "), true
}

// ============================================================================
// Common Intro Flattening Helper
// ============================================================================

type cgIntroItem struct {
	IsBinder bool
	Binder   cgBinder
	HypName  string
	HypProp  cgProp
}

func cgFlattenIntros(root cgProp, used map[string]bool) ([]cgIntroItem, cgProp) {
	var items []cgIntroItem
	cur := root
	for {
		switch n := cur.(type) {
		case cgForallProp:
			for _, b := range n.Binders {
				items = append(items, cgIntroItem{IsBinder: true, Binder: b})
			}
			cur = n.Body
		case cgImpProp:
			hName := cgFresh(used, "_cg_h")
			items = append(items, cgIntroItem{IsBinder: false, HypName: hName, HypProp: n.Prem})
			cur = n.Concl
		default:
			return items, cur
		}
	}
}

func cgIntroLine(items []cgIntroItem) string {
	var names []string
	for _, it := range items {
		if it.IsBinder {
			names = append(names, it.Binder.Name)
		} else {
			names = append(names, it.HypName)
		}
	}
	if len(names) == 0 {
		return ""
	}
	return "intro " + strings.Join(names, " ")
}

// cgExtractNatLB extracts a simple lower bound `varName >= lb` from a hypothesis prop.
func cgExtractNatLB(p cgProp) (varName string, lb int64, ok bool) {
	cmp, isCmp := p.(cgCmpProp)
	if !isCmp {
		return "", 0, false
	}
	switch cmp.Op {
	case "≤":
		if lit, ok1 := cmp.Left.(cgIntLit); ok1 && lit.Val.IsInt64() {
			if v, ok2 := cmp.Right.(cgVar); ok2 {
				return v.Name, lit.Val.Int64(), true
			}
		}
	case "≥":
		if v, ok1 := cmp.Left.(cgVar); ok1 {
			if lit, ok2 := cmp.Right.(cgIntLit); ok2 && lit.Val.IsInt64() {
				return v.Name, lit.Val.Int64(), true
			}
		}
	case "<":
		if lit, ok1 := cmp.Left.(cgIntLit); ok1 && lit.Val.IsInt64() {
			if v, ok2 := cmp.Right.(cgVar); ok2 {
				return v.Name, lit.Val.Int64() + 1, true
			}
		}
	case ">":
		if v, ok1 := cmp.Left.(cgVar); ok1 {
			if lit, ok2 := cmp.Right.(cgIntLit); ok2 && lit.Val.IsInt64() {
				return v.Name, lit.Val.Int64() + 1, true
			}
		}
	}
	return "", 0, false
}

// ============================================================================
// Engine 1: Automated Inductive Telescoping `noetherSum` Synthesizer
// ============================================================================

type cgSumSpec struct {
	fnExpr cgExpr
	limit  cgExpr
	slope  int64 // a in a*n + c
	offset int64 // c in a*n + c
	key    string
}

type cgRecRange struct {
	minOff int64
	maxOff int64
	hasAny bool
}

func (r *cgRecRange) observe(off int64) {
	if !r.hasAny {
		r.minOff = off
		r.maxOff = off
		r.hasAny = true
		return
	}
	if off < r.minOff {
		r.minOff = off
	}
	if off > r.maxOff {
		r.maxOff = off
	}
}

func cgSynthTelescopingSum(parsed cgParsedStmt) (string, bool) {
	used := cgCloneUsed(parsed.Used)
	items, concl := cgFlattenIntros(parsed.Root, used)
	cmp, ok := concl.(cgCmpProp)
	if !ok || cmp.Op != "=" {
		return "", false
	}

	// Collect Nat binders and optional lower-bound hypotheses.
	var natVars []string
	var hyps []cgIntroItem
	for _, it := range items {
		if it.IsBinder {
			if it.Binder.Type != cgTypeNat {
				return "", false
			}
			natVars = append(natVars, it.Binder.Name)
		} else {
			hyps = append(hyps, it)
		}
	}
	if len(natVars) == 0 || len(natVars) > 2 {
		return "", false
	}
	if cgExprHasOp(cmp.Left, "/") || cgExprHasOp(cmp.Right, "/") ||
		cgExprHasOp(cmp.Left, "%") || cgExprHasOp(cmp.Right, "%") {
		return "", false
	}

	// Determine lower bounds on variables from hypotheses (if any).
	varLB := make(map[string]int64)
	for _, h := range hyps {
		vn, lb, ok := cgExtractNatLB(h.HypProp)
		if !ok || lb < 0 || lb > 6 {
			return "", false
		}
		if lb > varLB[vn] {
			varLB[vn] = lb
		}
	}

	// Identify which Nat variable is the induction variable (appears in noetherSum upper limit
	// and is NOT free inside the noetherSum integrand).
	indVar := ""
	for _, v := range natVars {
		sums, ok := cgCollectSumsForVar(cmp.Left, cmp.Right, v, varLB[v])
		if ok && len(sums) > 0 {
			indVar = v
			break
		}
	}
	if indVar == "" {
		return "", false
	}
	c0 := varLB[indVar]
	if len(natVars) == 2 && len(hyps) > 0 {
		// Keep threshold shifting focused on single-variable identities.
		return "", false
	}

	// Check expression validity (only polynomials, noetherSum, noetherFib, noetherFact, const^affine)
	// and bound syntactic degree to guarantee numerical check completeness.
	if !cgValidEngine1Expr(cmp.Left, indVar, c0, 0) || !cgValidEngine1Expr(cmp.Right, indVar, c0, 0) {
		return "", false
	}
	if cgEngine1PolyDegree(cmp.Left) > 8 || cgEngine1PolyDegree(cmp.Right) > 8 {
		return "", false
	}

	// Soundness check in Go FIRST: exact big.Int evaluation over n = c0..c0+10 (and param in 0..4).
	maxN := int64(10)
	if cgExprHasCall(cmp.Left, "noetherFact") || cgExprHasCall(cmp.Right, "noetherFact") {
		maxN = 8
	}
	if len(natVars) == 1 {
		env := map[string]*big.Int{}
		for n := c0; n <= c0+maxN; n++ {
			env[indVar] = big.NewInt(n)
			lv, ok1 := cgEvalExpr(cmp.Left, env)
			rv, ok2 := cgEvalExpr(cmp.Right, env)
			if !ok1 || !ok2 || lv.Cmp(rv) != 0 {
				return "", false
			}
		}
	} else {
		paramVar := natVars[0]
		if paramVar == indVar {
			paramVar = natVars[1]
		}
		env := map[string]*big.Int{}
		for pv := int64(0); pv <= 4; pv++ {
			env[paramVar] = big.NewInt(pv)
			for n := int64(0); n <= 8; n++ {
				env[indVar] = big.NewInt(n)
				lv, ok1 := cgEvalExpr(cmp.Left, env)
				rv, ok2 := cgEvalExpr(cmp.Right, env)
				if !ok1 || !ok2 || lv.Cmp(rv) != 0 {
					return "", false
				}
			}
		}
	}

	// If c0 > 0, shift the goal to `∀ m : Nat, P(m + c0)` and prove that by induction on m.
	workLeft := cmp.Left
	workRight := cmp.Right
	indTargetVar := indVar
	if c0 > 0 {
		shiftVar := cgFresh(used, "_cg_m")
		shiftExpr := cgBin{Op: "+", Left: cgVar{Name: shiftVar}, Right: cgIntLit{Val: big.NewInt(c0)}}
		workLeft = cgSubstExpr(cmp.Left, indVar, shiftExpr)
		workRight = cgSubstExpr(cmp.Right, indVar, shiftExpr)
		indTargetVar = shiftVar
	}

	sums, ok := cgCollectSumsForVar(workLeft, workRight, indTargetVar, 0)
	if !ok || len(sums) == 0 {
		return "", false
	}

	// Fresh induction variables.
	stepVar := cgFresh(used, "_cg_k")
	ihName := cgFresh(used, "_cg_ih")
	stepSucc := cgBin{Op: "+", Left: cgVar{Name: stepVar}, Right: cgIntLit{Val: big.NewInt(1)}}
	stepBase := cgVar{Name: stepVar}

	// Collect all recurrence argument ranges across:
	//   - workLeft(m), workRight(m)
	//   - workLeft(m+1), workRight(m+1)
	//   - unfolded summands f(U(m) + j) for 0 <= j < a
	fibRanges := map[int64]*cgRecRange{}
	factRanges := map[int64]*cgRecRange{}
	type powKey struct {
		base  int64
		slope int64
	}
	powRanges := map[powKey]*cgRecRange{}

	observeExpr := func(e cgExpr) bool {
		return cgObserveEngine1Recs(e, stepVar, func(slope, off int64) {
			r := fibRanges[slope]
			if r == nil {
				r = &cgRecRange{}
				fibRanges[slope] = r
			}
			r.observe(off)
		}, func(slope, off int64) {
			r := factRanges[slope]
			if r == nil {
				r = &cgRecRange{}
				factRanges[slope] = r
			}
			r.observe(off)
		}, func(base, slope, off int64) {
			pk := powKey{base: base, slope: slope}
			r := powRanges[pk]
			if r == nil {
				r = &cgRecRange{}
				powRanges[pk] = r
			}
			r.observe(off)
		})
	}

	if !observeExpr(cgSubstExpr(workLeft, indTargetVar, stepBase)) ||
		!observeExpr(cgSubstExpr(workRight, indTargetVar, stepBase)) ||
		!observeExpr(cgSubstExpr(workLeft, indTargetVar, stepSucc)) ||
		!observeExpr(cgSubstExpr(workRight, indTargetVar, stepSucc)) {
		return "", false
	}

	// Compute unfolded summand expressions and observe recurrences inside them.
	type sumStepInfo struct {
		spec      cgSumSpec
		limBase   string
		limSucc   string
		summands  []string
		unfoldArg string // U(m) + a
	}
	var sumInfos []sumStepInfo
	for _, s := range sums {
		limBaseExpr := cgSubstExpr(s.limit, indTargetVar, stepBase)
		limSuccExpr := cgSubstExpr(s.limit, indTargetVar, stepSucc)
		var summands []string
		for j := int64(0); j < s.slope; j++ {
			var idxExpr cgExpr = limBaseExpr
			if j > 0 {
				idxExpr = cgBin{Op: "+", Left: limBaseExpr, Right: cgIntLit{Val: big.NewInt(j)}}
			}
			termExpr := cgApplySumFn(s.fnExpr, idxExpr)
			if !observeExpr(termExpr) {
				return "", false
			}
			summands = append(summands, cgRenderExpr(termExpr))
		}
		sumInfos = append(sumInfos, sumStepInfo{
			spec:      s,
			limBase:   cgRenderExpr(limBaseExpr),
			limSucc:   cgRenderExpr(limSuccExpr),
			summands:  summands,
			unfoldArg: fmt.Sprintf("(%s) + %d", cgRenderExpr(limBaseExpr), s.slope),
		})
	}

	// Build tactic script.
	var lines []string
	if intro := cgIntroLine(items); intro != "" {
		lines = append(lines, intro)
	}

	hasSub := cgExprHasOp(workLeft, "-") || cgExprHasOp(workRight, "-")
	fibPosName := ""
	factPosName := ""
	powPosNames := map[int64]string{}

	// Emit positivity helpers only if Nat subtraction appears in the statement.
	if hasSub {
		if len(fibRanges) > 0 {
			fibPosName = cgFresh(used, "_cg_hfib_pos")
			jVar := cgFresh(used, "_cg_j")
			rVar := cgFresh(used, "_cg_r")
			sVar := cgFresh(used, "_cg_s")
			lines = append(lines,
				fmt.Sprintf("have %s : ∀ %s : Nat, 1 ≤ noetherFib (%s + 1) := by", fibPosName, jVar, jVar),
				fmt.Sprintf("  intro %s", jVar),
				fmt.Sprintf("  induction %s with", jVar),
				"  | zero => decide",
				fmt.Sprintf("  | succ %s _ihp =>", rVar),
				fmt.Sprintf("    cases %s with", rVar),
				"    | zero => decide",
				fmt.Sprintf("    | succ %s =>", sVar),
				fmt.Sprintf("      have _h : noetherFib (%s + 1 + 1 + 1) = noetherFib (%s + 1 + 1) + noetherFib (%s + 1) := rfl", sVar, sVar, sVar),
				"      omega",
			)
		}
		if len(factRanges) > 0 {
			factPosName = cgFresh(used, "_cg_hfact_pos")
			jVar := cgFresh(used, "_cg_j")
			rVar := cgFresh(used, "_cg_r")
			lines = append(lines,
				fmt.Sprintf("have %s : ∀ %s : Nat, 1 ≤ noetherFact %s := by", factPosName, jVar, jVar),
				fmt.Sprintf("  intro %s", jVar),
				fmt.Sprintf("  induction %s with", jVar),
				"  | zero => decide",
				fmt.Sprintf("  | succ %s _ihp =>", rVar),
				"    simp only [noetherFact]",
				fmt.Sprintf("    have _h : 1 * 1 ≤ (%s + 1) * noetherFact %s := Nat.mul_le_mul (by omega) _ihp", rVar, rVar),
				"    omega",
			)
		}
		var powBases []int64
		for pk := range powRanges {
			if pk.base >= 1 {
				if _, exists := powPosNames[pk.base]; !exists {
					powPosNames[pk.base] = cgFresh(used, fmt.Sprintf("_cg_hpow%d_pos", pk.base))
					powBases = append(powBases, pk.base)
				}
			}
		}
		sort.Slice(powBases, func(i, j int) bool { return powBases[i] < powBases[j] })
		for _, b := range powBases {
			pn := powPosNames[b]
			jVar := cgFresh(used, "_cg_j")
			lines = append(lines,
				fmt.Sprintf("have %s : ∀ %s : Nat, 1 ≤ %d ^ %s := fun %s => Nat.one_le_pow %s %d (by omega)", pn, jVar, b, jVar, jVar, jVar, b),
			)
		}
	}

	// Build the induction body (indent increases by 2 spaces if wrapped inside `_cg_hmain` for c0 > 0).
	indent := ""
	mainHelperName := ""
	if c0 > 0 {
		mainHelperName = cgFresh(used, "_cg_hmain")
		lines = append(lines,
			fmt.Sprintf("have %s : ∀ %s : Nat, %s = %s := by", mainHelperName, indTargetVar, cgRenderExpr(workLeft), cgRenderExpr(workRight)),
			fmt.Sprintf("  intro %s", indTargetVar),
		)
		indent = "  "
	}

	baseTactic := "decide"
	if len(natVars) > 1 {
		baseDefs := []string{"noetherSum"}
		if cgExprHasCall(workLeft, "noetherFib") || cgExprHasCall(workRight, "noetherFib") {
			baseDefs = append(baseDefs, "noetherFib")
		}
		if cgExprHasCall(workLeft, "noetherFact") || cgExprHasCall(workRight, "noetherFact") {
			baseDefs = append(baseDefs, "noetherFact")
		}
		baseTactic = fmt.Sprintf("simp only [%s]; grind", strings.Join(baseDefs, ", "))
	}

	lines = append(lines,
		fmt.Sprintf("%sinduction %s with", indent, indTargetVar),
		fmt.Sprintf("%s| zero => %s", indent, baseTactic),
		fmt.Sprintf("%s| succ %s %s =>", indent, stepVar, ihName),
	)
	stepIndent := indent + "  "

	// Unfold every `noetherSum` step.
	for i, si := range sumInfos {
		hName := cgFresh(used, fmt.Sprintf("_cg_hsum%d", i))
		idxName := cgFresh(used, "_cg_hidx")
		fnRendered := cgRenderAtom(si.spec.fnExpr)
		rhsSum := fmt.Sprintf("noetherSum %s (%s)", fnRendered, si.limBase)
		for _, sm := range si.summands {
			rhsSum += fmt.Sprintf(" + (%s)", sm)
		}
		lines = append(lines,
			fmt.Sprintf("%shave %s : noetherSum %s (%s) = %s := by", stepIndent, hName, fnRendered, si.limSucc, rhsSum),
			fmt.Sprintf("%s  have %s : (%s) = %s := by omega", stepIndent, idxName, si.limSucc, si.unfoldArg),
			fmt.Sprintf("%s  rw [%s]; simp only [noetherSum]", stepIndent, idxName),
		)
	}

	// Emit Fibonacci recurrence shifts for each slope.
	var fibSlopes []int64
	for sl := range fibRanges {
		fibSlopes = append(fibSlopes, sl)
	}
	sort.Slice(fibSlopes, func(i, j int) bool { return fibSlopes[i] < fibSlopes[j] })
	for _, sl := range fibSlopes {
		r := fibRanges[sl]
		if !r.hasAny || r.minOff < 0 || r.maxOff-r.minOff > 12 {
			return "", false
		}
		for d := r.minOff + 2; d <= r.maxOff; d++ {
			hn := cgFresh(used, "_cg_hfib")
			hi := cgFresh(used, "_cg_hfidx")
			cur := cgAffineExprOf(stepVar, sl, d)
			prev1 := cgAffineExprOf(stepVar, sl, d-1)
			prev2 := cgAffineExprOf(stepVar, sl, d-2)
			lines = append(lines,
				fmt.Sprintf("%shave %s : noetherFib (%s) = noetherFib (%s) + noetherFib (%s) := by", stepIndent, hn, cur, prev1, prev2),
				fmt.Sprintf("%s  have %s : (%s) = (%s) + 2 := by omega", stepIndent, hi, cur, prev2),
				fmt.Sprintf("%s  rw [%s]; rfl", stepIndent, hi),
			)
		}
		if fibPosName != "" {
			for d := r.minOff; d <= r.maxOff; d++ {
				if d >= 1 {
					hp := cgFresh(used, "_cg_hfp")
					arg := cgAffineExprOf(stepVar, sl, d-1)
					lines = append(lines, fmt.Sprintf("%shave %s := %s (%s)", stepIndent, hp, fibPosName, arg))
				}
			}
		}
	}

	// Emit Factorial recurrence shifts for each slope.
	var factSlopes []int64
	for sl := range factRanges {
		factSlopes = append(factSlopes, sl)
	}
	sort.Slice(factSlopes, func(i, j int) bool { return factSlopes[i] < factSlopes[j] })
	for _, sl := range factSlopes {
		r := factRanges[sl]
		if !r.hasAny || r.minOff < 0 || r.maxOff-r.minOff > 12 {
			return "", false
		}
		for d := r.minOff + 1; d <= r.maxOff; d++ {
			hn := cgFresh(used, "_cg_hfact")
			hi := cgFresh(used, "_cg_hfaidx")
			cur := cgAffineExprOf(stepVar, sl, d)
			prev := cgAffineExprOf(stepVar, sl, d-1)
			lines = append(lines,
				fmt.Sprintf("%shave %s : noetherFact (%s) = (%s) * noetherFact (%s) := by", stepIndent, hn, cur, cur, prev),
				fmt.Sprintf("%s  have %s : (%s) = (%s) + 1 := by omega", stepIndent, hi, cur, prev),
				fmt.Sprintf("%s  rw [%s]; simp only [noetherFact]", stepIndent, hi),
			)
		}
		if factPosName != "" {
			for d := r.minOff; d <= r.maxOff; d++ {
				if d >= 0 {
					hp := cgFresh(used, "_cg_hfap")
					arg := cgAffineExprOf(stepVar, sl, d)
					lines = append(lines, fmt.Sprintf("%shave %s := %s (%s)", stepIndent, hp, factPosName, arg))
				}
			}
		}
	}

	// Emit Constant-Base Power shifts for each (base, slope).
	var pKeys []powKey
	for pk := range powRanges {
		pKeys = append(pKeys, pk)
	}
	sort.Slice(pKeys, func(i, j int) bool {
		if pKeys[i].base != pKeys[j].base {
			return pKeys[i].base < pKeys[j].base
		}
		return pKeys[i].slope < pKeys[j].slope
	})
	for _, pk := range pKeys {
		r := powRanges[pk]
		if !r.hasAny || r.minOff < 0 || r.maxOff-r.minOff > 12 {
			return "", false
		}
		for d := r.minOff + 1; d <= r.maxOff; d++ {
			hn := cgFresh(used, "_cg_hpow")
			hi := cgFresh(used, "_cg_hpidx")
			cur := cgAffineExprOf(stepVar, pk.slope, d)
			prev := cgAffineExprOf(stepVar, pk.slope, d-1)
			lines = append(lines,
				fmt.Sprintf("%shave %s : %d ^ (%s) = %d ^ (%s) * %d := by", stepIndent, hn, pk.base, cur, pk.base, prev, pk.base),
				fmt.Sprintf("%s  have %s : (%s) = (%s) + 1 := by omega", stepIndent, hi, cur, prev),
				fmt.Sprintf("%s  rw [%s, Nat.pow_succ]", stepIndent, hi),
			)
		}
		if pn, ok := powPosNames[pk.base]; ok {
			for d := r.minOff; d <= r.maxOff; d++ {
				if d >= 0 {
					hp := cgFresh(used, "_cg_hpp")
					arg := cgAffineExprOf(stepVar, pk.slope, d)
					lines = append(lines, fmt.Sprintf("%shave %s := %s (%s)", stepIndent, hp, pn, arg))
				}
			}
		}
	}

	// Clear quantified positivity helpers so grind never spends time instantiating them.
	var toClear []string
	if fibPosName != "" {
		toClear = append(toClear, fibPosName)
	}
	if factPosName != "" {
		toClear = append(toClear, factPosName)
	}
	var clearPowBases []int64
	for b := range powPosNames {
		clearPowBases = append(clearPowBases, b)
	}
	sort.Slice(clearPowBases, func(i, j int) bool { return clearPowBases[i] < clearPowBases[j] })
	for _, b := range clearPowBases {
		toClear = append(toClear, powPosNames[b])
	}
	if len(toClear) > 0 {
		lines = append(lines, fmt.Sprintf("%sclear %s", stepIndent, strings.Join(toClear, " ")))
	}

	lines = append(lines, fmt.Sprintf("%sgrind", stepIndent))

	if c0 > 0 {
		heqName := cgFresh(used, "_cg_heq")
		lines = append(lines,
			fmt.Sprintf("have %s : %s = (%s - %d) + %d := by omega", heqName, indVar, indVar, c0, c0),
			fmt.Sprintf("rw [%s]", heqName),
			fmt.Sprintf("exact %s (%s - %d)", mainHelperName, indVar, c0),
		)
	}

	return strings.Join(lines, "\n"), true
}

func cgApplySumFn(fnExpr, idxExpr cgExpr) cgExpr {
	switch fn := fnExpr.(type) {
	case cgLam:
		if fn.Param == "_" {
			return fn.Body
		}
		return cgSubstExpr(fn.Body, fn.Param, idxExpr)
	case cgVar:
		return cgCall{Fn: fn.Name, Args: []cgExpr{idxExpr}}
	default:
		return fnExpr
	}
}

func cgCollectSumsForVar(left, right cgExpr, indVar string, c0 int64) ([]cgSumSpec, bool) {
	var out []cgSumSpec
	seen := map[string]bool{}
	ok := true
	var walk func(e cgExpr)
	walk = func(e cgExpr) {
		if !ok {
			return
		}
		switch n := e.(type) {
		case cgBin:
			walk(n.Left)
			walk(n.Right)
		case cgCall:
			if n.Fn == "noetherSum" {
				if len(n.Args) != 2 {
					ok = false
					return
				}
				// Integrand must not depend freely on indVar.
				if cgFreeVarInExpr(n.Args[0], indVar) {
					ok = false
					return
				}
				// Must not have nested noetherSum inside integrand.
				if cgExprHasCall(n.Args[0], "noetherSum") {
					ok = false
					return
				}
				ma, isAff := cgParseMultiAffine(n.Args[1])
				if !isAff || len(ma.Coeffs) != 1 || ma.Coeffs[indVar] < 1 || ma.Coeffs[indVar] > 4 {
					ok = false
					return
				}
				slope := ma.Coeffs[indVar]
				if slope*c0+ma.Const < 0 || ma.Const > 6 {
					ok = false
					return
				}
				key := cgRenderExpr(n)
				if !seen[key] {
					seen[key] = true
					out = append(out, cgSumSpec{
						fnExpr: n.Args[0],
						limit:  n.Args[1],
						slope:  slope,
						offset: ma.Const,
						key:    key,
					})
				}
				return
			}
			for _, a := range n.Args {
				walk(a)
			}
		case cgLam:
			walk(n.Body)
		}
	}
	walk(left)
	walk(right)
	return out, ok
}

func cgValidEngine1Expr(e cgExpr, indVar string, c0 int64, depth int) bool {
	if depth > 40 {
		return false
	}
	switch n := e.(type) {
	case cgIntLit, cgVar:
		return true
	case cgBin:
		switch n.Op {
		case "+", "-", "*":
			return cgValidEngine1Expr(n.Left, indVar, c0, depth+1) && cgValidEngine1Expr(n.Right, indVar, c0, depth+1)
		case "^":
			// Either constant base ^ affine exp, OR expr ^ small constant exp.
			if baseLit, isBase := n.Left.(cgIntLit); isBase && baseLit.Val.IsInt64() && baseLit.Val.Int64() >= 1 && baseLit.Val.Int64() <= 10 {
				if ma, ok := cgParseMultiAffine(n.Right); ok && len(ma.Coeffs) <= 1 {
					return true
				}
			}
			if expLit, isExp := n.Right.(cgIntLit); isExp && expLit.Val.IsInt64() && expLit.Val.Sign() >= 0 && expLit.Val.Int64() <= 6 {
				return cgValidEngine1Expr(n.Left, indVar, c0, depth+1)
			}
			return false
		default:
			return false
		}
	case cgCall:
		switch n.Fn {
		case "noetherSum":
			if len(n.Args) != 2 {
				return false
			}
			switch fn := n.Args[0].(type) {
			case cgLam:
				if !cgValidEngine1Expr(fn.Body, fn.Param, 0, depth+1) {
					return false
				}
			case cgVar:
				if fn.Name != "noetherFib" && fn.Name != "noetherFact" {
					return false
				}
			default:
				return false
			}
			return cgValidEngine1Expr(n.Args[1], indVar, c0, depth+1)
		case "noetherFib", "noetherFact":
			if len(n.Args) != 1 {
				return false
			}
			ma, ok := cgParseMultiAffine(n.Args[0])
			if !ok || len(ma.Coeffs) > 1 {
				return false
			}
			for _, sl := range ma.Coeffs {
				if sl < 0 || sl > 4 {
					return false
				}
			}
			return true
		default:
			return false
		}
	default:
		return false
	}
}

func cgEngine1PolyDegree(e cgExpr) int {
	switch n := e.(type) {
	case cgIntLit:
		return 0
	case cgVar:
		return 1
	case cgBin:
		switch n.Op {
		case "+", "-":
			dl, dr := cgEngine1PolyDegree(n.Left), cgEngine1PolyDegree(n.Right)
			if dl > dr {
				return dl
			}
			return dr
		case "*":
			return cgEngine1PolyDegree(n.Left) + cgEngine1PolyDegree(n.Right)
		case "^":
			if expLit, ok := n.Right.(cgIntLit); ok && expLit.Val.IsInt64() {
				return cgEngine1PolyDegree(n.Left) * int(expLit.Val.Int64())
			}
			return 2
		default:
			return 99
		}
	case cgCall:
		if n.Fn == "noetherSum" && len(n.Args) == 2 {
			if lam, ok := n.Args[0].(cgLam); ok {
				return cgEngine1PolyDegree(lam.Body) + 1
			}
			return 2
		}
		return 2
	default:
		return 99
	}
}

func cgObserveEngine1Recs(
	e cgExpr,
	stepVar string,
	onFib func(slope, off int64),
	onFact func(slope, off int64),
	onPow func(base, slope, off int64),
) bool {
	switch n := e.(type) {
	case cgIntLit, cgVar:
		return true
	case cgBin:
		if n.Op == "^" {
			if baseLit, isBase := n.Left.(cgIntLit); isBase && baseLit.Val.IsInt64() {
				if _, isExpLit := n.Right.(cgIntLit); !isExpLit {
					ma, ok := cgParseMultiAffine(n.Right)
					if !ok || len(ma.Coeffs) != 1 {
						return false
					}
					sl, has := ma.Coeffs[stepVar]
					if !has || sl < 1 || sl > 4 || ma.Const < 0 {
						return false
					}
					onPow(baseLit.Val.Int64(), sl, ma.Const)
					return true
				}
			}
		}
		return cgObserveEngine1Recs(n.Left, stepVar, onFib, onFact, onPow) &&
			cgObserveEngine1Recs(n.Right, stepVar, onFib, onFact, onPow)
	case cgCall:
		switch n.Fn {
		case "noetherSum":
			return true
		case "noetherFib":
			if len(n.Args) != 1 {
				return false
			}
			ma, ok := cgParseMultiAffine(n.Args[0])
			if !ok {
				return false
			}
			if len(ma.Coeffs) == 0 {
				return true
			}
			sl, has := ma.Coeffs[stepVar]
			if len(ma.Coeffs) != 1 || !has || sl < 1 || sl > 4 || ma.Const < 0 {
				return false
			}
			onFib(sl, ma.Const)
			return true
		case "noetherFact":
			if len(n.Args) != 1 {
				return false
			}
			ma, ok := cgParseMultiAffine(n.Args[0])
			if !ok {
				return false
			}
			if len(ma.Coeffs) == 0 {
				return true
			}
			sl, has := ma.Coeffs[stepVar]
			if len(ma.Coeffs) != 1 || !has || sl < 1 || sl > 4 || ma.Const < 0 {
				return false
			}
			onFact(sl, ma.Const)
			return true
		default:
			return false
		}
	default:
		return false
	}
}

// ============================================================================
// Engine 2: Fibonacci Addition-Law & Divisibility Synthesizer
// ============================================================================

func cgFibAddLemmaLines(used map[string]bool) (string, []string) {
	name := cgFresh(used, "_cg_hfib_add")
	a := cgFresh(used, "_cg_fa")
	b := cgFresh(used, "_cg_fb")
	k := cgFresh(used, "_cg_fk")
	ih := cgFresh(used, "_cg_fih")
	lines := []string{
		fmt.Sprintf("have %s : ∀ %s %s : Nat, noetherFib (%s + %s + 1) = noetherFib %s * noetherFib %s + noetherFib (%s + 1) * noetherFib (%s + 1) := by", name, a, b, a, b, a, b, a, b),
		fmt.Sprintf("  intro %s %s", a, b),
		fmt.Sprintf("  induction %s generalizing %s with", b, a),
		"  | zero => simp [noetherFib]",
		fmt.Sprintf("  | succ %s %s =>", k, ih),
		fmt.Sprintf("    have _h1 : %s + (%s + 1) + 1 = (%s + 1) + %s + 1 := by omega", a, k, a, k),
		fmt.Sprintf("    rw [_h1, %s (%s + 1)]", ih, a),
		fmt.Sprintf("    have _ha : noetherFib (%s + 2) = noetherFib (%s + 1) + noetherFib %s := rfl", a, a, a),
		fmt.Sprintf("    have _hk : noetherFib (%s + 2) = noetherFib (%s + 1) + noetherFib %s := rfl", k, k, k),
		"    rw [_ha, _hk]",
		"    grind",
	}
	return name, lines
}

func cgFibDvdMulLemmaLines(used map[string]bool, fibAddName string) (string, []string) {
	name := cgFresh(used, "_cg_hfib_mul")
	x := cgFresh(used, "_cg_fx")
	y := cgFresh(used, "_cg_fy")
	xp := cgFresh(used, "_cg_fxp")
	k := cgFresh(used, "_cg_fk")
	kp := cgFresh(used, "_cg_fkp")
	ih := cgFresh(used, "_cg_fih")
	lines := []string{
		fmt.Sprintf("have %s : ∀ %s %s : Nat, noetherFib %s ∣ noetherFib (%s * %s) := by", name, x, y, x, x, y),
		fmt.Sprintf("  intro %s %s", x, y),
		fmt.Sprintf("  cases %s with", x),
		"  | zero => simp [noetherFib]",
		fmt.Sprintf("  | succ %s =>", xp),
		fmt.Sprintf("    induction %s with", y),
		"    | zero => simp [noetherFib]",
		fmt.Sprintf("    | succ %s %s =>", k, ih),
		fmt.Sprintf("      cases %s with", k),
		"      | zero => simp",
		fmt.Sprintf("      | succ %s =>", kp),
		fmt.Sprintf("        have _harg : (%s + 1) * (%s + 1 + 1) = (%s + 1) * (%s + 1) + %s + 1 := by grind", xp, kp, xp, kp, xp),
		fmt.Sprintf("        rw [_harg, %s ((%s + 1) * (%s + 1)) %s]", fibAddName, xp, kp, xp),
		fmt.Sprintf("        exact Nat.dvd_add (Nat.dvd_mul_right_of_dvd %s (noetherFib %s)) (Nat.dvd_mul_left_of_dvd (Nat.dvd_refl (noetherFib (%s + 1))) (noetherFib ((%s + 1) * (%s + 1) + 1)))", ih, xp, xp, xp, kp),
	}
	return name, lines
}

func cgCheckNumericNatProp(vars []string, hyps []cgIntroItem, concl cgProp, maxVal int64) bool {
	if len(vars) > 4 {
		return false
	}
	env := make(map[string]*big.Int, len(vars))
	var dfs func(idx int) bool
	dfs = func(idx int) bool {
		if idx == len(vars) {
			for _, h := range hyps {
				hv, ok := cgEvalProp(h.HypProp, env)
				if !ok {
					return false
				}
				if !hv {
					return true
				}
			}
			cv, ok := cgEvalProp(concl, env)
			return ok && cv
		}
		for v := int64(0); v <= maxVal; v++ {
			env[vars[idx]] = big.NewInt(v)
			if !dfs(idx + 1) {
				return false
			}
		}
		return true
	}
	return dfs(0)
}

func cgSynthFib(parsed cgParsedStmt) (string, bool) {
	used := cgCloneUsed(parsed.Used)
	items, concl := cgFlattenIntros(parsed.Root, used)
	cmp, ok := concl.(cgCmpProp)
	if !ok {
		return "", false
	}
	var natVars []string
	var hyps []cgIntroItem
	for _, it := range items {
		if it.IsBinder {
			if it.Binder.Type != cgTypeNat {
				return "", false
			}
			natVars = append(natVars, it.Binder.Name)
		} else {
			hyps = append(hyps, it)
		}
	}
	if len(natVars) == 0 || len(natVars) > 4 {
		return "", false
	}
	if cgExprHasOp(cmp.Left, "/") || cgExprHasOp(cmp.Right, "/") ||
		cgExprHasOp(cmp.Left, "%") || cgExprHasOp(cmp.Right, "%") {
		return "", false
	}

	// Soundness check FIRST in Go over [0..7] (or [0..5] for 3-4 vars).
	maxVal := int64(7)
	if len(natVars) >= 3 {
		maxVal = 5
	}
	if !cgCheckNumericNatProp(natVars, hyps, concl, maxVal) {
		return "", false
	}

	switch cmp.Op {
	case "∣":
		return cgSynthFibDiv(items, hyps, cmp, used)
	case "=":
		return cgSynthFibIdentity(items, natVars, hyps, cmp, used)
	default:
		return "", false
	}
}

func cgSynthFibDiv(items, hyps []cgIntroItem, cmp cgCmpProp, used map[string]bool) (string, bool) {
	// RHS must be `noetherFib B`.
	rCall, ok := cmp.Right.(cgCall)
	if !ok || rCall.Fn != "noetherFib" || len(rCall.Args) != 1 {
		return "", false
	}
	argB := rCall.Args[0]

	// LHS is `noetherFib A` (or a constant `c = noetherFib k`).
	var argA cgExpr
	changeConstFibIdx := int64(-1)
	if lCall, isCall := cmp.Left.(cgCall); isCall && lCall.Fn == "noetherFib" && len(lCall.Args) == 1 {
		argA = lCall.Args[0]
	} else if lit, isLit := cmp.Left.(cgIntLit); isLit && lit.Val.IsInt64() {
		c := lit.Val.Int64()
		if c == 1 {
			var lines []string
			if intro := cgIntroLine(items); intro != "" {
				lines = append(lines, intro)
			}
			lines = append(lines, "exact Nat.one_dvd _")
			return strings.Join(lines, "\n"), true
		}
		for k := int64(3); k <= 15; k++ {
			if evalNoetherFib(k).Cmp(lit.Val) == 0 {
				changeConstFibIdx = k
				argA = cgIntLit{Val: big.NewInt(k)}
				break
			}
		}
		if changeConstFibIdx < 0 {
			return "", false
		}
	} else {
		return "", false
	}

	// Special case: `noetherFib 1` or `noetherFib 2` = 1 divides everything.
	if lit, isLit := argA.(cgIntLit); isLit && lit.Val.IsInt64() && (lit.Val.Int64() == 1 || lit.Val.Int64() == 2) {
		var lines []string
		if intro := cgIntroLine(items); intro != "" {
			lines = append(lines, intro)
		}
		lines = append(lines, "simp [noetherFib]")
		return strings.Join(lines, "\n"), true
	}

	polyA, okA := cgExprToPoly(argA)
	polyB, okB := cgExprToPoly(argB)
	if !okA || !okB {
		return "", false
	}

	// Path 1: Check divisibility hypothesis `h : D ∣ E` where A = D and E divides B.
	for _, h := range hyps {
		hCmp, isCmp := h.HypProp.(cgCmpProp)
		if !isCmp || hCmp.Op != "∣" {
			continue
		}
		polyD, okD := cgExprToPoly(hCmp.Left)
		polyE, okE := cgExprToPoly(hCmp.Right)
		if !okD || !okE {
			continue
		}
		// Check D == A (quotient = 1) and E | B (or A | D and E | B).
		qDA, okDA := cgPolyDivExactNat(polyD, polyA)
		qBE, okBE := cgPolyDivExactNat(polyB, polyE)
		if !okDA || !okBE {
			continue
		}
		qDAStr, ok1 := qDA.renderNat()
		qBEStr, ok2 := qBE.renderNat()
		if !ok1 || !ok2 {
			continue
		}
		var lines []string
		if intro := cgIntroLine(items); intro != "" {
			lines = append(lines, intro)
		}
		if changeConstFibIdx >= 0 {
			lines = append(lines, fmt.Sprintf("change noetherFib %d ∣ %s", changeConstFibIdx, cgRenderExpr(cmp.Right)))
		}
		fibAddName, addLines := cgFibAddLemmaLines(used)
		lines = append(lines, addLines...)
		fibMulName, mulLines := cgFibDvdMulLemmaLines(used, fibAddName)
		lines = append(lines, mulLines...)
		qVar := cgFresh(used, "_cg_q")
		hqVar := cgFresh(used, "_cg_hq")
		hbVar := cgFresh(used, "_cg_hb")
		lines = append(lines,
			fmt.Sprintf("rcases %s with ⟨%s, %s⟩", h.HypName, qVar, hqVar),
			fmt.Sprintf("have %s : %s = (%s) * ((%s) * %s * (%s)) := by", hbVar, cgRenderExpr(argB), cgRenderExpr(argA), qDAStr, qVar, qBEStr),
			fmt.Sprintf("  clear %s %s", fibAddName, fibMulName),
			"  grind",
			fmt.Sprintf("rw [%s]", hbVar),
			fmt.Sprintf("exact %s (%s) ((%s) * %s * (%s))", fibMulName, cgRenderExpr(argA), qDAStr, qVar, qBEStr),
		)
		return strings.Join(lines, "\n"), true
	}

	// Path 2: Direct exact polynomial division B = A * Q over Nat.
	quot, ok := cgPolyDivExactNat(polyB, polyA)
	if !ok {
		return "", false
	}
	quotStr, ok := quot.renderNat()
	if !ok {
		return "", false
	}

	var lines []string
	if intro := cgIntroLine(items); intro != "" {
		lines = append(lines, intro)
	}
	if changeConstFibIdx >= 0 {
		lines = append(lines, fmt.Sprintf("change noetherFib %d ∣ %s", changeConstFibIdx, cgRenderExpr(cmp.Right)))
	}
	fibAddName, addLines := cgFibAddLemmaLines(used)
	lines = append(lines, addLines...)
	fibMulName, mulLines := cgFibDvdMulLemmaLines(used, fibAddName)
	lines = append(lines, mulLines...)

	argAStr := cgRenderExpr(argA)
	argBStr := cgRenderExpr(argB)
	hargName := cgFresh(used, "_cg_harg")
	lines = append(lines,
		fmt.Sprintf("have %s : %s = (%s) * (%s) := by", hargName, argBStr, argAStr, quotStr),
		fmt.Sprintf("  clear %s %s", fibAddName, fibMulName),
		"  grind",
		fmt.Sprintf("rw [%s]", hargName),
		fmt.Sprintf("exact %s (%s) (%s)", fibMulName, argAStr, quotStr),
	)
	return strings.Join(lines, "\n"), true
}

func cgSynthFibIdentity(items []cgIntroItem, natVars []string, hyps []cgIntroItem, cmp cgCmpProp, used map[string]bool) (string, bool) {
	// Extract variable lower bounds from hypotheses (if any).
	varLB := map[string]int64{}
	for _, h := range hyps {
		vn, lb, ok := cgExtractNatLB(h.HypProp)
		if !ok || lb < 0 || lb > 4 {
			return "", false
		}
		if lb > varLB[vn] {
			varLB[vn] = lb
		}
	}

	// Collect all `noetherFib(arg)` multi-affine arguments in LHS and RHS.
	var fibArgs []cgMultiAffine
	valid := true
	var walk func(e cgExpr)
	walk = func(e cgExpr) {
		if !valid {
			return
		}
		switch n := e.(type) {
		case cgIntLit, cgVar:
		case cgBin:
			switch n.Op {
			case "+", "*", "-":
				walk(n.Left)
				walk(n.Right)
			case "^":
				lit, isLit := n.Right.(cgIntLit)
				if !isLit || !lit.Val.IsInt64() || lit.Val.Sign() < 0 || lit.Val.Int64() > 4 {
					valid = false
					return
				}
				walk(n.Left)
			default:
				valid = false
			}
		case cgCall:
			if n.Fn != "noetherFib" || len(n.Args) != 1 {
				valid = false
				return
			}
			ma, ok := cgParseMultiAffine(n.Args[0])
			if !ok {
				valid = false
				return
			}
			for _, c := range ma.Coeffs {
				if c < 0 || c > 3 {
					valid = false
					return
				}
			}
			fibArgs = append(fibArgs, ma)
		default:
			valid = false
		}
	}
	walk(cmp.Left)
	walk(cmp.Right)
	if !valid || len(fibArgs) == 0 {
		return "", false
	}

	// Track per-variable offset ranges (for single-var recurrence shifts) and
	// compound arguments (total coeff weight >= 2) needing `_hfib_add`.
	singleRanges := map[string]*cgRecRange{}
	observeSingle := func(v string, off int64) {
		r := singleRanges[v]
		if r == nil {
			r = &cgRecRange{}
			singleRanges[v] = r
		}
		r.observe(off)
	}

	var compoundArgs []cgMultiAffine
	for _, ma := range fibArgs {
		weight := int64(0)
		for _, c := range ma.Coeffs {
			weight += c
		}
		if weight == 1 {
			for v := range ma.Coeffs {
				observeSingle(v, ma.Const)
			}
		} else if weight >= 2 {
			compoundArgs = append(compoundArgs, ma)
		}
	}

	var lines []string
	if intro := cgIntroLine(items); intro != "" {
		lines = append(lines, intro)
	}

	// If compound args exist, emit `_hfib_add` and instantiate it to decompose each compound arg
	// down into single-variable `noetherFib` terms.
	fibAddName := ""
	if len(compoundArgs) > 0 {
		var addLines []string
		fibAddName, addLines = cgFibAddLemmaLines(used)
		lines = append(lines, addLines...)

		emittedInst := map[string]bool{}
		emitAddInst := func(aExpr, bExpr string) {
			key := aExpr + "|" + bExpr
			if emittedInst[key] {
				return
			}
			emittedInst[key] = true
			hn := cgFresh(used, "_cg_hinst")
			lines = append(lines, fmt.Sprintf("have %s := %s (%s) (%s)", hn, fibAddName, aExpr, bExpr))
		}

		for _, ma := range compoundArgs {
			// Flatten variable occurrences into a deterministic list (e.g. 2*n -> [n, n], m+k -> [m, k]).
			var vs []string
			for v := range ma.Coeffs {
				vs = append(vs, v)
			}
			sort.Strings(vs)
			var flat []string
			for _, v := range vs {
				for c := int64(0); c < ma.Coeffs[v]; c++ {
					flat = append(flat, v)
				}
			}
			if len(flat) != 2 {
				return "", false
			}
			v1, v2 := flat[0], flat[1]
			d := ma.Const
			if d >= 1 {
				// Instantiate `_hfib_add` at `(v1 + (d-1), v2)` AND `(v1, v2 + (d-1))` if d > 1.
				a1 := cgAffineExprOf(v1, 1, d-1)
				b1 := cgAffineExprOf(v2, 1, 0)
				emitAddInst(a1, b1)
				observeSingle(v1, d-1)
				observeSingle(v1, d)
				observeSingle(v2, 0)
				observeSingle(v2, 1)
				if d > 1 {
					a2 := cgAffineExprOf(v1, 1, 0)
					b2 := cgAffineExprOf(v2, 1, d-1)
					emitAddInst(a2, b2)
					observeSingle(v1, 0)
					observeSingle(v1, 1)
					observeSingle(v2, d-1)
					observeSingle(v2, d)
				}
			} else if d == 0 {
				// Need `v1 >= 1` or `v2 >= 1` so `v1 + v2 = (v1 - 1) + v2 + 1`.
				if varLB[v1] >= 1 {
					emitAddInst(fmt.Sprintf("%s - 1", v1), v2)
					observeSingle(v1, -1)
					observeSingle(v1, 0)
					observeSingle(v2, 0)
					observeSingle(v2, 1)
				} else if varLB[v2] >= 1 {
					emitAddInst(v1, fmt.Sprintf("%s - 1", v2))
					observeSingle(v1, 0)
					observeSingle(v1, 1)
					observeSingle(v2, -1)
					observeSingle(v2, 0)
				} else {
					// Handle `noetherFib (2 * n)` or `noetherFib (m + k)` unconditionally by splitting `v1 = 0` vs `v1 = v1' + 1`?
					// Only safe if we case-split on v1; decline complex unguarded d=0 unless v1=v2.
					return "", false
				}
			} else {
				return "", false
			}
		}
		lines = append(lines, fmt.Sprintf("clear %s", fibAddName))
	}

	// Emit single-variable Fibonacci recurrences for each variable appearing.
	var svs []string
	for v := range singleRanges {
		svs = append(svs, v)
	}
	sort.Strings(svs)
	for _, v := range svs {
		r := singleRanges[v]
		if !r.hasAny || r.maxOff-r.minOff > 10 {
			return "", false
		}
		minStart := r.minOff
		if minStart < 0 {
			if varLB[v] < -minStart {
				return "", false
			}
		}
		for d := minStart + 2; d <= r.maxOff; d++ {
			hn := cgFresh(used, "_cg_hfib")
			hi := cgFresh(used, "_cg_hfidx")
			renderShift := func(off int64) string {
				if off < 0 {
					return fmt.Sprintf("%s - %d", v, -off)
				}
				return cgAffineExprOf(v, 1, off)
			}
			cur := renderShift(d)
			p1 := renderShift(d - 1)
			p2 := renderShift(d - 2)
			lines = append(lines,
				fmt.Sprintf("have %s : noetherFib (%s) = noetherFib (%s) + noetherFib (%s) := by", hn, cur, p1, p2),
				fmt.Sprintf("  have %s : (%s) = (%s) + 2 := by omega", hi, cur, p2),
				fmt.Sprintf("  rw [%s]; rfl", hi),
			)
		}
	}

	lines = append(lines, "grind")
	return strings.Join(lines, "\n"), true
}

// ============================================================================
// Engine 3: Binomial / Pascal / Vandermonde Convolution Synthesizer
// ============================================================================

func cgChooseGtZeroLines(used map[string]bool) (string, []string) {
	name := cgFresh(used, "_cg_hchoose_gt")
	a := cgFresh(used, "_cg_ca")
	b := cgFresh(used, "_cg_cb")
	ap := cgFresh(used, "_cg_cap")
	bp := cgFresh(used, "_cg_cbp")
	ih := cgFresh(used, "_cg_cih")
	lines := []string{
		fmt.Sprintf("have %s : ∀ %s %s : Nat, %s < %s → noetherChoose %s %s = 0 := by", name, a, b, a, b, a, b),
		fmt.Sprintf("  intro %s", a),
		fmt.Sprintf("  induction %s with", a),
		fmt.Sprintf("  | zero => intro %s _hb; cases %s with | zero => omega | succ _ => rfl", b, b),
		fmt.Sprintf("  | succ %s %s =>", ap, ih),
		fmt.Sprintf("    intro %s _hb", b),
		fmt.Sprintf("    cases %s with", b),
		"    | zero => omega",
		fmt.Sprintf("    | succ %s =>", bp),
		"      simp only [noetherChoose]",
		fmt.Sprintf("      rw [%s %s (by omega), %s (%s + 1) (by omega)]", ih, bp, ih, bp),
	}
	return name, lines
}

func cgChooseSelfLines(used map[string]bool, gtName string) (string, []string) {
	name := cgFresh(used, "_cg_hchoose_self")
	a := cgFresh(used, "_cg_csa")
	ap := cgFresh(used, "_cg_csap")
	ih := cgFresh(used, "_cg_csih")
	lines := []string{
		fmt.Sprintf("have %s : ∀ %s : Nat, noetherChoose %s %s = 1 := by", name, a, a, a),
		fmt.Sprintf("  intro %s", a),
		fmt.Sprintf("  induction %s with", a),
		"  | zero => rfl",
		fmt.Sprintf("  | succ %s %s => simp only [noetherChoose, %s, %s %s (%s + 1) (by omega)]", ap, ih, ih, gtName, ap, ap),
	}
	return name, lines
}

func cgChooseSymLines(used map[string]bool, gtName, selfName string) (string, []string) {
	name := cgFresh(used, "_cg_hchoose_sym")
	a := cgFresh(used, "_cg_sya")
	b := cgFresh(used, "_cg_syb")
	ap := cgFresh(used, "_cg_syap")
	bp := cgFresh(used, "_cg_sybp")
	ih := cgFresh(used, "_cg_syih")
	lines := []string{
		fmt.Sprintf("have %s : ∀ %s %s : Nat, %s ≤ %s → noetherChoose %s (%s - %s) = noetherChoose %s %s := by", name, a, b, b, a, a, a, b, a, b),
		fmt.Sprintf("  intro %s", a),
		fmt.Sprintf("  induction %s with", a),
		"  | zero =>",
		fmt.Sprintf("    intro %s _hb", b),
		fmt.Sprintf("    have _h0 : %s = 0 := by omega", b),
		"    rw [_h0]",
		fmt.Sprintf("  | succ %s %s =>", ap, ih),
		fmt.Sprintf("    intro %s _hb", b),
		fmt.Sprintf("    cases %s with", b),
		fmt.Sprintf("    | zero => simp [noetherChoose, %s]", selfName),
		fmt.Sprintf("    | succ %s =>", bp),
		fmt.Sprintf("      by_cases _htop : %s = %s", bp, ap),
		fmt.Sprintf("      · subst _htop; simp [noetherChoose, %s, %s]", selfName, gtName),
		fmt.Sprintf("      · have _hsub : %s + 1 - (%s + 1) = (%s - (%s + 1)) + 1 := by omega", ap, bp, ap, bp),
		"        rw [_hsub]",
		fmt.Sprintf("        have _hp1 : noetherChoose (%s + 1) (%s - (%s + 1) + 1) = noetherChoose %s (%s - (%s + 1)) + noetherChoose %s (%s - (%s + 1) + 1) := rfl", ap, ap, bp, ap, ap, bp, ap, ap, bp),
		fmt.Sprintf("        have _hp2 : noetherChoose (%s + 1) (%s + 1) = noetherChoose %s %s + noetherChoose %s (%s + 1) := rfl", ap, bp, ap, bp, ap, bp),
		fmt.Sprintf("        have _hsub2 : %s - (%s + 1) + 1 = %s - %s := by omega", ap, bp, ap, bp),
		fmt.Sprintf("        rw [_hp1, _hp2, _hsub2, %s (%s + 1) (by omega), %s %s (by omega)]", ih, bp, ih, bp),
		"        omega",
	}
	return name, lines
}

func cgSumHelpersLines(used map[string]bool) (shiftName, addName, zeroName, congrName string, lines []string) {
	shiftName = cgFresh(used, "_cg_hsum_shift")
	addName = cgFresh(used, "_cg_hsum_add")
	zeroName = cgFresh(used, "_cg_hsum_zero")
	congrName = cgFresh(used, "_cg_hsum_congr")
	lines = []string{
		fmt.Sprintf("have %s : ∀ (_f : Nat → Nat) (_q : Nat), noetherSum _f (_q + 1) = _f 0 + noetherSum (fun _j => _f (_j + 1)) _q := by", shiftName),
		"  intro _f _q",
		"  induction _q with",
		"  | zero => simp [noetherSum]",
		"  | succ _s _ihs =>",
		"    have _h1 : noetherSum _f (_s + 1 + 1) = noetherSum _f (_s + 1) + _f (_s + 1) := rfl",
		"    have _h2 : noetherSum (fun _j => _f (_j + 1)) (_s + 1) = noetherSum (fun _j => _f (_j + 1)) _s + _f (_s + 1) := rfl",
		"    rw [_h1, _h2, _ihs]; omega",
		fmt.Sprintf("have %s : ∀ (_f _g : Nat → Nat) (_q : Nat), noetherSum (fun _j => _f _j + _g _j) _q = noetherSum _f _q + noetherSum _g _q := by", addName),
		"  intro _f _g _q",
		"  induction _q with",
		"  | zero => rfl",
		"  | succ _s _ihs => simp only [noetherSum, _ihs]; omega",
		fmt.Sprintf("have %s : ∀ (_f : Nat → Nat) (_q : Nat), (∀ _j : Nat, _f _j = 0) → noetherSum _f _q = 0 := by", zeroName),
		"  intro _f _q _hf",
		"  induction _q with",
		"  | zero => rfl",
		"  | succ _s _ihs => simp only [noetherSum, _ihs, _hf _s]",
		fmt.Sprintf("have %s : ∀ (_f _g : Nat → Nat) (_q : Nat), (∀ _j : Nat, _j < _q → _f _j = _g _j) → noetherSum _f _q = noetherSum _g _q := by", congrName),
		"  intro _f _g _q _hfg",
		"  induction _q with",
		"  | zero => rfl",
		"  | succ _s _ihs => simp only [noetherSum, _ihs (fun _j _hj => _hfg _j (by omega)), _hfg _s (by omega)]",
	}
	return
}

func cgVandermondeLemmaLines(used map[string]bool, shiftName, addName, zeroName, congrName string) (string, []string) {
	name := cgFresh(used, "_cg_hvand")
	a := cgFresh(used, "_cg_va")
	b := cgFresh(used, "_cg_vb")
	c := cgFresh(used, "_cg_vc")
	ap := cgFresh(used, "_cg_vap")
	cp := cgFresh(used, "_cg_vcp")
	ih := cgFresh(used, "_cg_vih")
	lines := []string{
		fmt.Sprintf("have %s : ∀ %s %s %s : Nat, noetherSum (fun _j => noetherChoose %s _j * noetherChoose %s (%s - _j)) (%s + 1) = noetherChoose (%s + %s) %s := by", name, a, b, c, a, b, c, c, a, b, c),
		fmt.Sprintf("  intro %s %s %s", a, b, c),
		fmt.Sprintf("  induction %s generalizing %s with", a, c),
		"  | zero =>",
		fmt.Sprintf("    rw [%s]", shiftName),
		fmt.Sprintf("    have _h0 : noetherChoose 0 0 * noetherChoose %s (%s - 0) = noetherChoose %s %s := by simp [noetherChoose]", b, c, b, c),
		fmt.Sprintf("    have _hz : noetherSum (fun _j => noetherChoose 0 (_j + 1) * noetherChoose %s (%s - (_j + 1))) %s = 0 := %s _ %s (fun _j => by simp [noetherChoose])", b, c, c, zeroName, c),
		"    rw [_h0, _hz]; simp",
		fmt.Sprintf("  | succ %s %s =>", ap, ih),
		fmt.Sprintf("    cases %s with", c),
		"    | zero => simp [noetherSum, noetherChoose]",
		fmt.Sprintf("    | succ %s =>", cp),
		fmt.Sprintf("      rw [%s]", shiftName),
		fmt.Sprintf("      have _h0 : noetherChoose (%s + 1) 0 * noetherChoose %s (%s + 1 - 0) = noetherChoose %s 0 * noetherChoose %s (%s + 1 - 0) := by simp [noetherChoose]", ap, b, cp, ap, b, cp),
		fmt.Sprintf("      have _hstep : noetherSum (fun _j => noetherChoose (%s + 1) (_j + 1) * noetherChoose %s (%s + 1 - (_j + 1))) (%s + 1) =", ap, b, cp, cp),
		fmt.Sprintf("          noetherSum (fun _j => noetherChoose %s _j * noetherChoose %s (%s - _j)) (%s + 1) +", ap, b, cp, cp),
		fmt.Sprintf("          noetherSum (fun _j => noetherChoose %s (_j + 1) * noetherChoose %s (%s + 1 - (_j + 1))) (%s + 1) := by", ap, b, cp, cp),
		fmt.Sprintf("        rw [← %s]", addName),
		fmt.Sprintf("        apply %s", congrName),
		"        intro _j _",
		fmt.Sprintf("        have _hp : noetherChoose (%s + 1) (_j + 1) = noetherChoose %s _j + noetherChoose %s (_j + 1) := rfl", ap, ap, ap),
		fmt.Sprintf("        have _hs : %s + 1 - (_j + 1) = %s - _j := by omega", cp, cp),
		"        rw [_hp, Nat.add_mul, _hs]",
		"      rw [_h0, _hstep]",
		fmt.Sprintf("      have _hshift2 : noetherChoose %s 0 * noetherChoose %s (%s + 1 - 0) +", ap, b, cp),
		fmt.Sprintf("          noetherSum (fun _j => noetherChoose %s (_j + 1) * noetherChoose %s (%s + 1 - (_j + 1))) (%s + 1) =", ap, b, cp, cp),
		fmt.Sprintf("          noetherSum (fun _k => noetherChoose %s _k * noetherChoose %s (%s + 1 - _k)) (%s + 1 + 1) :=", ap, b, cp, cp),
		fmt.Sprintf("        (%s (fun _k => noetherChoose %s _k * noetherChoose %s (%s + 1 - _k)) (%s + 1)).symm", shiftName, ap, b, cp, cp),
		fmt.Sprintf("      have _hrhs : noetherChoose (%s + 1 + %s) (%s + 1) = noetherChoose (%s + %s) %s + noetherChoose (%s + %s) (%s + 1) := by", ap, b, cp, ap, b, cp, ap, b, cp),
		fmt.Sprintf("        have _ha : %s + 1 + %s = (%s + %s) + 1 := by omega", ap, b, ap, b),
		"        rw [_ha]; rfl",
		fmt.Sprintf("      have _hih1 := %s %s", ih, cp),
		fmt.Sprintf("      have _hih2 := %s (%s + 1)", ih, cp),
		"      rw [_hrhs]; omega",
	}
	return name, lines
}

func cgRowSumLemmaLines(used map[string]bool, gtName, shiftName, addName string) (string, []string) {
	name := cgFresh(used, "_cg_hrow")
	m := cgFresh(used, "_cg_rm")
	mp := cgFresh(used, "_cg_rmp")
	ih := cgFresh(used, "_cg_rih")
	lines := []string{
		fmt.Sprintf("have %s : ∀ %s : Nat, noetherSum (fun _k => noetherChoose %s _k) (%s + 1) = 2 ^ %s := by", name, m, m, m, m),
		fmt.Sprintf("  intro %s", m),
		fmt.Sprintf("  induction %s with", m),
		"  | zero => decide",
		fmt.Sprintf("  | succ %s %s =>", mp, ih),
		fmt.Sprintf("    rw [%s]", shiftName),
		fmt.Sprintf("    have _h0 : noetherChoose (%s + 1) 0 = noetherChoose %s 0 := by simp [noetherChoose]", mp, mp),
		fmt.Sprintf("    have _hbody : noetherSum (fun _j => noetherChoose (%s + 1) (_j + 1)) (%s + 1) = noetherSum (fun _j => noetherChoose %s _j) (%s + 1) + noetherSum (fun _j => noetherChoose %s (_j + 1)) (%s + 1) := by", mp, mp, mp, mp, mp, mp),
		fmt.Sprintf("      rw [← %s]; rfl", addName),
		fmt.Sprintf("    have _htail : noetherChoose %s 0 + noetherSum (fun _j => noetherChoose %s (_j + 1)) (%s + 1) = noetherSum (fun _k => noetherChoose %s _k) (%s + 2) := (%s (fun _k => noetherChoose %s _k) (%s + 1)).symm", mp, mp, mp, mp, mp, shiftName, mp, mp),
		fmt.Sprintf("    have _hlast : noetherSum (fun _k => noetherChoose %s _k) (%s + 2) = noetherSum (fun _k => noetherChoose %s _k) (%s + 1) + noetherChoose %s (%s + 1) := rfl", mp, mp, mp, mp, mp, mp),
		fmt.Sprintf("    have _hz : noetherChoose %s (%s + 1) = 0 := %s %s (%s + 1) (by omega)", mp, mp, gtName, mp, mp),
		fmt.Sprintf("    have _hpow : 2 ^ (%s + 1) = 2 ^ %s * 2 := Nat.pow_succ 2 %s", mp, mp, mp),
		"    rw [_h0, _hbody, _hpow]; omega",
	}
	return name, lines
}

func cgSynthBinomial(parsed cgParsedStmt) (string, bool) {
	used := cgCloneUsed(parsed.Used)
	items, concl := cgFlattenIntros(parsed.Root, used)
	cmp, ok := concl.(cgCmpProp)
	if !ok || cmp.Op != "=" {
		return "", false
	}
	var natVars []string
	var hyps []cgIntroItem
	for _, it := range items {
		if it.IsBinder {
			if it.Binder.Type != cgTypeNat {
				return "", false
			}
			natVars = append(natVars, it.Binder.Name)
		} else {
			hyps = append(hyps, it)
		}
	}
	if len(natVars) == 0 || len(natVars) > 4 {
		return "", false
	}
	if cgExprHasOp(cmp.Left, "/") || cgExprHasOp(cmp.Right, "/") ||
		cgExprHasOp(cmp.Left, "%") || cgExprHasOp(cmp.Right, "%") {
		return "", false
	}

	// Soundness check FIRST in Go across small inputs.
	maxVal := int64(8)
	if len(natVars) == 2 {
		maxVal = 7
	} else if len(natVars) >= 3 {
		maxVal = 6
	}
	if !cgCheckNumericNatProp(natVars, hyps, concl, maxVal) {
		return "", false
	}

	// Try both orientations of `LHS = RHS`.
	for _, flipped := range []bool{false, true} {
		lhs, rhs := cmp.Left, cmp.Right
		if flipped {
			lhs, rhs = rhs, lhs
		}
		if len(hyps) == 0 {
			// Sub-engine 3A: Vandermonde convolution (including commuted & C(n,k)^2).
			if proof, ok := cgSynthVandermonde(items, lhs, rhs, flipped, cgCloneUsed(used)); ok {
				return proof, true
			}
			// Sub-engine 3B: Binomial row-sum (`2 ^ M`, shifted, extended limit, or scaled).
			if proof, ok := cgSynthBinomialRowSum(items, lhs, rhs, flipped, cgCloneUsed(used)); ok {
				return proof, true
			}
			// Sub-engine 3C: Hockey-Stick / column / diagonal Pascal sums.
			if proof, ok := cgSynthHockeyStick(items, natVars, lhs, rhs, flipped, cgCloneUsed(used)); ok {
				return proof, true
			}
		}
	}

	// Sub-engine 3D: Direct non-sum binomial identities (Pascal, iterated Pascal, symmetry, edge cases).
	if !cgExprHasCall(cmp.Left, "noetherSum") && !cgExprHasCall(cmp.Right, "noetherSum") {
		if proof, ok := cgSynthDirectBinomial(items, natVars, hyps, cmp, cgCloneUsed(used)); ok {
			return proof, true
		}
	}

	return "", false
}

func cgSynthVandermonde(items []cgIntroItem, lhs, rhs cgExpr, flipped bool, used map[string]bool) (string, bool) {
	sumCall, ok := lhs.(cgCall)
	if !ok || sumCall.Fn != "noetherSum" || len(sumCall.Args) != 2 {
		return "", false
	}
	lam, ok := sumCall.Args[0].(cgLam)
	if !ok || lam.Param == "_" {
		return "", false
	}
	rhsCall, ok := rhs.(cgCall)
	if !ok || rhsCall.Fn != "noetherChoose" || len(rhsCall.Args) != 2 {
		return "", false
	}

	kVar := lam.Param
	// Extract the two binomial factors from `C1 * C2` or `C1 ^ 2`.
	var c1, c2 cgCall
	isPow2 := false
	switch body := lam.Body.(type) {
	case cgBin:
		if body.Op == "*" {
			a1, ok1 := body.Left.(cgCall)
			a2, ok2 := body.Right.(cgCall)
			if !ok1 || !ok2 || a1.Fn != "noetherChoose" || a2.Fn != "noetherChoose" || len(a1.Args) != 2 || len(a2.Args) != 2 {
				return "", false
			}
			c1, c2 = a1, a2
		} else if body.Op == "^" {
			a1, ok1 := body.Left.(cgCall)
			lit, ok2 := body.Right.(cgIntLit)
			if !ok1 || !ok2 || a1.Fn != "noetherChoose" || len(a1.Args) != 2 || !lit.Val.IsInt64() || lit.Val.Int64() != 2 {
				return "", false
			}
			c1, c2 = a1, a1
			isPow2 = true
		} else {
			return "", false
		}
	default:
		return "", false
	}

	// Check upper limit is `R + 1` where `R` is affine without `k`.
	limAff, ok := cgParseMultiAffine(sumCall.Args[1])
	if !ok || limAff.Coeffs[kVar] != 0 {
		return "", false
	}
	rhsTopAff, ok := cgParseMultiAffine(rhsCall.Args[0])
	if !ok {
		return "", false
	}
	rhsBotAff, ok := cgParseMultiAffine(rhsCall.Args[1])
	if !ok {
		return "", false
	}
	if !limAff.equal(rhsBotAff.addConst(1)) {
		return "", false
	}

	// Parse both choose calls' top and bottom arguments.
	m1, ok1 := cgParseMultiAffine(c1.Args[0])
	k1, ok2 := cgParseMultiAffine(c1.Args[1])
	m2, ok3 := cgParseMultiAffine(c2.Args[0])
	k2, ok4 := cgParseMultiAffine(c2.Args[1])
	if !ok1 || !ok2 || !ok3 || !ok4 {
		return "", false
	}
	if m1.Coeffs[kVar] != 0 || m2.Coeffs[kVar] != 0 {
		return "", false
	}
	if !rhsTopAff.equal(m1.add(m2)) {
		return "", false
	}

	// Determine Vandermonde mode:
	// Mode 0: k1 == k, k2 == R - k (standard)
	// Mode 1: k1 == R - k, k2 == k (commuted product)
	// Mode 2: k1 == k, k2 == k, m1 == m2 == R (sum of binomial squares `∑ C(n,k)^2 = C(2n,n)`)
	kOnly := cgMultiAffine{Const: 0, Coeffs: map[string]int64{kVar: 1}}
	rMinusK := cgMultiAffine{Const: rhsBotAff.Const, Coeffs: map[string]int64{}}
	for v, c := range rhsBotAff.Coeffs {
		rMinusK.Coeffs[v] = c
	}
	rMinusK.Coeffs[kVar] -= 1

	mode := -1
	var M, N, R cgExpr
	if k1.equal(kOnly) && k2.equal(rMinusK) {
		mode = 0
		M, N, R = c1.Args[0], c2.Args[0], rhsCall.Args[1]
	} else if k1.equal(rMinusK) && k2.equal(kOnly) {
		mode = 1
		M, N, R = c2.Args[0], c1.Args[0], rhsCall.Args[1]
	} else if k1.equal(kOnly) && k2.equal(kOnly) && m1.equal(rhsBotAff) && m2.equal(rhsBotAff) {
		mode = 2
		M, N, R = rhsCall.Args[1], rhsCall.Args[1], rhsCall.Args[1]
	} else {
		return "", false
	}

	var lines []string
	if intro := cgIntroLine(items); intro != "" {
		lines = append(lines, intro)
	}
	if flipped {
		lines = append(lines, "symm")
	}

	symName := ""
	if mode == 2 {
		gtName, gtLines := cgChooseGtZeroLines(used)
		lines = append(lines, gtLines...)
		selfName, selfLines := cgChooseSelfLines(used, gtName)
		lines = append(lines, selfLines...)
		var symLines []string
		symName, symLines = cgChooseSymLines(used, gtName, selfName)
		lines = append(lines, symLines...)
	}

	shiftName, addName, zeroName, congrName, sumLines := cgSumHelpersLines(used)
	lines = append(lines, sumLines...)
	vandName, vandLines := cgVandermondeLemmaLines(used, shiftName, addName, zeroName, congrName)
	lines = append(lines, vandLines...)

	mStr, nStr, rStr := cgRenderExpr(M), cgRenderExpr(N), cgRenderExpr(R)
	// Align upper limit, RHS top, and integrand to canonical `_cg_hvand M N R`.
	limStr := cgRenderExpr(sumCall.Args[1])
	rhsTopStr := cgRenderExpr(rhsCall.Args[0])

	hSumEq := cgFresh(used, "_cg_hsum_eq")
	hLimEq := cgFresh(used, "_cg_hlim_eq")
	hTopEq := cgFresh(used, "_cg_htop_eq")

	lines = append(lines,
		fmt.Sprintf("have %s : (%s) = (%s) + 1 := by omega", hLimEq, limStr, rStr),
		fmt.Sprintf("have %s : (%s) = (%s) + (%s) := by omega", hTopEq, rhsTopStr, mStr, nStr),
		fmt.Sprintf("rw [%s, %s]", hLimEq, hTopEq),
	)

	switch mode {
	case 0:
		lines = append(lines,
			fmt.Sprintf("have %s : noetherSum (%s) ((%s) + 1) = noetherSum (fun _j => noetherChoose (%s) _j * noetherChoose (%s) ((%s) - _j)) ((%s) + 1) := %s _ _ ((%s) + 1) (fun _j _ => congr (congrArg (· * ·) (congr (congrArg noetherChoose (by omega)) (by omega))) (congr (congrArg noetherChoose (by omega)) (by omega)))",
				hSumEq, cgRenderExpr(lam), rStr, mStr, nStr, rStr, rStr, congrName, rStr),
			fmt.Sprintf("rw [%s]", hSumEq),
		)
	case 1:
		lines = append(lines,
			fmt.Sprintf("have %s : noetherSum (%s) ((%s) + 1) = noetherSum (fun _j => noetherChoose (%s) _j * noetherChoose (%s) ((%s) - _j)) ((%s) + 1) := %s _ _ ((%s) + 1) (fun _j _ => (Nat.mul_comm _ _).trans (congr (congrArg (· * ·) (congr (congrArg noetherChoose (by omega)) (by omega))) (congr (congrArg noetherChoose (by omega)) (by omega))))",
				hSumEq, cgRenderExpr(lam), rStr, mStr, nStr, rStr, rStr, congrName, rStr),
			fmt.Sprintf("rw [%s]", hSumEq),
		)
	case 2:
		if isPow2 {
			lines = append(lines,
				fmt.Sprintf("have %s : noetherSum (%s) ((%s) + 1) = noetherSum (fun _j => noetherChoose (%s) _j * noetherChoose (%s) ((%s) - _j)) ((%s) + 1) := %s _ _ ((%s) + 1) (fun _j _hj => (Nat.pow_two _).trans (congr (congrArg (· * ·) (congr (congrArg noetherChoose (by omega)) rfl)) ((congr (congrArg noetherChoose (by omega)) rfl).trans (%s (%s) _j (by omega)).symm)))",
					hSumEq, cgRenderExpr(lam), rStr, mStr, nStr, rStr, rStr, congrName, rStr, symName, rStr),
				fmt.Sprintf("rw [%s]", hSumEq),
			)
		} else {
			lines = append(lines,
				fmt.Sprintf("have %s : noetherSum (%s) ((%s) + 1) = noetherSum (fun _j => noetherChoose (%s) _j * noetherChoose (%s) ((%s) - _j)) ((%s) + 1) := %s _ _ ((%s) + 1) (fun _j _hj => congr (congrArg (· * ·) (congr (congrArg noetherChoose (by omega)) rfl)) ((congr (congrArg noetherChoose (by omega)) rfl).trans (%s (%s) _j (by omega)).symm))",
					hSumEq, cgRenderExpr(lam), rStr, mStr, nStr, rStr, rStr, congrName, rStr, symName, rStr),
				fmt.Sprintf("rw [%s]", hSumEq),
			)
		}
	}
	lines = append(lines, fmt.Sprintf("exact %s (%s) (%s) (%s)", vandName, mStr, nStr, rStr))
	return strings.Join(lines, "\n"), true
}

func cgSynthBinomialRowSum(items []cgIntroItem, lhs, rhs cgExpr, flipped bool, used map[string]bool) (string, bool) {
	// Recognize `[c *] noetherSum (fun k => [c' *] noetherChoose M k) (M + 1 + extra) = [c * c' *] 2 ^ M`
	scaleL := int64(1)
	coreL := lhs
	if b, ok := lhs.(cgBin); ok && b.Op == "*" {
		if lit, ok1 := b.Left.(cgIntLit); ok1 && lit.Val.IsInt64() && lit.Val.Sign() > 0 {
			scaleL = lit.Val.Int64()
			coreL = b.Right
		} else if lit, ok2 := b.Right.(cgIntLit); ok2 && lit.Val.IsInt64() && lit.Val.Sign() > 0 {
			scaleL = lit.Val.Int64()
			coreL = b.Left
		}
	}
	sumCall, ok := coreL.(cgCall)
	if !ok || sumCall.Fn != "noetherSum" || len(sumCall.Args) != 2 {
		return "", false
	}
	lam, ok := sumCall.Args[0].(cgLam)
	if !ok || lam.Param == "_" {
		return "", false
	}
	kVar := lam.Param
	scaleIn := int64(1)
	bodyCore := lam.Body
	if b, ok := lam.Body.(cgBin); ok && b.Op == "*" {
		if lit, ok1 := b.Left.(cgIntLit); ok1 && lit.Val.IsInt64() && lit.Val.Sign() > 0 {
			scaleIn = lit.Val.Int64()
			bodyCore = b.Right
		} else if lit, ok2 := b.Right.(cgIntLit); ok2 && lit.Val.IsInt64() && lit.Val.Sign() > 0 {
			scaleIn = lit.Val.Int64()
			bodyCore = b.Left
		}
	}
	cCall, ok := bodyCore.(cgCall)
	if !ok || cCall.Fn != "noetherChoose" || len(cCall.Args) != 2 {
		return "", false
	}
	if v, ok := cCall.Args[1].(cgVar); !ok || v.Name != kVar {
		return "", false
	}
	mExpr := cCall.Args[0]
	if cgFreeVarInExpr(mExpr, kVar) {
		return "", false
	}
	mAff, ok := cgParseMultiAffine(mExpr)
	if !ok {
		return "", false
	}
	limAff, ok := cgParseMultiAffine(sumCall.Args[1])
	if !ok {
		return "", false
	}
	// Check lim = M + 1 + extra with extra in [0..4].
	extra := int64(-1)
	for e := int64(0); e <= 4; e++ {
		if limAff.equal(mAff.addConst(1 + e)) {
			extra = e
			break
		}
	}
	if extra < 0 {
		return "", false
	}

	// Parse RHS as `[scaleR *] 2 ^ expR` where `expR = M + shift`.
	scaleR := int64(1)
	coreR := rhs
	if b, ok := rhs.(cgBin); ok && b.Op == "*" {
		if lit, ok1 := b.Left.(cgIntLit); ok1 && lit.Val.IsInt64() && lit.Val.Sign() > 0 {
			scaleR = lit.Val.Int64()
			coreR = b.Right
		} else if lit, ok2 := b.Right.(cgIntLit); ok2 && lit.Val.IsInt64() && lit.Val.Sign() > 0 {
			scaleR = lit.Val.Int64()
			coreR = b.Left
		}
	}
	powBin, ok := coreR.(cgBin)
	if !ok || powBin.Op != "^" {
		return "", false
	}
	baseLit, ok := powBin.Left.(cgIntLit)
	if !ok || !baseLit.Val.IsInt64() || baseLit.Val.Int64() != 2 {
		return "", false
	}
	expAff, ok := cgParseMultiAffine(powBin.Right)
	if !ok {
		return "", false
	}
	// Verify scaleL * scaleIn == scaleR * 2^shift.
	shift := int64(-1)
	for s := int64(0); s <= 4; s++ {
		if expAff.equal(mAff.addConst(s)) {
			shift = s
			break
		}
	}
	if shift < 0 || scaleL*scaleIn != scaleR*(int64(1)<<uint(shift)) {
		return "", false
	}

	var lines []string
	if intro := cgIntroLine(items); intro != "" {
		lines = append(lines, intro)
	}
	if flipped {
		lines = append(lines, "symm")
	}

	gtName, gtLines := cgChooseGtZeroLines(used)
	lines = append(lines, gtLines...)
	shiftName, addName, _, congrName, sumLines := cgSumHelpersLines(used)
	lines = append(lines, sumLines...)
	rowName, rowLines := cgRowSumLemmaLines(used, gtName, shiftName, addName)
	lines = append(lines, rowLines...)

	mStr := cgRenderExpr(mExpr)
	limStr := cgRenderExpr(sumCall.Args[1])
	hLim := cgFresh(used, "_cg_hlim")
	lines = append(lines,
		fmt.Sprintf("have %s : (%s) = (%s) + %d := by omega", hLim, limStr, mStr, 1+extra),
		fmt.Sprintf("rw [%s]", hLim),
	)

	if scaleIn != 1 {
		hScale := cgFresh(used, "_cg_hscale")
		lines = append(lines,
			fmt.Sprintf("have %s : ∀ (_c : Nat) (_f : Nat → Nat) (_q : Nat), noetherSum (fun _k => _c * _f _k) _q = _c * noetherSum _f _q := by", hScale),
			"  intro _c _f _q; induction _q with | zero => simp [noetherSum] | succ _s _ih => simp only [noetherSum, _ih, Nat.mul_add]",
		)
		hNorm := cgFresh(used, "_cg_hnorm")
		lines = append(lines,
			fmt.Sprintf("have %s : noetherSum (%s) ((%s) + %d) = %d * noetherSum (fun _k => noetherChoose (%s) _k) ((%s) + %d) := (%s _ (fun _k => %d * noetherChoose (%s) _k) ((%s) + %d) (fun _k _ => by omega)).trans (%s %d (fun _k => noetherChoose (%s) _k) ((%s) + %d))",
				hNorm, cgRenderExpr(lam), mStr, 1+extra, scaleIn, mStr, mStr, 1+extra, congrName, scaleIn, mStr, mStr, 1+extra, hScale, scaleIn, mStr, mStr, 1+extra),
			fmt.Sprintf("rw [%s]", hNorm),
		)
	}

	// Peel `extra` zero terms above `M + 1`.
	for e := extra; e >= 1; e-- {
		hPeel := cgFresh(used, "_cg_hpeel")
		lines = append(lines,
			fmt.Sprintf("have %s : noetherSum (fun _k => noetherChoose (%s) _k) ((%s) + %d) = noetherSum (fun _k => noetherChoose (%s) _k) ((%s) + %d) + noetherChoose (%s) ((%s) + %d) := rfl",
				hPeel, mStr, mStr, 1+e, mStr, mStr, e, mStr, mStr, e),
			fmt.Sprintf("rw [%s, %s (%s) ((%s) + %d) (by omega), Nat.add_zero]", hPeel, gtName, mStr, mStr, e),
		)
	}

	hRowInst := cgFresh(used, "_cg_hrow_i")
	lines = append(lines, fmt.Sprintf("have %s := %s (%s)", hRowInst, rowName, mStr))
	if shift > 0 {
		hExp := cgFresh(used, "_cg_hexp")
		lines = append(lines,
			fmt.Sprintf("have %s : (%s) = (%s) + %d := by omega", hExp, cgRenderExpr(powBin.Right), mStr, shift),
			fmt.Sprintf("rw [%s]", hExp),
		)
		for s := int64(0); s < shift; s++ {
			lines = append(lines, "rw [Nat.pow_succ]")
		}
	} else {
		hExp := cgFresh(used, "_cg_hexp")
		lines = append(lines,
			fmt.Sprintf("have %s : (%s) = (%s) := by omega", hExp, cgRenderExpr(powBin.Right), mStr),
			fmt.Sprintf("rw [%s]", hExp),
		)
	}
	lines = append(lines, "omega")
	return strings.Join(lines, "\n"), true
}

func cgSynthHockeyStick(items []cgIntroItem, natVars []string, lhs, rhs cgExpr, flipped bool, used map[string]bool) (string, bool) {
	sumCall, ok := lhs.(cgCall)
	if !ok || sumCall.Fn != "noetherSum" || len(sumCall.Args) != 2 {
		return "", false
	}
	lam, ok := sumCall.Args[0].(cgLam)
	if !ok || lam.Param == "_" {
		return "", false
	}
	cIn, ok := lam.Body.(cgCall)
	if !ok || cIn.Fn != "noetherChoose" || len(cIn.Args) != 2 {
		return "", false
	}
	cOut, ok := rhs.(cgCall)
	if !ok || cOut.Fn != "noetherChoose" || len(cOut.Args) != 2 {
		return "", false
	}

	kVar := lam.Param
	aIn, ok1 := cgParseMultiAffine(cIn.Args[0])
	bIn, ok2 := cgParseMultiAffine(cIn.Args[1])
	limAff, ok3 := cgParseMultiAffine(sumCall.Args[1])
	aOut, ok4 := cgParseMultiAffine(cOut.Args[0])
	bOut, ok5 := cgParseMultiAffine(cOut.Args[1])
	if !ok1 || !ok2 || !ok3 || !ok4 || !ok5 {
		return "", false
	}
	if aIn.Coeffs[kVar] != 1 {
		return "", false
	}

	// Pick the induction variable `n` from limAff (must have coeff 1 in limAff and NOT appear in integrand).
	indVar := ""
	for _, v := range natVars {
		if limAff.Coeffs[v] == 1 && !cgFreeVarInExpr(lam, v) {
			indVar = v
			break
		}
	}
	if indVar == "" || len(limAff.Coeffs) != 1 || limAff.Const < 0 || limAff.Const > 2 {
		return "", false
	}

	// Check Column Hockey-Stick (`bIn` independent of k, `bOut == bIn + 1`, `aOut == aIn(k := lim)`)
	// OR Diagonal Hockey-Stick (`bIn == k`, `lim == n + 1`, `bOut == n`, `aOut == aIn(k := lim)`).
	isColumn := bIn.Coeffs[kVar] == 0
	isDiag := bIn.Coeffs[kVar] == 1 && len(bIn.Coeffs) == 1 && bIn.Const == 0 && limAff.Const == 1

	// Compute aIn with k replaced by limAff:
	aAtLim := cgMultiAffine{Const: aIn.Const + limAff.Const, Coeffs: map[string]int64{}}
	for v, c := range aIn.Coeffs {
		if v != kVar {
			aAtLim.Coeffs[v] += c
		}
	}
	for v, c := range limAff.Coeffs {
		aAtLim.Coeffs[v] += c
	}
	if !aOut.equal(aAtLim) {
		return "", false
	}

	if isColumn {
		if !bOut.equal(bIn.addConst(1)) {
			return "", false
		}
	} else if isDiag {
		nOnly := cgMultiAffine{Const: 0, Coeffs: map[string]int64{indVar: 1}}
		if !bOut.equal(nOnly) {
			return "", false
		}
	} else {
		return "", false
	}

	var lines []string
	if intro := cgIntroLine(items); intro != "" {
		lines = append(lines, intro)
	}
	if flipped {
		lines = append(lines, "symm")
	}

	gtName, gtLines := cgChooseGtZeroLines(used)
	lines = append(lines, gtLines...)
	selfName, selfLines := cgChooseSelfLines(used, gtName)
	lines = append(lines, selfLines...)

	mVar := cgFresh(used, "_cg_hm")
	ihName := cgFresh(used, "_cg_hih")
	mExpr := cgVar{Name: mVar}
	mSucc := cgBin{Op: "+", Left: mExpr, Right: cgIntLit{Val: big.NewInt(1)}}

	lines = append(lines, fmt.Sprintf("induction %s with", indVar))

	// Base case n = 0.
	if isDiag {
		lines = append(lines, "| zero => simp [noetherSum, noetherChoose]")
	} else if limAff.Const == 0 {
		if len(natVars) == 1 {
			lines = append(lines, "| zero => decide")
		} else {
			lines = append(lines, fmt.Sprintf("| zero => simp [noetherSum, noetherChoose, %s]", gtName))
		}
	} else {
		if len(natVars) == 1 {
			lines = append(lines, "| zero => decide")
		} else {
			dAff := cgMultiAffine{Const: aIn.Const, Coeffs: map[string]int64{}}
			for v, c := range aIn.Coeffs {
				if v != kVar {
					dAff.Coeffs[v] = c
				}
			}
			if dAff.equal(bIn) && limAff.Const == 1 {
				bStr := cgRenderExpr(cIn.Args[1])
				inTop0 := cgRenderExpr(cgSubstExpr(cIn.Args[0], kVar, cgIntLit{Val: big.NewInt(0)}))
				outTop0 := cgRenderExpr(cgSubstExpr(cOut.Args[0], indVar, cgIntLit{Val: big.NewInt(0)}))
				outBot := cgRenderExpr(cOut.Args[1])
				lines = append(lines,
					"| zero =>",
					"  simp only [noetherSum]",
					fmt.Sprintf("  have _hb1 : 0 + noetherChoose (%s) (%s) = noetherChoose (%s) (%s) := by rw [Nat.zero_add]; exact congr (congrArg noetherChoose (by omega)) rfl", inTop0, bStr, bStr, bStr),
					fmt.Sprintf("  have _hb2 : noetherChoose (%s) (%s) = noetherChoose ((%s) + 1) ((%s) + 1) := congr (congrArg noetherChoose (by omega)) (by omega)", outTop0, outBot, bStr, bStr),
					fmt.Sprintf("  rw [_hb1, _hb2, %s, %s]", selfName, selfName),
				)
			} else if len(dAff.Coeffs) == 0 && dAff.Const == 0 && limAff.Const == 1 {
				bStr := cgRenderExpr(cIn.Args[1])
				lines = append(lines,
					"| zero =>",
					"  simp only [noetherSum, Nat.zero_add]",
					fmt.Sprintf("  cases %s with", bStr),
					"  | zero => decide",
					"  | succ _ => simp [noetherChoose]",
				)
			} else {
				return "", false
			}
		}
	}

	// Inductive step `succ m ih`.
	limM := cgRenderExpr(cgSubstExpr(sumCall.Args[1], indVar, mExpr))
	limMS := cgRenderExpr(cgSubstExpr(sumCall.Args[1], indVar, mSucc))
	termAtM := cgRenderExpr(cgSubstExpr(lam.Body, kVar, cgSubstExpr(sumCall.Args[1], indVar, mExpr)))
	aOutM := cgRenderExpr(cgSubstExpr(cOut.Args[0], indVar, mExpr))
	aOutMS := cgRenderExpr(cgSubstExpr(cOut.Args[0], indVar, mSucc))
	bOutM := cgRenderExpr(cgSubstExpr(cOut.Args[1], indVar, mExpr))
	bOutMS := cgRenderExpr(cgSubstExpr(cOut.Args[1], indVar, mSucc))

	lines = append(lines,
		fmt.Sprintf("| succ %s %s =>", mVar, ihName),
		fmt.Sprintf("  have _hlim : (%s) = (%s) + 1 := by omega", limMS, limM),
		fmt.Sprintf("  have _hstep : noetherSum (%s) (%s) = noetherSum (%s) (%s) + (%s) := by rw [_hlim]; rfl",
			cgRenderExpr(lam), limMS, cgRenderExpr(lam), limM, termAtM),
		fmt.Sprintf("  rw [_hstep, %s]", ihName),
	)

	if isColumn {
		bInStr := cgRenderExpr(cIn.Args[1])
		inTopM := cgRenderExpr(cgSubstExpr(cIn.Args[0], kVar, cgSubstExpr(sumCall.Args[1], indVar, mExpr)))
		lines = append(lines,
			fmt.Sprintf("  have _h_lhs : noetherChoose (%s) (%s) = noetherChoose (%s) (%s) := congr (congrArg noetherChoose (by omega)) rfl", inTopM, bInStr, aOutM, bInStr),
			fmt.Sprintf("  have _h_mid : noetherChoose (%s) (%s) = noetherChoose (%s) ((%s) + 1) := congr (congrArg noetherChoose rfl) (by omega)", aOutM, bOutM, aOutM, bInStr),
			fmt.Sprintf("  have _h_rhs : noetherChoose (%s) (%s) = noetherChoose ((%s) + 1) ((%s) + 1) := congr (congrArg noetherChoose (by omega)) (by omega)", aOutMS, bOutMS, aOutM, bInStr),
			"  rw [_h_lhs, _h_mid, _h_rhs]",
			fmt.Sprintf("  have _hp : noetherChoose ((%s) + 1) ((%s) + 1) = noetherChoose (%s) (%s) + noetherChoose (%s) ((%s) + 1) := rfl",
				aOutM, bInStr, aOutM, bInStr, aOutM, bInStr),
			"  omega",
		)
	} else {
		// Diagonal Hockey-Stick: C(aOutM, m) + C(aOutM, m + 1) = C(aOutM + 1, m + 1).
		inTopM := cgRenderExpr(cgSubstExpr(cIn.Args[0], kVar, cgSubstExpr(sumCall.Args[1], indVar, mExpr)))
		inBotM := cgRenderExpr(cgSubstExpr(cIn.Args[1], kVar, cgSubstExpr(sumCall.Args[1], indVar, mExpr)))
		lines = append(lines,
			fmt.Sprintf("  have _h_lhs : noetherChoose (%s) (%s) = noetherChoose (%s) ((%s) + 1) := congr (congrArg noetherChoose (by omega)) (by omega)", inTopM, inBotM, aOutM, bOutM),
			fmt.Sprintf("  have _h_rhs : noetherChoose (%s) (%s) = noetherChoose ((%s) + 1) ((%s) + 1) := congr (congrArg noetherChoose (by omega)) (by omega)", aOutMS, bOutMS, aOutM, bOutM),
			"  rw [_h_lhs, _h_rhs]",
			fmt.Sprintf("  have _hp : noetherChoose ((%s) + 1) ((%s) + 1) = noetherChoose (%s) (%s) + noetherChoose (%s) ((%s) + 1) := rfl",
				aOutM, bOutM, aOutM, bOutM, aOutM, bOutM),
			"  omega",
		)
	}

	return strings.Join(lines, "\n"), true
}

func cgSynthDirectBinomial(items []cgIntroItem, natVars []string, hyps []cgIntroItem, cmp cgCmpProp, used map[string]bool) (string, bool) {
	// 1. Binomial symmetry: `k ≤ n → noetherChoose n (n - k) = noetherChoose n k` (either orientation).
	for _, flipped := range []bool{false, true} {
		l, r := cmp.Left, cmp.Right
		if flipped {
			l, r = r, l
		}
		lc, ok1 := l.(cgCall)
		rc, ok2 := r.(cgCall)
		if ok1 && ok2 && lc.Fn == "noetherChoose" && rc.Fn == "noetherChoose" && len(lc.Args) == 2 && len(rc.Args) == 2 {
			nAffL, okA := cgParseMultiAffine(lc.Args[0])
			nAffR, okB := cgParseMultiAffine(rc.Args[0])
			kAffL, okC := cgParseMultiAffine(lc.Args[1])
			kAffR, okD := cgParseMultiAffine(rc.Args[1])
			if okA && okB && okC && okD && nAffL.equal(nAffR) {
				// Check kAffL + kAffR == nAffL.
				if kAffL.add(kAffR).equal(nAffL) {
					// Verify there is a hypothesis guaranteeing `kAffR <= nAffL` (or `kAffL <= nAffL`).
					var lines []string
					if intro := cgIntroLine(items); intro != "" {
						lines = append(lines, intro)
					}
					if flipped {
						lines = append(lines, "symm")
					}
					gtName, gtLines := cgChooseGtZeroLines(used)
					lines = append(lines, gtLines...)
					selfName, selfLines := cgChooseSelfLines(used, gtName)
					lines = append(lines, selfLines...)
					symName, symLines := cgChooseSymLines(used, gtName, selfName)
					lines = append(lines, symLines...)
					nStr := cgRenderExpr(rc.Args[0])
					kStr := cgRenderExpr(rc.Args[1])
					lines = append(lines,
						fmt.Sprintf("have _hn : (%s) = (%s) := by omega", cgRenderExpr(lc.Args[0]), nStr),
						fmt.Sprintf("have _hk : (%s) = (%s) - (%s) := by omega", cgRenderExpr(lc.Args[1]), nStr, kStr),
						"rw [_hn, _hk]",
						fmt.Sprintf("exact %s (%s) (%s) (by omega)", symName, nStr, kStr),
					)
					// Only emit if we actually have a hypothesis (otherwise `by omega` fails for k > n).
					if len(hyps) > 0 {
						return strings.Join(lines, "\n"), true
					}
				}
			}
		}
	}

	// 2. Iterated Pascal identities (no hypotheses, same top/bottom base variables).
	if len(hyps) == 0 && len(natVars) <= 2 {
		type chPair struct {
			topBase string
			botBase string
			topOff  int64
			botOff  int64
		}
		var calls []chPair
		valid := true
		var walk func(e cgExpr)
		walk = func(e cgExpr) {
			if !valid {
				return
			}
			switch n := e.(type) {
			case cgIntLit:
			case cgBin:
				if n.Op != "+" && n.Op != "*" {
					valid = false
					return
				}
				walk(n.Left)
				walk(n.Right)
			case cgCall:
				if n.Fn != "noetherChoose" || len(n.Args) != 2 {
					valid = false
					return
				}
				ta, ok1 := cgParseMultiAffine(n.Args[0])
				ba, ok2 := cgParseMultiAffine(n.Args[1])
				if !ok1 || !ok2 || len(ta.Coeffs) != 1 || len(ba.Coeffs) != 1 {
					valid = false
					return
				}
				var tv, bv string
				for k, c := range ta.Coeffs {
					if c != 1 {
						valid = false
						return
					}
					tv = k
				}
				for k, c := range ba.Coeffs {
					if c != 1 {
						valid = false
						return
					}
					bv = k
				}
				if ta.Const < 0 || ba.Const < 0 || ta.Const > 5 || ba.Const > 5 {
					valid = false
					return
				}
				calls = append(calls, chPair{topBase: tv, botBase: bv, topOff: ta.Const, botOff: ba.Const})
			default:
				valid = false
			}
		}
		walk(cmp.Left)
		walk(cmp.Right)
		if valid && len(calls) >= 2 {
			tb, bb := calls[0].topBase, calls[0].botBase
			minT, maxT := calls[0].topOff, calls[0].topOff
			minB, maxB := calls[0].botOff, calls[0].botOff
			same := true
			for _, cp := range calls[1:] {
				if cp.topBase != tb || cp.botBase != bb {
					same = false
					break
				}
				if cp.topOff < minT {
					minT = cp.topOff
				}
				if cp.topOff > maxT {
					maxT = cp.topOff
				}
				if cp.botOff < minB {
					minB = cp.botOff
				}
				if cp.botOff > maxB {
					maxB = cp.botOff
				}
			}
			if same && maxT > minT && maxT-minT <= 4 && maxB-minB <= 4 {
				var lines []string
				if intro := cgIntroLine(items); intro != "" {
					lines = append(lines, intro)
				}
				for t := maxT; t > minT; t-- {
					for b := maxB; b >= minB+1; b-- {
						hn := cgFresh(used, "_cg_hp")
						tStr := cgAffineExprOf(tb, 1, t)
						tmStr := cgAffineExprOf(tb, 1, t-1)
						bStr := cgAffineExprOf(bb, 1, b)
						bmStr := cgAffineExprOf(bb, 1, b-1)
						lines = append(lines,
							fmt.Sprintf("have %s : noetherChoose (%s) (%s) = noetherChoose (%s) (%s) + noetherChoose (%s) (%s) := by", hn, tStr, bStr, tmStr, bmStr, tmStr, bStr),
							fmt.Sprintf("  have _ht : (%s) = (%s) + 1 := by omega", tStr, tmStr),
							fmt.Sprintf("  have _hb : (%s) = (%s) + 1 := by omega", bStr, bmStr),
							"  rw [_ht, _hb]; rfl",
						)
					}
				}
				lines = append(lines, "grind")
				return strings.Join(lines, "\n"), true
			}
		}
	}

	return "", false
}

// ============================================================================
// Engine 4: Extremal Triangle-Free / Simple Graph Synthesizer
// ============================================================================

type cgSymHyp struct {
	hypName  string
	bounded  bool
	uBoundAt int // position of bound premises if bounded
	vBoundAt int
	reversed bool // true if `adj v u = adj u v`
}

type cgIrreflHyp struct {
	hypName  string
	bounded  bool
	reversed bool // true if `false = adj u u`
}

type cgTriPremKind int

const (
	cgTriPremLt cgTriPremKind = iota
	cgTriPremEdgeTrue
)

type cgTriPrem struct {
	kind      cgTriPremKind
	varIdx    int // for Lt: which of 0,1,2 is < n
	uIdx      int // for EdgeTrue: adj var[uIdx] var[vIdx] = true
	vIdx      int
	flippedEq bool // true if `true = adj u v`
}

type cgTriFreeHyp struct {
	hypName     string
	prems       []cgTriPrem
	conclUIdx   int
	conclVIdx   int
	conclFlipEq bool // true if `false = adj u v`
	hasAndPrem  bool // true if premises had conjunctions (handled via split)
}

type cgGraphCtx struct {
	items    []cgIntroItem
	adjName  string
	nName    string
	sym      *cgSymHyp
	irrefl   *cgIrreflHyp
	triFree  *cgTriFreeHyp
	ltHyps   map[string]string           // vertex var -> hypName proving `v < n`
	edgeHyps map[[2]string]cgEdgeHypInfo // [u, v] -> hypName proving `adj u v = true`
	used     map[string]bool
}

type cgEdgeHypInfo struct {
	hypName   string
	flippedEq bool
}

func cgIsAdjCall(e cgExpr, adjName string) (u, v cgExpr, ok bool) {
	c, isCall := e.(cgCall)
	if !isCall || c.Fn != adjName || len(c.Args) != 2 {
		return nil, nil, false
	}
	return c.Args[0], c.Args[1], true
}

func cgMatchAdjBool(p cgProp, adjName string, wantVal bool) (u, v cgExpr, flippedEq bool, ok bool) {
	cmp, isCmp := p.(cgCmpProp)
	if !isCmp || cmp.Op != "=" {
		return nil, nil, false, false
	}
	if bl, isBool := cmp.Right.(cgBoolLit); isBool && bl.Val == wantVal {
		u, v, ok := cgIsAdjCall(cmp.Left, adjName)
		return u, v, false, ok
	}
	if bl, isBool := cmp.Left.(cgBoolLit); isBool && bl.Val == wantVal {
		u, v, ok := cgIsAdjCall(cmp.Right, adjName)
		return u, v, true, ok
	}
	return nil, nil, false, false
}

func cgMatchVarLtN(p cgProp, nName string) (vName string, ok bool) {
	cmp, isCmp := p.(cgCmpProp)
	if !isCmp {
		return "", false
	}
	if cmp.Op == "<" {
		if lv, ok1 := cmp.Left.(cgVar); ok1 {
			if rv, ok2 := cmp.Right.(cgVar); ok2 && rv.Name == nName {
				return lv.Name, true
			}
		}
	}
	if cmp.Op == ">" {
		if lv, ok1 := cmp.Left.(cgVar); ok1 && lv.Name == nName {
			if rv, ok2 := cmp.Right.(cgVar); ok2 {
				return rv.Name, true
			}
		}
	}
	return "", false
}

func cgParseGraphHyp(h cgIntroItem, ctx *cgGraphCtx) {
	// Check vertex-level `u < n` or `adj u v = true` hypotheses.
	if vn, ok := cgMatchVarLtN(h.HypProp, ctx.nName); ok {
		ctx.ltHyps[vn] = h.HypName
		return
	}
	if u, v, fl, ok := cgMatchAdjBool(h.HypProp, ctx.adjName, true); ok {
		uv, ok1 := u.(cgVar)
		vv, ok2 := v.(cgVar)
		if ok1 && ok2 {
			ctx.edgeHyps[[2]string{uv.Name, vv.Name}] = cgEdgeHypInfo{hypName: h.HypName, flippedEq: fl}
			return
		}
	}

	// Quantified graph hypotheses: symmetry, irreflexivity, triangle-freeness.
	var qVars []string
	var qPrems []cgProp
	cur := h.HypProp
	for {
		if fa, ok := cur.(cgForallProp); ok {
			for _, b := range fa.Binders {
				if b.Type != cgTypeNat {
					return
				}
				qVars = append(qVars, b.Name)
			}
			cur = fa.Body
			continue
		}
		if imp, ok := cur.(cgImpProp); ok {
			qPrems = append(qPrems, imp.Prem)
			cur = imp.Concl
			continue
		}
		break
	}

	// 1. Irreflexivity: `∀ u, [u < n →] adj u u = false`
	if len(qVars) == 1 && len(qPrems) <= 1 {
		u, v, fl, ok := cgMatchAdjBool(cur, ctx.adjName, false)
		if ok {
			uv, ok1 := u.(cgVar)
			vv, ok2 := v.(cgVar)
			if ok1 && ok2 && uv.Name == qVars[0] && vv.Name == qVars[0] {
				if len(qPrems) == 0 {
					ctx.irrefl = &cgIrreflHyp{hypName: h.HypName, bounded: false, reversed: fl}
					return
				}
				if vn, okLt := cgMatchVarLtN(qPrems[0], ctx.nName); okLt && vn == qVars[0] {
					ctx.irrefl = &cgIrreflHyp{hypName: h.HypName, bounded: true, reversed: fl}
					return
				}
			}
		}
	}

	// 2. Symmetry: `∀ u v, [u < n → v < n →] adj u v = adj v u`
	if len(qVars) == 2 && (len(qPrems) == 0 || len(qPrems) == 2) {
		if cmp, ok := cur.(cgCmpProp); ok && cmp.Op == "=" {
			l1, l2, ok1 := cgIsAdjCall(cmp.Left, ctx.adjName)
			r1, r2, ok2 := cgIsAdjCall(cmp.Right, ctx.adjName)
			if ok1 && ok2 {
				lv1, okL1 := l1.(cgVar)
				lv2, okL2 := l2.(cgVar)
				rv1, okR1 := r1.(cgVar)
				rv2, okR2 := r2.(cgVar)
				if okL1 && okL2 && okR1 && okR2 {
					dir1 := lv1.Name == qVars[0] && lv2.Name == qVars[1] && rv1.Name == qVars[1] && rv2.Name == qVars[0]
					dir2 := lv1.Name == qVars[1] && lv2.Name == qVars[0] && rv1.Name == qVars[0] && rv2.Name == qVars[1]
					if dir1 || dir2 {
						if len(qPrems) == 0 {
							ctx.sym = &cgSymHyp{hypName: h.HypName, bounded: false, reversed: dir2}
							return
						}
						v0, okA := cgMatchVarLtN(qPrems[0], ctx.nName)
						v1, okB := cgMatchVarLtN(qPrems[1], ctx.nName)
						if okA && okB && ((v0 == qVars[0] && v1 == qVars[1]) || (v0 == qVars[1] && v1 == qVars[0])) {
							uAt, vAt := 0, 1
							if v0 == qVars[1] {
								uAt, vAt = 1, 0
							}
							ctx.sym = &cgSymHyp{hypName: h.HypName, bounded: true, uBoundAt: uAt, vBoundAt: vAt, reversed: dir2}
							return
						}
					}
				}
			}
		}
	}

	// 3. Triangle-freeness: `∀ u v w, [bounds] → adj p1 = true → adj p2 = true → adj p3 = false`
	if len(qVars) == 3 {
		varIdx := map[string]int{qVars[0]: 0, qVars[1]: 1, qVars[2]: 2}
		cu, cv, cfl, ok := cgMatchAdjBool(cur, ctx.adjName, false)
		if !ok {
			return
		}
		cuv, ok1 := cu.(cgVar)
		cvv, ok2 := cv.(cgVar)
		if !ok1 || !ok2 {
			return
		}
		ci, okI := varIdx[cuv.Name]
		cj, okJ := varIdx[cvv.Name]
		if !okI || !okJ || ci == cj {
			return
		}
		var prems []cgTriPrem
		edgePairs := map[[2]int]bool{}
		mkPair := func(a, b int) [2]int {
			if a < b {
				return [2]int{a, b}
			}
			return [2]int{b, a}
		}
		edgePairs[mkPair(ci, cj)] = true

		for _, pr := range qPrems {
			if vn, okLt := cgMatchVarLtN(pr, ctx.nName); okLt {
				idx, okV := varIdx[vn]
				if !okV {
					return
				}
				prems = append(prems, cgTriPrem{kind: cgTriPremLt, varIdx: idx})
				continue
			}
			eu, ev, efl, okE := cgMatchAdjBool(pr, ctx.adjName, true)
			if !okE {
				return
			}
			euv, okU := eu.(cgVar)
			evv, okV := ev.(cgVar)
			if !okU || !okV {
				return
			}
			ei, okEI := varIdx[euv.Name]
			ej, okEJ := varIdx[evv.Name]
			if !okEI || !okEJ || ei == ej {
				return
			}
			prems = append(prems, cgTriPrem{kind: cgTriPremEdgeTrue, uIdx: ei, vIdx: ej, flippedEq: efl})
			edgePairs[mkPair(ei, ej)] = true
		}
		// Must cover all 3 distinct pairs of the triangle {0,1}, {1,2}, {0,2}.
		if len(edgePairs) == 3 {
			ctx.triFree = &cgTriFreeHyp{
				hypName:     h.HypName,
				prems:       prems,
				conclUIdx:   ci,
				conclVIdx:   cj,
				conclFlipEq: cfl,
			}
		}
	}
}

// cgEmitTriFreeApply emits Lean lines deriving `adj vExpr wExpr = false` given
// `hu : uExpr < n`, `hv : vExpr < n`, `hw : wExpr < n`,
// `huv : adj uExpr vExpr = true`, `huw : adj uExpr wExpr = true`.
func (ctx *cgGraphCtx) emitTriFreeApply(uExpr, vExpr, wExpr, hu, hv, hw, huv, huw string) ([]string, bool) {
	if ctx.triFree == nil {
		return nil, false
	}
	tf := ctx.triFree
	// Indices in our local triple: 0 = u, 1 = v, 2 = w.
	// We know edges {0,1} (with dir 0->1 = huv) and {0,2} (with dir 0->2 = huw); want {1,2} (dir 1->2).
	exprs := [3]string{uExpr, vExpr, wExpr}
	lts := [3]string{hu, hv, hw}

	perms := [][3]int{
		{0, 1, 2}, {0, 2, 1}, {1, 0, 2}, {1, 2, 0}, {2, 0, 1}, {2, 1, 0},
	}

	bestPerm := [3]int{-1, -1, -1}
	bestFlips := 999
	for _, perm := range perms {
		cU, cV := perm[tf.conclUIdx], perm[tf.conclVIdx]
		if !((cU == 1 && cV == 2) || (cU == 2 && cV == 1)) {
			continue
		}
		flips := 0
		if cU == 2 && cV == 1 {
			flips++
		}
		ok := true
		for _, pr := range tf.prems {
			if pr.kind == cgTriPremEdgeTrue {
				pU, pV := perm[pr.uIdx], perm[pr.vIdx]
				if (pU == 0 && pV == 1) || (pU == 0 && pV == 2) {
					// matches directly
				} else if (pU == 1 && pV == 0) || (pU == 2 && pV == 0) {
					flips++
				} else {
					ok = false
					break
				}
			}
		}
		if ok && (flips == 0 || ctx.sym != nil) && flips < bestFlips {
			bestFlips = flips
			bestPerm = perm
		}
	}
	if bestPerm[0] < 0 {
		return nil, false
	}

	symRewrite := func(a, b, ha, hb string) string {
		if ctx.sym.bounded {
			if ctx.sym.uBoundAt == 0 {
				if ctx.sym.reversed {
					return fmt.Sprintf("(%s %s %s %s %s).symm", ctx.sym.hypName, a, b, ha, hb)
				}
				return fmt.Sprintf("%s %s %s %s %s", ctx.sym.hypName, a, b, ha, hb)
			}
			if ctx.sym.reversed {
				return fmt.Sprintf("(%s %s %s %s %s).symm", ctx.sym.hypName, a, b, hb, ha)
			}
			return fmt.Sprintf("%s %s %s %s %s", ctx.sym.hypName, a, b, hb, ha)
		}
		if ctx.sym.reversed {
			return fmt.Sprintf("(%s %s %s).symm", ctx.sym.hypName, a, b)
		}
		return fmt.Sprintf("%s %s %s", ctx.sym.hypName, a, b)
	}

	var lines []string
	var callArgs []string
	for i := 0; i < 3; i++ {
		callArgs = append(callArgs, fmt.Sprintf("(%s)", exprs[bestPerm[i]]))
	}
	for idx, pr := range tf.prems {
		if pr.kind == cgTriPremLt {
			callArgs = append(callArgs, lts[bestPerm[pr.varIdx]])
		} else {
			pU, pV := bestPerm[pr.uIdx], bestPerm[pr.vIdx]
			hTmp := fmt.Sprintf("_cg_te%d", idx)
			if pU == 0 && pV == 1 {
				if pr.flippedEq {
					lines = append(lines, fmt.Sprintf("have %s : true = %s (%s) (%s) := (%s).symm", hTmp, ctx.adjName, uExpr, vExpr, huv))
				} else {
					lines = append(lines, fmt.Sprintf("have %s : %s (%s) (%s) = true := %s", hTmp, ctx.adjName, uExpr, vExpr, huv))
				}
			} else if pU == 0 && pV == 2 {
				if pr.flippedEq {
					lines = append(lines, fmt.Sprintf("have %s : true = %s (%s) (%s) := (%s).symm", hTmp, ctx.adjName, uExpr, wExpr, huw))
				} else {
					lines = append(lines, fmt.Sprintf("have %s : %s (%s) (%s) = true := %s", hTmp, ctx.adjName, uExpr, wExpr, huw))
				}
			} else if pU == 1 && pV == 0 {
				lines = append(lines, fmt.Sprintf("have %s : %s (%s) (%s) = true := by rw [%s]; exact %s", hTmp, ctx.adjName, vExpr, uExpr, symRewrite(vExpr, uExpr, hv, hu), huv))
				if pr.flippedEq {
					hTmp2 := hTmp + "f"
					lines = append(lines, fmt.Sprintf("have %s := (%s).symm", hTmp2, hTmp))
					hTmp = hTmp2
				}
			} else if pU == 2 && pV == 0 {
				lines = append(lines, fmt.Sprintf("have %s : %s (%s) (%s) = true := by rw [%s]; exact %s", hTmp, ctx.adjName, wExpr, uExpr, symRewrite(wExpr, uExpr, hw, hu), huw))
				if pr.flippedEq {
					hTmp2 := hTmp + "f"
					lines = append(lines, fmt.Sprintf("have %s := (%s).symm", hTmp2, hTmp))
					hTmp = hTmp2
				}
			}
			callArgs = append(callArgs, hTmp)
		}
	}

	cU, cV := bestPerm[tf.conclUIdx], bestPerm[tf.conclVIdx]
	rawCall := fmt.Sprintf("%s %s", tf.hypName, strings.Join(callArgs, " "))
	if tf.conclFlipEq {
		rawCall = fmt.Sprintf("(%s).symm", rawCall)
	}
	if cU == 1 && cV == 2 {
		lines = append(lines, fmt.Sprintf("exact %s", rawCall))
	} else {
		// cU == 2 && cV == 1: rewrite `adj v w = adj w v` via symmetry.
		lines = append(lines,
			fmt.Sprintf("rw [%s]", symRewrite(vExpr, wExpr, hv, hw)),
			fmt.Sprintf("exact %s", rawCall),
		)
	}
	return lines, true
}

func cgSynthGraph(parsed cgParsedStmt) (string, bool) {
	used := cgCloneUsed(parsed.Used)
	items, concl := cgFlattenIntros(parsed.Root, used)
	cmp, ok := concl.(cgCmpProp)
	if !ok || (cmp.Op != "≤" && cmp.Op != "≥") {
		return "", false
	}

	// Normalize to `lo ≤ hi`.
	lo, hi := cmp.Left, cmp.Right
	if cmp.Op == "≥" {
		lo, hi = hi, lo
	}

	// Identify the graph adjacency binder `(adj : Nat → Nat → Bool)` and vertex count `n`.
	adjName := ""
	var natBinders []string
	for _, it := range items {
		if it.IsBinder {
			if it.Binder.Type == cgTypeAdj {
				if adjName != "" {
					return "", false
				}
				adjName = it.Binder.Name
			} else if it.Binder.Type == cgTypeNat {
				natBinders = append(natBinders, it.Binder.Name)
			} else {
				return "", false
			}
		}
	}
	if adjName == "" || len(natBinders) == 0 {
		return "", false
	}

	// Identify `n` as the second argument of `noetherDegSum adj n` or `noetherDeg adj n u`.
	nName := cgFindGraphN(lo, hi, adjName)
	if nName == "" {
		return "", false
	}

	ctx := &cgGraphCtx{
		items:    items,
		adjName:  adjName,
		nName:    nName,
		ltHyps:   make(map[string]string),
		edgeHyps: make(map[[2]string]cgEdgeHypInfo),
		used:     used,
	}
	for _, it := range items {
		if !it.IsBinder {
			cgParseGraphHyp(it, ctx)
		}
	}

	// Branch A: Edge-degree sum bound (`noetherDeg adj n u + noetherDeg adj n v ≤ n` and valid scalings).
	if cgExprHasCall(lo, "noetherDeg") && !cgExprHasCall(lo, "noetherDegSum") && !cgExprHasCall(hi, "noetherDegSum") {
		if proof, ok := cgSynthGraphDegBound(ctx, lo, hi); ok {
			return proof, true
		}
		return "", false
	}

	// Branch B: Degree-sum bounds (Mantel's Theorem & simple-graph bounds on `noetherDegSum adj n`).
	if cgExprHasCall(lo, "noetherDegSum") && !cgExprHasCall(hi, "noetherDegSum") {
		if proof, ok := cgSynthGraphDegSumBound(ctx, lo, hi); ok {
			return proof, true
		}
		return "", false
	}

	return "", false
}

func cgFindGraphN(lo, hi cgExpr, adjName string) string {
	found := ""
	var walk func(e cgExpr)
	walk = func(e cgExpr) {
		if found != "" {
			return
		}
		switch n := e.(type) {
		case cgBin:
			walk(n.Left)
			walk(n.Right)
		case cgCall:
			if (n.Fn == "noetherDegSum" && len(n.Args) == 2) || (n.Fn == "noetherDeg" && len(n.Args) == 3) {
				if av, ok1 := n.Args[0].(cgVar); ok1 && av.Name == adjName {
					if nv, ok2 := n.Args[1].(cgVar); ok2 {
						found = nv.Name
						return
					}
				}
			}
			for _, a := range n.Args {
				walk(a)
			}
		}
	}
	walk(lo)
	walk(hi)
	return found
}

// cgGraphSumHelperLines emits _hsum_le, _hsum_add, _hsum_const for graph proofs.
func cgGraphSumHelperLines(used map[string]bool) (sumLe, sumAdd, sumConst string, lines []string) {
	sumLe = cgFresh(used, "_cg_hsum_le")
	sumAdd = cgFresh(used, "_cg_hsum_add")
	sumConst = cgFresh(used, "_cg_hsum_const")
	lines = []string{
		fmt.Sprintf("have %s : ∀ (_f _g : Nat → Nat) (_q : Nat), (∀ _k : Nat, _k < _q → _f _k ≤ _g _k) → noetherSum _f _q ≤ noetherSum _g _q := by", sumLe),
		"  intro _f _g _q _hfg",
		"  induction _q with",
		"  | zero => simp [noetherSum]",
		"  | succ _s _ihs =>",
		"    simp only [noetherSum]",
		"    have _h1 := _ihs (fun _k _hk => _hfg _k (by omega))",
		"    have _h2 := _hfg _s (by omega)",
		"    omega",
		fmt.Sprintf("have %s : ∀ (_f _g : Nat → Nat) (_q : Nat), noetherSum (fun _k => _f _k + _g _k) _q = noetherSum _f _q + noetherSum _g _q := by", sumAdd),
		"  intro _f _g _q",
		"  induction _q with",
		"  | zero => rfl",
		"  | succ _s _ihs => simp only [noetherSum, _ihs]; omega",
		fmt.Sprintf("have %s : ∀ (_c _q : Nat), noetherSum (fun _ => _c) _q = _q * _c := by", sumConst),
		"  intro _c _q",
		"  induction _q with",
		"  | zero => simp [noetherSum]",
		"  | succ _s _ihs => simp only [noetherSum, _ihs, Nat.succ_mul]",
	}
	return
}

// cgSynthGraphDegBound handles vertex/edge degree bounds:
//   - Triangle-free edge-degree sum: `noetherDeg adj n u + noetherDeg adj n v ≤ n` (and valid scalings)
//   - Irreflexive single-vertex bound: `noetherDeg adj n u + 1 ≤ n` or `noetherDeg adj n u ≤ n - 1`
//   - Unconditional single-vertex bound: `noetherDeg adj n u ≤ n`
func cgSynthGraphDegBound(ctx *cgGraphCtx, lo, hi cgExpr) (string, bool) {
	// Parse `lo` as linear combination of `noetherDeg adj n <v>` plus constant.
	degTerms := map[string]int64{}
	loConst := int64(0)
	var parseLo func(e cgExpr, mult int64) bool
	parseLo = func(e cgExpr, mult int64) bool {
		switch n := e.(type) {
		case cgIntLit:
			if !n.Val.IsInt64() {
				return false
			}
			loConst += mult * n.Val.Int64()
			return true
		case cgBin:
			if n.Op == "+" {
				return parseLo(n.Left, mult) && parseLo(n.Right, mult)
			}
			if n.Op == "*" {
				if lit, ok := n.Left.(cgIntLit); ok && lit.Val.IsInt64() {
					return parseLo(n.Right, mult*lit.Val.Int64())
				}
				if lit, ok := n.Right.(cgIntLit); ok && lit.Val.IsInt64() {
					return parseLo(n.Left, mult*lit.Val.Int64())
				}
			}
			return false
		case cgCall:
			if n.Fn == "noetherDeg" && len(n.Args) == 3 {
				av, ok1 := n.Args[0].(cgVar)
				nv, ok2 := n.Args[1].(cgVar)
				uv, ok3 := n.Args[2].(cgVar)
				if ok1 && ok2 && ok3 && av.Name == ctx.adjName && nv.Name == ctx.nName {
					degTerms[uv.Name] += mult
					return true
				}
			}
			return false
		default:
			return false
		}
	}
	if !parseLo(lo, 1) || len(degTerms) == 0 || len(degTerms) > 2 {
		return "", false
	}

	// Parse `hi` as affine `hiCoeff * n + hiConst` (or `n - 1`).
	hiAff, ok := cgParseMultiAffine(hi)
	if !ok {
		return "", false
	}
	for k := range hiAff.Coeffs {
		if k != ctx.nName {
			return "", false
		}
	}
	hiCoeff := hiAff.Coeffs[ctx.nName]
	hiConst := hiAff.Const

	// Case 1: Edge-degree sum bound `c * (deg u + deg v) + loConst ≤ hiCoeff * n + hiConst`.
	if len(degTerms) == 2 {
		var vs []string
		for v := range degTerms {
			vs = append(vs, v)
		}
		sort.Strings(vs)
		uVar, vVar := vs[0], vs[1]
		c := degTerms[uVar]
		if c <= 0 || degTerms[vVar] != c || loConst > hiConst || hiCoeff < c || hiConst < 0 {
			return "", false
		}
		hu, okU := ctx.ltHyps[uVar]
		hv, okV := ctx.ltHyps[vVar]
		if !okU || !okV || ctx.triFree == nil {
			return "", false
		}
		edgeInfo, hasUV := ctx.edgeHyps[[2]string{uVar, vVar}]
		if !hasUV {
			if revInfo, hasVU := ctx.edgeHyps[[2]string{vVar, uVar}]; hasVU {
				uVar, vVar = vVar, uVar
				hu, hv = hv, hu
				edgeInfo = revInfo
				hasUV = true
			}
		}
		if !hasUV {
			return "", false
		}

		// Check triangle-free application lines for `(uVar, vVar, _w)`.
		huvName := cgFresh(ctx.used, "_cg_huv")
		tfLines, ok := ctx.emitTriFreeApply(uVar, vVar, "_w", hu, hv, "_hw", huvName, "_h1")
		if !ok {
			return "", false
		}

		var lines []string
		if intro := cgIntroLine(ctx.items); intro != "" {
			lines = append(lines, intro)
		}
		sumLe, sumAdd, sumConst, sumLines := cgGraphSumHelperLines(ctx.used)
		lines = append(lines, sumLines...)
		if edgeInfo.flippedEq {
			lines = append(lines, fmt.Sprintf("have %s : %s %s %s = true := (%s).symm", huvName, ctx.adjName, uVar, vVar, edgeInfo.hypName))
		} else {
			lines = append(lines, fmt.Sprintf("have %s : %s %s %s = true := %s", huvName, ctx.adjName, uVar, vVar, edgeInfo.hypName))
		}
		hEdge := cgFresh(ctx.used, "_cg_hedge")
		lines = append(lines,
			fmt.Sprintf("have %s : noetherDeg %s %s %s + noetherDeg %s %s %s ≤ %s := by", hEdge, ctx.adjName, ctx.nName, uVar, ctx.adjName, ctx.nName, vVar, ctx.nName),
			"  unfold noetherDeg",
			fmt.Sprintf("  rw [← %s]", sumAdd),
			fmt.Sprintf("  have _hpt := %s (fun _w => (if %s %s _w then 1 else 0) + (if %s %s _w then 1 else 0)) (fun _ => 1) %s (fun _w _hw => by", sumLe, ctx.adjName, uVar, ctx.adjName, vVar, ctx.nName),
			fmt.Sprintf("    cases _h1 : %s %s _w with", ctx.adjName, uVar),
			fmt.Sprintf("    | false => cases %s %s _w <;> simp", ctx.adjName, vVar),
			"    | true =>",
			fmt.Sprintf("      have _h2 : %s %s _w = false := by", ctx.adjName, vVar),
		)
		for _, tl := range tfLines {
			lines = append(lines, "        "+tl)
		}
		lines = append(lines,
			"      simp [_h2])",
			fmt.Sprintf("  rw [%s] at _hpt", sumConst),
			"  omega",
			"omega",
		)
		return strings.Join(lines, "\n"), true
	}

	// Case 2: Single-vertex degree bound (`deg u ≤ n`, or `deg u + 1 ≤ n` / `deg u ≤ n - 1` with irrefl).
	var uVar string
	var c int64
	for v, coef := range degTerms {
		uVar, c = v, coef
	}
	if c <= 0 || hiCoeff < c {
		return "", false
	}
	// Subcase 2a: Unconditional `c * deg u + loConst ≤ hiCoeff * n + hiConst` when loConst <= hiConst and hiConst >= 0.
	if loConst <= hiConst && hiConst >= 0 {
		var lines []string
		if intro := cgIntroLine(ctx.items); intro != "" {
			lines = append(lines, intro)
		}
		sumLe, _, sumConst, sumLines := cgGraphSumHelperLines(ctx.used)
		lines = append(lines, sumLines...)
		lines = append(lines,
			fmt.Sprintf("have _hdle : noetherDeg %s %s %s ≤ %s := by", ctx.adjName, ctx.nName, uVar, ctx.nName),
			"  unfold noetherDeg",
			fmt.Sprintf("  have _h := %s (fun _v => if %s %s _v then 1 else 0) (fun _ => 1) %s (fun _v _ => by cases %s %s _v <;> simp)", sumLe, ctx.adjName, uVar, ctx.nName, ctx.adjName, uVar),
			fmt.Sprintf("  rw [%s] at _h", sumConst),
			"  omega",
			"omega",
		)
		return strings.Join(lines, "\n"), true
	}

	// Subcase 2b: Irreflexive bound `c * deg u + loConst ≤ hiCoeff * n + hiConst` requiring `deg u + 1 ≤ n`.
	hu, okU := ctx.ltHyps[uVar]
	if okU && ctx.irrefl != nil && loConst-hiConst <= c {
		var lines []string
		if intro := cgIntroLine(ctx.items); intro != "" {
			lines = append(lines, intro)
		}
		sumLe, _, sumConst, sumLines := cgGraphSumHelperLines(ctx.used)
		lines = append(lines, sumLines...)
		lines = append(lines, cgIrreflDegLemmaLines(ctx, sumLe, sumConst)...)
		lines = append(lines,
			fmt.Sprintf("have _hd := _cg_hdeg_irrefl %s %s (Nat.le_refl _) %s", ctx.nName, uVar, hu),
			"omega",
		)
		return strings.Join(lines, "\n"), true
	}

	return "", false
}

func cgIrreflDegLemmaLines(ctx *cgGraphCtx, sumLe, sumConst string) []string {
	var irreflTerm string
	if ctx.irrefl.bounded {
		irreflTerm = fmt.Sprintf("%s _u (by omega)", ctx.irrefl.hypName)
	} else {
		irreflTerm = fmt.Sprintf("%s _u", ctx.irrefl.hypName)
	}
	if ctx.irrefl.reversed {
		irreflTerm = fmt.Sprintf("(%s).symm", irreflTerm)
	}
	return []string{
		fmt.Sprintf("have _cg_hdeg_irrefl : ∀ (_q _u : Nat), _q ≤ %s → _u < _q → noetherDeg %s _q _u + 1 ≤ _q := by", ctx.nName, ctx.adjName),
		"  intro _q _u _hq _hu",
		"  unfold noetherDeg",
		"  induction _q with",
		"  | zero => omega",
		"  | succ _s _ihs =>",
		"    simp only [noetherSum]",
		"    by_cases _heq : _u = _s",
		"    · subst _heq",
		fmt.Sprintf("      have _hirr_u : %s _u _u = false := %s", ctx.adjName, irreflTerm),
		"      simp only [_hirr_u, Bool.false_eq_true, ↓reduceIte]",
		fmt.Sprintf("      have _hle := %s (fun _v => if %s _u _v then 1 else 0) (fun _ => 1) _u (fun _v _ => by cases %s _u _v <;> simp)", sumLe, ctx.adjName, ctx.adjName),
		fmt.Sprintf("      rw [%s] at _hle", sumConst),
		"      omega",
		"    · have _ih' := _ihs (by omega) (by omega)",
		fmt.Sprintf("      cases %s _u _s <;> simp <;> omega", ctx.adjName),
	}
}

// cgGraphDegSumGoal parses `lo ≤ hi` involving `noetherDegSum adj n` and `n`.
type cgDegSumGoal struct {
	degCoeff  int64  // c in `c * degSum + addN * n + addConst`
	addN      int64  // coefficient of `+ n` on LHS
	addConst  int64  // additive constant on LHS
	rhsKind   string // "quad" (`d * n * n`), "quad_div" (`(d * n * n) / k`), "simple_prod" (`d * n * (n - 1)`), "simple_sub" (`d * n * n - subN * n`)
	rhsD      int64
	rhsDivK   int64
	rhsSubN   int64
	hasPowTwo bool
}

func cgParseDegSumGoal(lo, hi cgExpr, adjName, nName string) (cgDegSumGoal, bool) {
	var g cgDegSumGoal
	// Parse LHS: linear combination of `noetherDegSum adj n`, `n`, and constants.
	var parseLo func(e cgExpr, mult int64) bool
	parseLo = func(e cgExpr, mult int64) bool {
		switch n := e.(type) {
		case cgIntLit:
			if !n.Val.IsInt64() {
				return false
			}
			g.addConst += mult * n.Val.Int64()
			return true
		case cgVar:
			if n.Name == nName {
				g.addN += mult
				return true
			}
			return false
		case cgBin:
			if n.Op == "+" {
				return parseLo(n.Left, mult) && parseLo(n.Right, mult)
			}
			if n.Op == "*" {
				if lit, ok := n.Left.(cgIntLit); ok && lit.Val.IsInt64() {
					return parseLo(n.Right, mult*lit.Val.Int64())
				}
				if lit, ok := n.Right.(cgIntLit); ok && lit.Val.IsInt64() {
					return parseLo(n.Left, mult*lit.Val.Int64())
				}
			}
			return false
		case cgCall:
			if n.Fn == "noetherDegSum" && len(n.Args) == 2 {
				av, ok1 := n.Args[0].(cgVar)
				nv, ok2 := n.Args[1].(cgVar)
				if ok1 && ok2 && av.Name == adjName && nv.Name == nName {
					g.degCoeff += mult
					return true
				}
			}
			return false
		default:
			return false
		}
	}
	if !parseLo(lo, 1) || g.degCoeff <= 0 || g.addConst != 0 || g.addN < 0 {
		return cgDegSumGoal{}, false
	}

	g.hasPowTwo = cgExprHasOp(hi, "^")

	// Helper: check if expr is `d * n * n` (via polynomial expansion in n).
	parseQuadN := func(e cgExpr) (int64, bool) {
		poly, ok := cgExprToPoly(e)
		if !ok || len(poly.terms) != 1 {
			return 0, false
		}
		c, has := poly.terms[nName+"^2"]
		if !has || !c.IsInt64() || c.Sign() <= 0 {
			return 0, false
		}
		return c.Int64(), true
	}

	// Case 1: `hi` is `(d * n * n) / k` (floor division Mantel).
	if div, ok := hi.(cgBin); ok && div.Op == "/" {
		if kLit, okK := div.Right.(cgIntLit); okK && kLit.Val.IsInt64() && kLit.Val.Int64() > 0 {
			if d, okQ := parseQuadN(div.Left); okQ {
				g.rhsKind = "quad_div"
				g.rhsD = d
				g.rhsDivK = kLit.Val.Int64()
				return g, true
			}
		}
		return cgDegSumGoal{}, false
	}

	// Case 2: `hi` is `d * n * n`.
	if d, okQ := parseQuadN(hi); okQ {
		g.rhsKind = "quad"
		g.rhsD = d
		return g, true
	}

	// Case 3: `hi` is `d * n * n - subN * n`.
	if sub, ok := hi.(cgBin); ok && sub.Op == "-" {
		d, okQ := parseQuadN(sub.Left)
		if okQ {
			ra, okR := cgParseMultiAffine(sub.Right)
			if okR && len(ra.Coeffs) == 1 && ra.Coeffs[nName] > 0 && ra.Const == 0 {
				g.rhsKind = "simple_sub"
				g.rhsD = d
				g.rhsSubN = ra.Coeffs[nName]
				return g, true
			}
		}
	}

	// Case 4: `hi` is `[d *] n * (n - 1)` (in any factor order).
	if d, okS := cgParseSimpleProd(hi, nName); okS {
		g.rhsKind = "simple_prod"
		g.rhsD = d
		return g, true
	}

	return cgDegSumGoal{}, false
}

func cgParseSimpleProd(e cgExpr, nName string) (int64, bool) {
	// Flatten top-level `*` factors: must contain one `n`, one `n - 1`, and optional positive int constants.
	var factors []cgExpr
	var flat func(x cgExpr)
	flat = func(x cgExpr) {
		if b, ok := x.(cgBin); ok && b.Op == "*" {
			flat(b.Left)
			flat(b.Right)
			return
		}
		factors = append(factors, x)
	}
	flat(e)
	hasN := false
	hasNMinus1 := false
	coeff := int64(1)
	for _, f := range factors {
		if lit, ok := f.(cgIntLit); ok && lit.Val.IsInt64() && lit.Val.Sign() > 0 {
			coeff *= lit.Val.Int64()
			continue
		}
		if v, ok := f.(cgVar); ok && v.Name == nName && !hasN {
			hasN = true
			continue
		}
		if b, ok := f.(cgBin); ok && b.Op == "-" && !hasNMinus1 {
			if lv, ok1 := b.Left.(cgVar); ok1 && lv.Name == nName {
				if rl, ok2 := b.Right.(cgIntLit); ok2 && rl.Val.IsInt64() && rl.Val.Int64() == 1 {
					hasNMinus1 = true
					continue
				}
			}
		}
		return 0, false
	}
	return coeff, hasN && hasNMinus1
}

// cgGraphExtremalCheck verifies a degree-sum inequality on extremal finite graphs:
//   - For triangle-free graphs: complete bipartite K_{a, b} (degSum = 2*a*b) for n = 0..8
//   - For irreflexive graphs: complete simple graph K_n (degSum = n*(n-1)) for n = 0..8
//   - For unconstrained graphs: complete reflexive graph (degSum = n*n) for n = 0..8
func cgGraphExtremalCheck(g cgDegSumGoal, isTriFree, isIrrefl bool) bool {
	checkPoint := func(n, degSum int64) bool {
		lhs := g.degCoeff*degSum + g.addN*n + g.addConst
		var rhs int64
		switch g.rhsKind {
		case "quad":
			rhs = g.rhsD * n * n
		case "quad_div":
			rhs = (g.rhsD * n * n) / g.rhsDivK
		case "simple_prod":
			if n == 0 {
				rhs = 0
			} else {
				rhs = g.rhsD * n * (n - 1)
			}
		case "simple_sub":
			rhs = g.rhsD*n*n - g.rhsSubN*n
			if rhs < 0 {
				rhs = 0
			}
		default:
			return false
		}
		return lhs <= rhs
	}
	for n := int64(0); n <= 8; n++ {
		if isTriFree {
			a := n / 2
			b := n - a
			if !checkPoint(n, 2*a*b) {
				return false
			}
			if !checkPoint(n, 0) {
				return false
			}
		} else if isIrrefl {
			degSum := int64(0)
			if n > 0 {
				degSum = n * (n - 1)
			}
			if !checkPoint(n, degSum) || !checkPoint(n, 0) {
				return false
			}
		} else {
			if !checkPoint(n, n*n) || !checkPoint(n, 0) {
				return false
			}
		}
	}
	return true
}

func cgGraphHypNames(ctx *cgGraphCtx) []string {
	var out []string
	for _, it := range ctx.items {
		if !it.IsBinder {
			out = append(out, it.HypName)
		}
	}
	return out
}

func cgSynthGraphDegSumBound(ctx *cgGraphCtx, lo, hi cgExpr) (string, bool) {
	g, ok := cgParseDegSumGoal(lo, hi, ctx.adjName, ctx.nName)
	if !ok {
		return "", false
	}

	// Path 1: Mantel's Theorem (`2 * degSum ≤ n * n` and valid scalings/floor-divs)
	// when triangle-freeness is present.
	if ctx.triFree != nil && g.addN == 0 && (g.rhsKind == "quad" || g.rhsKind == "quad_div") {
		validMantel := false
		if g.rhsKind == "quad" && g.degCoeff <= 2*g.rhsD {
			validMantel = true
		} else if g.rhsKind == "quad_div" && g.degCoeff*g.rhsDivK <= 2*g.rhsD {
			validMantel = true
		}
		if validMantel && cgGraphExtremalCheck(g, true, true) {
			if proof, ok := cgEmitMantelProof(ctx, g, lo, hi); ok {
				return proof, true
			}
		}
		if !validMantel {
			return "", false
		}
	}

	// Path 2: Simple-graph degree-sum bound (`degSum ≤ n * (n - 1)` / `degSum + n ≤ n * n`)
	// requires irreflexivity (when tighter than `degSum ≤ n * n`).
	if ctx.irrefl != nil && cgGraphExtremalCheck(g, false, true) {
		validSimple := false
		switch g.rhsKind {
		case "quad":
			if g.degCoeff <= g.rhsD && g.addN <= g.rhsD {
				validSimple = true
			}
		case "simple_prod":
			if g.addN == 0 && g.degCoeff <= g.rhsD {
				validSimple = true
			}
		case "simple_sub":
			if g.degCoeff <= g.rhsD && g.addN+g.rhsSubN <= g.rhsD {
				validSimple = true
			}
		}
		if validSimple {
			return cgEmitSimpleDegSumProof(ctx, g, lo, hi), true
		}
	}

	// Path 3: Unconditional bound `c * degSum ≤ d * n * n` (with `c <= d`, `addN == 0`, no irrefl needed!).
	if g.rhsKind == "quad" && g.addN == 0 && g.degCoeff <= g.rhsD && cgGraphExtremalCheck(g, false, false) {
		return cgEmitUncondDegSumProof(ctx, g, lo, hi), true
	}

	return "", false
}

func cgEmitMantelProof(ctx *cgGraphCtx, g cgDegSumGoal, lo, hi cgExpr) (string, bool) {
	uVar := cgFresh(ctx.used, "_cg_u")
	vVar := cgFresh(ctx.used, "_cg_v")
	wVar := cgFresh(ctx.used, "_cg_w")
	mVar := cgFresh(ctx.used, "_cg_m")
	u0Var := cgFresh(ctx.used, "_cg_u0")
	hnVar := cgFresh(ctx.used, "_cg_hn")
	hmantelVar := cgFresh(ctx.used, "_cg_hmantel")

	tfLinesN, ok := ctx.emitTriFreeApply(uVar, vVar, wVar, "_hu_n", "_hv_n", "_hw_n", "_huv", "_h1")
	if !ok {
		return "", false
	}

	adj := ctx.adjName
	n := ctx.nName
	var lines []string
	if intro := cgIntroLine(ctx.items); intro != "" {
		lines = append(lines, intro)
	}
	sumLe, sumAdd, sumConst, sumLines := cgGraphSumHelperLines(ctx.used)
	lines = append(lines, sumLines...)

	lines = append(lines,
		fmt.Sprintf("have %s : 2 * noetherDegSum %s %s ≤ %s * %s := by", hmantelVar, adj, n, n, n),
		fmt.Sprintf("  cases %s : %s with", hnVar, n),
		"  | zero => simp [noetherDegSum, noetherSum]",
		fmt.Sprintf("  | succ %s =>", mVar),
		fmt.Sprintf("    have _hmax : ∀ (_q : Nat), _q ≤ %s + 1 → 0 < _q → ∃ %s : Nat, %s < _q ∧ ∀ %s : Nat, %s < _q → noetherDeg %s (%s + 1) %s ≤ noetherDeg %s (%s + 1) %s := by", mVar, u0Var, u0Var, vVar, vVar, adj, mVar, vVar, adj, mVar, u0Var),
		"      intro _q",
		"      induction _q with",
		"      | zero => intro _ _h0; omega",
		"      | succ _s _ihs =>",
		"        intro _hle _",
		"        cases _s with",
		"        | zero =>",
		fmt.Sprintf("          refine ⟨0, by omega, fun %s _hv => ?_⟩", vVar),
		fmt.Sprintf("          have _hv0 : %s = 0 := by omega", vVar),
		"          rw [_hv0]; exact Nat.le_refl _",
		"        | succ _sp =>",
		"          rcases _ihs (by omega) (by omega) with ⟨_u1, _hu1, _hmax1⟩",
		fmt.Sprintf("          by_cases _hcmp : noetherDeg %s (%s + 1) _u1 ≤ noetherDeg %s (%s + 1) (_sp + 1)", adj, mVar, adj, mVar),
		fmt.Sprintf("          · refine ⟨_sp + 1, by omega, fun %s _hv => ?_⟩", vVar),
		fmt.Sprintf("            by_cases _hveq : %s = _sp + 1", vVar),
		"            · subst _hveq; exact Nat.le_refl _",
		fmt.Sprintf("            · exact Nat.le_trans (_hmax1 %s (by omega)) _hcmp", vVar),
		fmt.Sprintf("          · refine ⟨_u1, by omega, fun %s _hv => ?_⟩", vVar),
		fmt.Sprintf("            by_cases _hveq : %s = _sp + 1", vVar),
		"            · subst _hveq; omega",
		fmt.Sprintf("            · exact _hmax1 %s (by omega)", vVar),
		fmt.Sprintf("    rcases _hmax (%s + 1) (Nat.le_refl _) (by omega) with ⟨%s, _hu0, _hmax_u0⟩", mVar, u0Var),
		fmt.Sprintf("    have _hedge : ∀ %s %s : Nat, %s < %s + 1 → %s < %s + 1 → %s %s %s = true → noetherDeg %s (%s + 1) %s + noetherDeg %s (%s + 1) %s ≤ %s + 1 := by", uVar, vVar, uVar, mVar, vVar, mVar, adj, uVar, vVar, adj, mVar, uVar, adj, mVar, vVar, mVar),
		fmt.Sprintf("      intro %s %s _hu _hv _huv", uVar, vVar),
		fmt.Sprintf("      have _hu_n : %s < %s := by omega", uVar, n),
		fmt.Sprintf("      have _hv_n : %s < %s := by omega", vVar, n),
		"      unfold noetherDeg",
		fmt.Sprintf("      rw [← %s]", sumAdd),
		fmt.Sprintf("      have _hpt := %s (fun %s => (if %s %s %s then 1 else 0) + (if %s %s %s then 1 else 0)) (fun _ => 1) (%s + 1) (fun %s _hw => by", sumLe, wVar, adj, uVar, wVar, adj, vVar, wVar, mVar, wVar),
		fmt.Sprintf("        have _hw_n : %s < %s := by omega", wVar, n),
		fmt.Sprintf("        cases _h1 : %s %s %s with", adj, uVar, wVar),
		fmt.Sprintf("        | false => cases %s %s %s <;> simp", adj, vVar, wVar),
		"        | true =>",
		fmt.Sprintf("          have _h2 : %s %s %s = false := by", adj, vVar, wVar),
	)
	for _, tl := range tfLinesN {
		lines = append(lines, "            "+tl)
	}
	lines = append(lines,
		"          simp [_h2])",
		fmt.Sprintf("      rw [%s] at _hpt", sumConst),
		"      omega",
		fmt.Sprintf("    have _hdle : noetherDeg %s (%s + 1) %s ≤ %s + 1 := by", adj, mVar, u0Var, mVar),
		"      unfold noetherDeg",
		fmt.Sprintf("      have _h := %s (fun %s => if %s %s %s then 1 else 0) (fun _ => 1) (%s + 1) (fun %s _ => by cases %s %s %s <;> simp)", sumLe, vVar, adj, u0Var, vVar, mVar, vVar, adj, u0Var, vVar),
		fmt.Sprintf("      rw [%s] at _h", sumConst),
		"      omega",
		fmt.Sprintf("    have _hpt_v : ∀ %s : Nat, %s < %s + 1 → noetherDeg %s (%s + 1) %s ≤ if %s %s %s then (%s + 1 - noetherDeg %s (%s + 1) %s) else noetherDeg %s (%s + 1) %s := by", vVar, vVar, mVar, adj, mVar, vVar, adj, u0Var, vVar, mVar, adj, mVar, u0Var, adj, mVar, u0Var),
		fmt.Sprintf("      intro %s _hv", vVar),
		fmt.Sprintf("      cases _huv : %s %s %s with", adj, u0Var, vVar),
		fmt.Sprintf("      | false => simp; exact _hmax_u0 %s _hv", vVar),
		fmt.Sprintf("      | true => simp; have _h := _hedge %s %s _hu0 _hv _huv; omega", u0Var, vVar),
		fmt.Sprintf("    have _hsum_split : ∀ (_a _b _q : Nat), noetherSum (fun %s => if %s %s %s then _a else _b) _q = noetherSum (fun %s => if %s %s %s then 1 else 0) _q * _a + (_q - noetherSum (fun %s => if %s %s %s then 1 else 0) _q) * _b := by", vVar, adj, u0Var, vVar, vVar, adj, u0Var, vVar, vVar, adj, u0Var, vVar),
		"      intro _a _b _q",
		"      induction _q with",
		"      | zero => simp [noetherSum]",
		"      | succ _s _ihs =>",
		fmt.Sprintf("        have _hcnts : noetherSum (fun %s => if %s %s %s then 1 else 0) _s ≤ _s := by", vVar, adj, u0Var, vVar),
		fmt.Sprintf("          have _h := %s (fun %s => if %s %s %s then 1 else 0) (fun _ => 1) _s (fun %s _ => by cases %s %s %s <;> simp)", sumLe, vVar, adj, u0Var, vVar, vVar, adj, u0Var, vVar),
		fmt.Sprintf("          rw [%s] at _h; omega", sumConst),
		"        simp only [noetherSum]",
		"        rw [_ihs]",
		fmt.Sprintf("        cases %s %s _s with", adj, u0Var),
		"        | true =>",
		"          simp only [↓reduceIte]",
		fmt.Sprintf("          have _hsub : _s + 1 - (noetherSum (fun %s => if %s %s %s then 1 else 0) _s + 1) = _s - noetherSum (fun %s => if %s %s %s then 1 else 0) _s := by omega", vVar, adj, u0Var, vVar, vVar, adj, u0Var, vVar),
		"          rw [_hsub, Nat.add_mul, Nat.one_mul]; omega",
		"        | false =>",
		"          simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]",
		fmt.Sprintf("          have _hsub : _s + 1 - noetherSum (fun %s => if %s %s %s then 1 else 0) _s = (_s - noetherSum (fun %s => if %s %s %s then 1 else 0) _s) + 1 := by omega", vVar, adj, u0Var, vVar, vVar, adj, u0Var, vVar),
		"          rw [_hsub, Nat.add_mul, Nat.one_mul]; omega",
		fmt.Sprintf("    have _hbound : noetherDegSum %s (%s + 1) ≤ noetherSum (fun %s => if %s %s %s then (%s + 1 - noetherDeg %s (%s + 1) %s) else noetherDeg %s (%s + 1) %s) (%s + 1) := by", adj, mVar, vVar, adj, u0Var, vVar, mVar, adj, mVar, u0Var, adj, mVar, u0Var, mVar),
		"      unfold noetherDegSum",
		fmt.Sprintf("      exact %s _ _ (%s + 1) _hpt_v", sumLe, mVar),
		"    rw [_hsum_split] at _hbound",
		fmt.Sprintf("    have _hdef : noetherSum (fun %s => if %s %s %s then 1 else 0) (%s + 1) = noetherDeg %s (%s + 1) %s := rfl", vVar, adj, u0Var, vVar, mVar, adj, mVar, u0Var),
		"    rw [_hdef] at _hbound",
		"    have _hamgm : ∀ _x _y : Nat, 4 * (_x * _y) ≤ (_x + _y) * (_x + _y) := by",
		"      intro _x _y",
		"      rcases Nat.le_total _x _y with _h | _h",
		"      · obtain ⟨_t, rfl⟩ := Nat.exists_eq_add_of_le _h",
		"        have _h1 : (_x + (_x + _t)) * (_x + (_x + _t)) = 4 * (_x * (_x + _t)) + _t * _t := by",
		"          simp only [Nat.add_mul, Nat.mul_add, Nat.mul_comm _t _x]; omega",
		"        omega",
		"      · obtain ⟨_t, rfl⟩ := Nat.exists_eq_add_of_le _h",
		"        have _h1 : (_y + _t + _y) * (_y + _t + _y) = 4 * ((_y + _t) * _y) + _t * _t := by",
		"          simp only [Nat.add_mul, Nat.mul_add, Nat.mul_comm _t _y]; omega",
		"        omega",
		fmt.Sprintf("    have _hq := _hamgm (noetherDeg %s (%s + 1) %s) (%s + 1 - noetherDeg %s (%s + 1) %s)", adj, mVar, u0Var, mVar, adj, mVar, u0Var),
		fmt.Sprintf("    have _hsum_xy : noetherDeg %s (%s + 1) %s + (%s + 1 - noetherDeg %s (%s + 1) %s) = %s + 1 := by omega", adj, mVar, u0Var, mVar, adj, mVar, u0Var, mVar),
		"    rw [_hsum_xy] at _hq",
		fmt.Sprintf("    have _hcomm : (%s + 1 - noetherDeg %s (%s + 1) %s) * noetherDeg %s (%s + 1) %s = noetherDeg %s (%s + 1) %s * (%s + 1 - noetherDeg %s (%s + 1) %s) := Nat.mul_comm _ _", mVar, adj, mVar, u0Var, adj, mVar, u0Var, adj, mVar, u0Var, mVar, adj, mVar, u0Var),
		"    rw [_hcomm] at _hbound",
		"    omega",
	)

	clearList := append(cgGraphHypNames(ctx), sumLe, sumAdd, sumConst, hmantelVar)
	clearCmd := "clear " + strings.Join(clearList, " ")
	loCanon := fmt.Sprintf("%d * noetherDegSum %s %s", g.degCoeff, adj, n)
	var hiCanon string
	if g.rhsKind == "quad_div" {
		hiCanon = fmt.Sprintf("(%d * (%s * %s)) / %d", g.rhsD, n, n, g.rhsDivK)
	} else {
		hiCanon = fmt.Sprintf("%d * (%s * %s)", g.rhsD, n, n)
	}
	lines = append(lines,
		fmt.Sprintf("have _cg_hlo : (%s) = %s := by %s; grind", cgRenderExpr(lo), loCanon, clearCmd),
		fmt.Sprintf("have _cg_hhi : (%s) = %s := by %s; grind", cgRenderExpr(hi), hiCanon, clearCmd),
		"rw [_cg_hlo, _cg_hhi]",
		"omega",
	)
	return strings.Join(lines, "\n"), true
}

func cgEmitSimpleDegSumProof(ctx *cgGraphCtx, g cgDegSumGoal, lo, hi cgExpr) string {
	adj := ctx.adjName
	n := ctx.nName
	var lines []string
	if intro := cgIntroLine(ctx.items); intro != "" {
		lines = append(lines, intro)
	}
	sumLe, sumAdd, sumConst, sumLines := cgGraphSumHelperLines(ctx.used)
	lines = append(lines, sumLines...)
	lines = append(lines, cgIrreflDegLemmaLines(ctx, sumLe, sumConst)...)
	lines = append(lines,
		fmt.Sprintf("have _cg_hsimple : noetherDegSum %s %s ≤ %s * (%s - 1) := by", adj, n, n, n),
		"  unfold noetherDegSum",
		fmt.Sprintf("  have _h := %s (fun _u => noetherDeg %s %s _u) (fun _ => %s - 1) %s (fun _u _hu => by have _hd := _cg_hdeg_irrefl %s _u (Nat.le_refl _) _hu; omega)", sumLe, adj, n, n, n, n),
		fmt.Sprintf("  rw [%s] at _h", sumConst),
		"  exact _h",
		fmt.Sprintf("have _cg_hnn : %s * %s = %s * (%s - 1) + %s := by", n, n, n, n, n),
		fmt.Sprintf("  cases %s with", n),
		"  | zero => rfl",
		"  | succ _k => simp [Nat.mul_succ]",
	)

	clearList := append(cgGraphHypNames(ctx), sumLe, sumAdd, sumConst, "_cg_hdeg_irrefl", "_cg_hsimple")
	clearCmd := "clear " + strings.Join(clearList, " ")
	loCanon := fmt.Sprintf("%d * noetherDegSum %s %s + %d * %s", g.degCoeff, adj, n, g.addN, n)
	var hiCanon string
	switch g.rhsKind {
	case "simple_prod":
		hiCanon = fmt.Sprintf("%d * (%s * (%s - 1)) + 0 * %s", g.rhsD, n, n, n)
	case "simple_sub":
		hiCanon = fmt.Sprintf("%d * (%s * (%s - 1)) + %d * %s", g.rhsD, n, n, g.rhsD-g.rhsSubN, n)
	default:
		hiCanon = fmt.Sprintf("%d * (%s * (%s - 1)) + %d * %s", g.rhsD, n, n, g.rhsD, n)
	}
	lines = append(lines,
		fmt.Sprintf("have _cg_hlo : (%s) = %s := by %s _cg_hnn; grind", cgRenderExpr(lo), loCanon, clearCmd),
		fmt.Sprintf("have _cg_hhi : (%s) = %s := by %s; grind", cgRenderExpr(hi), hiCanon, clearCmd),
		"rw [_cg_hlo, _cg_hhi]",
		"omega",
	)
	return strings.Join(lines, "\n")
}

func cgEmitUncondDegSumProof(ctx *cgGraphCtx, g cgDegSumGoal, lo, hi cgExpr) string {
	adj := ctx.adjName
	n := ctx.nName
	var lines []string
	if intro := cgIntroLine(ctx.items); intro != "" {
		lines = append(lines, intro)
	}
	sumLe, sumAdd, sumConst, sumLines := cgGraphSumHelperLines(ctx.used)
	lines = append(lines, sumLines...)
	lines = append(lines,
		fmt.Sprintf("have _cg_huncond : noetherDegSum %s %s ≤ %s * %s := by", adj, n, n, n),
		"  unfold noetherDegSum",
		fmt.Sprintf("  have _h := %s (fun _u => noetherDeg %s %s _u) (fun _ => %s) %s (fun _u _ => by unfold noetherDeg; have _hd := %s (fun _v => if %s _u _v then 1 else 0) (fun _ => 1) %s (fun _v _ => by cases %s _u _v <;> simp); rw [%s] at _hd; omega)", sumLe, adj, n, n, n, sumLe, adj, n, adj, sumConst),
		fmt.Sprintf("  rw [%s] at _h", sumConst),
		"  exact _h",
	)
	clearList := append(cgGraphHypNames(ctx), sumLe, sumAdd, sumConst, "_cg_huncond")
	clearCmd := "clear " + strings.Join(clearList, " ")
	loCanon := fmt.Sprintf("%d * noetherDegSum %s %s", g.degCoeff, adj, n)
	hiCanon := fmt.Sprintf("%d * (%s * %s)", g.rhsD, n, n)
	lines = append(lines,
		fmt.Sprintf("have _cg_hlo : (%s) = %s := by %s; grind", cgRenderExpr(lo), loCanon, clearCmd),
		fmt.Sprintf("have _cg_hhi : (%s) = %s := by %s; grind", cgRenderExpr(hi), hiCanon, clearCmd),
		"rw [_cg_hlo, _cg_hhi]",
		"omega",
	)
	return strings.Join(lines, "\n")
}
