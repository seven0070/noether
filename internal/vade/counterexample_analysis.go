package vade

import (
	"errors"
	"fmt"
	"math/big"
	"sort"
	"strconv"
	"strings"
	"unicode"
	"unicode/utf8"
)

// HuntAnalysisAndBitVecCounterexample searches for Lean-verifiable counterexamples across
// three mathematical domains in pure core Lean 4.37.1:
//  1. False epsilon-N / epsilon-delta limits, uniform continuity, derivatives, and
//     contraction / fixed-point claims over Rat.
//  2. False Complex / Gaussian (Q(i) / Z[i]) algebraic & division-by-zero traps over Rat / Int.
//  3. False BitVec w hardware & modular bitwise identities (both fixed-width and polymorphic w).
//
// When Found is true, CustomTactics contains pure core Lean 4.37.1 refutation tactics
// compatible with VerifyCounterexampleInLean (0 sorryAx, 0 ofReduceBool, 0 Mathlib).
func HuntAnalysisAndBitVecCounterexample(stmt string) CounterexampleResult {
	s := strings.TrimSpace(stmt)
	if s == "" {
		return CounterexampleResult{}
	}
	anySupported := false

	// 1. BitVec hardware & modular bitwise traps.
	if strings.Contains(s, "BitVec") {
		res := acxHuntBitVec(s)
		if res.Found {
			return res
		}
		if res.Supported {
			anySupported = true
		}
	}

	// 2. Analysis traps over Rat (epsilon-N limits, non-uniform continuity,
	//    epsilon-delta derivatives, contraction / higher-order Rat -> Rat traps).
	if strings.Contains(s, "Rat") {
		res := acxHuntAnalysis(s)
		if res.Found {
			return res
		}
		if res.Supported {
			anySupported = true
		}
	}

	// 3. Universal Complex / Gaussian (Q(i) / Z[i]) traps over Rat / Int / pairs.
	if strings.Contains(s, "Rat") || strings.Contains(s, "Int") {
		res := acxHuntComplexGaussian(s)
		if res.Found {
			return res
		}
		if res.Supported {
			anySupported = true
		}
	}

	return CounterexampleResult{Supported: anySupported}
}

// ===========================================================================
// Shared Lexer & AST for Analysis, Complex/Gaussian, and BitVec Expressions
// ===========================================================================

type acxTokKind int

const (
	acxTokEOF acxTokKind = iota
	acxTokIdent
	acxTokInt
	acxTokLParen
	acxTokRParen
	acxTokLBrace
	acxTokRBrace
	acxTokLBracket
	acxTokRBracket
	acxTokColon
	acxTokComma
	acxTokSemi
	acxTokDot
	acxTokHash
	acxTokAssign
	acxTokForall
	acxTokExists
	acxTokArrow
	acxTokFatArrow
	acxTokIff
	acxTokAnd
	acxTokOr
	acxTokNot
	acxTokBoolAnd
	acxTokBoolOr
	acxTokBoolEq
	acxTokBangEq
	acxTokBang
	acxTokEq
	acxTokNeq
	acxTokLt
	acxTokLe
	acxTokGt
	acxTokGe
	acxTokPlus
	acxTokMinus
	acxTokStar
	acxTokSlash
	acxTokPercent
	acxTokCaret
	acxTokUpArrow
	acxTokTimes // ×
	acxTokBVAnd // &&&
	acxTokBVOr  // |||
	acxTokBVXor // ^^^
	acxTokBVNot // ~~~
	acxTokShl   // <<<
	acxTokShr   // >>>
	acxTokAppend
	acxTokPipe
)

type acxTok struct {
	kind acxTokKind
	text string
	pos  int
}

func acxIsIdentStart(r rune) bool {
	if r == '_' {
		return true
	}
	if unicode.IsLetter(r) {
		return true
	}
	return false
}

func acxIsIdentCont(r rune) bool {
	if acxIsIdentStart(r) || unicode.IsDigit(r) || r == '\'' {
		return true
	}
	// Subscript digits/letters sometimes used in math identifiers.
	if r >= 0x2080 && r <= 0x209C {
		return true
	}
	return false
}

func acxLex(src string) ([]acxTok, error) {
	var toks []acxTok
	for i := 0; i < len(src); {
		r, w := utf8.DecodeRuneInString(src[i:])
		if unicode.IsSpace(r) {
			i += w
			continue
		}
		// Line comments --
		if strings.HasPrefix(src[i:], "--") {
			for i < len(src) && src[i] != '\n' {
				i++
			}
			continue
		}
		pos := i
		switch r {
		case '∀':
			toks = append(toks, acxTok{acxTokForall, "∀", pos})
			i += w
			continue
		case '∃':
			toks = append(toks, acxTok{acxTokExists, "∃", pos})
			i += w
			continue
		case '→':
			toks = append(toks, acxTok{acxTokArrow, "→", pos})
			i += w
			continue
		case '↔':
			toks = append(toks, acxTok{acxTokIff, "↔", pos})
			i += w
			continue
		case '∧':
			toks = append(toks, acxTok{acxTokAnd, "∧", pos})
			i += w
			continue
		case '∨':
			toks = append(toks, acxTok{acxTokOr, "∨", pos})
			i += w
			continue
		case '¬':
			toks = append(toks, acxTok{acxTokNot, "¬", pos})
			i += w
			continue
		case '≠':
			toks = append(toks, acxTok{acxTokNeq, "≠", pos})
			i += w
			continue
		case '≤':
			toks = append(toks, acxTok{acxTokLe, "≤", pos})
			i += w
			continue
		case '≥':
			toks = append(toks, acxTok{acxTokGe, "≥", pos})
			i += w
			continue
		case '↑':
			toks = append(toks, acxTok{acxTokUpArrow, "↑", pos})
			i += w
			continue
		case '×':
			toks = append(toks, acxTok{acxTokTimes, "×", pos})
			i += w
			continue
		}

		rest := src[i:]
		switch {
		case strings.HasPrefix(rest, "&&&"):
			toks = append(toks, acxTok{acxTokBVAnd, "&&&", pos})
			i += 3
			continue
		case strings.HasPrefix(rest, "|||"):
			toks = append(toks, acxTok{acxTokBVOr, "|||", pos})
			i += 3
			continue
		case strings.HasPrefix(rest, "^^^"):
			toks = append(toks, acxTok{acxTokBVXor, "^^^", pos})
			i += 3
			continue
		case strings.HasPrefix(rest, "~~~"):
			toks = append(toks, acxTok{acxTokBVNot, "~~~", pos})
			i += 3
			continue
		case strings.HasPrefix(rest, "<<<"):
			toks = append(toks, acxTok{acxTokShl, "<<<", pos})
			i += 3
			continue
		case strings.HasPrefix(rest, ">>>"):
			toks = append(toks, acxTok{acxTokShr, ">>>", pos})
			i += 3
			continue
		case strings.HasPrefix(rest, "<->"):
			toks = append(toks, acxTok{acxTokIff, "<->", pos})
			i += 3
			continue
		case strings.HasPrefix(rest, "->"):
			toks = append(toks, acxTok{acxTokArrow, "->", pos})
			i += 2
			continue
		case strings.HasPrefix(rest, "=>"):
			toks = append(toks, acxTok{acxTokFatArrow, "=>", pos})
			i += 2
			continue
		case strings.HasPrefix(rest, ":="):
			toks = append(toks, acxTok{acxTokAssign, ":=", pos})
			i += 2
			continue
		case strings.HasPrefix(rest, `/\`):
			toks = append(toks, acxTok{acxTokAnd, `/\`, pos})
			i += 2
			continue
		case strings.HasPrefix(rest, `\/`):
			toks = append(toks, acxTok{acxTokOr, `\/`, pos})
			i += 2
			continue
		case strings.HasPrefix(rest, "&&"):
			toks = append(toks, acxTok{acxTokBoolAnd, "&&", pos})
			i += 2
			continue
		case strings.HasPrefix(rest, "||"):
			toks = append(toks, acxTok{acxTokBoolOr, "||", pos})
			i += 2
			continue
		case strings.HasPrefix(rest, "=="):
			toks = append(toks, acxTok{acxTokBoolEq, "==", pos})
			i += 2
			continue
		case strings.HasPrefix(rest, "!="):
			toks = append(toks, acxTok{acxTokBangEq, "!=", pos})
			i += 2
			continue
		case strings.HasPrefix(rest, "<="):
			toks = append(toks, acxTok{acxTokLe, "<=", pos})
			i += 2
			continue
		case strings.HasPrefix(rest, ">="):
			toks = append(toks, acxTok{acxTokGe, ">=", pos})
			i += 2
			continue
		case strings.HasPrefix(rest, "++"):
			toks = append(toks, acxTok{acxTokAppend, "++", pos})
			i += 2
			continue
		}

		c := src[i]
		switch c {
		case '(':
			toks = append(toks, acxTok{acxTokLParen, "(", pos})
			i++
			continue
		case ')':
			toks = append(toks, acxTok{acxTokRParen, ")", pos})
			i++
			continue
		case '{':
			toks = append(toks, acxTok{acxTokLBrace, "{", pos})
			i++
			continue
		case '}':
			toks = append(toks, acxTok{acxTokRBrace, "}", pos})
			i++
			continue
		case '[':
			toks = append(toks, acxTok{acxTokLBracket, "[", pos})
			i++
			continue
		case ']':
			toks = append(toks, acxTok{acxTokRBracket, "]", pos})
			i++
			continue
		case ':':
			toks = append(toks, acxTok{acxTokColon, ":", pos})
			i++
			continue
		case ',':
			toks = append(toks, acxTok{acxTokComma, ",", pos})
			i++
			continue
		case ';':
			toks = append(toks, acxTok{acxTokSemi, ";", pos})
			i++
			continue
		case '.':
			toks = append(toks, acxTok{acxTokDot, ".", pos})
			i++
			continue
		case '#':
			toks = append(toks, acxTok{acxTokHash, "#", pos})
			i++
			continue
		case '=':
			toks = append(toks, acxTok{acxTokEq, "=", pos})
			i++
			continue
		case '<':
			toks = append(toks, acxTok{acxTokLt, "<", pos})
			i++
			continue
		case '>':
			toks = append(toks, acxTok{acxTokGt, ">", pos})
			i++
			continue
		case '+':
			toks = append(toks, acxTok{acxTokPlus, "+", pos})
			i++
			continue
		case '-':
			toks = append(toks, acxTok{acxTokMinus, "-", pos})
			i++
			continue
		case '*':
			toks = append(toks, acxTok{acxTokStar, "*", pos})
			i++
			continue
		case '/':
			toks = append(toks, acxTok{acxTokSlash, "/", pos})
			i++
			continue
		case '%':
			toks = append(toks, acxTok{acxTokPercent, "%", pos})
			i++
			continue
		case '^':
			toks = append(toks, acxTok{acxTokCaret, "^", pos})
			i++
			continue
		case '!':
			toks = append(toks, acxTok{acxTokBang, "!", pos})
			i++
			continue
		case '|':
			toks = append(toks, acxTok{acxTokPipe, "|", pos})
			i++
			continue
		}

		// Integer literal (decimal, 0x..., 0b...).
		if c >= '0' && c <= '9' {
			start := i
			if c == '0' && i+1 < len(src) && (src[i+1] == 'x' || src[i+1] == 'X') {
				i += 2
				for i < len(src) && ((src[i] >= '0' && src[i] <= '9') || (src[i] >= 'a' && src[i] <= 'f') || (src[i] >= 'A' && src[i] <= 'F') || src[i] == '_') {
					i++
				}
			} else if c == '0' && i+1 < len(src) && (src[i+1] == 'b' || src[i+1] == 'B') {
				i += 2
				for i < len(src) && (src[i] == '0' || src[i] == '1' || src[i] == '_') {
					i++
				}
			} else {
				for i < len(src) && ((src[i] >= '0' && src[i] <= '9') || src[i] == '_') {
					i++
				}
			}
			toks = append(toks, acxTok{acxTokInt, strings.ReplaceAll(src[start:i], "_", ""), pos})
			continue
		}

		// Identifier (including dotted names like BitVec.ult, Rat.abs).
		if acxIsIdentStart(r) {
			start := i
			i += w
			for i < len(src) {
				nr, nw := utf8.DecodeRuneInString(src[i:])
				if acxIsIdentCont(nr) {
					i += nw
					continue
				}
				break
			}
			ident := src[start:i]
			switch ident {
			case "forall":
				toks = append(toks, acxTok{acxTokForall, ident, pos})
			case "exists":
				toks = append(toks, acxTok{acxTokExists, ident, pos})
			case "Not":
				toks = append(toks, acxTok{acxTokNot, ident, pos})
			default:
				toks = append(toks, acxTok{acxTokIdent, ident, pos})
			}
			continue
		}

		return nil, fmt.Errorf("acx: unexpected character %q at %d", r, i)
	}
	toks = append(toks, acxTok{acxTokEOF, "", len(src)})
	return toks, nil
}

// acxExprKind enumerates AST node kinds.
type acxExprKind int

const (
	acxExprInt acxExprKind = iota
	acxExprBool
	acxExprVar
	acxExprPair
	acxExprProj // expr.1, expr.2, expr.toNat, expr.toInt, expr.msb, etc.
	acxExprUnary
	acxExprBin
	acxExprBVLit // val#width
	acxExprCall
	acxExprIf
	acxExprLet
	acxExprLam
	acxExprForall
	acxExprExists
	acxExprCast // (expr : Type)
)

type acxBinder struct {
	name     string
	typ      string
	implicit bool
}

type acxExpr struct {
	kind    acxExprKind
	text    string // ident, op, field, cast type
	intVal  *big.Int
	boolVal bool
	left    *acxExpr
	right   *acxExpr
	cond    *acxExpr
	args    []*acxExpr
	binders []acxBinder
	body    *acxExpr
}

type acxParser struct {
	toks []acxTok
	pos  int
}

func (p *acxParser) peek() acxTok {
	if p.pos >= len(p.toks) {
		return acxTok{kind: acxTokEOF}
	}
	return p.toks[p.pos]
}

func (p *acxParser) peekAt(off int) acxTok {
	idx := p.pos + off
	if idx < 0 || idx >= len(p.toks) {
		return acxTok{kind: acxTokEOF}
	}
	return p.toks[idx]
}

func (p *acxParser) next() acxTok {
	t := p.peek()
	if p.pos < len(p.toks) {
		p.pos++
	}
	return t
}

func (p *acxParser) parseTypeString() (string, error) {
	// Parses a Lean type expression up to ')', '}', ',', ':=', '=>'.
	var parts []string
	depth := 0
	for {
		t := p.peek()
		if t.kind == acxTokEOF {
			break
		}
		if depth == 0 {
			if t.kind == acxTokRParen || t.kind == acxTokRBrace || t.kind == acxTokComma || t.kind == acxTokAssign || t.kind == acxTokFatArrow || t.kind == acxTokSemi {
				break
			}
		}
		if t.kind == acxTokLParen || t.kind == acxTokLBrace || t.kind == acxTokLBracket {
			depth++
		} else if t.kind == acxTokRParen || t.kind == acxTokRBrace || t.kind == acxTokRBracket {
			if depth == 0 {
				break
			}
			depth--
		}
		parts = append(parts, p.next().text)
	}
	res := strings.TrimSpace(strings.Join(parts, " "))
	if res == "" {
		return "", errors.New("acx: empty type")
	}
	return res, nil
}

func (p *acxParser) parseBinders(stopAtComma bool) ([]acxBinder, error) {
	var binders []acxBinder
	for {
		t := p.peek()
		if t.kind == acxTokEOF {
			break
		}
		if stopAtComma && t.kind == acxTokComma {
			p.next()
			break
		}
		if !stopAtComma && t.kind == acxTokFatArrow {
			p.next()
			break
		}
		if t.kind == acxTokLParen || t.kind == acxTokLBrace {
			implicit := t.kind == acxTokLBrace
			closeKind := acxTokRParen
			if implicit {
				closeKind = acxTokRBrace
			}
			p.next()
			var names []string
			for p.peek().kind == acxTokIdent {
				names = append(names, p.next().text)
			}
			typ := ""
			if p.peek().kind == acxTokColon {
				p.next()
				var err error
				typ, err = p.parseTypeString()
				if err != nil {
					return nil, err
				}
			}
			if p.peek().kind != closeKind {
				return nil, fmt.Errorf("acx: expected closing binder bracket, got %q", p.peek().text)
			}
			p.next()
			for _, nm := range names {
				binders = append(binders, acxBinder{name: nm, typ: typ, implicit: implicit})
			}
			continue
		}
		if t.kind == acxTokIdent {
			var names []string
			for p.peek().kind == acxTokIdent {
				names = append(names, p.next().text)
			}
			typ := ""
			if p.peek().kind == acxTokColon {
				p.next()
				var err error
				typ, err = p.parseTypeString()
				if err != nil {
					return nil, err
				}
			}
			for _, nm := range names {
				binders = append(binders, acxBinder{name: nm, typ: typ})
			}
			continue
		}
		break
	}
	if len(binders) == 0 {
		return nil, errors.New("acx: expected binder")
	}
	return binders, nil
}

func (p *acxParser) parseExpr() (*acxExpr, error) {
	t := p.peek()
	switch t.kind {
	case acxTokIdent:
		if t.text == "let" {
			return p.parseLet()
		}
		if t.text == "fun" {
			return p.parseLam()
		}
		if t.text == "if" {
			return p.parseIf()
		}
	case acxTokForall:
		p.next()
		binders, err := p.parseBinders(true)
		if err != nil {
			return nil, err
		}
		body, err := p.parseExpr()
		if err != nil {
			return nil, err
		}
		return &acxExpr{kind: acxExprForall, binders: binders, body: body}, nil
	case acxTokExists:
		p.next()
		binders, err := p.parseBinders(true)
		if err != nil {
			return nil, err
		}
		body, err := p.parseExpr()
		if err != nil {
			return nil, err
		}
		return &acxExpr{kind: acxExprExists, binders: binders, body: body}, nil
	}
	return p.parseIff()
}

func (p *acxParser) parseLet() (*acxExpr, error) {
	p.next() // consume "let"
	if p.peek().kind == acxTokIdent && p.peek().text == "rec" {
		return nil, errors.New("acx: let rec not supported in analysis/bitvec parser")
	}
	if p.peek().kind != acxTokIdent {
		return nil, fmt.Errorf("acx: expected ident after let, got %q", p.peek().text)
	}
	name := p.next().text
	// Optional parameters before := (e.g. let f (x : Rat) : Rat := ...).
	var params []acxBinder
	for p.peek().kind == acxTokLParen || (p.peek().kind == acxTokIdent && p.peek().text != ":=") {
		if p.peek().kind == acxTokLParen {
			p.next()
			var pnames []string
			for p.peek().kind == acxTokIdent {
				pnames = append(pnames, p.next().text)
			}
			ptyp := ""
			if p.peek().kind == acxTokColon {
				p.next()
				var err error
				ptyp, err = p.parseTypeString()
				if err != nil {
					return nil, err
				}
			}
			if p.peek().kind != acxTokRParen {
				return nil, errors.New("acx: expected ) in let param")
			}
			p.next()
			for _, pn := range pnames {
				params = append(params, acxBinder{name: pn, typ: ptyp})
			}
		} else {
			params = append(params, acxBinder{name: p.next().text})
		}
	}
	// Optional return type annotation : T
	if p.peek().kind == acxTokColon {
		p.next()
		if _, err := p.parseTypeString(); err != nil {
			return nil, err
		}
	}
	if p.peek().kind != acxTokAssign {
		return nil, fmt.Errorf("acx: expected := in let %s, got %q", name, p.peek().text)
	}
	p.next()
	val, err := p.parseExpr()
	if err != nil {
		return nil, err
	}
	if len(params) > 0 {
		val = &acxExpr{kind: acxExprLam, binders: params, body: val}
	}
	if p.peek().kind == acxTokSemi {
		p.next()
	}
	body, err := p.parseExpr()
	if err != nil {
		return nil, err
	}
	return &acxExpr{kind: acxExprLet, text: name, left: val, body: body}, nil
}

func (p *acxParser) parseLam() (*acxExpr, error) {
	p.next() // consume "fun"
	binders, err := p.parseBinders(false)
	if err != nil {
		return nil, err
	}
	body, err := p.parseExpr()
	if err != nil {
		return nil, err
	}
	return &acxExpr{kind: acxExprLam, binders: binders, body: body}, nil
}

func (p *acxParser) parseIf() (*acxExpr, error) {
	p.next() // consume "if"
	cond, err := p.parseExpr()
	if err != nil {
		return nil, err
	}
	if p.peek().kind != acxTokIdent || p.peek().text != "then" {
		return nil, fmt.Errorf("acx: expected then, got %q", p.peek().text)
	}
	p.next()
	thenBr, err := p.parseExpr()
	if err != nil {
		return nil, err
	}
	if p.peek().kind != acxTokIdent || p.peek().text != "else" {
		return nil, fmt.Errorf("acx: expected else, got %q", p.peek().text)
	}
	p.next()
	elseBr, err := p.parseExpr()
	if err != nil {
		return nil, err
	}
	return &acxExpr{kind: acxExprIf, cond: cond, left: thenBr, right: elseBr}, nil
}

func (p *acxParser) parseIff() (*acxExpr, error) {
	lhs, err := p.parseImpl()
	if err != nil {
		return nil, err
	}
	for p.peek().kind == acxTokIff {
		p.next()
		rhs, err := p.parseImpl()
		if err != nil {
			return nil, err
		}
		lhs = &acxExpr{kind: acxExprBin, text: "↔", left: lhs, right: rhs}
	}
	return lhs, nil
}

func (p *acxParser) parseImpl() (*acxExpr, error) {
	lhs, err := p.parseOr()
	if err != nil {
		return nil, err
	}
	if p.peek().kind == acxTokArrow {
		p.next()
		rhs, err := p.parseExpr()
		if err != nil {
			return nil, err
		}
		return &acxExpr{kind: acxExprBin, text: "→", left: lhs, right: rhs}, nil
	}
	return lhs, nil
}

func (p *acxParser) parseOr() (*acxExpr, error) {
	lhs, err := p.parseAnd()
	if err != nil {
		return nil, err
	}
	for p.peek().kind == acxTokOr || p.peek().kind == acxTokBoolOr {
		op := p.next().text
		if op == `\/` {
			op = "∨"
		}
		rhs, err := p.parseAnd()
		if err != nil {
			return nil, err
		}
		lhs = &acxExpr{kind: acxExprBin, text: op, left: lhs, right: rhs}
	}
	return lhs, nil
}

func (p *acxParser) parseAnd() (*acxExpr, error) {
	lhs, err := p.parseNot()
	if err != nil {
		return nil, err
	}
	for p.peek().kind == acxTokAnd || p.peek().kind == acxTokBoolAnd {
		op := p.next().text
		if op == `/\` {
			op = "∧"
		}
		rhs, err := p.parseNot()
		if err != nil {
			return nil, err
		}
		lhs = &acxExpr{kind: acxExprBin, text: op, left: lhs, right: rhs}
	}
	return lhs, nil
}

func (p *acxParser) parseNot() (*acxExpr, error) {
	if p.peek().kind == acxTokForall {
		p.next()
		binders, err := p.parseBinders(true)
		if err != nil {
			return nil, err
		}
		body, err := p.parseExpr()
		if err != nil {
			return nil, err
		}
		return &acxExpr{kind: acxExprForall, binders: binders, body: body}, nil
	}
	if p.peek().kind == acxTokExists {
		p.next()
		binders, err := p.parseBinders(true)
		if err != nil {
			return nil, err
		}
		body, err := p.parseExpr()
		if err != nil {
			return nil, err
		}
		return &acxExpr{kind: acxExprExists, binders: binders, body: body}, nil
	}
	if p.peek().kind == acxTokNot || p.peek().kind == acxTokBang {
		op := p.next().text
		sub, err := p.parseNot()
		if err != nil {
			return nil, err
		}
		return &acxExpr{kind: acxExprUnary, text: op, left: sub}, nil
	}
	return p.parseCmp()
}

func (p *acxParser) parseCmp() (*acxExpr, error) {
	lhs, err := p.parseBVOr()
	if err != nil {
		return nil, err
	}
	switch p.peek().kind {
	case acxTokEq, acxTokNeq, acxTokLt, acxTokLe, acxTokGt, acxTokGe, acxTokBoolEq, acxTokBangEq:
		op := p.next().text
		switch op {
		case "<=":
			op = "≤"
		case ">=":
			op = "≥"
		case "!=":
			op = "≠"
		}
		rhs, err := p.parseBVOr()
		if err != nil {
			return nil, err
		}
		return &acxExpr{kind: acxExprBin, text: op, left: lhs, right: rhs}, nil
	}
	return lhs, nil
}

func (p *acxParser) parseBVOr() (*acxExpr, error) {
	lhs, err := p.parseBVXor()
	if err != nil {
		return nil, err
	}
	for p.peek().kind == acxTokBVOr {
		p.next()
		rhs, err := p.parseBVXor()
		if err != nil {
			return nil, err
		}
		lhs = &acxExpr{kind: acxExprBin, text: "|||", left: lhs, right: rhs}
	}
	return lhs, nil
}

func (p *acxParser) parseBVXor() (*acxExpr, error) {
	lhs, err := p.parseBVAnd()
	if err != nil {
		return nil, err
	}
	for p.peek().kind == acxTokBVXor {
		p.next()
		rhs, err := p.parseBVAnd()
		if err != nil {
			return nil, err
		}
		lhs = &acxExpr{kind: acxExprBin, text: "^^^", left: lhs, right: rhs}
	}
	return lhs, nil
}

func (p *acxParser) parseBVAnd() (*acxExpr, error) {
	lhs, err := p.parseAdd()
	if err != nil {
		return nil, err
	}
	for p.peek().kind == acxTokBVAnd {
		p.next()
		rhs, err := p.parseAdd()
		if err != nil {
			return nil, err
		}
		lhs = &acxExpr{kind: acxExprBin, text: "&&&", left: lhs, right: rhs}
	}
	return lhs, nil
}

func (p *acxParser) parseAdd() (*acxExpr, error) {
	lhs, err := p.parseMul()
	if err != nil {
		return nil, err
	}
	for p.peek().kind == acxTokPlus || p.peek().kind == acxTokMinus || p.peek().kind == acxTokAppend {
		op := p.next().text
		rhs, err := p.parseMul()
		if err != nil {
			return nil, err
		}
		lhs = &acxExpr{kind: acxExprBin, text: op, left: lhs, right: rhs}
	}
	return lhs, nil
}

func (p *acxParser) parseMul() (*acxExpr, error) {
	lhs, err := p.parseShift()
	if err != nil {
		return nil, err
	}
	for p.peek().kind == acxTokStar || p.peek().kind == acxTokSlash || p.peek().kind == acxTokPercent {
		op := p.next().text
		rhs, err := p.parseShift()
		if err != nil {
			return nil, err
		}
		lhs = &acxExpr{kind: acxExprBin, text: op, left: lhs, right: rhs}
	}
	return lhs, nil
}

func (p *acxParser) parseShift() (*acxExpr, error) {
	lhs, err := p.parseUnary()
	if err != nil {
		return nil, err
	}
	for p.peek().kind == acxTokShl || p.peek().kind == acxTokShr {
		op := p.next().text
		rhs, err := p.parseUnary()
		if err != nil {
			return nil, err
		}
		lhs = &acxExpr{kind: acxExprBin, text: op, left: lhs, right: rhs}
	}
	return lhs, nil
}

func (p *acxParser) parseUnary() (*acxExpr, error) {
	switch p.peek().kind {
	case acxTokMinus:
		p.next()
		sub, err := p.parseUnary()
		if err != nil {
			return nil, err
		}
		return &acxExpr{kind: acxExprUnary, text: "-", left: sub}, nil
	case acxTokBVNot:
		p.next()
		sub, err := p.parseUnary()
		if err != nil {
			return nil, err
		}
		return &acxExpr{kind: acxExprUnary, text: "~~~", left: sub}, nil
	case acxTokUpArrow:
		p.next()
		sub, err := p.parseUnary()
		if err != nil {
			return nil, err
		}
		return &acxExpr{kind: acxExprCast, text: "Rat", left: sub}, nil
	}
	return p.parsePow()
}

func (p *acxParser) parsePow() (*acxExpr, error) {
	lhs, err := p.parseApp()
	if err != nil {
		return nil, err
	}
	if p.peek().kind == acxTokCaret {
		p.next()
		rhs, err := p.parseUnary()
		if err != nil {
			return nil, err
		}
		return &acxExpr{kind: acxExprBin, text: "^", left: lhs, right: rhs}, nil
	}
	return lhs, nil
}

func (p *acxParser) canStartAtom() bool {
	t := p.peek()
	switch t.kind {
	case acxTokInt, acxTokLParen, acxTokUpArrow:
		return true
	case acxTokIdent:
		switch t.text {
		case "then", "else", "in", "by", "with", "where", "let", "fun", "if", "match":
			return false
		}
		return true
	}
	return false
}

func (p *acxParser) parseApp() (*acxExpr, error) {
	head, err := p.parsePostfix()
	if err != nil {
		return nil, err
	}
	var args []*acxExpr
	for p.canStartAtom() {
		// Only treat juxtaposition as function application if head can be callable.
		if head.kind != acxExprVar && head.kind != acxExprProj && head.kind != acxExprCall && head.kind != acxExprLam {
			break
		}
		arg, err := p.parsePostfix()
		if err != nil {
			return nil, err
		}
		args = append(args, arg)
	}
	if len(args) == 0 {
		return head, nil
	}
	return &acxExpr{kind: acxExprCall, left: head, args: args}, nil
}

func (p *acxParser) parsePostfix() (*acxExpr, error) {
	e, err := p.parseAtom()
	if err != nil {
		return nil, err
	}
	for {
		if p.peek().kind == acxTokDot {
			p.next()
			ft := p.peek()
			if ft.kind != acxTokIdent && ft.kind != acxTokInt {
				return nil, fmt.Errorf("acx: expected field after '.', got %q", ft.text)
			}
			p.next()
			// Combine dotted module prefix like BitVec.ult into a single var if e is a bare ident.
			if e.kind == acxExprVar && (e.text == "BitVec" || e.text == "Rat" || e.text == "Int" || e.text == "Nat") && ft.kind == acxTokIdent {
				e = &acxExpr{kind: acxExprVar, text: e.text + "." + ft.text}
			} else {
				e = &acxExpr{kind: acxExprProj, text: ft.text, left: e}
			}
			continue
		}
		if p.peek().kind == acxTokHash {
			p.next()
			wExpr, err := p.parseAtom()
			if err != nil {
				return nil, err
			}
			e = &acxExpr{kind: acxExprBVLit, left: e, right: wExpr}
			continue
		}
		break
	}
	return e, nil
}

func (p *acxParser) parseAtom() (*acxExpr, error) {
	t := p.peek()
	switch t.kind {
	case acxTokInt:
		p.next()
		bi, ok := acxParseBigInt(t.text)
		if !ok {
			return nil, fmt.Errorf("acx: bad int literal %q", t.text)
		}
		return &acxExpr{kind: acxExprInt, intVal: bi, text: t.text}, nil
	case acxTokIdent:
		p.next()
		if t.text == "true" {
			return &acxExpr{kind: acxExprBool, boolVal: true, text: "true"}, nil
		}
		if t.text == "false" {
			return &acxExpr{kind: acxExprBool, boolVal: false, text: "false"}, nil
		}
		return &acxExpr{kind: acxExprVar, text: t.text}, nil
	case acxTokLParen:
		p.next()
		inner, err := p.parseExpr()
		if err != nil {
			return nil, err
		}
		if p.peek().kind == acxTokColon {
			p.next()
			typ, err := p.parseTypeString()
			if err != nil {
				return nil, err
			}
			if p.peek().kind != acxTokRParen {
				return nil, fmt.Errorf("acx: expected ) after type cast, got %q", p.peek().text)
			}
			p.next()
			return &acxExpr{kind: acxExprCast, text: typ, left: inner}, nil
		}
		if p.peek().kind == acxTokComma {
			p.next()
			snd, err := p.parseExpr()
			if err != nil {
				return nil, err
			}
			if p.peek().kind != acxTokRParen {
				return nil, fmt.Errorf("acx: expected ) after pair, got %q", p.peek().text)
			}
			p.next()
			return &acxExpr{kind: acxExprPair, left: inner, right: snd}, nil
		}
		if p.peek().kind != acxTokRParen {
			return nil, fmt.Errorf("acx: expected ), got %q", p.peek().text)
		}
		p.next()
		return inner, nil
	case acxTokUpArrow:
		p.next()
		sub, err := p.parseAtom()
		if err != nil {
			return nil, err
		}
		return &acxExpr{kind: acxExprCast, text: "Rat", left: sub}, nil
	default:
		return nil, fmt.Errorf("acx: unexpected token %q", t.text)
	}
}

func acxParseBigInt(s string) (*big.Int, bool) {
	bi := new(big.Int)
	if strings.HasPrefix(s, "0x") || strings.HasPrefix(s, "0X") {
		_, ok := bi.SetString(s[2:], 16)
		return bi, ok
	}
	if strings.HasPrefix(s, "0b") || strings.HasPrefix(s, "0B") {
		_, ok := bi.SetString(s[2:], 2)
		return bi, ok
	}
	_, ok := bi.SetString(s, 10)
	return bi, ok
}

func acxParseStatement(stmt string) (*acxExpr, error) {
	toks, err := acxLex(stmt)
	if err != nil {
		return nil, err
	}
	p := &acxParser{toks: toks}
	expr, err := p.parseExpr()
	if err != nil {
		return nil, err
	}
	if p.peek().kind != acxTokEOF {
		return nil, fmt.Errorf("acx: trailing token %q", p.peek().text)
	}
	return expr, nil
}

// acxFormatExpr renders an acxExpr back to pure core Lean 4 syntax, with optional
// variable substitutions.
func acxFormatExpr(e *acxExpr, subs map[string]string) string {
	if e == nil {
		return ""
	}
	switch e.kind {
	case acxExprInt:
		return e.intVal.String()
	case acxExprBool:
		if e.boolVal {
			return "true"
		}
		return "false"
	case acxExprVar:
		if subs != nil {
			if repl, ok := subs[e.text]; ok {
				return repl
			}
		}
		return e.text
	case acxExprCast:
		inner := acxFormatExpr(e.left, subs)
		return fmt.Sprintf("(%s : %s)", inner, e.text)
	case acxExprUnary:
		if e.text == "-" {
			return fmt.Sprintf("(-(%s))", acxFormatExpr(e.left, subs))
		}
		return fmt.Sprintf("(%s(%s))", e.text, acxFormatExpr(e.left, subs))
	case acxExprBin:
		return fmt.Sprintf("(%s %s %s)", acxFormatExpr(e.left, subs), e.text, acxFormatExpr(e.right, subs))
	case acxExprPair:
		return fmt.Sprintf("(%s, %s)", acxFormatExpr(e.left, subs), acxFormatExpr(e.right, subs))
	case acxExprProj:
		return fmt.Sprintf("(%s).%s", acxFormatExpr(e.left, subs), e.text)
	case acxExprCall:
		parts := []string{acxFormatExpr(e.left, subs)}
		for _, a := range e.args {
			parts = append(parts, "("+acxFormatExpr(a, subs)+")")
		}
		return "(" + strings.Join(parts, " ") + ")"
	case acxExprIf:
		return fmt.Sprintf("(if %s then %s else %s)", acxFormatExpr(e.cond, subs), acxFormatExpr(e.left, subs), acxFormatExpr(e.right, subs))
	default:
		return e.text
	}
}

// ===========================================================================
// Domain 3: BitVec w Hardware & Modular Bitwise Counterexample Hunter
// ===========================================================================

type acxBVValKind int

const (
	acxBVKindBV acxBVValKind = iota
	acxBVKindInt
	acxBVKindBool
)

type acxBVVal struct {
	kind  acxBVValKind
	width int      // for acxBVKindBV
	val   *big.Int // always in [0, 2^width - 1] for BV; exact integer for Int
	bval  bool     // for acxBVKindBool
}

func acxBVMod(v *big.Int, w int) *big.Int {
	if w <= 0 {
		return big.NewInt(0)
	}
	mod := new(big.Int).Lsh(big.NewInt(1), uint(w))
	res := new(big.Int).Mod(v, mod)
	if res.Sign() < 0 {
		res.Add(res, mod)
	}
	return res
}

func acxBVToSigned(v *big.Int, w int) *big.Int {
	if w <= 0 {
		return big.NewInt(0)
	}
	u := acxBVMod(v, w)
	half := new(big.Int).Lsh(big.NewInt(1), uint(w-1))
	if u.Cmp(half) >= 0 {
		full := new(big.Int).Lsh(big.NewInt(1), uint(w))
		return new(big.Int).Sub(u, full)
	}
	return u
}

func acxBVMask(w int) *big.Int {
	if w <= 0 {
		return big.NewInt(0)
	}
	return new(big.Int).Sub(new(big.Int).Lsh(big.NewInt(1), uint(w)), big.NewInt(1))
}

type acxBVVarSpec struct {
	name     string
	kind     string // "nat", "bv", "bool"
	fixedW   int    // >= 0 if fixed width
	widthVar string // non-empty if width is a Nat variable like w
	implicit bool
	rawType  string
}

func acxParseBVType(typ string) (kind string, fixedW int, widthVar string, ok bool) {
	t := strings.TrimSpace(typ)
	if t == "Nat" || t == "Int" {
		return "nat", -1, "", true
	}
	if t == "Bool" {
		return "bool", -1, "", true
	}
	if strings.HasPrefix(t, "BitVec") {
		rest := strings.TrimSpace(strings.TrimPrefix(t, "BitVec"))
		rest = strings.Trim(rest, "()")
		rest = strings.TrimSpace(rest)
		if rest == "" {
			return "", -1, "", false
		}
		if n, err := strconv.Atoi(rest); err == nil && n >= 0 && n <= 256 {
			return "bv", n, "", true
		}
		// Width variable like w
		if len(rest) > 0 && acxIsIdentStart(rune(rest[0])) && !strings.ContainsAny(rest, " +-*/()") {
			return "bv", -1, rest, true
		}
	}
	return "", -1, "", false
}

func acxHuntBitVec(stmt string) CounterexampleResult {
	ast, err := acxParseStatement(stmt)
	if err != nil {
		return CounterexampleResult{}
	}

	// Collect leading lets and universal binders.
	letEnv := make(map[string]*acxExpr)
	cur := ast
	for cur.kind == acxExprLet {
		letEnv[cur.text] = cur.left
		cur = cur.body
	}

	var specs []acxBVVarSpec
	hasImplicit := false
	for cur.kind == acxExprForall {
		for _, b := range cur.binders {
			k, fw, wv, ok := acxParseBVType(b.typ)
			if !ok {
				return CounterexampleResult{}
			}
			if b.implicit {
				hasImplicit = true
			}
			specs = append(specs, acxBVVarSpec{
				name:     b.name,
				kind:     k,
				fixedW:   fw,
				widthVar: wv,
				implicit: b.implicit,
				rawType:  b.typ,
			})
		}
		cur = cur.body
	}

	// Must have at least one BitVec binder or BitVec literal.
	hasBV := false
	for _, sp := range specs {
		if sp.kind == "bv" {
			hasBV = true
			break
		}
	}
	if !hasBV && !strings.Contains(stmt, "#") {
		return CounterexampleResult{}
	}

	body := cur
	// Collect width variables vs non-width variables.
	widthVars := make(map[string]bool)
	for _, sp := range specs {
		if sp.widthVar != "" {
			widthVars[sp.widthVar] = true
		}
	}

	// Build candidate width assignments for width variables.
	var wVarIndices []int
	for i, sp := range specs {
		if sp.kind == "nat" && widthVars[sp.name] {
			wVarIndices = append(wVarIndices, i)
		}
	}

	evalWith := func(vals []acxBVVal) (bool, error) {
		env := make(map[string]acxBVVal, len(specs))
		for i, sp := range specs {
			env[sp.name] = vals[i]
		}
		v, eerr := acxBVEval(body, env, letEnv, -1)
		if eerr != nil {
			return false, eerr
		}
		if v.kind != acxBVKindBool {
			return false, errors.New("acx: non-boolean BitVec body")
		}
		return v.bval, nil
	}

	// Search widths in order: 1, 2, 4, 8, 0 (preferring small positive widths).
	widthChoices := []int{1, 2, 4, 8, 0}
	if len(wVarIndices) > 1 {
		widthChoices = []int{1, 2, 4}
	}

	foundVals := []acxBVVal(nil)
	supported := true

	var searchWidths func(idx int, wAssign map[string]int)
	searchWidths = func(idx int, wAssign map[string]int) {
		if foundVals != nil || !supported {
			return
		}
		if idx == len(wVarIndices) {
			candVals := make([][]acxBVVal, len(specs))
			for i, sp := range specs {
				switch sp.kind {
				case "nat":
					if w, ok := wAssign[sp.name]; ok {
						candVals[i] = []acxBVVal{{kind: acxBVKindInt, val: big.NewInt(int64(w))}}
					} else {
						candVals[i] = []acxBVVal{
							{kind: acxBVKindInt, val: big.NewInt(0)},
							{kind: acxBVKindInt, val: big.NewInt(1)},
							{kind: acxBVKindInt, val: big.NewInt(2)},
							{kind: acxBVKindInt, val: big.NewInt(3)},
							{kind: acxBVKindInt, val: big.NewInt(4)},
							{kind: acxBVKindInt, val: big.NewInt(7)},
							{kind: acxBVKindInt, val: big.NewInt(8)},
						}
					}
				case "bool":
					candVals[i] = []acxBVVal{
						{kind: acxBVKindBool, bval: false},
						{kind: acxBVKindBool, bval: true},
					}
				case "bv":
					w := sp.fixedW
					if sp.widthVar != "" {
						w = wAssign[sp.widthVar]
					}
					candVals[i] = acxBVCandidates(w)
				}
			}

			// 1. Bounded Cartesian grid search over boundary candidates.
			curVals := make([]acxBVVal, len(specs))
			evals := 0
			const maxGrid = 4096
			var dfs func(k int)
			dfs = func(k int) {
				if foundVals != nil || !supported || evals >= maxGrid {
					return
				}
				if k == len(specs) {
					evals++
					ok, eerr := evalWith(curVals)
					if eerr != nil {
						supported = false
						return
					}
					if !ok {
						foundVals = append([]acxBVVal(nil), curVals...)
					}
					return
				}
				for _, c := range candVals[k] {
					curVals[k] = c
					dfs(k + 1)
					if foundVals != nil || !supported || evals >= maxGrid {
						return
					}
				}
			}
			dfs(0)

			// 2. Deterministic LCG random sampling if grid did not find one.
			if foundVals == nil && supported && len(specs) > 0 {
				seed := uint64(0x9e3779b97f4a7c15)
				nextRand := func() uint64 {
					seed = seed*6364136223846793005 + 1442695040888963407
					return seed >> 17
				}
				for s := 0; s < 512 && foundVals == nil && supported; s++ {
					for i, sp := range specs {
						switch sp.kind {
						case "nat":
							if w, ok := wAssign[sp.name]; ok {
								curVals[i] = acxBVVal{kind: acxBVKindInt, val: big.NewInt(int64(w))}
							} else {
								curVals[i] = acxBVVal{kind: acxBVKindInt, val: big.NewInt(int64(nextRand() % 32))}
							}
						case "bool":
							curVals[i] = acxBVVal{kind: acxBVKindBool, bval: (nextRand() & 1) == 1}
						case "bv":
							w := sp.fixedW
							if sp.widthVar != "" {
								w = wAssign[sp.widthVar]
							}
							var rbig *big.Int
							if w <= 62 {
								mod := uint64(1) << uint(w)
								rbig = new(big.Int).SetUint64(nextRand() % mod)
							} else {
								rbig = acxBVMod(new(big.Int).SetUint64(nextRand()), w)
							}
							curVals[i] = acxBVVal{kind: acxBVKindBV, width: w, val: rbig}
						}
					}
					ok, eerr := evalWith(curVals)
					if eerr != nil {
						supported = false
						return
					}
					if !ok {
						foundVals = append([]acxBVVal(nil), curVals...)
					}
				}
			}
			return
		}
		sp := specs[wVarIndices[idx]]
		for _, w := range widthChoices {
			wAssign[sp.name] = w
			searchWidths(idx+1, wAssign)
			if foundVals != nil || !supported {
				return
			}
		}
	}
	searchWidths(0, make(map[string]int))

	if !supported {
		return CounterexampleResult{Supported: false}
	}
	if foundVals == nil {
		return CounterexampleResult{Supported: true, Found: false}
	}

	// Shrink non-width BitVec/Nat variables toward small values.
	for i, sp := range specs {
		if sp.kind == "nat" && widthVars[sp.name] {
			continue
		}
		if sp.kind == "bv" {
			for _, small := range []int64{0, 1, 2, 3} {
				cand := acxBVVal{kind: acxBVKindBV, width: foundVals[i].width, val: acxBVMod(big.NewInt(small), foundVals[i].width)}
				if cand.val.Cmp(foundVals[i].val) >= 0 {
					continue
				}
				orig := foundVals[i]
				foundVals[i] = cand
				ok, eerr := evalWith(foundVals)
				if eerr == nil && !ok {
					break
				}
				foundVals[i] = orig
			}
		}
	}

	// Format Lean 4 witness arguments.
	var argStrs []string
	var sumParts []string
	for i, sp := range specs {
		v := foundVals[i]
		switch sp.kind {
		case "nat":
			s := v.val.String()
			argStrs = append(argStrs, s)
			sumParts = append(sumParts, fmt.Sprintf("%s=%s", sp.name, s))
		case "bool":
			s := "false"
			if v.bval {
				s = "true"
			}
			argStrs = append(argStrs, s)
			sumParts = append(sumParts, fmt.Sprintf("%s=%s", sp.name, s))
		case "bv":
			s := fmt.Sprintf("%s#%d", v.val.String(), v.width)
			argStrs = append(argStrs, s)
			sumParts = append(sumParts, fmt.Sprintf("%s=%s", sp.name, s))
		}
	}

	head := "h"
	if hasImplicit {
		head = "@h"
	}
	app := head
	if len(argStrs) > 0 {
		app = head + " " + strings.Join(argStrs, " ")
	}
	summary := "BitVec counterexample: " + strings.Join(sumParts, ", ")
	if len(sumParts) == 0 {
		summary = "BitVec ground counterexample"
	}

	tactics := []string{
		fmt.Sprintf("intro h\nhave h1 := %s\nrevert h1\ndecide\n", app),
		fmt.Sprintf("intro h\nhave h1 := %s\nrevert h1\nsimp_all\ndecide\n", app),
		fmt.Sprintf("intro h\nhave h1 := %s\ngrind\n", app),
	}

	return CounterexampleResult{
		Supported:     true,
		Found:         true,
		Summary:       summary,
		CustomTactics: tactics,
	}
}

func acxBVCandidates(w int) []acxBVVal {
	if w <= 0 {
		return []acxBVVal{{kind: acxBVKindBV, width: 0, val: big.NewInt(0)}}
	}
	var raw []*big.Int
	raw = append(raw, big.NewInt(0), big.NewInt(1))
	if w >= 2 {
		raw = append(raw, big.NewInt(2))
	}
	maxVal := acxBVMask(w)
	raw = append(raw, maxVal)
	if w >= 2 {
		raw = append(raw, new(big.Int).Sub(maxVal, big.NewInt(1)))
		half := new(big.Int).Lsh(big.NewInt(1), uint(w-1))
		raw = append(raw, half)
		raw = append(raw, new(big.Int).Sub(half, big.NewInt(1)))
		if w >= 3 {
			raw = append(raw, new(big.Int).Add(half, big.NewInt(1)))
		}
	}
	// Alternating bitmasks 0x55... and 0xAA...
	if w >= 4 {
		alt55 := big.NewInt(0)
		altAA := big.NewInt(0)
		for b := 0; b < w; b++ {
			if b%2 == 0 {
				alt55.SetBit(alt55, b, 1)
			} else {
				altAA.SetBit(altAA, b, 1)
			}
		}
		raw = append(raw, alt55, altAA)
	}
	seen := make(map[string]bool, len(raw))
	var out []acxBVVal
	for _, r := range raw {
		m := acxBVMod(r, w)
		key := m.String()
		if !seen[key] {
			seen[key] = true
			out = append(out, acxBVVal{kind: acxBVKindBV, width: w, val: m})
		}
	}
	return out
}

func acxBVEval(e *acxExpr, env map[string]acxBVVal, letEnv map[string]*acxExpr, hintW int) (acxBVVal, error) {
	if e == nil {
		return acxBVVal{}, errors.New("acx: nil expr")
	}
	switch e.kind {
	case acxExprBool:
		return acxBVVal{kind: acxBVKindBool, bval: e.boolVal}, nil
	case acxExprInt:
		if hintW >= 0 {
			return acxBVVal{kind: acxBVKindBV, width: hintW, val: acxBVMod(e.intVal, hintW)}, nil
		}
		return acxBVVal{kind: acxBVKindInt, val: new(big.Int).Set(e.intVal)}, nil
	case acxExprVar:
		if v, ok := env[e.text]; ok {
			return v, nil
		}
		if le, ok := letEnv[e.text]; ok {
			return acxBVEval(le, env, letEnv, hintW)
		}
		return acxBVVal{}, fmt.Errorf("acx: unknown BitVec var %q", e.text)
	case acxExprBVLit:
		wv, err := acxBVEval(e.right, env, letEnv, -1)
		if err != nil || wv.kind != acxBVKindInt || !wv.val.IsInt64() {
			return acxBVVal{}, errors.New("acx: invalid BitVec literal width")
		}
		w := int(wv.val.Int64())
		if w < 0 || w > 512 {
			return acxBVVal{}, errors.New("acx: BitVec width out of range")
		}
		vv, err := acxBVEval(e.left, env, letEnv, -1)
		if err != nil || vv.kind != acxBVKindInt {
			return acxBVVal{}, errors.New("acx: invalid BitVec literal value")
		}
		return acxBVVal{kind: acxBVKindBV, width: w, val: acxBVMod(vv.val, w)}, nil
	case acxExprCast:
		k, fw, wv, ok := acxParseBVType(e.text)
		if ok && k == "bv" {
			w := fw
			if wv != "" {
				wval, exists := env[wv]
				if !exists || wval.kind != acxBVKindInt || !wval.val.IsInt64() {
					return acxBVVal{}, errors.New("acx: unknown width var in cast")
				}
				w = int(wval.val.Int64())
			}
			sub, err := acxBVEval(e.left, env, letEnv, w)
			if err != nil {
				return acxBVVal{}, err
			}
			if sub.kind == acxBVKindBV {
				return acxBVVal{kind: acxBVKindBV, width: w, val: acxBVMod(sub.val, w)}, nil
			}
			if sub.kind == acxBVKindInt {
				return acxBVVal{kind: acxBVKindBV, width: w, val: acxBVMod(sub.val, w)}, nil
			}
		}
		return acxBVEval(e.left, env, letEnv, hintW)
	case acxExprLet:
		lv, err := acxBVEval(e.left, env, letEnv, -1)
		if err != nil {
			return acxBVVal{}, err
		}
		nenv := make(map[string]acxBVVal, len(env)+1)
		for k, v := range env {
			nenv[k] = v
		}
		nenv[e.text] = lv
		return acxBVEval(e.body, nenv, letEnv, hintW)
	case acxExprIf:
		cv, err := acxBVEval(e.cond, env, letEnv, -1)
		if err != nil || cv.kind != acxBVKindBool {
			return acxBVVal{}, errors.New("acx: non-bool if condition")
		}
		if cv.bval {
			return acxBVEval(e.left, env, letEnv, hintW)
		}
		return acxBVEval(e.right, env, letEnv, hintW)
	case acxExprProj:
		sub, err := acxBVEval(e.left, env, letEnv, -1)
		if err != nil {
			return acxBVVal{}, err
		}
		if sub.kind != acxBVKindBV {
			return acxBVVal{}, fmt.Errorf("acx: projection .%s on non-BitVec", e.text)
		}
		switch e.text {
		case "toNat":
			return acxBVVal{kind: acxBVKindInt, val: new(big.Int).Set(sub.val)}, nil
		case "toInt":
			return acxBVVal{kind: acxBVKindInt, val: acxBVToSigned(sub.val, sub.width)}, nil
		case "msb":
			if sub.width == 0 {
				return acxBVVal{kind: acxBVKindBool, bval: false}, nil
			}
			return acxBVVal{kind: acxBVKindBool, bval: sub.val.Bit(sub.width-1) == 1}, nil
		default:
			return acxBVVal{}, fmt.Errorf("acx: unsupported BitVec projection .%s", e.text)
		}
	case acxExprUnary:
		switch e.text {
		case "¬", "!", "Not":
			sub, err := acxBVEval(e.left, env, letEnv, -1)
			if err != nil || sub.kind != acxBVKindBool {
				return acxBVVal{}, errors.New("acx: non-bool negation")
			}
			return acxBVVal{kind: acxBVKindBool, bval: !sub.bval}, nil
		case "-":
			sub, err := acxBVEval(e.left, env, letEnv, hintW)
			if err != nil {
				return acxBVVal{}, err
			}
			if sub.kind == acxBVKindBV {
				neg := new(big.Int).Neg(sub.val)
				return acxBVVal{kind: acxBVKindBV, width: sub.width, val: acxBVMod(neg, sub.width)}, nil
			}
			if sub.kind == acxBVKindInt {
				return acxBVVal{kind: acxBVKindInt, val: new(big.Int).Neg(sub.val)}, nil
			}
			return acxBVVal{}, errors.New("acx: invalid unary minus")
		case "~~~":
			sub, err := acxBVEval(e.left, env, letEnv, hintW)
			if err != nil || sub.kind != acxBVKindBV {
				return acxBVVal{}, errors.New("acx: ~~~ on non-BitVec")
			}
			mask := acxBVMask(sub.width)
			return acxBVVal{kind: acxBVKindBV, width: sub.width, val: new(big.Int).Xor(sub.val, mask)}, nil
		}
		return acxBVVal{}, fmt.Errorf("acx: unsupported unary op %q", e.text)
	case acxExprBin:
		// Short-circuit logical ops.
		switch e.text {
		case "→":
			lv, err := acxBVEval(e.left, env, letEnv, -1)
			if err != nil || lv.kind != acxBVKindBool {
				return acxBVVal{}, errors.New("acx: non-bool impl lhs")
			}
			if !lv.bval {
				return acxBVVal{kind: acxBVKindBool, bval: true}, nil
			}
			return acxBVEval(e.right, env, letEnv, -1)
		case "∧", "&&":
			lv, err := acxBVEval(e.left, env, letEnv, -1)
			if err != nil || lv.kind != acxBVKindBool {
				return acxBVVal{}, errors.New("acx: non-bool and lhs")
			}
			if !lv.bval {
				return acxBVVal{kind: acxBVKindBool, bval: false}, nil
			}
			return acxBVEval(e.right, env, letEnv, -1)
		case "∨", "||":
			lv, err := acxBVEval(e.left, env, letEnv, -1)
			if err != nil || lv.kind != acxBVKindBool {
				return acxBVVal{}, errors.New("acx: non-bool or lhs")
			}
			if lv.bval {
				return acxBVVal{kind: acxBVKindBool, bval: true}, nil
			}
			return acxBVEval(e.right, env, letEnv, -1)
		case "↔":
			lv, err := acxBVEval(e.left, env, letEnv, -1)
			if err != nil || lv.kind != acxBVKindBool {
				return acxBVVal{}, errors.New("acx: non-bool iff lhs")
			}
			rv, err := acxBVEval(e.right, env, letEnv, -1)
			if err != nil || rv.kind != acxBVKindBool {
				return acxBVVal{}, errors.New("acx: non-bool iff rhs")
			}
			return acxBVVal{kind: acxBVKindBool, bval: lv.bval == rv.bval}, nil
		}

		// Shift ops: RHS can be Nat or BitVec.
		if e.text == "<<<" || e.text == ">>>" {
			lv, err := acxBVEval(e.left, env, letEnv, hintW)
			if err != nil || lv.kind != acxBVKindBV {
				return acxBVVal{}, errors.New("acx: shift lhs must be BitVec")
			}
			rv, err := acxBVEval(e.right, env, letEnv, -1)
			if err != nil || (rv.kind != acxBVKindInt && rv.kind != acxBVKindBV) {
				return acxBVVal{}, errors.New("acx: invalid shift amount")
			}
			sh := uint(0)
			if rv.val.Sign() > 0 {
				if !rv.val.IsUint64() || rv.val.Uint64() >= uint64(lv.width) {
					return acxBVVal{kind: acxBVKindBV, width: lv.width, val: big.NewInt(0)}, nil
				}
				sh = uint(rv.val.Uint64())
			}
			if e.text == "<<<" {
				res := new(big.Int).Lsh(lv.val, sh)
				return acxBVVal{kind: acxBVKindBV, width: lv.width, val: acxBVMod(res, lv.width)}, nil
			}
			res := new(big.Int).Rsh(lv.val, sh)
			return acxBVVal{kind: acxBVKindBV, width: lv.width, val: acxBVMod(res, lv.width)}, nil
		}

		// Evaluate LHS and RHS, propagating BitVec width hint to integer literals.
		lv, err := acxBVEval(e.left, env, letEnv, hintW)
		if err != nil {
			return acxBVVal{}, err
		}
		rh := hintW
		if lv.kind == acxBVKindBV {
			rh = lv.width
		}
		rv, err := acxBVEval(e.right, env, letEnv, rh)
		if err != nil {
			return acxBVVal{}, err
		}
		// Coerce integer literal on LHS if RHS is BitVec.
		if lv.kind == acxBVKindInt && rv.kind == acxBVKindBV {
			lv = acxBVVal{kind: acxBVKindBV, width: rv.width, val: acxBVMod(lv.val, rv.width)}
		}

		// Append (++)
		if e.text == "++" {
			if lv.kind != acxBVKindBV || rv.kind != acxBVKindBV {
				return acxBVVal{}, errors.New("acx: ++ requires BitVec")
			}
			nw := lv.width + rv.width
			res := new(big.Int).Or(new(big.Int).Lsh(lv.val, uint(rv.width)), rv.val)
			return acxBVVal{kind: acxBVKindBV, width: nw, val: acxBVMod(res, nw)}, nil
		}

		// Comparisons
		switch e.text {
		case "=", "==":
			if lv.kind == acxBVKindBool && rv.kind == acxBVKindBool {
				return acxBVVal{kind: acxBVKindBool, bval: lv.bval == rv.bval}, nil
			}
			if lv.kind == rv.kind {
				return acxBVVal{kind: acxBVKindBool, bval: lv.val.Cmp(rv.val) == 0}, nil
			}
			return acxBVVal{}, errors.New("acx: type mismatch in =")
		case "≠":
			if lv.kind == acxBVKindBool && rv.kind == acxBVKindBool {
				return acxBVVal{kind: acxBVKindBool, bval: lv.bval != rv.bval}, nil
			}
			if lv.kind == rv.kind {
				return acxBVVal{kind: acxBVKindBool, bval: lv.val.Cmp(rv.val) != 0}, nil
			}
			return acxBVVal{}, errors.New("acx: type mismatch in ≠")
		case "<":
			return acxBVVal{kind: acxBVKindBool, bval: lv.val.Cmp(rv.val) < 0}, nil
		case "≤":
			return acxBVVal{kind: acxBVKindBool, bval: lv.val.Cmp(rv.val) <= 0}, nil
		case ">":
			return acxBVVal{kind: acxBVKindBool, bval: lv.val.Cmp(rv.val) > 0}, nil
		case "≥":
			return acxBVVal{kind: acxBVKindBool, bval: lv.val.Cmp(rv.val) >= 0}, nil
		}

		// BitVec arithmetic & bitwise ops
		if lv.kind == acxBVKindBV && rv.kind == acxBVKindBV {
			if lv.width != rv.width {
				return acxBVVal{}, errors.New("acx: BitVec width mismatch")
			}
			w := lv.width
			switch e.text {
			case "+":
				return acxBVVal{kind: acxBVKindBV, width: w, val: acxBVMod(new(big.Int).Add(lv.val, rv.val), w)}, nil
			case "-":
				return acxBVVal{kind: acxBVKindBV, width: w, val: acxBVMod(new(big.Int).Sub(lv.val, rv.val), w)}, nil
			case "*":
				return acxBVVal{kind: acxBVKindBV, width: w, val: acxBVMod(new(big.Int).Mul(lv.val, rv.val), w)}, nil
			case "/":
				if rv.val.Sign() == 0 {
					return acxBVVal{kind: acxBVKindBV, width: w, val: big.NewInt(0)}, nil
				}
				return acxBVVal{kind: acxBVKindBV, width: w, val: acxBVMod(new(big.Int).Quo(lv.val, rv.val), w)}, nil
			case "%":
				if rv.val.Sign() == 0 {
					return acxBVVal{kind: acxBVKindBV, width: w, val: new(big.Int).Set(lv.val)}, nil
				}
				return acxBVVal{kind: acxBVKindBV, width: w, val: acxBVMod(new(big.Int).Rem(lv.val, rv.val), w)}, nil
			case "&&&":
				return acxBVVal{kind: acxBVKindBV, width: w, val: new(big.Int).And(lv.val, rv.val)}, nil
			case "|||":
				return acxBVVal{kind: acxBVKindBV, width: w, val: new(big.Int).Or(lv.val, rv.val)}, nil
			case "^^^":
				return acxBVVal{kind: acxBVKindBV, width: w, val: new(big.Int).Xor(lv.val, rv.val)}, nil
			}
		}

		// Integer/Nat arithmetic
		if lv.kind == acxBVKindInt && rv.kind == acxBVKindInt {
			switch e.text {
			case "+":
				return acxBVVal{kind: acxBVKindInt, val: new(big.Int).Add(lv.val, rv.val)}, nil
			case "-":
				return acxBVVal{kind: acxBVKindInt, val: new(big.Int).Sub(lv.val, rv.val)}, nil
			case "*":
				return acxBVVal{kind: acxBVKindInt, val: new(big.Int).Mul(lv.val, rv.val)}, nil
			case "/":
				if rv.val.Sign() == 0 {
					return acxBVVal{kind: acxBVKindInt, val: big.NewInt(0)}, nil
				}
				return acxBVVal{kind: acxBVKindInt, val: new(big.Int).Quo(lv.val, rv.val)}, nil
			case "%":
				if rv.val.Sign() == 0 {
					return acxBVVal{kind: acxBVKindInt, val: new(big.Int).Set(lv.val)}, nil
				}
				return acxBVVal{kind: acxBVKindInt, val: new(big.Int).Rem(lv.val, rv.val)}, nil
			case "^":
				if rv.val.Sign() < 0 || !rv.val.IsInt64() || rv.val.Int64() > 64 {
					return acxBVVal{}, errors.New("acx: exponent out of range")
				}
				return acxBVVal{kind: acxBVKindInt, val: new(big.Int).Exp(lv.val, rv.val, nil)}, nil
			}
		}
		return acxBVVal{}, fmt.Errorf("acx: unsupported binop %q", e.text)
	case acxExprCall:
		return acxBVEvalCall(e, env, letEnv)
	default:
		return acxBVVal{}, errors.New("acx: unsupported BitVec expr kind")
	}
}

func acxBVEvalCall(e *acxExpr, env map[string]acxBVVal, letEnv map[string]*acxExpr) (acxBVVal, error) {
	// Method call syntax: x.slt y, x.ult y, x.rotateLeft k, etc.
	if e.left.kind == acxExprProj {
		recv, err := acxBVEval(e.left.left, env, letEnv, -1)
		if err != nil {
			return acxBVVal{}, err
		}
		return acxBVEvalBuiltin(e.left.text, append([]acxBVVal{recv}, acxMustEvalArgs(e.args, env, letEnv, recv.width)...))
	}
	if e.left.kind == acxExprVar {
		fn := e.left.text
		// User-defined let lambda
		if le, ok := letEnv[fn]; ok && le.kind == acxExprLam && len(le.binders) == len(e.args) {
			nenv := make(map[string]acxBVVal, len(env)+len(e.args))
			for k, v := range env {
				nenv[k] = v
			}
			for i, b := range le.binders {
				av, err := acxBVEval(e.args[i], env, letEnv, -1)
				if err != nil {
					return acxBVVal{}, err
				}
				nenv[b.name] = av
			}
			return acxBVEval(le.body, nenv, letEnv, -1)
		}
		short := strings.TrimPrefix(fn, "BitVec.")
		args := make([]acxBVVal, len(e.args))
		for i, a := range e.args {
			av, err := acxBVEval(a, env, letEnv, -1)
			if err != nil {
				return acxBVVal{}, err
			}
			args[i] = av
		}
		return acxBVEvalBuiltin(short, args)
	}
	return acxBVVal{}, errors.New("acx: unsupported BitVec call")
}

func acxMustEvalArgs(exprs []*acxExpr, env map[string]acxBVVal, letEnv map[string]*acxExpr, hintW int) []acxBVVal {
	out := make([]acxBVVal, len(exprs))
	for i, a := range exprs {
		v, err := acxBVEval(a, env, letEnv, hintW)
		if err != nil {
			return nil
		}
		out[i] = v
	}
	return out
}

func acxBVEvalBuiltin(name string, args []acxBVVal) (acxBVVal, error) {
	if args == nil {
		return acxBVVal{}, errors.New("acx: failed to eval args")
	}
	switch name {
	case "ofNat":
		if len(args) == 2 && args[0].kind == acxBVKindInt && args[1].kind == acxBVKindInt {
			w := int(args[0].val.Int64())
			return acxBVVal{kind: acxBVKindBV, width: w, val: acxBVMod(args[1].val, w)}, nil
		}
	case "ofInt":
		if len(args) == 2 && args[0].kind == acxBVKindInt && args[1].kind == acxBVKindInt {
			w := int(args[0].val.Int64())
			return acxBVVal{kind: acxBVKindBV, width: w, val: acxBVMod(args[1].val, w)}, nil
		}
	case "allOnes":
		if len(args) == 1 && args[0].kind == acxBVKindInt {
			w := int(args[0].val.Int64())
			return acxBVVal{kind: acxBVKindBV, width: w, val: acxBVMask(w)}, nil
		}
	case "zero":
		if len(args) == 1 && args[0].kind == acxBVKindInt {
			w := int(args[0].val.Int64())
			return acxBVVal{kind: acxBVKindBV, width: w, val: big.NewInt(0)}, nil
		}
	case "ult":
		if len(args) == 2 && args[0].kind == acxBVKindBV && args[1].kind == acxBVKindBV {
			return acxBVVal{kind: acxBVKindBool, bval: args[0].val.Cmp(args[1].val) < 0}, nil
		}
	case "ule":
		if len(args) == 2 && args[0].kind == acxBVKindBV && args[1].kind == acxBVKindBV {
			return acxBVVal{kind: acxBVKindBool, bval: args[0].val.Cmp(args[1].val) <= 0}, nil
		}
	case "slt":
		if len(args) == 2 && args[0].kind == acxBVKindBV && args[1].kind == acxBVKindBV {
			a := acxBVToSigned(args[0].val, args[0].width)
			b := acxBVToSigned(args[1].val, args[1].width)
			return acxBVVal{kind: acxBVKindBool, bval: a.Cmp(b) < 0}, nil
		}
	case "sle":
		if len(args) == 2 && args[0].kind == acxBVKindBV && args[1].kind == acxBVKindBV {
			a := acxBVToSigned(args[0].val, args[0].width)
			b := acxBVToSigned(args[1].val, args[1].width)
			return acxBVVal{kind: acxBVKindBool, bval: a.Cmp(b) <= 0}, nil
		}
	case "sshiftRight":
		if len(args) == 2 && args[0].kind == acxBVKindBV && (args[1].kind == acxBVKindInt || args[1].kind == acxBVKindBV) {
			w := args[0].width
			s := acxBVToSigned(args[0].val, w)
			sh := uint(0)
			if args[1].val.Sign() > 0 {
				if !args[1].val.IsUint64() || args[1].val.Uint64() >= uint64(w) {
					if s.Sign() < 0 {
						return acxBVVal{kind: acxBVKindBV, width: w, val: acxBVMask(w)}, nil
					}
					return acxBVVal{kind: acxBVKindBV, width: w, val: big.NewInt(0)}, nil
				}
				sh = uint(args[1].val.Uint64())
			}
			// Arithmetic right shift (floor division by 2^sh).
			res := new(big.Int).Rsh(s, sh)
			return acxBVVal{kind: acxBVKindBV, width: w, val: acxBVMod(res, w)}, nil
		}
	case "rotateLeft":
		if len(args) == 2 && args[0].kind == acxBVKindBV && args[1].kind == acxBVKindInt {
			w := args[0].width
			if w == 0 {
				return args[0], nil
			}
			k := int(new(big.Int).Mod(args[1].val, big.NewInt(int64(w))).Int64())
			hi := acxBVMod(new(big.Int).Lsh(args[0].val, uint(k)), w)
			lo := new(big.Int).Rsh(args[0].val, uint(w-k))
			return acxBVVal{kind: acxBVKindBV, width: w, val: new(big.Int).Or(hi, lo)}, nil
		}
	case "rotateRight":
		if len(args) == 2 && args[0].kind == acxBVKindBV && args[1].kind == acxBVKindInt {
			w := args[0].width
			if w == 0 {
				return args[0], nil
			}
			k := int(new(big.Int).Mod(args[1].val, big.NewInt(int64(w))).Int64())
			lo := new(big.Int).Rsh(args[0].val, uint(k))
			hi := acxBVMod(new(big.Int).Lsh(args[0].val, uint(w-k)), w)
			return acxBVVal{kind: acxBVKindBV, width: w, val: new(big.Int).Or(hi, lo)}, nil
		}
	case "zeroExtend", "truncate":
		if len(args) == 2 && args[0].kind == acxBVKindBV && args[1].kind == acxBVKindInt {
			nw := int(args[1].val.Int64())
			return acxBVVal{kind: acxBVKindBV, width: nw, val: acxBVMod(args[0].val, nw)}, nil
		}
	case "signExtend":
		if len(args) == 2 && args[0].kind == acxBVKindBV && args[1].kind == acxBVKindInt {
			nw := int(args[1].val.Int64())
			s := acxBVToSigned(args[0].val, args[0].width)
			return acxBVVal{kind: acxBVKindBV, width: nw, val: acxBVMod(s, nw)}, nil
		}
	case "getLsbD":
		if len(args) == 2 && args[0].kind == acxBVKindBV && args[1].kind == acxBVKindInt {
			idx := args[1].val.Int64()
			if idx < 0 || idx >= int64(args[0].width) {
				return acxBVVal{kind: acxBVKindBool, bval: false}, nil
			}
			return acxBVVal{kind: acxBVKindBool, bval: args[0].val.Bit(int(idx)) == 1}, nil
		}
	case "and":
		if len(args) == 2 && args[0].kind == acxBVKindBV && args[1].kind == acxBVKindBV {
			return acxBVVal{kind: acxBVKindBV, width: args[0].width, val: new(big.Int).And(args[0].val, args[1].val)}, nil
		}
	case "or":
		if len(args) == 2 && args[0].kind == acxBVKindBV && args[1].kind == acxBVKindBV {
			return acxBVVal{kind: acxBVKindBV, width: args[0].width, val: new(big.Int).Or(args[0].val, args[1].val)}, nil
		}
	case "xor":
		if len(args) == 2 && args[0].kind == acxBVKindBV && args[1].kind == acxBVKindBV {
			return acxBVVal{kind: acxBVKindBV, width: args[0].width, val: new(big.Int).Xor(args[0].val, args[1].val)}, nil
		}
	case "not":
		if len(args) == 1 && args[0].kind == acxBVKindBV {
			return acxBVVal{kind: acxBVKindBV, width: args[0].width, val: new(big.Int).Xor(args[0].val, acxBVMask(args[0].width))}, nil
		}
	case "sdiv":
		if len(args) == 2 && args[0].kind == acxBVKindBV && args[1].kind == acxBVKindBV {
			w := args[0].width
			a := acxBVToSigned(args[0].val, w)
			b := acxBVToSigned(args[1].val, w)
			if b.Sign() == 0 {
				return acxBVVal{kind: acxBVKindBV, width: w, val: big.NewInt(0)}, nil
			}
			return acxBVVal{kind: acxBVKindBV, width: w, val: acxBVMod(new(big.Int).Quo(a, b), w)}, nil
		}
	case "srem":
		if len(args) == 2 && args[0].kind == acxBVKindBV && args[1].kind == acxBVKindBV {
			w := args[0].width
			a := acxBVToSigned(args[0].val, w)
			b := acxBVToSigned(args[1].val, w)
			if b.Sign() == 0 {
				return acxBVVal{kind: acxBVKindBV, width: w, val: new(big.Int).Set(args[0].val)}, nil
			}
			return acxBVVal{kind: acxBVKindBV, width: w, val: acxBVMod(new(big.Int).Rem(a, b), w)}, nil
		}
	}
	return acxBVVal{}, fmt.Errorf("acx: unsupported BitVec builtin %q", name)
}

// ===========================================================================
// Exact *big.Rat / Pair / Function Evaluator for Analysis & Complex/Gaussian
// ===========================================================================

type acxValKind int

const (
	acxValRat acxValKind = iota
	acxValBool
	acxValPair
	acxValFunc
)

type acxVal struct {
	kind  acxValKind
	rat   *big.Rat
	bval  bool
	first *acxVal
	snd   *acxVal
	fn    func(*big.Rat) (*big.Rat, error)
}

func acxRatFromInt(n int64) *big.Rat {
	return big.NewRat(n, 1)
}

func acxRatFromFrac(num, den int64) *big.Rat {
	return big.NewRat(num, den)
}

func acxFormatRatLean(r *big.Rat) string {
	if r.IsInt() {
		n := r.Num()
		if n.Sign() < 0 {
			return fmt.Sprintf("(%s : Rat)", n.String())
		}
		return n.String()
	}
	return fmt.Sprintf("((%s : Rat) / %s)", r.Num().String(), r.Denom().String())
}

func acxEvalRat(e *acxExpr, env map[string]acxVal, letEnv map[string]*acxExpr) (acxVal, error) {
	if e == nil {
		return acxVal{}, errors.New("acx: nil rat expr")
	}
	switch e.kind {
	case acxExprInt:
		return acxVal{kind: acxValRat, rat: new(big.Rat).SetInt(e.intVal)}, nil
	case acxExprBool:
		return acxVal{kind: acxValBool, bval: e.boolVal}, nil
	case acxExprVar:
		if v, ok := env[e.text]; ok {
			return v, nil
		}
		if le, ok := letEnv[e.text]; ok {
			return acxEvalRat(le, env, letEnv)
		}
		return acxVal{}, fmt.Errorf("acx: unknown var %q", e.text)
	case acxExprCast:
		return acxEvalRat(e.left, env, letEnv)
	case acxExprPair:
		a, err := acxEvalRat(e.left, env, letEnv)
		if err != nil {
			return acxVal{}, err
		}
		b, err := acxEvalRat(e.right, env, letEnv)
		if err != nil {
			return acxVal{}, err
		}
		return acxVal{kind: acxValPair, first: &a, snd: &b}, nil
	case acxExprProj:
		sub, err := acxEvalRat(e.left, env, letEnv)
		if err != nil {
			return acxVal{}, err
		}
		if sub.kind == acxValPair {
			if e.text == "1" {
				return *sub.first, nil
			}
			if e.text == "2" {
				return *sub.snd, nil
			}
		}
		if sub.kind == acxValRat && e.text == "abs" {
			return acxVal{kind: acxValRat, rat: new(big.Rat).Abs(sub.rat)}, nil
		}
		return acxVal{}, fmt.Errorf("acx: unsupported projection .%s", e.text)
	case acxExprLet:
		if e.left.kind == acxExprLam {
			nlet := make(map[string]*acxExpr, len(letEnv)+1)
			for k, v := range letEnv {
				nlet[k] = v
			}
			nlet[e.text] = e.left
			return acxEvalRat(e.body, env, nlet)
		}
		lv, err := acxEvalRat(e.left, env, letEnv)
		if err != nil {
			return acxVal{}, err
		}
		nenv := make(map[string]acxVal, len(env)+1)
		for k, v := range env {
			nenv[k] = v
		}
		nenv[e.text] = lv
		return acxEvalRat(e.body, nenv, letEnv)
	case acxExprIf:
		cv, err := acxEvalRat(e.cond, env, letEnv)
		if err != nil || cv.kind != acxValBool {
			return acxVal{}, errors.New("acx: non-bool if condition")
		}
		if cv.bval {
			return acxEvalRat(e.left, env, letEnv)
		}
		return acxEvalRat(e.right, env, letEnv)
	case acxExprUnary:
		sub, err := acxEvalRat(e.left, env, letEnv)
		if err != nil {
			return acxVal{}, err
		}
		switch e.text {
		case "-":
			if sub.kind != acxValRat {
				return acxVal{}, errors.New("acx: unary minus on non-rat")
			}
			return acxVal{kind: acxValRat, rat: new(big.Rat).Neg(sub.rat)}, nil
		case "¬", "!", "Not":
			if sub.kind != acxValBool {
				return acxVal{}, errors.New("acx: not on non-bool")
			}
			return acxVal{kind: acxValBool, bval: !sub.bval}, nil
		}
		return acxVal{}, fmt.Errorf("acx: unsupported unary %q", e.text)
	case acxExprBin:
		switch e.text {
		case "→":
			lv, err := acxEvalRat(e.left, env, letEnv)
			if err != nil || lv.kind != acxValBool {
				return acxVal{}, errors.New("acx: non-bool impl lhs")
			}
			if !lv.bval {
				return acxVal{kind: acxValBool, bval: true}, nil
			}
			return acxEvalRat(e.right, env, letEnv)
		case "∧", "&&":
			lv, err := acxEvalRat(e.left, env, letEnv)
			if err != nil || lv.kind != acxValBool {
				return acxVal{}, errors.New("acx: non-bool and lhs")
			}
			if !lv.bval {
				return acxVal{kind: acxValBool, bval: false}, nil
			}
			return acxEvalRat(e.right, env, letEnv)
		case "∨", "||":
			lv, err := acxEvalRat(e.left, env, letEnv)
			if err != nil || lv.kind != acxValBool {
				return acxVal{}, errors.New("acx: non-bool or lhs")
			}
			if lv.bval {
				return acxVal{kind: acxValBool, bval: true}, nil
			}
			return acxEvalRat(e.right, env, letEnv)
		case "↔":
			lv, err := acxEvalRat(e.left, env, letEnv)
			if err != nil || lv.kind != acxValBool {
				return acxVal{}, errors.New("acx: non-bool iff lhs")
			}
			rv, err := acxEvalRat(e.right, env, letEnv)
			if err != nil || rv.kind != acxValBool {
				return acxVal{}, errors.New("acx: non-bool iff rhs")
			}
			return acxVal{kind: acxValBool, bval: lv.bval == rv.bval}, nil
		}

		lv, err := acxEvalRat(e.left, env, letEnv)
		if err != nil {
			return acxVal{}, err
		}
		rv, err := acxEvalRat(e.right, env, letEnv)
		if err != nil {
			return acxVal{}, err
		}
		if lv.kind == acxValPair && rv.kind == acxValPair {
			eq := acxValEqual(lv, rv)
			if e.text == "=" || e.text == "==" {
				return acxVal{kind: acxValBool, bval: eq}, nil
			}
			if e.text == "≠" {
				return acxVal{kind: acxValBool, bval: !eq}, nil
			}
			return acxVal{}, errors.New("acx: unsupported pair op")
		}
		if lv.kind != acxValRat || rv.kind != acxValRat {
			return acxVal{}, fmt.Errorf("acx: type mismatch in %q", e.text)
		}
		switch e.text {
		case "=":
			return acxVal{kind: acxValBool, bval: lv.rat.Cmp(rv.rat) == 0}, nil
		case "==":
			return acxVal{kind: acxValBool, bval: lv.rat.Cmp(rv.rat) == 0}, nil
		case "≠":
			return acxVal{kind: acxValBool, bval: lv.rat.Cmp(rv.rat) != 0}, nil
		case "<":
			return acxVal{kind: acxValBool, bval: lv.rat.Cmp(rv.rat) < 0}, nil
		case "≤":
			return acxVal{kind: acxValBool, bval: lv.rat.Cmp(rv.rat) <= 0}, nil
		case ">":
			return acxVal{kind: acxValBool, bval: lv.rat.Cmp(rv.rat) > 0}, nil
		case "≥":
			return acxVal{kind: acxValBool, bval: lv.rat.Cmp(rv.rat) >= 0}, nil
		case "+":
			return acxVal{kind: acxValRat, rat: new(big.Rat).Add(lv.rat, rv.rat)}, nil
		case "-":
			return acxVal{kind: acxValRat, rat: new(big.Rat).Sub(lv.rat, rv.rat)}, nil
		case "*":
			return acxVal{kind: acxValRat, rat: new(big.Rat).Mul(lv.rat, rv.rat)}, nil
		case "/":
			// Lean 4 Rat division by 0 evaluates to 0.
			if rv.rat.Sign() == 0 {
				return acxVal{kind: acxValRat, rat: acxRatFromInt(0)}, nil
			}
			return acxVal{kind: acxValRat, rat: new(big.Rat).Quo(lv.rat, rv.rat)}, nil
		case "%":
			if !lv.rat.IsInt() || !rv.rat.IsInt() {
				return acxVal{}, errors.New("acx: % on non-integers")
			}
			if rv.rat.Sign() == 0 {
				return acxVal{kind: acxValRat, rat: new(big.Rat).Set(lv.rat)}, nil
			}
			m := new(big.Int).Mod(lv.rat.Num(), rv.rat.Num())
			return acxVal{kind: acxValRat, rat: new(big.Rat).SetInt(m)}, nil
		case "^":
			if !rv.rat.IsInt() || !rv.rat.Num().IsInt64() {
				return acxVal{}, errors.New("acx: non-integer exponent")
			}
			exp := rv.rat.Num().Int64()
			if exp < 0 {
				return acxVal{}, errors.New("acx: negative exponent")
			}
			if exp == 0 {
				return acxVal{kind: acxValRat, rat: acxRatFromInt(1)}, nil
			}
			// Fast path for (-1)^n or 1^n or 0^n with arbitrarily large n!
			if lv.rat.Cmp(acxRatFromInt(0)) == 0 {
				return acxVal{kind: acxValRat, rat: acxRatFromInt(0)}, nil
			}
			if lv.rat.Cmp(acxRatFromInt(1)) == 0 {
				return acxVal{kind: acxValRat, rat: acxRatFromInt(1)}, nil
			}
			if lv.rat.Cmp(acxRatFromInt(-1)) == 0 {
				if exp%2 == 0 {
					return acxVal{kind: acxValRat, rat: acxRatFromInt(1)}, nil
				}
				return acxVal{kind: acxValRat, rat: acxRatFromInt(-1)}, nil
			}
			if exp > 16 {
				return acxVal{}, errors.New("acx: exponent too large")
			}
			res := acxRatFromInt(1)
			for i := int64(0); i < exp; i++ {
				res.Mul(res, lv.rat)
			}
			return acxVal{kind: acxValRat, rat: res}, nil
		}
		return acxVal{}, fmt.Errorf("acx: unsupported rat binop %q", e.text)
	case acxExprCall:
		if e.left.kind == acxExprVar {
			fnName := e.left.text
			if fnName == "abs" || fnName == "Rat.abs" {
				if len(e.args) == 1 {
					av, err := acxEvalRat(e.args[0], env, letEnv)
					if err != nil || av.kind != acxValRat {
						return acxVal{}, errors.New("acx: abs on non-rat")
					}
					return acxVal{kind: acxValRat, rat: new(big.Rat).Abs(av.rat)}, nil
				}
			}
			if fv, ok := env[fnName]; ok && fv.kind == acxValFunc && len(e.args) == 1 {
				av, err := acxEvalRat(e.args[0], env, letEnv)
				if err != nil || av.kind != acxValRat {
					return acxVal{}, errors.New("acx: func arg non-rat")
				}
				res, err := fv.fn(av.rat)
				if err != nil {
					return acxVal{}, err
				}
				return acxVal{kind: acxValRat, rat: res}, nil
			}
			if le, ok := letEnv[fnName]; ok && le.kind == acxExprLam && len(le.binders) == len(e.args) {
				nenv := make(map[string]acxVal, len(env)+len(e.args))
				for k, v := range env {
					nenv[k] = v
				}
				for i, b := range le.binders {
					av, err := acxEvalRat(e.args[i], env, letEnv)
					if err != nil {
						return acxVal{}, err
					}
					nenv[b.name] = av
				}
				return acxEvalRat(le.body, nenv, letEnv)
			}
		}
		return acxVal{}, errors.New("acx: unsupported rat call")
	default:
		return acxVal{}, errors.New("acx: unsupported rat expr")
	}
}

func acxValEqual(a, b acxVal) bool {
	if a.kind != b.kind {
		return false
	}
	switch a.kind {
	case acxValRat:
		return a.rat.Cmp(b.rat) == 0
	case acxValBool:
		return a.bval == b.bval
	case acxValPair:
		return acxValEqual(*a.first, *b.first) && acxValEqual(*a.snd, *b.snd)
	default:
		return false
	}
}

// ===========================================================================
// Domain 1: Analysis Counterexample Hunter (Limits, Continuity, Derivatives, Contractions)
// ===========================================================================

func acxHuntAnalysis(stmt string) CounterexampleResult {
	ast, err := acxParseStatement(stmt)
	if err != nil {
		return CounterexampleResult{}
	}

	letEnv := make(map[string]*acxExpr)
	cur := ast
	for cur.kind == acxExprLet {
		letEnv[cur.text] = cur.left
		cur = cur.body
	}

	anySupported := false

	// 1D. Higher-order function traps over Rat -> Rat (contraction q >= 1, fixed points, etc.).
	if strings.Contains(stmt, "Rat → Rat") || strings.Contains(stmt, "Rat -> Rat") {
		res := acxHuntContractionOrHO(cur, letEnv)
		if res.Found {
			return res
		}
		if res.Supported {
			anySupported = true
		}
	}

	// 1A. Sequence limits: ∀ ε : Rat, [0 < ε →] ∃ N : Nat, ∀ n : Nat, N ≤ n → Body
	if res := acxHuntSequenceLimit(cur, letEnv); res.Found {
		return res
	} else if res.Supported {
		anySupported = true
	}

	// 1B. Non-uniform continuity: ∀ ε : Rat, [0 < ε →] ∃ δ : Rat, 0 < δ ∧ ∀ x y : Rat, Cond → Body
	if res := acxHuntNonUniformContinuity(cur, letEnv); res.Found {
		return res
	} else if res.Supported {
		anySupported = true
	}

	// 1C. False epsilon-delta derivative: [∀ x : Rat,] ∀ ε : Rat, [0 < ε →] ∃ δ : Rat, 0 < δ ∧ ∀ h : Rat, ...
	if res := acxHuntFalseDerivative(cur, letEnv); res.Found {
		return res
	} else if res.Supported {
		anySupported = true
	}

	return CounterexampleResult{Supported: anySupported}
}

// acxFlattenForall collects chained ∀ binders into a flat slice and returns the inner body.
func acxFlattenForall(e *acxExpr) ([]acxBinder, *acxExpr) {
	var bs []acxBinder
	cur := e
	for cur != nil && cur.kind == acxExprForall {
		bs = append(bs, cur.binders...)
		cur = cur.body
	}
	return bs, cur
}

// acxIsPosGuard checks whether an expression is `0 < v` or `v > 0`.
func acxIsPosGuard(e *acxExpr, varName string) bool {
	if e == nil || e.kind != acxExprBin {
		return false
	}
	if e.text == "<" && acxIsZeroExpr(e.left) && acxIsVarExpr(e.right, varName) {
		return true
	}
	if e.text == ">" && acxIsVarExpr(e.left, varName) && acxIsZeroExpr(e.right) {
		return true
	}
	return false
}

func acxIsZeroExpr(e *acxExpr) bool {
	if e == nil {
		return false
	}
	if e.kind == acxExprCast {
		return acxIsZeroExpr(e.left)
	}
	return e.kind == acxExprInt && e.intVal.Sign() == 0
}

func acxIsVarExpr(e *acxExpr, name string) bool {
	if e == nil {
		return false
	}
	if e.kind == acxExprCast {
		return acxIsVarExpr(e.left, name)
	}
	return e.kind == acxExprVar && e.text == name
}

func acxContainsVar(e *acxExpr, name string) bool {
	if e == nil {
		return false
	}
	if e.kind == acxExprVar && e.text == name {
		return true
	}
	if acxContainsVar(e.left, name) || acxContainsVar(e.right, name) || acxContainsVar(e.cond, name) || acxContainsVar(e.body, name) {
		return true
	}
	for _, a := range e.args {
		if acxContainsVar(a, name) {
			return true
		}
	}
	return false
}

// acxCollectDivisions collects all (num, den) pairs of `/` subexpressions where den contains targetVar.
func acxCollectDivisions(e *acxExpr, targetVar string, letEnv map[string]*acxExpr) [][2]*acxExpr {
	var out [][2]*acxExpr
	var walk func(node *acxExpr)
	walk = func(node *acxExpr) {
		if node == nil {
			return
		}
		if node.kind == acxExprBin && node.text == "/" && acxContainsVar(node.right, targetVar) {
			out = append(out, [2]*acxExpr{node.left, node.right})
		}
		walk(node.left)
		walk(node.right)
		walk(node.cond)
		walk(node.body)
		for _, a := range node.args {
			walk(a)
		}
	}
	walk(e)
	return out
}

// acxHasNegOnePow checks if (-1)^n or (-1 : Rat)^n appears in e.
func acxHasNegOnePow(e *acxExpr, varName string) bool {
	if e == nil {
		return false
	}
	if e.kind == acxExprBin && e.text == "^" && acxContainsVar(e.right, varName) {
		base := e.left
		if base.kind == acxExprCast {
			base = base.left
		}
		if base.kind == acxExprUnary && base.text == "-" && base.left.kind == acxExprInt && base.left.intVal.Cmp(big.NewInt(1)) == 0 {
			return true
		}
	}
	if acxHasNegOnePow(e.left, varName) || acxHasNegOnePow(e.right, varName) || acxHasNegOnePow(e.cond, varName) || acxHasNegOnePow(e.body, varName) {
		return true
	}
	for _, a := range e.args {
		if acxHasNegOnePow(a, varName) {
			return true
		}
	}
	return false
}

// --- Sub-engine 1A: Sequence Limits ---

func acxHuntSequenceLimit(ast *acxExpr, letEnv map[string]*acxExpr) CounterexampleResult {
	bs, inner := acxFlattenForall(ast)
	if len(bs) != 1 || strings.TrimSpace(bs[0].typ) != "Rat" {
		return CounterexampleResult{}
	}
	epsName := bs[0].name

	hasEpsGuard := false
	exExpr := inner
	if inner.kind == acxExprBin && inner.text == "→" && acxIsPosGuard(inner.left, epsName) {
		hasEpsGuard = true
		exExpr = inner.right
	}
	if exExpr == nil || exExpr.kind != acxExprExists || len(exExpr.binders) != 1 {
		return CounterexampleResult{}
	}
	nTyp := strings.TrimSpace(exExpr.binders[0].typ)
	if nTyp != "" && nTyp != "Nat" {
		return CounterexampleResult{}
	}
	capN := exExpr.binders[0].name

	// Inner body: ∀ n : Nat, N ≤ n → P(ε, n)
	nBinders, nBody := acxFlattenForall(exExpr.body)
	if len(nBinders) != 1 {
		return CounterexampleResult{}
	}
	smallNTyp := strings.TrimSpace(nBinders[0].typ)
	if smallNTyp != "" && smallNTyp != "Nat" {
		return CounterexampleResult{}
	}
	smallN := nBinders[0].name

	hasNGuard := false
	pred := nBody
	if nBody.kind == acxExprBin && nBody.text == "→" {
		// Check N ≤ n or n ≥ N or N < n
		g := nBody.left
		if g.kind == acxExprBin && ((g.text == "≤" && acxIsVarExpr(g.left, capN) && acxIsVarExpr(g.right, smallN)) ||
			(g.text == "≥" && acxIsVarExpr(g.left, smallN) && acxIsVarExpr(g.right, capN)) ||
			(g.text == "<" && acxIsVarExpr(g.left, capN) && acxIsVarExpr(g.right, smallN))) {
			hasNGuard = true
			pred = nBody.right
		}
	}

	// Candidate epsilon values and symbolic n(N) witnesses.
	type nTemplate struct {
		leanExpr string
		evalN    func(int64) int64
		kind     string // "N", "N+1", "2N", "2N+1"
	}
	nTemplates := []nTemplate{
		{leanExpr: capN, evalN: func(N int64) int64 { return N }, kind: "N"},
		{leanExpr: fmt.Sprintf("%s + 1", capN), evalN: func(N int64) int64 { return N + 1 }, kind: "N+1"},
		{leanExpr: fmt.Sprintf("%s + 2", capN), evalN: func(N int64) int64 { return N + 2 }, kind: "N+2"},
		{leanExpr: fmt.Sprintf("2 * %s", capN), evalN: func(N int64) int64 { return 2 * N }, kind: "2N"},
		{leanExpr: fmt.Sprintf("2 * %s + 1", capN), evalN: func(N int64) int64 { return 2*N + 1 }, kind: "2N+1"},
	}

	epsList := []*big.Rat{
		acxRatFromInt(1),
		acxRatFromFrac(1, 2),
		acxRatFromFrac(1, 4),
		acxRatFromFrac(1, 8),
		acxRatFromFrac(1, 10),
		acxRatFromFrac(1, 100),
	}
	if !hasEpsGuard {
		epsList = append([]*big.Rat{acxRatFromInt(0), acxRatFromInt(-1)}, epsList...)
	}

	testNs := []int64{0, 1, 2, 3, 5, 10, 50, 100, 1000, 10000, 100000}

	for _, eps := range epsList {
		if hasEpsGuard && eps.Sign() <= 0 {
			continue
		}
		for _, tmpl := range nTemplates {
			allFalse := true
			evalOK := true
			for _, N := range testNs {
				nVal := tmpl.evalN(N)
				if hasNGuard && nVal < N {
					allFalse = false
					break
				}
				env := map[string]acxVal{
					epsName: {kind: acxValRat, rat: eps},
					capN:    {kind: acxValRat, rat: acxRatFromInt(N)},
					smallN:  {kind: acxValRat, rat: acxRatFromInt(nVal)},
				}
				v, eerr := acxEvalRat(pred, env, letEnv)
				if eerr != nil || v.kind != acxValBool {
					evalOK = false
					break
				}
				if v.bval {
					allFalse = false
					break
				}
			}
			if !evalOK {
				return CounterexampleResult{Supported: false}
			}
			if allFalse {
				return acxBuildSeqLimitRefutation(epsName, eps, hasEpsGuard, capN, smallN, hasNGuard, tmpl.leanExpr, tmpl.kind, pred, letEnv)
			}
		}
	}

	return CounterexampleResult{Supported: true, Found: false}
}

func acxBuildSeqLimitRefutation(
	epsName string, eps *big.Rat, hasEpsGuard bool,
	capN, smallN string, hasNGuard bool,
	nLean, nKind string,
	pred *acxExpr, letEnv map[string]*acxExpr,
) CounterexampleResult {
	epsLean := acxFormatRatLean(eps)
	obtainLine := fmt.Sprintf("obtain ⟨%s, hN⟩ := h (%s)", capN, epsLean)
	if hasEpsGuard {
		obtainLine = fmt.Sprintf("obtain ⟨%s, hN⟩ := h (%s) (by grind)", capN, epsLean)
	}
	specLine := fmt.Sprintf("have h1 := hN (%s)", nLean)
	if hasNGuard {
		specLine = fmt.Sprintf("have h1 := hN (%s) (by omega)", nLean)
	}

	var tactics []string

	// Candidate 1: oscillating (-1)^n proof if (-1)^n appears.
	if acxHasNegOnePow(pred, smallN) {
		var sb strings.Builder
		sb.WriteString("intro h\n")
		sb.WriteString(obtainLine + "\n")
		sb.WriteString(specLine + "\n")
		switch nKind {
		case "2N":
			sb.WriteString("have hpow_even : ∀ m : Nat, (-1 : Rat) ^ (2 * m) = 1 := by\n")
			sb.WriteString("  intro m\n")
			sb.WriteString("  induction m with\n")
			sb.WriteString("  | zero => exact Rat.pow_zero (-1)\n")
			sb.WriteString("  | succ k ih =>\n")
			sb.WriteString("    have : 2 * (k + 1) = (2 * k + 1) + 1 := by omega\n")
			sb.WriteString("    rw [this, Rat.pow_succ, Rat.pow_succ, ih]\n")
			sb.WriteString("    grind\n")
			sb.WriteString(fmt.Sprintf("have hpow := hpow_even %s\n", capN))
			sb.WriteString("grind\n")
		case "2N+1":
			sb.WriteString("have hpow_even : ∀ m : Nat, (-1 : Rat) ^ (2 * m) = 1 := by\n")
			sb.WriteString("  intro m\n")
			sb.WriteString("  induction m with\n")
			sb.WriteString("  | zero => exact Rat.pow_zero (-1)\n")
			sb.WriteString("  | succ k ih =>\n")
			sb.WriteString("    have : 2 * (k + 1) = (2 * k + 1) + 1 := by omega\n")
			sb.WriteString("    rw [this, Rat.pow_succ, Rat.pow_succ, ih]\n")
			sb.WriteString("    grind\n")
			sb.WriteString(fmt.Sprintf("have hpow_odd : (-1 : Rat) ^ (2 * %s + 1) = -1 := by\n", capN))
			sb.WriteString(fmt.Sprintf("  rw [Rat.pow_succ, hpow_even %s]\n", capN))
			sb.WriteString("  grind\n")
			sb.WriteString("grind\n")
		default:
			sb.WriteString("have hpow_pm : ∀ m : Nat, (-1 : Rat) ^ m = 1 ∨ (-1 : Rat) ^ m = -1 := by\n")
			sb.WriteString("  intro m\n")
			sb.WriteString("  induction m with\n")
			sb.WriteString("  | zero => left; exact Rat.pow_zero (-1)\n")
			sb.WriteString("  | succ k ih =>\n")
			sb.WriteString("    rcases ih with h_eq | h_eq\n")
			sb.WriteString("    · right; rw [Rat.pow_succ, h_eq]; grind\n")
			sb.WriteString("    · left; rw [Rat.pow_succ, h_eq]; grind\n")
			sb.WriteString(fmt.Sprintf("have hpow := hpow_pm (%s)\n", nLean))
			sb.WriteString("rcases hpow with hpow | hpow <;> grind\n")
		}
		tactics = append(tactics, sb.String())
	}

	// Candidate 2: rational division clearing if NUM / DEN with n in DEN appears.
	divs := acxCollectDivisions(pred, smallN, letEnv)
	if len(divs) > 0 {
		subMap := map[string]string{
			smallN: fmt.Sprintf("((%s : Nat) : Rat)", nLean),
		}
		var sb strings.Builder
		sb.WriteString("intro h\n")
		sb.WriteString(obtainLine + "\n")
		sb.WriteString(specLine + "\n")
		denIdxMap := make(map[string]int)
		seenFrac := make(map[string]bool)
		nextDen := 0
		nextFrac := 0
		for _, pair := range divs {
			denStr := acxFormatExpr(pair[1], subMap)
			numStr := acxFormatExpr(pair[0], subMap)
			dIdx, ok := denIdxMap[denStr]
			if !ok {
				dIdx = nextDen
				nextDen++
				denIdxMap[denStr] = dIdx
				sb.WriteString(fmt.Sprintf("have hden%d : (0 : Rat) < %s := by grind\n", dIdx, denStr))
				sb.WriteString(fmt.Sprintf("have hinv%d : (%s)⁻¹ * (%s) = 1 := Rat.inv_mul_cancel _ (by grind)\n", dIdx, denStr, denStr))
			}
			fkey := numStr + "||" + denStr
			if !seenFrac[fkey] {
				seenFrac[fkey] = true
				sb.WriteString(fmt.Sprintf("have hclear%d : ((%s) / (%s)) * (%s) = %s := by\n", nextFrac, numStr, denStr, denStr, numStr))
				sb.WriteString(fmt.Sprintf("  rw [Rat.div_def, Rat.mul_assoc, hinv%d, Rat.mul_one]\n", dIdx))
				nextFrac++
			}
		}
		if pred.kind == acxExprBin && pred.text == "∧" {
			sb.WriteString("have hm1 := Rat.mul_lt_mul_of_pos_right h1.1 hden0\n")
			sb.WriteString("have hm2 := Rat.mul_lt_mul_of_pos_right h1.2 hden0\n")
		} else {
			sb.WriteString("have hm := Rat.mul_lt_mul_of_pos_right h1 hden0\n")
		}
		sb.WriteString("grind\n")
		tactics = append(tactics, sb.String())
	}

	// Candidate 3: direct grind (works for linear/polynomial diverging sequences & missing 0 < ε).
	tactics = append(tactics, fmt.Sprintf("intro h\n%s\n%s\ngrind\n", obtainLine, specLine))

	return CounterexampleResult{
		Supported:     true,
		Found:         true,
		Summary:       fmt.Sprintf("sequence limit counterexample: %s=%s, %s=%s", epsName, eps.RatString(), smallN, nLean),
		CustomTactics: tactics,
	}
}

// --- Sub-engine 1B: Non-Uniform Continuity on Rat ---

func acxHuntNonUniformContinuity(ast *acxExpr, letEnv map[string]*acxExpr) CounterexampleResult {
	bs, inner := acxFlattenForall(ast)
	if len(bs) != 1 || strings.TrimSpace(bs[0].typ) != "Rat" {
		return CounterexampleResult{}
	}
	epsName := bs[0].name

	hasEpsGuard := false
	exExpr := inner
	if inner.kind == acxExprBin && inner.text == "→" && acxIsPosGuard(inner.left, epsName) {
		hasEpsGuard = true
		exExpr = inner.right
	}
	if exExpr == nil || exExpr.kind != acxExprExists || len(exExpr.binders) != 1 {
		return CounterexampleResult{}
	}
	deltaName := exExpr.binders[0].name
	deltaTyp := strings.TrimSpace(exExpr.binders[0].typ)
	if deltaTyp != "" && deltaTyp != "Rat" {
		return CounterexampleResult{}
	}

	hasDeltaGuard := false
	xyForall := exExpr.body
	if exExpr.body.kind == acxExprBin && exExpr.body.text == "∧" && acxIsPosGuard(exExpr.body.left, deltaName) {
		hasDeltaGuard = true
		xyForall = exExpr.body.right
	}
	xyBinders, xyBody := acxFlattenForall(xyForall)
	if len(xyBinders) != 2 {
		return CounterexampleResult{}
	}
	for _, b := range xyBinders {
		t := strings.TrimSpace(b.typ)
		if t != "" && t != "Rat" {
			return CounterexampleResult{}
		}
	}
	xName, yName := xyBinders[0].name, xyBinders[1].name

	type xyTemplate struct {
		xLean    string
		yLean    string
		evalX    func(*big.Rat) *big.Rat
		evalY    func(*big.Rat) *big.Rat
		usesInv  bool
		usesInv2 bool
	}

	templates := []xyTemplate{
		{
			xLean: fmt.Sprintf("1 / %s + 1", deltaName),
			yLean: fmt.Sprintf("1 / %s + 1 + %s / 2", deltaName, deltaName),
			evalX: func(d *big.Rat) *big.Rat { return new(big.Rat).Add(new(big.Rat).Inv(d), acxRatFromInt(1)) },
			evalY: func(d *big.Rat) *big.Rat {
				return new(big.Rat).Add(new(big.Rat).Add(new(big.Rat).Inv(d), acxRatFromInt(1)), new(big.Rat).Quo(d, acxRatFromInt(2)))
			},
			usesInv: true,
		},
		{
			xLean: fmt.Sprintf("2 / %s + 1", deltaName),
			yLean: fmt.Sprintf("2 / %s + 1 + %s / 2", deltaName, deltaName),
			evalX: func(d *big.Rat) *big.Rat {
				return new(big.Rat).Add(new(big.Rat).Quo(acxRatFromInt(2), d), acxRatFromInt(1))
			},
			evalY: func(d *big.Rat) *big.Rat {
				return new(big.Rat).Add(new(big.Rat).Add(new(big.Rat).Quo(acxRatFromInt(2), d), acxRatFromInt(1)), new(big.Rat).Quo(d, acxRatFromInt(2)))
			},
			usesInv: true,
		},
		{
			xLean: fmt.Sprintf("4 / %s + 1", deltaName),
			yLean: fmt.Sprintf("4 / %s + 1 + %s / 2", deltaName, deltaName),
			evalX: func(d *big.Rat) *big.Rat {
				return new(big.Rat).Add(new(big.Rat).Quo(acxRatFromInt(4), d), acxRatFromInt(1))
			},
			evalY: func(d *big.Rat) *big.Rat {
				return new(big.Rat).Add(new(big.Rat).Add(new(big.Rat).Quo(acxRatFromInt(4), d), acxRatFromInt(1)), new(big.Rat).Quo(d, acxRatFromInt(2)))
			},
			usesInv: true,
		},
		{
			xLean: fmt.Sprintf("-(%s / 4)", deltaName),
			yLean: fmt.Sprintf("%s / 4", deltaName),
			evalX: func(d *big.Rat) *big.Rat { return new(big.Rat).Neg(new(big.Rat).Quo(d, acxRatFromInt(4))) },
			evalY: func(d *big.Rat) *big.Rat { return new(big.Rat).Quo(d, acxRatFromInt(4)) },
		},
	}

	epsList := []*big.Rat{acxRatFromInt(1), acxRatFromFrac(1, 2), acxRatFromFrac(1, 4)}
	if !hasEpsGuard {
		epsList = append([]*big.Rat{acxRatFromInt(0), acxRatFromInt(-1)}, epsList...)
	}
	testDeltas := []*big.Rat{
		acxRatFromFrac(1, 1000),
		acxRatFromFrac(1, 100),
		acxRatFromFrac(1, 10),
		acxRatFromFrac(1, 2),
		acxRatFromInt(1),
		acxRatFromInt(2),
		acxRatFromInt(10),
		acxRatFromInt(100),
	}

	for _, eps := range epsList {
		if hasEpsGuard && eps.Sign() <= 0 {
			continue
		}
		for _, tmpl := range templates {
			allFalse := true
			evalOK := true
			for _, d := range testDeltas {
				xv := tmpl.evalX(d)
				yv := tmpl.evalY(d)
				env := map[string]acxVal{
					epsName:   {kind: acxValRat, rat: eps},
					deltaName: {kind: acxValRat, rat: d},
					xName:     {kind: acxValRat, rat: xv},
					yName:     {kind: acxValRat, rat: yv},
				}
				v, eerr := acxEvalRat(xyBody, env, letEnv)
				if eerr != nil || v.kind != acxValBool {
					evalOK = false
					break
				}
				if v.bval {
					allFalse = false
					break
				}
			}
			if !evalOK {
				return CounterexampleResult{Supported: false}
			}
			if allFalse {
				epsLean := acxFormatRatLean(eps)
				var sb strings.Builder
				sb.WriteString("intro h\n")
				if hasEpsGuard && hasDeltaGuard {
					sb.WriteString(fmt.Sprintf("obtain ⟨%s, hδ, hxy⟩ := h (%s) (by grind)\n", deltaName, epsLean))
				} else if hasDeltaGuard {
					sb.WriteString(fmt.Sprintf("obtain ⟨%s, hδ, hxy⟩ := h (%s)\n", deltaName, epsLean))
				} else if hasEpsGuard {
					sb.WriteString(fmt.Sprintf("obtain ⟨%s, hxy⟩ := h (%s) (by grind)\n", deltaName, epsLean))
				} else {
					sb.WriteString(fmt.Sprintf("obtain ⟨%s, hxy⟩ := h (%s)\n", deltaName, epsLean))
				}
				if tmpl.usesInv {
					sb.WriteString(fmt.Sprintf("have hinv : %s * (1 / %s) = 1 := by\n", deltaName, deltaName))
					sb.WriteString(fmt.Sprintf("  rw [Rat.div_def, Rat.one_mul, Rat.mul_inv_cancel %s (by grind)]\n", deltaName))
					sb.WriteString(fmt.Sprintf("have hsq : (0 : Rat) ≤ %s * %s := Rat.mul_nonneg (Rat.le_of_lt hδ) (Rat.le_of_lt hδ)\n", deltaName, deltaName))
				}
				sb.WriteString(fmt.Sprintf("have h1 := hxy (%s) (%s)\n", tmpl.xLean, tmpl.yLean))
				sb.WriteString("grind\n")

				// Second tactic: explicitly pass antecedent proof `(by constructor <;> grind)`.
				var sb2 strings.Builder
				sb2.WriteString("intro h\n")
				if hasEpsGuard && hasDeltaGuard {
					sb2.WriteString(fmt.Sprintf("obtain ⟨%s, hδ, hxy⟩ := h (%s) (by grind)\n", deltaName, epsLean))
				} else if hasDeltaGuard {
					sb2.WriteString(fmt.Sprintf("obtain ⟨%s, hδ, hxy⟩ := h (%s)\n", deltaName, epsLean))
				} else if hasEpsGuard {
					sb2.WriteString(fmt.Sprintf("obtain ⟨%s, hxy⟩ := h (%s) (by grind)\n", deltaName, epsLean))
				} else {
					sb2.WriteString(fmt.Sprintf("obtain ⟨%s, hxy⟩ := h (%s)\n", deltaName, epsLean))
				}
				if tmpl.usesInv {
					sb2.WriteString(fmt.Sprintf("have hinv : %s * (1 / %s) = 1 := by\n", deltaName, deltaName))
					sb2.WriteString(fmt.Sprintf("  rw [Rat.div_def, Rat.one_mul, Rat.mul_inv_cancel %s (by grind)]\n", deltaName))
					sb2.WriteString(fmt.Sprintf("have hsq : (0 : Rat) ≤ %s * %s := Rat.mul_nonneg (Rat.le_of_lt hδ) (Rat.le_of_lt hδ)\n", deltaName, deltaName))
				}
				sb2.WriteString(fmt.Sprintf("have h1 := hxy (%s) (%s) (by constructor <;> grind)\n", tmpl.xLean, tmpl.yLean))
				sb2.WriteString("grind\n")

				return CounterexampleResult{
					Supported:     true,
					Found:         true,
					Summary:       fmt.Sprintf("non-uniform continuity counterexample: %s=%s, %s=%s, %s=%s", epsName, eps.RatString(), xName, tmpl.xLean, yName, tmpl.yLean),
					CustomTactics: []string{sb.String(), sb2.String()},
				}
			}
		}
	}

	return CounterexampleResult{Supported: true, Found: false}
}

// --- Sub-engine 1C: False epsilon-delta Derivatives on Rat ---

func acxHuntFalseDerivative(ast *acxExpr, letEnv map[string]*acxExpr) CounterexampleResult {
	bs, inner := acxFlattenForall(ast)
	// Supports:
	//   ∀ (x : Rat) (ε : Rat), 0 < ε → ∃ δ : Rat, 0 < δ ∧ ∀ h : Rat, ...
	//   ∀ (ε : Rat), 0 < ε → ∃ δ : Rat, 0 < δ ∧ ∀ h : Rat, ...
	if len(bs) < 1 || len(bs) > 2 {
		return CounterexampleResult{}
	}
	for _, b := range bs {
		if strings.TrimSpace(b.typ) != "Rat" {
			return CounterexampleResult{}
		}
	}
	hasX := len(bs) == 2
	xName := ""
	epsName := bs[0].name
	if hasX {
		xName = bs[0].name
		epsName = bs[1].name
	}

	hasEpsGuard := false
	exExpr := inner
	if inner.kind == acxExprBin && inner.text == "→" && acxIsPosGuard(inner.left, epsName) {
		hasEpsGuard = true
		exExpr = inner.right
	}
	if exExpr == nil || exExpr.kind != acxExprExists || len(exExpr.binders) != 1 {
		return CounterexampleResult{}
	}
	deltaName := exExpr.binders[0].name
	deltaTyp := strings.TrimSpace(exExpr.binders[0].typ)
	if deltaTyp != "" && deltaTyp != "Rat" {
		return CounterexampleResult{}
	}

	hasDeltaGuard := false
	hForall := exExpr.body
	if exExpr.body.kind == acxExprBin && exExpr.body.text == "∧" && acxIsPosGuard(exExpr.body.left, deltaName) {
		hasDeltaGuard = true
		hForall = exExpr.body.right
	}
	hBinders, hBody := acxFlattenForall(hForall)
	if len(hBinders) != 1 {
		return CounterexampleResult{}
	}
	hTyp := strings.TrimSpace(hBinders[0].typ)
	if hTyp != "" && hTyp != "Rat" {
		return CounterexampleResult{}
	}
	hName := hBinders[0].name

	xCands := []*big.Rat{acxRatFromInt(0)}
	if hasX {
		xCands = []*big.Rat{acxRatFromInt(0), acxRatFromInt(1), acxRatFromInt(-1), acxRatFromInt(2), acxRatFromFrac(1, 2)}
	}
	epsCands := []*big.Rat{acxRatFromFrac(1, 2), acxRatFromFrac(1, 4), acxRatFromFrac(1, 8), acxRatFromInt(1)}
	if !hasEpsGuard {
		epsCands = append([]*big.Rat{acxRatFromInt(0), acxRatFromInt(-1)}, epsCands...)
	}
	threshCands := []*big.Rat{acxRatFromFrac(1, 2), acxRatFromFrac(1, 4), acxRatFromFrac(1, 8), acxRatFromFrac(1, 16)}
	testDeltas := []*big.Rat{
		acxRatFromFrac(1, 1000),
		acxRatFromFrac(1, 100),
		acxRatFromFrac(1, 16),
		acxRatFromFrac(1, 8),
		acxRatFromFrac(1, 4),
		acxRatFromFrac(1, 2),
		acxRatFromInt(1),
		acxRatFromInt(2),
		acxRatFromInt(10),
	}

	for _, xv := range xCands {
		for _, eps := range epsCands {
			if hasEpsGuard && eps.Sign() <= 0 {
				continue
			}
			for _, thresh := range threshCands {
				allFalse := true
				evalOK := true
				halfThresh := new(big.Rat).Quo(thresh, acxRatFromInt(2))
				for _, d := range testDeltas {
					var hv *big.Rat
					if d.Cmp(thresh) <= 0 {
						hv = new(big.Rat).Quo(d, acxRatFromInt(2))
					} else {
						hv = halfThresh
					}
					env := map[string]acxVal{
						epsName:   {kind: acxValRat, rat: eps},
						deltaName: {kind: acxValRat, rat: d},
						hName:     {kind: acxValRat, rat: hv},
					}
					if hasX {
						env[xName] = acxVal{kind: acxValRat, rat: xv}
					}
					v, eerr := acxEvalRat(hBody, env, letEnv)
					if eerr != nil || v.kind != acxValBool {
						evalOK = false
						break
					}
					if v.bval {
						allFalse = false
						break
					}
				}
				if !evalOK {
					return CounterexampleResult{Supported: false}
				}
				if allFalse {
					return acxBuildDerivRefutation(hasX, xName, xv, epsName, eps, hasEpsGuard, deltaName, hasDeltaGuard, hName, thresh, halfThresh, hBody, letEnv)
				}
			}
		}
	}

	return CounterexampleResult{Supported: true, Found: false}
}

func acxBuildDerivRefutation(
	hasX bool, xName string, xv *big.Rat,
	epsName string, eps *big.Rat, hasEpsGuard bool,
	deltaName string, hasDeltaGuard bool,
	hName string, thresh, halfThresh *big.Rat,
	hBody *acxExpr, letEnv map[string]*acxExpr,
) CounterexampleResult {
	epsLean := acxFormatRatLean(eps)
	threshLean := acxFormatRatLean(thresh)
	halfThreshLean := acxFormatRatLean(halfThresh)

	hCall := fmt.Sprintf("h (%s)", epsLean)
	if hasX {
		hCall = fmt.Sprintf("h (%s) (%s)", acxFormatRatLean(xv), epsLean)
	}
	if hasEpsGuard {
		hCall += " (by grind)"
	}

	obtainLine := fmt.Sprintf("obtain ⟨%s, hh⟩ := %s", deltaName, hCall)
	if hasDeltaGuard {
		obtainLine = fmt.Sprintf("obtain ⟨%s, hδ, hh⟩ := %s", deltaName, hCall)
	}

	// Collect any divisions by h (e.g. ((x + h)^2 - x^2) / h) so we can clear (δ/2) cleanly.
	divs := acxCollectDivisions(hBody, hName, letEnv)
	dHalf := fmt.Sprintf("(%s / 2)", deltaName)
	subMap := map[string]string{hName: dHalf}
	if hasX {
		subMap[xName] = acxFormatRatLean(xv)
	}

	emitDivClear := func(b *strings.Builder, hasConj bool) {
		if len(divs) == 0 {
			return
		}
		b.WriteString("  have hpos : (0 : Rat) < " + dHalf + " := by grind\n")
		b.WriteString(fmt.Sprintf("  have hinvL : (%s)⁻¹ * %s = 1 := Rat.inv_mul_cancel %s (by grind)\n", dHalf, dHalf, dHalf))
		seenFrac := make(map[string]bool)
		nextFrac := 0
		for _, pair := range divs {
			numStr := acxFormatExpr(pair[0], subMap)
			denStr := acxFormatExpr(pair[1], subMap)
			fkey := numStr + "||" + denStr
			if !seenFrac[fkey] {
				seenFrac[fkey] = true
				b.WriteString(fmt.Sprintf("  have hclear%d : ((%s) / (%s)) * (%s) = %s := by\n", nextFrac, numStr, denStr, denStr, numStr))
				b.WriteString("    rw [Rat.div_def, Rat.mul_assoc, hinvL, Rat.mul_one]\n")
				nextFrac++
			}
		}
		if hasConj {
			b.WriteString("  have hm1 := Rat.mul_lt_mul_of_pos_right h1.1 hpos\n")
			b.WriteString("  have hm2 := Rat.mul_lt_mul_of_pos_right h1.2 hpos\n")
		}
		b.WriteString("  have hsq : (0 : Rat) ≤ " + dHalf + " * " + dHalf + " := Rat.mul_nonneg (Rat.le_of_lt hpos) (Rat.le_of_lt hpos)\n")
		b.WriteString(fmt.Sprintf("  have hquad : %s * %s ≤ %s * (%s) := Rat.mul_le_mul_of_nonneg_left (by grind) (Rat.le_of_lt hpos)\n", dHalf, dHalf, dHalf, halfThreshLean))
	}

	var sb strings.Builder
	sb.WriteString("intro h\n")
	sb.WriteString(obtainLine + "\n")
	sb.WriteString(fmt.Sprintf("by_cases hle : %s ≤ %s\n", deltaName, threshLean))
	sb.WriteString(fmt.Sprintf("· have h1 := hh %s (by grind) (by constructor <;> grind)\n", dHalf))
	emitDivClear(&sb, true)
	sb.WriteString("  grind\n")
	sb.WriteString(fmt.Sprintf("· have h1 := hh (%s) (by grind) (by constructor <;> grind)\n", halfThreshLean))
	sb.WriteString("  grind\n")

	var sb2 strings.Builder
	sb2.WriteString("intro h\n")
	sb2.WriteString(obtainLine + "\n")
	sb2.WriteString(fmt.Sprintf("by_cases hle : %s ≤ %s\n", deltaName, threshLean))
	sb2.WriteString(fmt.Sprintf("· have h1 := hh %s\n", dHalf))
	emitDivClear(&sb2, false)
	sb2.WriteString("  grind\n")
	sb2.WriteString(fmt.Sprintf("· have h1 := hh (%s)\n", halfThreshLean))
	sb2.WriteString("  grind\n")

	sum := fmt.Sprintf("derivative counterexample: %s=%s", epsName, eps.RatString())
	if hasX {
		sum = fmt.Sprintf("derivative counterexample: %s=%s, %s=%s", xName, xv.RatString(), epsName, eps.RatString())
	}

	return CounterexampleResult{
		Supported:     true,
		Found:         true,
		Summary:       sum,
		CustomTactics: []string{sb.String(), sb2.String()},
	}
}

// --- Sub-engine 1D: Contraction / Higher-Order Rat -> Rat Traps ---

type acxRatFnCand struct {
	lean string
	fn   func(*big.Rat) (*big.Rat, error)
}

func acxHuntContractionOrHO(ast *acxExpr, letEnv map[string]*acxExpr) CounterexampleResult {
	// Parse top-level universal binders (Rat, Rat → Rat) and hypothesis chain:
	// e.g. ∀ (f : Rat → Rat), H1 → H2 → ∀ (x y : Rat), H3 → H4 → C
	// or   ∀ (q : Rat) (f : Rat → Rat), 0 ≤ q → H1 → ∀ (x y : Rat), ...
	type hoStep struct {
		isBinder bool
		binder   acxBinder
		hyp      *acxExpr
	}
	var steps []hoStep
	cur := ast
	for {
		if cur.kind == acxExprForall {
			for _, b := range cur.binders {
				steps = append(steps, hoStep{isBinder: true, binder: b})
			}
			cur = cur.body
			continue
		}
		if cur.kind == acxExprBin && cur.text == "→" {
			steps = append(steps, hoStep{isBinder: false, hyp: cur.left})
			cur = cur.right
			continue
		}
		break
	}
	concl := cur

	// Require at least one `Rat → Rat` binder and all other binders to be `Rat`.
	fnCount := 0
	ratCount := 0
	for _, st := range steps {
		if !st.isBinder {
			continue
		}
		t := strings.ReplaceAll(strings.TrimSpace(st.binder.typ), "->", "→")
		if t == "Rat → Rat" {
			fnCount++
		} else if t == "Rat" {
			ratCount++
		} else {
			return CounterexampleResult{}
		}
	}
	if fnCount != 1 || ratCount > 4 {
		return CounterexampleResult{}
	}

	fnCands := []acxRatFnCand{
		{lean: "(fun x => x)", fn: func(x *big.Rat) (*big.Rat, error) { return new(big.Rat).Set(x), nil }},
		{lean: "(fun x => x + 1)", fn: func(x *big.Rat) (*big.Rat, error) { return new(big.Rat).Add(x, acxRatFromInt(1)), nil }},
		{lean: "(fun x => -x)", fn: func(x *big.Rat) (*big.Rat, error) { return new(big.Rat).Neg(x), nil }},
		{lean: "(fun x => 2 * x)", fn: func(x *big.Rat) (*big.Rat, error) { return new(big.Rat).Mul(acxRatFromInt(2), x), nil }},
		{lean: "(fun _ => 0)", fn: func(_ *big.Rat) (*big.Rat, error) { return acxRatFromInt(0), nil }},
		{lean: "(fun _ => 1)", fn: func(_ *big.Rat) (*big.Rat, error) { return acxRatFromInt(1), nil }},
		{lean: "(fun x => x * x)", fn: func(x *big.Rat) (*big.Rat, error) { return new(big.Rat).Mul(x, x), nil }},
	}
	scalarCands := []*big.Rat{
		acxRatFromInt(0),
		acxRatFromInt(1),
		acxRatFromInt(2),
		acxRatFromInt(-1),
		acxRatFromFrac(1, 2),
	}
	gridPts := []*big.Rat{
		acxRatFromInt(-2), acxRatFromInt(-1), acxRatFromFrac(-1, 2),
		acxRatFromInt(0), acxRatFromFrac(1, 2), acxRatFromInt(1), acxRatFromInt(2),
	}

	// Helper to check a hypothesis (possibly universally quantified over Rat).
	checkHyp := func(h *acxExpr, env map[string]acxVal) (bool, error) {
		hbs, hinner := acxFlattenForall(h)
		if len(hbs) == 0 {
			v, err := acxEvalRat(h, env, letEnv)
			if err != nil || v.kind != acxValBool {
				return false, errors.New("acx: hyp eval error")
			}
			return v.bval, nil
		}
		if len(hbs) > 2 {
			return false, errors.New("acx: too many hyp binders")
		}
		nenv := make(map[string]acxVal, len(env)+len(hbs))
		for k, v := range env {
			nenv[k] = v
		}
		if len(hbs) == 1 {
			for _, g := range gridPts {
				nenv[hbs[0].name] = acxVal{kind: acxValRat, rat: g}
				v, err := acxEvalRat(hinner, nenv, letEnv)
				if err != nil || v.kind != acxValBool {
					return false, errors.New("acx: hyp1 eval error")
				}
				if !v.bval {
					return false, nil
				}
			}
			return true, nil
		}
		for _, g1 := range gridPts {
			nenv[hbs[0].name] = acxVal{kind: acxValRat, rat: g1}
			for _, g2 := range gridPts {
				nenv[hbs[1].name] = acxVal{kind: acxValRat, rat: g2}
				v, err := acxEvalRat(hinner, nenv, letEnv)
				if err != nil || v.kind != acxValBool {
					return false, errors.New("acx: hyp2 eval error")
				}
				if !v.bval {
					return false, nil
				}
			}
		}
		return true, nil
	}

	// Collect binder indices.
	var ratBinders []string
	var fnBinder string
	for _, st := range steps {
		if !st.isBinder {
			continue
		}
		t := strings.ReplaceAll(strings.TrimSpace(st.binder.typ), "->", "→")
		if t == "Rat → Rat" {
			fnBinder = st.binder.name
		} else {
			ratBinders = append(ratBinders, st.binder.name)
		}
	}

	// Search over (fnCand, scalarAssignments).
	for _, fc := range fnCands {
		env := map[string]acxVal{
			fnBinder: {kind: acxValFunc, fn: fc.fn},
		}
		curScalars := make([]*big.Rat, len(ratBinders))
		var found bool
		var searchScalars func(idx int)
		searchScalars = func(idx int) {
			if found {
				return
			}
			if idx == len(ratBinders) {
				for i, nm := range ratBinders {
					env[nm] = acxVal{kind: acxValRat, rat: curScalars[i]}
				}
				// Check all hypotheses hold.
				for _, st := range steps {
					if st.isBinder {
						continue
					}
					ok, err := checkHyp(st.hyp, env)
					if err != nil || !ok {
						return
					}
				}
				// Check conclusion is FALSE (supports both ground conclusion and `∃ x : Rat, ...`).
				if concl.kind == acxExprExists && len(concl.binders) == 1 {
					// Check if `∃ x : Rat, P(x)` is false on all grid points.
					exVar := concl.binders[0].name
					nenv := make(map[string]acxVal, len(env)+1)
					for k, v := range env {
						nenv[k] = v
					}
					for _, g := range gridPts {
						nenv[exVar] = acxVal{kind: acxValRat, rat: g}
						v, err := acxEvalRat(concl.body, nenv, letEnv)
						if err != nil || v.kind != acxValBool || v.bval {
							return
						}
					}
					found = true
					return
				}
				v, err := acxEvalRat(concl, env, letEnv)
				if err != nil || v.kind != acxValBool {
					return
				}
				if !v.bval {
					found = true
				}
				return
			}
			for _, sc := range scalarCands {
				curScalars[idx] = sc
				searchScalars(idx + 1)
				if found {
					return
				}
			}
		}
		searchScalars(0)
		if found {
			// Build Lean 4 proof applying h to binders and proving each hypothesis.
			var args1 []string
			var args2 []string
			scalarMap := make(map[string]*big.Rat, len(ratBinders))
			for i, nm := range ratBinders {
				scalarMap[nm] = curScalars[i]
			}
			for _, st := range steps {
				if st.isBinder {
					t := strings.ReplaceAll(strings.TrimSpace(st.binder.typ), "->", "→")
					if t == "Rat → Rat" {
						args1 = append(args1, fc.lean)
						args2 = append(args2, fc.lean)
					} else {
						s := fmt.Sprintf("(%s)", acxFormatRatLean(scalarMap[st.binder.name]))
						args1 = append(args1, s)
						args2 = append(args2, s)
					}
				} else {
					hbs, _ := acxFlattenForall(st.hyp)
					if len(hbs) > 0 {
						var bnames []string
						for _, b := range hbs {
							bnames = append(bnames, b.name)
						}
						args1 = append(args1, fmt.Sprintf("(by intro %s; grind)", strings.Join(bnames, " ")))
						args2 = append(args2, fmt.Sprintf("(by intro %s; split <;> constructor <;> grind)", strings.Join(bnames, " ")))
					} else {
						args1 = append(args1, "(by grind)")
						args2 = append(args2, "(by grind)")
					}
				}
			}
			var tacs []string
			if concl.kind == acxExprExists && len(concl.binders) == 1 {
				exVar := concl.binders[0].name
				tacs = append(tacs,
					fmt.Sprintf("intro h\nobtain ⟨%s, hx⟩ := h %s\ngrind\n", exVar, strings.Join(args1, " ")),
					fmt.Sprintf("intro h\nobtain ⟨%s, hx⟩ := h %s\ngrind\n", exVar, strings.Join(args2, " ")),
				)
			} else {
				tacs = append(tacs,
					fmt.Sprintf("intro h\nhave h1 := h %s\ngrind\n", strings.Join(args1, " ")),
					fmt.Sprintf("intro h\nhave h1 := h %s\ngrind\n", strings.Join(args2, " ")),
				)
			}
			var parts []string
			parts = append(parts, fmt.Sprintf("%s=%s", fnBinder, fc.lean))
			for i, nm := range ratBinders {
				parts = append(parts, fmt.Sprintf("%s=%s", nm, curScalars[i].RatString()))
			}
			return CounterexampleResult{
				Supported:     true,
				Found:         true,
				Summary:       "analysis HO counterexample: " + strings.Join(parts, ", "),
				CustomTactics: tacs,
			}
		}
	}

	return CounterexampleResult{Supported: true, Found: false}
}

// ===========================================================================
// Domain 2: Complex / Gaussian (Q(i) / Z[i]) Counterexample Hunter
// ===========================================================================

type acxCGVarSpec struct {
	name string
	kind string // "int", "rat", "int_pair", "rat_pair"
}

func acxParseCGType(typ string) (string, bool) {
	t := strings.TrimSpace(typ)
	t = strings.Trim(t, "()")
	t = strings.TrimSpace(t)
	switch t {
	case "Int":
		return "int", true
	case "Rat":
		return "rat", true
	case "Int × Int":
		return "int_pair", true
	case "Rat × Rat":
		return "rat_pair", true
	}
	return "", false
}

func acxHuntComplexGaussian(stmt string) CounterexampleResult {
	ast, err := acxParseStatement(stmt)
	if err != nil {
		return CounterexampleResult{}
	}

	letEnv := make(map[string]*acxExpr)
	cur := ast
	for cur.kind == acxExprLet {
		letEnv[cur.text] = cur.left
		cur = cur.body
	}

	bs, body := acxFlattenForall(cur)
	if len(bs) == 0 || len(bs) > 8 {
		return CounterexampleResult{}
	}

	specs := make([]acxCGVarSpec, len(bs))
	allInt := true
	for i, b := range bs {
		k, ok := acxParseCGType(b.typ)
		if !ok {
			return CounterexampleResult{}
		}
		if k == "rat" || k == "rat_pair" {
			allInt = false
		}
		specs[i] = acxCGVarSpec{name: b.name, kind: k}
	}

	// Reject nested quantifiers in body (those are handled by Domain 1).
	if acxHasQuantifier(body) {
		return CounterexampleResult{}
	}

	// Flatten pair variables into scalar coordinates for uniform search.
	type coordSpec struct {
		varIdx int
		isSnd  bool
		isRat  bool
	}
	var coords []coordSpec
	for i, sp := range specs {
		switch sp.kind {
		case "int":
			coords = append(coords, coordSpec{varIdx: i, isRat: false})
		case "rat":
			coords = append(coords, coordSpec{varIdx: i, isRat: true})
		case "int_pair":
			coords = append(coords, coordSpec{varIdx: i, isSnd: false, isRat: false})
			coords = append(coords, coordSpec{varIdx: i, isSnd: true, isRat: false})
		case "rat_pair":
			coords = append(coords, coordSpec{varIdx: i, isSnd: false, isRat: true})
			coords = append(coords, coordSpec{varIdx: i, isSnd: true, isRat: true})
		}
	}
	if len(coords) > 8 {
		return CounterexampleResult{}
	}

	buildEnv := func(vals []*big.Rat) map[string]acxVal {
		env := make(map[string]acxVal, len(specs))
		ci := 0
		for _, sp := range specs {
			switch sp.kind {
			case "int", "rat":
				env[sp.name] = acxVal{kind: acxValRat, rat: vals[ci]}
				ci++
			case "int_pair", "rat_pair":
				a := acxVal{kind: acxValRat, rat: vals[ci]}
				b := acxVal{kind: acxValRat, rat: vals[ci+1]}
				env[sp.name] = acxVal{kind: acxValPair, first: &a, snd: &b}
				ci += 2
			}
		}
		return env
	}

	evalCoords := func(vals []*big.Rat) (bool, error) {
		v, eerr := acxEvalRat(body, buildEnv(vals), letEnv)
		if eerr != nil {
			return false, eerr
		}
		if v.kind != acxValBool {
			return false, errors.New("acx: non-bool body")
		}
		return v.bval, nil
	}

	// Phase 1: small integer grid {0, 1, -1, 2}.
	smallGrid := []*big.Rat{acxRatFromInt(0), acxRatFromInt(1), acxRatFromInt(-1), acxRatFromInt(2)}
	if len(coords) >= 5 {
		smallGrid = []*big.Rat{acxRatFromInt(0), acxRatFromInt(1), acxRatFromInt(-1)}
	}

	curVals := make([]*big.Rat, len(coords))
	var foundVals []*big.Rat
	supported := true
	evals := 0
	const maxGrid = 4096

	var dfs func(k int)
	dfs = func(k int) {
		if foundVals != nil || !supported || evals >= maxGrid {
			return
		}
		if k == len(coords) {
			evals++
			ok, eerr := evalCoords(curVals)
			if eerr != nil {
				supported = false
				return
			}
			if !ok {
				foundVals = append([]*big.Rat(nil), curVals...)
			}
			return
		}
		for _, c := range smallGrid {
			curVals[k] = c
			dfs(k + 1)
			if foundVals != nil || !supported || evals >= maxGrid {
				return
			}
		}
	}
	dfs(0)

	// Phase 2: deterministic rational / wider integer sampling if needed.
	if foundVals == nil && supported {
		pool := []*big.Rat{
			acxRatFromInt(0), acxRatFromInt(1), acxRatFromInt(-1),
			acxRatFromInt(2), acxRatFromInt(-2), acxRatFromInt(3), acxRatFromInt(-3),
		}
		ratPool := append(append([]*big.Rat(nil), pool...),
			acxRatFromFrac(1, 2), acxRatFromFrac(-1, 2),
			acxRatFromFrac(1, 3), acxRatFromFrac(2, 3),
		)
		seed := uint64(0x517cc1b727220a95)
		nextRand := func() uint64 {
			seed = seed*6364136223846793005 + 1442695040888963407
			return seed >> 33
		}
		for s := 0; s < 512 && foundVals == nil && supported; s++ {
			for i, c := range coords {
				if c.isRat {
					curVals[i] = ratPool[nextRand()%uint64(len(ratPool))]
				} else {
					curVals[i] = pool[nextRand()%uint64(len(pool))]
				}
			}
			ok, eerr := evalCoords(curVals)
			if eerr != nil {
				supported = false
				break
			}
			if !ok {
				foundVals = append([]*big.Rat(nil), curVals...)
			}
		}
	}

	if !supported {
		return CounterexampleResult{Supported: false}
	}
	if foundVals == nil {
		return CounterexampleResult{Supported: true, Found: false}
	}

	// Shrink coordinates toward 0, 1, -1.
	shrinkOrder := []*big.Rat{acxRatFromInt(0), acxRatFromInt(1), acxRatFromInt(-1)}
	for i := range foundVals {
		for _, cand := range shrinkOrder {
			if cand.Cmp(foundVals[i]) == 0 {
				continue
			}
			orig := foundVals[i]
			foundVals[i] = cand
			ok, eerr := evalCoords(foundVals)
			if eerr == nil && !ok {
				break
			}
			foundVals[i] = orig
		}
	}

	// Render witness arguments for Lean 4.
	var argStrs []string
	var sumParts []string
	ci := 0
	for _, sp := range specs {
		switch sp.kind {
		case "int":
			n := foundVals[ci].Num().String()
			argStrs = append(argStrs, fmt.Sprintf("(%s : Int)", n))
			sumParts = append(sumParts, fmt.Sprintf("%s=%s", sp.name, n))
			ci++
		case "rat":
			r := acxFormatRatLean(foundVals[ci])
			argStrs = append(argStrs, fmt.Sprintf("(%s)", r))
			sumParts = append(sumParts, fmt.Sprintf("%s=%s", sp.name, foundVals[ci].RatString()))
			ci++
		case "int_pair":
			a := foundVals[ci].Num().String()
			b := foundVals[ci+1].Num().String()
			argStrs = append(argStrs, fmt.Sprintf("((%s : Int), (%s : Int))", a, b))
			sumParts = append(sumParts, fmt.Sprintf("%s=(%s,%s)", sp.name, a, b))
			ci += 2
		case "rat_pair":
			a := acxFormatRatLean(foundVals[ci])
			b := acxFormatRatLean(foundVals[ci+1])
			argStrs = append(argStrs, fmt.Sprintf("(%s, %s)", a, b))
			sumParts = append(sumParts, fmt.Sprintf("%s=(%s,%s)", sp.name, foundVals[ci].RatString(), foundVals[ci+1].RatString()))
			ci += 2
		}
	}

	app := "h " + strings.Join(argStrs, " ")
	var tactics []string
	if allInt {
		tactics = []string{
			fmt.Sprintf("intro h\nhave h1 := %s\nrevert h1\ndecide\n", app),
			fmt.Sprintf("intro h\nhave h1 := %s\nomega\n", app),
			fmt.Sprintf("intro h\nhave h1 := %s\ngrind\n", app),
		}
	} else {
		tactics = []string{
			fmt.Sprintf("intro h\nhave h1 := %s\ngrind\n", app),
			fmt.Sprintf("intro h\nhave h1 := %s\nrevert h1\ndecide\n", app),
		}
	}

	// Deterministic summary ordering (already in binder order).
	sort.SliceStable(sumParts, func(i, j int) bool { return false })

	return CounterexampleResult{
		Supported:     true,
		Found:         true,
		Summary:       "complex/gaussian counterexample: " + strings.Join(sumParts, ", "),
		CustomTactics: tactics,
	}
}

func acxHasQuantifier(e *acxExpr) bool {
	if e == nil {
		return false
	}
	if e.kind == acxExprForall || e.kind == acxExprExists {
		return true
	}
	if acxHasQuantifier(e.left) || acxHasQuantifier(e.right) || acxHasQuantifier(e.cond) || acxHasQuantifier(e.body) {
		return true
	}
	for _, a := range e.args {
		if acxHasQuantifier(a) {
			return true
		}
	}
	return false
}
