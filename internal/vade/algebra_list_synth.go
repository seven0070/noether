package vade

import (
	"fmt"
	"math/big"
	"sort"
	"strings"
	"unicode"
	"unicode/utf8"
)

// SynthesizeAlgebraListProof implements Noether's Engine #9 (`algebra_list`),
// a zero-AI, zero-Mathlib pure core Lean 4.37.1 symbolic proof synthesizer
// covering three general mathematical domains:
//
//   - Engine A1 — Universal Equational Abstract Algebra over arbitrary carrier
//     `(G : Type)`: groups (left- or right-sided axioms), monoids, identity
//     uniqueness, involution groups ⇒ abelian, Eckmann–Hilton (shared or
//     distinct identities), and abstract rings / near-rings. Soundness is
//     checked first over a comprehensive finite-model library (including all
//     16 two-element magmas, S_3, D_4, C_2..C_7, non-cancellative monoids,
//     non-associative unital loops, finite commutative & non-commutative rings,
//     near-rings, and Eckmann–Hilton countermodels) plus free-algebra word
//     reduction.
//   - Engine A2 — Structural `List` & Polymorphic Data-Structure Induction over
//     `List α`, `List Nat`, and `List Int`: supports `++`, `::`, `[]`,
//     `List.reverse`, `List.length`, `List.map`, `List.filter`, `List.sum`,
//     `List.foldl`, `List.foldr`, `List.replicate`, `List.take`, `List.drop`
//     (and dot-notation equivalents). Soundness is checked first by concrete
//     evaluation over finite lists and non-commuting functions/predicates.
//   - Engine A3 — Componentwise Matrix Algebra over `Int` and `Rat`:
//     multi-variable nonlinear polynomial matrix identities (4..18 variables,
//     degree ≥ 2 — e.g. 2×2 and 3×3 det(AB) = det(A)det(B), Cayley–Hamilton,
//     trace cyclicity, adjugate identities, SL_2 unimodularity). Soundness is
//     checked first via exact `*big.Rat` evaluation on ≥ 12 deterministic
//     satisfying assignments (with linear-pivot solving for equality
//     hypotheses).
func SynthesizeAlgebraListProof(stmt string) (string, bool) {
	return SynthesizeAlgebraListProofForTheorem("", stmt)
}

// SynthesizeAlgebraListProofForTheorem is like SynthesizeAlgebraListProof,
// additionally accepting the target theorem identifier so `let rec` list
// induction proofs can qualify lifted definitions under `<thmName>__stmt.<fn>`.
func SynthesizeAlgebraListProofForTheorem(thmName, stmt string) (string, bool) {
	trimmed := strings.TrimSpace(stmt)
	if trimmed == "" {
		return "", false
	}
	if err := ValidateLeanStatement(trimmed); err != nil {
		return "", false
	}
	// Quick lexical guard: Engine #9 handles universal equational/structural/matrix
	// goals, not existential witnesses.
	if strings.Contains(trimmed, "∃") || strings.Contains(trimmed, "exists ") {
		return "", false
	}

	if statementContainsLetRec(trimmed) {
		if body, ok := alSynthLetRecList(thmName, trimmed); ok {
			if err := VerifyCandidateProofBody(body); err == nil {
				return body, true
			}
		}
		return "", false
	}

	tel, ok := alParseTelescope(trimmed)
	if !ok || tel == nil || tel.Conclusion == nil {
		return "", false
	}

	if body, ok := alSynthAbstractAlgebra(tel); ok {
		if err := VerifyCandidateProofBody(body); err == nil {
			return body, true
		}
	}
	if body, ok := alSynthStructuralList(tel); ok {
		if err := VerifyCandidateProofBody(body); err == nil {
			return body, true
		}
	}
	if body, ok := alSynthMatrixAlgebra(tel); ok {
		if err := VerifyCandidateProofBody(body); err == nil {
			return body, true
		}
	}
	return "", false
}

// ============================================================================
// Shared Lexer, AST, and Universal Telescope Parser
// ============================================================================

type alTokKind int

const (
	alTokEOF alTokKind = iota
	alTokIdent
	alTokInt
	alTokForall // ∀ | forall
	alTokFun    // fun
	alTokIf     // if
	alTokThen   // then
	alTokElse   // else
	alTokLParen
	alTokRParen
	alTokLBrace
	alTokRBrace
	alTokLBrack
	alTokRBrack
	alTokComma
	alTokColon
	alTokDot
	alTokArrow    // → | ->
	alTokFatArrow // =>
	alTokAnd      // ∧ | /\
	alTokOr       // ∨ | \/
	alTokNot      // ¬
	alTokEq       // =
	alTokNe       // ≠ | !=
	alTokLe       // ≤ | <=
	alTokLt       // <
	alTokGe       // ≥ | >=
	alTokGt       // >
	alTokAppend   // ++
	alTokCons     // ::
	alTokPlus     // +
	alTokMinus    // -
	alTokStar     // *
	alTokSlash    // /
	alTokPercent  // %
	alTokCaret    // ^
	alTokBoolAnd  // &&
	alTokBoolOr   // ||
	alTokBoolEq   // ==
	alTokBang     // !
	alTokLet      // let
	alTokIn       // in
	alTokSemi     // ;
	alTokAssign   // :=
)

type alTok struct {
	Kind alTokKind
	Text string
}

func alLex(src string) ([]alTok, bool) {
	var toks []alTok
	n := len(src)
	for i := 0; i < n; {
		r, sz := utf8.DecodeRuneInString(src[i:])
		if r == utf8.RuneError && sz == 1 {
			return nil, false
		}
		if unicode.IsSpace(r) {
			i += sz
			continue
		}
		// Multi-character ASCII/Unicode operators.
		switch {
		case r == '∀':
			toks = append(toks, alTok{Kind: alTokForall, Text: "∀"})
			i += sz
			continue
		case r == '→':
			toks = append(toks, alTok{Kind: alTokArrow, Text: "→"})
			i += sz
			continue
		case r == '∧':
			toks = append(toks, alTok{Kind: alTokAnd, Text: "∧"})
			i += sz
			continue
		case r == '∨':
			toks = append(toks, alTok{Kind: alTokOr, Text: "∨"})
			i += sz
			continue
		case r == '¬':
			toks = append(toks, alTok{Kind: alTokNot, Text: "¬"})
			i += sz
			continue
		case r == '≠':
			toks = append(toks, alTok{Kind: alTokNe, Text: "≠"})
			i += sz
			continue
		case r == '≤':
			toks = append(toks, alTok{Kind: alTokLe, Text: "≤"})
			i += sz
			continue
		case r == '≥':
			toks = append(toks, alTok{Kind: alTokGe, Text: "≥"})
			i += sz
			continue
		}

		if i+1 < n {
			two := src[i : i+2]
			switch two {
			case "->":
				toks = append(toks, alTok{Kind: alTokArrow, Text: "→"})
				i += 2
				continue
			case "=>":
				toks = append(toks, alTok{Kind: alTokFatArrow, Text: "=>"})
				i += 2
				continue
			case "/\\":
				toks = append(toks, alTok{Kind: alTokAnd, Text: "∧"})
				i += 2
				continue
			case "\\/":
				toks = append(toks, alTok{Kind: alTokOr, Text: "∨"})
				i += 2
				continue
			case "!=":
				toks = append(toks, alTok{Kind: alTokNe, Text: "≠"})
				i += 2
				continue
			case "<=":
				toks = append(toks, alTok{Kind: alTokLe, Text: "≤"})
				i += 2
				continue
			case ">=":
				toks = append(toks, alTok{Kind: alTokGe, Text: "≥"})
				i += 2
				continue
			case "++":
				toks = append(toks, alTok{Kind: alTokAppend, Text: "++"})
				i += 2
				continue
			case "::":
				toks = append(toks, alTok{Kind: alTokCons, Text: "::"})
				i += 2
				continue
			case "&&":
				toks = append(toks, alTok{Kind: alTokBoolAnd, Text: "&&"})
				i += 2
				continue
			case "||":
				toks = append(toks, alTok{Kind: alTokBoolOr, Text: "||"})
				i += 2
				continue
			case "==":
				toks = append(toks, alTok{Kind: alTokBoolEq, Text: "=="})
				i += 2
				continue
			case ":=":
				toks = append(toks, alTok{Kind: alTokAssign, Text: ":="})
				i += 2
				continue
			}
		}

		switch src[i] {
		case '(':
			toks = append(toks, alTok{Kind: alTokLParen, Text: "("})
			i++
			continue
		case ')':
			toks = append(toks, alTok{Kind: alTokRParen, Text: ")"})
			i++
			continue
		case '{':
			toks = append(toks, alTok{Kind: alTokLBrace, Text: "{"})
			i++
			continue
		case '}':
			toks = append(toks, alTok{Kind: alTokRBrace, Text: "}"})
			i++
			continue
		case '[':
			toks = append(toks, alTok{Kind: alTokLBrack, Text: "["})
			i++
			continue
		case ']':
			toks = append(toks, alTok{Kind: alTokRBrack, Text: "]"})
			i++
			continue
		case ',':
			toks = append(toks, alTok{Kind: alTokComma, Text: ","})
			i++
			continue
		case ':':
			toks = append(toks, alTok{Kind: alTokColon, Text: ":"})
			i++
			continue
		case ';':
			toks = append(toks, alTok{Kind: alTokSemi, Text: ";"})
			i++
			continue
		case '.':
			toks = append(toks, alTok{Kind: alTokDot, Text: "."})
			i++
			continue
		case '=':
			toks = append(toks, alTok{Kind: alTokEq, Text: "="})
			i++
			continue
		case '<':
			toks = append(toks, alTok{Kind: alTokLt, Text: "<"})
			i++
			continue
		case '>':
			toks = append(toks, alTok{Kind: alTokGt, Text: ">"})
			i++
			continue
		case '+':
			toks = append(toks, alTok{Kind: alTokPlus, Text: "+"})
			i++
			continue
		case '-':
			toks = append(toks, alTok{Kind: alTokMinus, Text: "-"})
			i++
			continue
		case '*':
			toks = append(toks, alTok{Kind: alTokStar, Text: "*"})
			i++
			continue
		case '/':
			toks = append(toks, alTok{Kind: alTokSlash, Text: "/"})
			i++
			continue
		case '%':
			toks = append(toks, alTok{Kind: alTokPercent, Text: "%"})
			i++
			continue
		case '^':
			toks = append(toks, alTok{Kind: alTokCaret, Text: "^"})
			i++
			continue
		case '!':
			toks = append(toks, alTok{Kind: alTokBang, Text: "!"})
			i++
			continue
		}

		// Integer literal.
		if r >= '0' && r <= '9' {
			start := i
			for i < n && src[i] >= '0' && src[i] <= '9' {
				i++
			}
			toks = append(toks, alTok{Kind: alTokInt, Text: src[start:i]})
			continue
		}

		// Identifier (supports Unicode letters like α, β, γ, underscores, digits, primes).
		if unicode.IsLetter(r) || r == '_' {
			start := i
			i += sz
			for i < n {
				r2, sz2 := utf8.DecodeRuneInString(src[i:])
				if unicode.IsLetter(r2) || unicode.IsDigit(r2) || r2 == '_' || r2 == '\'' {
					i += sz2
				} else {
					break
				}
			}
			word := src[start:i]
			switch word {
			case "forall":
				toks = append(toks, alTok{Kind: alTokForall, Text: "∀"})
			case "fun":
				toks = append(toks, alTok{Kind: alTokFun, Text: "fun"})
			case "if":
				toks = append(toks, alTok{Kind: alTokIf, Text: "if"})
			case "then":
				toks = append(toks, alTok{Kind: alTokThen, Text: "then"})
			case "else":
				toks = append(toks, alTok{Kind: alTokElse, Text: "else"})
			case "let":
				toks = append(toks, alTok{Kind: alTokLet, Text: "let"})
			case "in":
				toks = append(toks, alTok{Kind: alTokIn, Text: "in"})
			default:
				toks = append(toks, alTok{Kind: alTokIdent, Text: word})
			}
			continue
		}

		// Unknown character — decline cleanly rather than misparsing.
		return nil, false
	}
	toks = append(toks, alTok{Kind: alTokEOF})
	return toks, true
}

// Type AST.
type alTypeKind int

const (
	alTUnknown alTypeKind = iota
	alTType               // Type
	alTPrim               // Nat, Int, Rat, Bool, or carrier / type var like G, α
	alTList               // List Elem
	alTFun                // From → To
)

type alType struct {
	Kind alTypeKind
	Name string
	Elem *alType
	From *alType
	To   *alType
}

func (t *alType) String() string {
	if t == nil {
		return ""
	}
	switch t.Kind {
	case alTType:
		return "Type"
	case alTPrim:
		return t.Name
	case alTList:
		if t.Elem != nil && (t.Elem.Kind == alTFun || t.Elem.Kind == alTList) {
			return "List (" + t.Elem.String() + ")"
		}
		return "List " + t.Elem.String()
	case alTFun:
		lhs := t.From.String()
		if t.From != nil && t.From.Kind == alTFun {
			lhs = "(" + lhs + ")"
		}
		return lhs + " → " + t.To.String()
	default:
		return "?"
	}
}

func alTypesEqual(a, b *alType) bool {
	if a == nil || b == nil {
		return a == b
	}
	if a.Kind != b.Kind || a.Name != b.Name {
		return false
	}
	return alTypesEqual(a.Elem, b.Elem) && alTypesEqual(a.From, b.From) && alTypesEqual(a.To, b.To)
}

// Expression AST.
type alExprKind int

const (
	alEVar alExprKind = iota
	alEInt
	alEBool
	alEListLit
	alEApp
	alEBin
	alEUnary
	alELam
	alEForall
	alEIf
	alEAscribe
	alELet
)

type alBinder struct {
	Name     string
	Type     *alType // nil when unannotated
	Implicit bool
}

type alExpr struct {
	Kind    alExprKind
	Name    string
	IntVal  *big.Int
	BoolVal bool
	Op      string
	Fn      *alExpr
	Arg     *alExpr
	Left    *alExpr
	Right   *alExpr
	Cond    *alExpr
	Then    *alExpr
	Else    *alExpr
	Val     *alExpr
	Items   []*alExpr
	Binders []alBinder
	Body    *alExpr
	TypeAnn *alType
}

type alParser struct {
	toks []alTok
	pos  int
}

func (p *alParser) peek() alTok {
	if p.pos >= len(p.toks) {
		return alTok{Kind: alTokEOF}
	}
	return p.toks[p.pos]
}

func (p *alParser) peekAt(off int) alTok {
	idx := p.pos + off
	if idx < 0 || idx >= len(p.toks) {
		return alTok{Kind: alTokEOF}
	}
	return p.toks[idx]
}

func (p *alParser) next() alTok {
	t := p.peek()
	if p.pos < len(p.toks) {
		p.pos++
	}
	return t
}

func (p *alParser) parseType() (*alType, bool) {
	lhs, ok := p.parseTypeAtom()
	if !ok {
		return nil, false
	}
	if p.peek().Kind == alTokArrow {
		p.next()
		rhs, ok := p.parseType()
		if !ok {
			return nil, false
		}
		return &alType{Kind: alTFun, From: lhs, To: rhs}, true
	}
	return lhs, true
}

func (p *alParser) parseTypeAtom() (*alType, bool) {
	t := p.peek()
	switch t.Kind {
	case alTokLParen:
		p.next()
		inner, ok := p.parseType()
		if !ok || p.peek().Kind != alTokRParen {
			return nil, false
		}
		p.next()
		return inner, true
	case alTokIdent:
		p.next()
		if t.Text == "Type" {
			// Optional universe level like `Type 0` or `Type _`.
			if p.peek().Kind == alTokInt || (p.peek().Kind == alTokIdent && p.peek().Text == "_") {
				p.next()
			}
			return &alType{Kind: alTType, Name: "Type"}, true
		}
		if t.Text == "List" {
			elem, ok := p.parseTypeAtom()
			if !ok {
				return nil, false
			}
			return &alType{Kind: alTList, Elem: elem}, true
		}
		return &alType{Kind: alTPrim, Name: t.Text}, true
	default:
		return nil, false
	}
}

func (p *alParser) parseForallBinders() ([]alBinder, bool) {
	var binders []alBinder
	for {
		t := p.peek()
		if t.Kind == alTokComma {
			p.next()
			if len(binders) == 0 {
				return nil, false
			}
			return binders, true
		}
		if t.Kind == alTokLParen || t.Kind == alTokLBrace {
			closeKind := alTokRParen
			implicit := false
			if t.Kind == alTokLBrace {
				closeKind = alTokRBrace
				implicit = true
			}
			p.next()
			var names []string
			for p.peek().Kind == alTokIdent {
				names = append(names, p.next().Text)
			}
			if len(names) == 0 {
				return nil, false
			}
			var ty *alType
			if p.peek().Kind == alTokColon {
				p.next()
				var ok bool
				ty, ok = p.parseType()
				if !ok {
					return nil, false
				}
			}
			if p.peek().Kind != closeKind {
				return nil, false
			}
			p.next()
			for _, name := range names {
				binders = append(binders, alBinder{Name: name, Type: ty, Implicit: implicit})
			}
			continue
		}
		if t.Kind == alTokIdent {
			var names []string
			for p.peek().Kind == alTokIdent {
				names = append(names, p.next().Text)
			}
			var ty *alType
			if p.peek().Kind == alTokColon {
				p.next()
				var ok bool
				ty, ok = p.parseType()
				if !ok {
					return nil, false
				}
			}
			for _, name := range names {
				binders = append(binders, alBinder{Name: name, Type: ty})
			}
			continue
		}
		return nil, false
	}
}

func (p *alParser) parseExpr() (*alExpr, bool) {
	return p.parseArrow()
}

func (p *alParser) parseArrow() (*alExpr, bool) {
	if p.peek().Kind == alTokForall {
		p.next()
		binders, ok := p.parseForallBinders()
		if !ok {
			return nil, false
		}
		body, ok := p.parseExpr()
		if !ok {
			return nil, false
		}
		return &alExpr{Kind: alEForall, Binders: binders, Body: body}, true
	}
	if p.peek().Kind == alTokFun {
		return p.parseLambda()
	}
	if p.peek().Kind == alTokLet {
		return p.parseLet()
	}
	lhs, ok := p.parseOr()
	if !ok {
		return nil, false
	}
	if p.peek().Kind == alTokArrow {
		p.next()
		rhs, ok := p.parseArrow()
		if !ok {
			return nil, false
		}
		return &alExpr{Kind: alEBin, Op: "→", Left: lhs, Right: rhs}, true
	}
	return lhs, true
}

func (p *alParser) parseLet() (*alExpr, bool) {
	if p.next().Kind != alTokLet {
		return nil, false
	}
	if p.peek().Kind != alTokIdent || p.peek().Text == "rec" {
		return nil, false
	}
	name := p.next().Text
	var ty *alType
	if p.peek().Kind == alTokColon {
		p.next()
		var ok bool
		ty, ok = p.parseType()
		if !ok {
			return nil, false
		}
	}
	if p.peek().Kind != alTokAssign {
		return nil, false
	}
	p.next()
	val, ok := p.parseExpr()
	if !ok {
		return nil, false
	}
	if p.peek().Kind != alTokSemi && p.peek().Kind != alTokIn {
		return nil, false
	}
	p.next()
	body, ok := p.parseExpr()
	if !ok {
		return nil, false
	}
	return &alExpr{Kind: alELet, Name: name, TypeAnn: ty, Val: val, Body: body}, true
}

func (p *alParser) parseLambda() (*alExpr, bool) {
	if p.next().Kind != alTokFun {
		return nil, false
	}
	var binders []alBinder
	for p.peek().Kind != alTokFatArrow && p.peek().Kind != alTokEOF {
		if p.peek().Kind == alTokColon {
			p.next()
			ty, ok := p.parseType()
			if !ok || len(binders) == 0 {
				return nil, false
			}
			for i := len(binders) - 1; i >= 0 && binders[i].Type == nil; i-- {
				binders[i].Type = ty
			}
			break
		}
		if p.peek().Kind == alTokLParen {
			p.next()
			var names []string
			for p.peek().Kind == alTokIdent {
				names = append(names, p.next().Text)
			}
			if len(names) == 0 {
				return nil, false
			}
			var ty *alType
			if p.peek().Kind == alTokColon {
				p.next()
				var ok bool
				ty, ok = p.parseType()
				if !ok {
					return nil, false
				}
			}
			if p.peek().Kind != alTokRParen {
				return nil, false
			}
			p.next()
			for _, name := range names {
				binders = append(binders, alBinder{Name: name, Type: ty})
			}
		} else if p.peek().Kind == alTokIdent {
			binders = append(binders, alBinder{Name: p.next().Text})
		} else {
			return nil, false
		}
	}
	if len(binders) == 0 || p.peek().Kind != alTokFatArrow {
		return nil, false
	}
	p.next()
	body, ok := p.parseExpr()
	if !ok {
		return nil, false
	}
	return &alExpr{Kind: alELam, Binders: binders, Body: body}, true
}

func (p *alParser) parseOr() (*alExpr, bool) {
	lhs, ok := p.parseAnd()
	if !ok {
		return nil, false
	}
	if p.peek().Kind == alTokOr {
		p.next()
		rhs, ok := p.parseOr()
		if !ok {
			return nil, false
		}
		return &alExpr{Kind: alEBin, Op: "∨", Left: lhs, Right: rhs}, true
	}
	return lhs, true
}

func (p *alParser) parseAnd() (*alExpr, bool) {
	lhs, ok := p.parsePropNot()
	if !ok {
		return nil, false
	}
	if p.peek().Kind == alTokAnd {
		p.next()
		rhs, ok := p.parseAnd()
		if !ok {
			return nil, false
		}
		return &alExpr{Kind: alEBin, Op: "∧", Left: lhs, Right: rhs}, true
	}
	return lhs, true
}

func (p *alParser) parsePropNot() (*alExpr, bool) {
	if p.peek().Kind == alTokForall {
		return p.parseArrow()
	}
	if p.peek().Kind == alTokNot {
		p.next()
		sub, ok := p.parsePropNot()
		if !ok {
			return nil, false
		}
		return &alExpr{Kind: alEUnary, Op: "¬", Arg: sub}, true
	}
	return p.parseCompare()
}

func (p *alParser) parseCompare() (*alExpr, bool) {
	lhs, ok := p.parseBoolOr()
	if !ok {
		return nil, false
	}
	switch p.peek().Kind {
	case alTokEq, alTokNe, alTokLe, alTokLt, alTokGe, alTokGt:
		op := p.next().Text
		rhs, ok := p.parseBoolOr()
		if !ok {
			return nil, false
		}
		return &alExpr{Kind: alEBin, Op: op, Left: lhs, Right: rhs}, true
	}
	return lhs, true
}

func (p *alParser) parseBoolOr() (*alExpr, bool) {
	lhs, ok := p.parseBoolAnd()
	if !ok {
		return nil, false
	}
	for p.peek().Kind == alTokBoolOr {
		p.next()
		rhs, ok := p.parseBoolAnd()
		if !ok {
			return nil, false
		}
		lhs = &alExpr{Kind: alEBin, Op: "||", Left: lhs, Right: rhs}
	}
	return lhs, true
}

func (p *alParser) parseBoolAnd() (*alExpr, bool) {
	lhs, ok := p.parseBoolEq()
	if !ok {
		return nil, false
	}
	for p.peek().Kind == alTokBoolAnd {
		p.next()
		rhs, ok := p.parseBoolEq()
		if !ok {
			return nil, false
		}
		lhs = &alExpr{Kind: alEBin, Op: "&&", Left: lhs, Right: rhs}
	}
	return lhs, true
}

func (p *alParser) parseBoolEq() (*alExpr, bool) {
	lhs, ok := p.parseListOps()
	if !ok {
		return nil, false
	}
	for p.peek().Kind == alTokBoolEq {
		p.next()
		rhs, ok := p.parseListOps()
		if !ok {
			return nil, false
		}
		lhs = &alExpr{Kind: alEBin, Op: "==", Left: lhs, Right: rhs}
	}
	return lhs, true
}

func (p *alParser) parseListOps() (*alExpr, bool) {
	lhs, ok := p.parseAdd()
	if !ok {
		return nil, false
	}
	if p.peek().Kind == alTokAppend || p.peek().Kind == alTokCons {
		op := p.next().Text
		rhs, ok := p.parseListOps()
		if !ok {
			return nil, false
		}
		return &alExpr{Kind: alEBin, Op: op, Left: lhs, Right: rhs}, true
	}
	return lhs, true
}

func (p *alParser) parseAdd() (*alExpr, bool) {
	lhs, ok := p.parseMul()
	if !ok {
		return nil, false
	}
	for p.peek().Kind == alTokPlus || p.peek().Kind == alTokMinus {
		op := p.next().Text
		rhs, ok := p.parseMul()
		if !ok {
			return nil, false
		}
		lhs = &alExpr{Kind: alEBin, Op: op, Left: lhs, Right: rhs}
	}
	return lhs, true
}

func (p *alParser) parseMul() (*alExpr, bool) {
	lhs, ok := p.parseUnary()
	if !ok {
		return nil, false
	}
	for p.peek().Kind == alTokStar || p.peek().Kind == alTokSlash || p.peek().Kind == alTokPercent {
		op := p.next().Text
		rhs, ok := p.parseUnary()
		if !ok {
			return nil, false
		}
		lhs = &alExpr{Kind: alEBin, Op: op, Left: lhs, Right: rhs}
	}
	return lhs, true
}

func (p *alParser) parseUnary() (*alExpr, bool) {
	if p.peek().Kind == alTokMinus || p.peek().Kind == alTokBang {
		op := p.next().Text
		arg, ok := p.parseUnary()
		if !ok {
			return nil, false
		}
		return &alExpr{Kind: alEUnary, Op: op, Arg: arg}, true
	}
	return p.parsePow()
}

func (p *alParser) parsePow() (*alExpr, bool) {
	lhs, ok := p.parseApp()
	if !ok {
		return nil, false
	}
	if p.peek().Kind == alTokCaret {
		p.next()
		rhs, ok := p.parseUnary()
		if !ok {
			return nil, false
		}
		return &alExpr{Kind: alEBin, Op: "^", Left: lhs, Right: rhs}, true
	}
	return lhs, true
}

func (p *alParser) canStartAtom(t alTok) bool {
	switch t.Kind {
	case alTokIdent, alTokInt, alTokLParen, alTokLBrack, alTokIf:
		return true
	}
	return false
}

// alDotMethodArity maps Lean 4 dot-notation List method names to the number of
// explicit arguments expected BEFORE placing the receiver last (e.g., `xs.map f`
// has 1 arg `f` and desugars to `List.map f xs`).
var alDotMethodArity = map[string]int{
	"reverse": 0,
	"length":  0,
	"sum":     0,
	"map":     1,
	"filter":  1,
	"take":    1,
	"drop":    1,
	"append":  1,
	"foldl":   2,
	"foldr":   2,
}

func (p *alParser) parseApp() (*alExpr, bool) {
	fn, ok := p.parsePostfixAtom()
	if !ok {
		return nil, false
	}
	for p.canStartAtom(p.peek()) {
		arg, ok := p.parsePostfixAtom()
		if !ok {
			return nil, false
		}
		fn = &alExpr{Kind: alEApp, Fn: fn, Arg: arg}
	}
	return fn, true
}

func (p *alParser) parsePostfixAtom() (*alExpr, bool) {
	base, ok := p.parseAtom()
	if !ok {
		return nil, false
	}
	for p.peek().Kind == alTokDot && p.peekAt(1).Kind == alTokIdent {
		p.next() // '.'
		method := p.next().Text
		// Qualified namespace identifier (e.g. `List.reverse`, `Nat.add`).
		if base.Kind == alEVar && (base.Name == "List" || base.Name == "Nat" || base.Name == "Int" || base.Name == "Rat" || base.Name == "Bool") {
			base = &alExpr{Kind: alEVar, Name: base.Name + "." + method}
			continue
		}
		// Dot-notation List method (e.g. `xs.reverse`, `xs.map f`, `xs.foldl f init`).
		extraArgs, isListMethod := alDotMethodArity[method]
		if !isListMethod {
			return nil, false
		}
		var args []*alExpr
		for k := 0; k < extraArgs; k++ {
			if !p.canStartAtom(p.peek()) {
				return nil, false
			}
			a, ok := p.parsePostfixAtom()
			if !ok {
				return nil, false
			}
			args = append(args, a)
		}
		if method == "append" {
			base = &alExpr{Kind: alEBin, Op: "++", Left: base, Right: args[0]}
			continue
		}
		res := &alExpr{Kind: alEVar, Name: "List." + method}
		for _, a := range args {
			res = &alExpr{Kind: alEApp, Fn: res, Arg: a}
		}
		res = &alExpr{Kind: alEApp, Fn: res, Arg: base}
		base = res
	}
	return base, true
}

func (p *alParser) parseAtom() (*alExpr, bool) {
	t := p.peek()
	switch t.Kind {
	case alTokInt:
		p.next()
		v, ok := new(big.Int).SetString(t.Text, 10)
		if !ok {
			return nil, false
		}
		return &alExpr{Kind: alEInt, IntVal: v}, true
	case alTokIdent:
		p.next()
		if t.Text == "true" {
			return &alExpr{Kind: alEBool, BoolVal: true}, true
		}
		if t.Text == "false" {
			return &alExpr{Kind: alEBool, BoolVal: false}, true
		}
		return &alExpr{Kind: alEVar, Name: t.Text}, true
	case alTokLBrack:
		p.next()
		var items []*alExpr
		if p.peek().Kind != alTokRBrack {
			for {
				item, ok := p.parseExpr()
				if !ok {
					return nil, false
				}
				items = append(items, item)
				if p.peek().Kind == alTokComma {
					p.next()
					continue
				}
				break
			}
		}
		if p.peek().Kind != alTokRBrack {
			return nil, false
		}
		p.next()
		return &alExpr{Kind: alEListLit, Items: items}, true
	case alTokIf:
		p.next()
		cond, ok := p.parseExpr()
		if !ok || p.peek().Kind != alTokThen {
			return nil, false
		}
		p.next()
		thenE, ok := p.parseExpr()
		if !ok || p.peek().Kind != alTokElse {
			return nil, false
		}
		p.next()
		elseE, ok := p.parseExpr()
		if !ok {
			return nil, false
		}
		return &alExpr{Kind: alEIf, Cond: cond, Then: thenE, Else: elseE}, true
	case alTokLParen:
		p.next()
		inner, ok := p.parseExpr()
		if !ok {
			return nil, false
		}
		if p.peek().Kind == alTokColon {
			p.next()
			ty, ok := p.parseType()
			if !ok || p.peek().Kind != alTokRParen {
				return nil, false
			}
			p.next()
			return &alExpr{Kind: alEAscribe, Arg: inner, TypeAnn: ty}, true
		}
		if p.peek().Kind != alTokRParen {
			return nil, false
		}
		p.next()
		return inner, true
	default:
		return nil, false
	}
}

type alIntroItem struct {
	IsPremise bool
	Binder    alBinder
	Premise   *alExpr
}

type alTelescope struct {
	Items      []alIntroItem
	Binders    []alBinder
	Premises   []*alExpr // Raw top-level premises in intro order.
	Conclusion *alExpr
	UsedNames  map[string]bool
}

func alCollectExprNames(e *alExpr, used map[string]bool) {
	if e == nil {
		return
	}
	switch e.Kind {
	case alEVar:
		for _, part := range strings.Split(e.Name, ".") {
			if part != "" {
				used[part] = true
			}
		}
	case alEApp:
		alCollectExprNames(e.Fn, used)
		alCollectExprNames(e.Arg, used)
	case alEBin:
		alCollectExprNames(e.Left, used)
		alCollectExprNames(e.Right, used)
	case alEUnary, alEAscribe:
		alCollectExprNames(e.Arg, used)
	case alEListLit:
		for _, it := range e.Items {
			alCollectExprNames(it, used)
		}
	case alELam, alEForall:
		for _, b := range e.Binders {
			used[b.Name] = true
		}
		alCollectExprNames(e.Body, used)
	case alEIf:
		alCollectExprNames(e.Cond, used)
		alCollectExprNames(e.Then, used)
		alCollectExprNames(e.Else, used)
	case alELet:
		used[e.Name] = true
		alCollectTypeNames(e.TypeAnn, used)
		alCollectExprNames(e.Val, used)
		alCollectExprNames(e.Body, used)
	}
}

func alCollectTypeNames(t *alType, used map[string]bool) {
	if t == nil {
		return
	}
	if t.Name != "" {
		used[t.Name] = true
	}
	alCollectTypeNames(t.Elem, used)
	alCollectTypeNames(t.From, used)
	alCollectTypeNames(t.To, used)
}

func alParseTelescope(stmt string) (*alTelescope, bool) {
	toks, ok := alLex(stmt)
	if !ok {
		return nil, false
	}
	p := &alParser{toks: toks}
	root, ok := p.parseExpr()
	if !ok || p.peek().Kind != alTokEOF {
		return nil, false
	}

	used := make(map[string]bool)
	for k := range forbiddenProofTokens {
		used[k] = true
	}
	alCollectExprNames(root, used)

	tel := &alTelescope{UsedNames: used}
	cur := root
	for cur != nil {
		if cur.Kind == alEForall {
			for _, b := range cur.Binders {
				alCollectTypeNames(b.Type, used)
				tel.Items = append(tel.Items, alIntroItem{IsPremise: false, Binder: b})
				tel.Binders = append(tel.Binders, b)
			}
			cur = cur.Body
			continue
		}
		if cur.Kind == alEBin && cur.Op == "→" {
			tel.Items = append(tel.Items, alIntroItem{IsPremise: true, Premise: cur.Left})
			tel.Premises = append(tel.Premises, cur.Left)
			cur = cur.Right
			continue
		}
		break
	}
	tel.Conclusion = cur
	if len(tel.Binders) == 0 || tel.Conclusion == nil {
		return nil, false
	}
	return tel, true
}

func alFreshName(used map[string]bool, base string) string {
	if !used[base] {
		used[base] = true
		return base
	}
	for i := 0; ; i++ {
		cand := fmt.Sprintf("%s%d", base, i)
		if !used[cand] {
			used[cand] = true
			return cand
		}
	}
}

func alSplitConj(e *alExpr) []*alExpr {
	if e == nil {
		return nil
	}
	if e.Kind == alEBin && e.Op == "∧" {
		return append(alSplitConj(e.Left), alSplitConj(e.Right)...)
	}
	return []*alExpr{e}
}

// alUnapply decomposes nested `alEApp` into `(head, args)`.
func alUnapply(e *alExpr) (*alExpr, []*alExpr) {
	var rev []*alExpr
	cur := e
	for cur != nil && cur.Kind == alEApp {
		rev = append(rev, cur.Arg)
		cur = cur.Fn
	}
	for i, j := 0, len(rev)-1; i < j; i, j = i+1, j-1 {
		rev[i], rev[j] = rev[j], rev[i]
	}
	return cur, rev
}

// alExprContainsVar reports whether `name` occurs free inside `e`.
func alExprContainsVar(e *alExpr, name string) bool {
	if e == nil {
		return false
	}
	switch e.Kind {
	case alEVar:
		return e.Name == name
	case alEApp:
		return alExprContainsVar(e.Fn, name) || alExprContainsVar(e.Arg, name)
	case alEBin:
		return alExprContainsVar(e.Left, name) || alExprContainsVar(e.Right, name)
	case alEUnary, alEAscribe:
		return alExprContainsVar(e.Arg, name)
	case alEListLit:
		for _, it := range e.Items {
			if alExprContainsVar(it, name) {
				return true
			}
		}
	case alELam, alEForall:
		for _, b := range e.Binders {
			if b.Name == name {
				return false
			}
		}
		return alExprContainsVar(e.Body, name)
	case alEIf:
		return alExprContainsVar(e.Cond, name) || alExprContainsVar(e.Then, name) || alExprContainsVar(e.Else, name)
	case alELet:
		if alExprContainsVar(e.Val, name) {
			return true
		}
		if e.Name == name {
			return false
		}
		return alExprContainsVar(e.Body, name)
	}
	return false
}

// ============================================================================
// Engine A1 — Universal Equational Abstract Algebra over Arbitrary `(G : Type)`
// ============================================================================

type alAlgRole int

const (
	alAlgElem alAlgRole = iota
	alAlgUnary
	alAlgBinary
)

type alAlgPremise struct {
	Name      string // Lean hypothesis name after intro/rcases/have
	DerivTerm string // Optional Lean term deriving this flattened premise (for `∀ x, P ∧ Q`)
	Expr      *alExpr
	Quant     []string // Inner ∀ bound variable names (empty for local eq hyps)
	LHS       *alExpr
	RHS       *alExpr
	ImpLHS    *alExpr // Non-nil when premise is `ImpLHS = ImpRHS → LHS = RHS`
	ImpRHS    *alExpr
	IsImpl    bool
	IsQuant   bool
}

type alAlgEq struct {
	LHS *alExpr
	RHS *alExpr
}

type alAlgProblem struct {
	Carrier   string
	BinOps    []string
	UnaryOps  []string
	Elems     []string // All carrier-typed binders (both constants & elements)
	Constants map[string]bool
	Roles     map[string]alAlgRole
	Premises  []alAlgPremise
	Goals     []alAlgEq
	IntroSeq  []string // Lean intro names corresponding to tel.Items
	RawPrems  []struct {
		IntroName string
		TopConjs  []string
		Flattened []alAlgPremise
	}
	UsedNames map[string]bool
}

func alClassifyCarrierType(t *alType, carrier string) (alAlgRole, bool) {
	if t == nil {
		// Unannotated inner universal variable defaults to carrier.
		return alAlgElem, true
	}
	if t.Kind == alTPrim && t.Name == carrier {
		return alAlgElem, true
	}
	if t.Kind == alTFun && t.From != nil && t.To != nil {
		if t.From.Kind == alTPrim && t.From.Name == carrier &&
			t.To.Kind == alTPrim && t.To.Name == carrier {
			return alAlgUnary, true
		}
		if t.From.Kind == alTPrim && t.From.Name == carrier &&
			t.To.Kind == alTFun && t.To.From != nil && t.To.To != nil &&
			t.To.From.Kind == alTPrim && t.To.From.Name == carrier &&
			t.To.To.Kind == alTPrim && t.To.To.Name == carrier {
			return alAlgBinary, true
		}
	}
	return 0, false
}

func alParseAlgTerm(e *alExpr, roles map[string]alAlgRole, bound map[string]bool) bool {
	if e == nil {
		return false
	}
	switch e.Kind {
	case alEVar:
		if bound[e.Name] {
			return true
		}
		role, ok := roles[e.Name]
		return ok && role == alAlgElem
	case alEApp:
		head, args := alUnapply(e)
		if head == nil || head.Kind != alEVar {
			return false
		}
		role, ok := roles[head.Name]
		if !ok {
			return false
		}
		if role == alAlgUnary && len(args) == 1 {
			return alParseAlgTerm(args[0], roles, bound)
		}
		if role == alAlgBinary && len(args) == 2 {
			return alParseAlgTerm(args[0], roles, bound) && alParseAlgTerm(args[1], roles, bound)
		}
		return false
	default:
		return false
	}
}

func alCollectAlgFreeElems(e *alExpr, roles map[string]alAlgRole, bound map[string]bool, out map[string]bool) {
	if e == nil {
		return
	}
	switch e.Kind {
	case alEVar:
		if !bound[e.Name] {
			if role, ok := roles[e.Name]; ok && role == alAlgElem {
				out[e.Name] = true
			}
		}
	case alEApp:
		alCollectAlgFreeElems(e.Fn, roles, bound, out)
		alCollectAlgFreeElems(e.Arg, roles, bound, out)
	}
}

func alSplitConjWithProj(e *alExpr, proj string) []struct {
	expr *alExpr
	proj string
} {
	if e == nil {
		return nil
	}
	if e.Kind == alEBin && e.Op == "∧" {
		l := alSplitConjWithProj(e.Left, proj+".1")
		r := alSplitConjWithProj(e.Right, proj+".2")
		return append(l, r...)
	}
	return []struct {
		expr *alExpr
		proj string
	}{{expr: e, proj: proj}}
}

func alExtractAlgProblem(tel *alTelescope) (*alAlgProblem, bool) {
	var carriers []string
	for _, b := range tel.Binders {
		if b.Type != nil && b.Type.Kind == alTType {
			carriers = append(carriers, b.Name)
		}
		if b.Type != nil && b.Type.Kind == alTList {
			return nil, false
		}
	}
	if len(carriers) != 1 {
		return nil, false
	}
	carrier := carriers[0]

	prob := &alAlgProblem{
		Carrier:   carrier,
		Constants: make(map[string]bool),
		Roles:     make(map[string]alAlgRole),
		UsedNames: make(map[string]bool),
	}
	for k, v := range tel.UsedNames {
		prob.UsedNames[k] = v
	}

	for _, b := range tel.Binders {
		if b.Name == carrier && b.Type != nil && b.Type.Kind == alTType {
			continue
		}
		role, ok := alClassifyCarrierType(b.Type, carrier)
		if !ok {
			return nil, false
		}
		prob.Roles[b.Name] = role
		switch role {
		case alAlgBinary:
			prob.BinOps = append(prob.BinOps, b.Name)
		case alAlgUnary:
			prob.UnaryOps = append(prob.UnaryOps, b.Name)
		case alAlgElem:
			prob.Elems = append(prob.Elems, b.Name)
		}
	}
	if len(prob.BinOps) == 0 || len(prob.BinOps) > 2 || len(prob.UnaryOps) > 2 {
		return nil, false
	}

	// Build intro sequence and flatten premises (including `∀ x, P x ∧ Q x` and `∀ ..., e1 → e2`).
	for _, item := range tel.Items {
		if !item.IsPremise {
			prob.IntroSeq = append(prob.IntroSeq, item.Binder.Name)
			continue
		}
		hName := alFreshName(prob.UsedNames, "_al_h")
		prob.IntroSeq = append(prob.IntroSeq, hName)
		conjs := alSplitConj(item.Premise)
		var flat []alAlgPremise
		var topConjs []string
		for ci, c := range conjs {
			baseName := hName
			if len(conjs) > 1 {
				baseName = alFreshName(prob.UsedNames, fmt.Sprintf("%s_%d", hName, ci))
				topConjs = append(topConjs, baseName)
			}
			cur := c
			var qvars []string
			bound := make(map[string]bool)
			for cur != nil && cur.Kind == alEForall {
				for _, b := range cur.Binders {
					if b.Type != nil {
						r, ok := alClassifyCarrierType(b.Type, carrier)
						if !ok || r != alAlgElem {
							return nil, false
						}
					}
					qvars = append(qvars, b.Name)
					bound[b.Name] = true
				}
				cur = cur.Body
			}
			innerConjs := alSplitConjWithProj(cur, "")
			for ii, ic := range innerConjs {
				pName := baseName
				derivTerm := ""
				if len(innerConjs) > 1 {
					pName = alFreshName(prob.UsedNames, fmt.Sprintf("%s_%d", baseName, ii))
					if len(qvars) > 0 {
						qv := strings.Join(qvars, " ")
						derivTerm = fmt.Sprintf("fun %s => (%s %s)%s", qv, baseName, qv, ic.proj)
					} else {
						derivTerm = baseName + ic.proj
					}
				}
				body := ic.expr
				var impLHS, impRHS *alExpr
				isImpl := false
				if body != nil && body.Kind == alEBin && body.Op == "→" && body.Left != nil && body.Right != nil {
					if body.Left.Kind == alEBin && body.Left.Op == "=" &&
						alParseAlgTerm(body.Left.Left, prob.Roles, bound) &&
						alParseAlgTerm(body.Left.Right, prob.Roles, bound) {
						impLHS = body.Left.Left
						impRHS = body.Left.Right
						body = body.Right
						isImpl = true
					} else {
						return nil, false
					}
				}
				if body == nil || body.Kind != alEBin || body.Op != "=" {
					return nil, false
				}
				if !alParseAlgTerm(body.Left, prob.Roles, bound) || !alParseAlgTerm(body.Right, prob.Roles, bound) {
					return nil, false
				}
				if len(qvars) > 0 {
					alCollectAlgFreeElems(body.Left, prob.Roles, bound, prob.Constants)
					alCollectAlgFreeElems(body.Right, prob.Roles, bound, prob.Constants)
					if isImpl {
						alCollectAlgFreeElems(impLHS, prob.Roles, bound, prob.Constants)
						alCollectAlgFreeElems(impRHS, prob.Roles, bound, prob.Constants)
					}
				}
				ap := alAlgPremise{
					Name:      pName,
					DerivTerm: derivTerm,
					Expr:      ic.expr,
					Quant:     qvars,
					LHS:       body.Left,
					RHS:       body.Right,
					ImpLHS:    impLHS,
					ImpRHS:    impRHS,
					IsImpl:    isImpl,
					IsQuant:   len(qvars) > 0,
				}
				flat = append(flat, ap)
				prob.Premises = append(prob.Premises, ap)
			}
		}
		prob.RawPrems = append(prob.RawPrems, struct {
			IntroName string
			TopConjs  []string
			Flattened []alAlgPremise
		}{IntroName: hName, TopConjs: topConjs, Flattened: flat})
	}

	// Parse conclusion conjuncts.
	emptyBound := map[string]bool{}
	for _, g := range alSplitConj(tel.Conclusion) {
		if g == nil || g.Kind != alEBin || g.Op != "=" {
			return nil, false
		}
		if !alParseAlgTerm(g.Left, prob.Roles, emptyBound) || !alParseAlgTerm(g.Right, prob.Roles, emptyBound) {
			return nil, false
		}
		prob.Goals = append(prob.Goals, alAlgEq{LHS: g.Left, RHS: g.Right})
	}
	if len(prob.Goals) == 0 {
		return nil, false
	}
	return prob, true
}

// --- A1 Finite-Model Soundness Checker ---

type alFiniteModel struct {
	Size    int
	Bins    [][][]int // Candidate binary operation tables (each Size x Size)
	Unaries [][]int   // Candidate unary operation tables (each Size)
}

func alMakeCyclicModel(n int) alFiniteModel {
	add := make([][]int, n)
	inv := make([]int, n)
	idU := make([]int, n)
	for i := 0; i < n; i++ {
		add[i] = make([]int, n)
		for j := 0; j < n; j++ {
			add[i][j] = (i + j) % n
		}
		inv[i] = (n - i) % n
		idU[i] = i
	}
	return alFiniteModel{Size: n, Bins: [][][]int{add}, Unaries: [][]int{inv, idU}}
}

// alMakeS3Model constructs the non-abelian symmetric group S_3 (order 6)
// represented as semidirect product Bool × Z_3: index = b*3 + k.
func alMakeS3Model() alFiniteModel {
	op := make([][]int, 6)
	inv := make([]int, 6)
	idU := make([]int, 6)
	for i := 0; i < 6; i++ {
		op[i] = make([]int, 6)
		b1, k1 := i/3, i%3
		for j := 0; j < 6; j++ {
			b2, k2 := j/3, j%3
			b := b1 ^ b2
			k := (k1 + k2) % 3
			if b1 == 1 {
				k = (k1 + (3 - k2)) % 3
			}
			op[i][j] = b*3 + k
		}
		if b1 == 1 {
			inv[i] = i
		} else {
			inv[i] = (3 - k1) % 3
		}
		idU[i] = i
	}
	return alFiniteModel{Size: 6, Bins: [][][]int{op}, Unaries: [][]int{inv, idU}}
}

// alMakeD4Model constructs the non-abelian dihedral group D_4 (order 8).
func alMakeD4Model() alFiniteModel {
	op := make([][]int, 8)
	inv := make([]int, 8)
	for i := 0; i < 8; i++ {
		op[i] = make([]int, 8)
		b1, k1 := i/4, i%4
		for j := 0; j < 8; j++ {
			b2, k2 := j/4, j%4
			b := b1 ^ b2
			k := (k1 + k2) % 4
			if b1 == 1 {
				k = (k1 + (4 - k2)) % 4
			}
			op[i][j] = b*4 + k
		}
		if b1 == 1 {
			inv[i] = i
		} else {
			inv[i] = (4 - k1) % 4
		}
	}
	return alFiniteModel{Size: 8, Bins: [][][]int{op}, Unaries: [][]int{inv}}
}

// alMakeHeis3Model constructs the non-abelian Heisenberg group over F_3
// (order 27): every element has order dividing 3 (x^3 = e), yet the group
// is non-abelian, catching Burnside exponent-3 overclaims.
func alMakeHeis3Model() alFiniteModel {
	op := make([][]int, 27)
	inv := make([]int, 27)
	for i := 0; i < 27; i++ {
		op[i] = make([]int, 27)
		x1, y1, z1 := i/9, (i/3)%3, i%3
		for j := 0; j < 27; j++ {
			x2, y2, z2 := j/9, (j/3)%3, j%3
			x := (x1 + x2) % 3
			y := (y1 + y2) % 3
			z := (z1 + z2 + x1*y2) % 3
			op[i][j] = x*9 + y*3 + z
		}
		ix := (3 - x1) % 3
		iy := (3 - y1) % 3
		iz := (3 - z1 + x1*y1) % 3
		inv[i] = ix*9 + iy*3 + iz
	}
	return alFiniteModel{Size: 27, Bins: [][][]int{op}, Unaries: [][]int{inv}}
}

// alMakeNonAssocInvLoop3 builds a 3-element unital non-associative magma where
// 0 is a 2-sided identity, every element satisfies op x x = 0, and op is
// non-commutative (op 1 2 = 1 ≠ 2 = op 2 1) and non-associative.
func alMakeNonAssocInvLoop3() alFiniteModel {
	op := [][]int{
		{0, 1, 2},
		{1, 0, 1},
		{2, 2, 0},
	}
	idU := []int{0, 1, 2}
	return alFiniteModel{Size: 3, Bins: [][][]int{op}, Unaries: [][]int{idU}}
}

// alMakeRingModel builds Z/nZ with (+, *) and neg.
func alMakeRingModel(n int) alFiniteModel {
	add := make([][]int, n)
	mul := make([][]int, n)
	neg := make([]int, n)
	idU := make([]int, n)
	for i := 0; i < n; i++ {
		add[i] = make([]int, n)
		mul[i] = make([]int, n)
		for j := 0; j < n; j++ {
			add[i][j] = (i + j) % n
			mul[i][j] = (i * j) % n
		}
		neg[i] = (n - i) % n
		idU[i] = i
	}
	return alFiniteModel{Size: n, Bins: [][][]int{add, mul}, Unaries: [][]int{neg, idU}}
}

// alMakeNonCommRing builds the non-commutative ring of 2x2 matrices of the form
// [[a, b], [0, 0]] over Z/pZ (size p^2): (a,b)*(c,d) = (ac, ad).
func alMakeNonCommRing(p int) alFiniteModel {
	n := p * p
	add := make([][]int, n)
	mul := make([][]int, n)
	neg := make([]int, n)
	for i := 0; i < n; i++ {
		add[i] = make([]int, n)
		mul[i] = make([]int, n)
		a, b := i/p, i%p
		for j := 0; j < n; j++ {
			c, d := j/p, j%p
			add[i][j] = ((a+c)%p)*p + ((b + d) % p)
			mul[i][j] = ((a*c)%p)*p + ((a * d) % p)
		}
		neg[i] = ((p-a)%p)*p + ((p - b) % p)
	}
	return alFiniteModel{Size: n, Bins: [][][]int{add, mul}, Unaries: [][]int{neg}}
}

// alMakeNearRingModel builds Z/3Z with add and a one-sided distributive mul
// (mul(x,y) = y is left-distributive only; mul(x,y) = x is right-distributive only;
// mul(x,y) = 1 is non-distributive).
func alMakeNearRingModels() []alFiniteModel {
	add := [][]int{{0, 1, 2}, {1, 2, 0}, {2, 0, 1}}
	neg := []int{0, 2, 1}
	projR := [][]int{{0, 1, 2}, {0, 1, 2}, {0, 1, 2}}
	projL := [][]int{{0, 0, 0}, {1, 1, 1}, {2, 2, 2}}
	const1 := [][]int{{1, 1, 1}, {1, 1, 1}, {1, 1, 1}}
	return []alFiniteModel{
		{Size: 3, Bins: [][][]int{add, projR}, Unaries: [][]int{neg}},
		{Size: 3, Bins: [][][]int{add, projL}, Unaries: [][]int{neg}},
		{Size: 3, Bins: [][][]int{add, const1}, Unaries: [][]int{neg}},
	}
}

// alMakeEHCountermodels builds 2-op countermodels targeting missing Eckmann–Hilton axioms.
func alMakeEHCountermodels() []alFiniteModel {
	s3 := alMakeS3Model().Bins[0]
	c3 := alMakeCyclicModel(3).Bins[0]
	loop3 := alMakeNonAssocInvLoop3().Bins[0]
	leftZero2 := [][]int{{0, 1}, {0, 1}}
	rightZero2 := [][]int{{0, 0}, {1, 1}}
	min2 := [][]int{{0, 0}, {0, 1}}
	max2 := [][]int{{0, 1}, {1, 1}}
	xor2 := [][]int{{0, 1}, {1, 0}}
	id2 := []int{0, 1}
	not2 := []int{1, 0}
	id3 := []int{0, 1, 2}
	return []alFiniteModel{
		{Size: 6, Bins: [][][]int{s3, s3}, Unaries: [][]int{alMakeS3Model().Unaries[0]}},
		{Size: 3, Bins: [][][]int{c3, loop3}, Unaries: [][]int{id3}},
		{Size: 2, Bins: [][][]int{leftZero2, leftZero2}, Unaries: [][]int{id2, not2}},
		{Size: 2, Bins: [][][]int{rightZero2, rightZero2}, Unaries: [][]int{id2, not2}},
		{Size: 2, Bins: [][][]int{min2, max2}, Unaries: [][]int{id2, not2}},
		{Size: 2, Bins: [][][]int{xor2, min2}, Unaries: [][]int{id2, not2}},
	}
}

func alEvalAlgTerm(e *alExpr, binVals map[string][][]int, unaryVals map[string][]int, elemVals map[string]int) int {
	if e.Kind == alEVar {
		return elemVals[e.Name]
	}
	head, args := alUnapply(e)
	if len(args) == 1 {
		v := alEvalAlgTerm(args[0], binVals, unaryVals, elemVals)
		return unaryVals[head.Name][v]
	}
	v1 := alEvalAlgTerm(args[0], binVals, unaryVals, elemVals)
	v2 := alEvalAlgTerm(args[1], binVals, unaryVals, elemVals)
	return binVals[head.Name][v1][v2]
}

func alEvalAlgPremise(p alAlgPremise, binVals map[string][][]int, unaryVals map[string][]int, env map[string]int) bool {
	if p.IsImpl {
		if alEvalAlgTerm(p.ImpLHS, binVals, unaryVals, env) != alEvalAlgTerm(p.ImpRHS, binVals, unaryVals, env) {
			return true
		}
	}
	return alEvalAlgTerm(p.LHS, binVals, unaryVals, env) == alEvalAlgTerm(p.RHS, binVals, unaryVals, env)
}

func alCheckQuantPremise(p alAlgPremise, size int, binVals map[string][][]int, unaryVals map[string][]int, env map[string]int) bool {
	if len(p.Quant) == 0 {
		return alEvalAlgPremise(p, binVals, unaryVals, env)
	}
	var rec func(idx int) bool
	rec = func(idx int) bool {
		if idx == len(p.Quant) {
			return alEvalAlgPremise(p, binVals, unaryVals, env)
		}
		vName := p.Quant[idx]
		prev, hadPrev := env[vName]
		for v := 0; v < size; v++ {
			env[vName] = v
			if !rec(idx + 1) {
				if hadPrev {
					env[vName] = prev
				} else {
					delete(env, vName)
				}
				return false
			}
		}
		if hadPrev {
			env[vName] = prev
		} else {
			delete(env, vName)
		}
		return true
	}
	return rec(0)
}

func alTestSingleModelAssignment(prob *alAlgProblem, size int, binVals map[string][][]int, unaryVals map[string][]int) bool {
	// Separate constants (free in quantified axioms) from remaining free element vars.
	var constNames, freeElems []string
	for _, e := range prob.Elems {
		if prob.Constants[e] {
			constNames = append(constNames, e)
		} else {
			freeElems = append(freeElems, e)
		}
	}

	env := make(map[string]int, len(prob.Elems)+4)
	// Check constants exhaustively (at most 2-3 constants in practice; cap at 64 combos).
	constLimit := 1
	for range constNames {
		constLimit *= size
		if constLimit > 64 {
			constLimit = 64
			break
		}
	}

	var quantPrems, localPrems []alAlgPremise
	for _, pr := range prob.Premises {
		if pr.IsQuant {
			quantPrems = append(quantPrems, pr)
		} else {
			localPrems = append(localPrems, pr)
		}
	}

	// Returns false if a countermodel (all premises true, some goal false) is found!
	checkFreeElems := func() bool {
		total := 1
		for range freeElems {
			total *= size
			if total > 1024 {
				break
			}
		}
		if total <= 1024 {
			var rec func(idx int) bool
			rec = func(idx int) bool {
				if idx == len(freeElems) {
					for _, lp := range localPrems {
						if !alEvalAlgPremise(lp, binVals, unaryVals, env) {
							return true
						}
					}
					for _, g := range prob.Goals {
						if alEvalAlgTerm(g.LHS, binVals, unaryVals, env) != alEvalAlgTerm(g.RHS, binVals, unaryVals, env) {
							return false // COUNTEREXAMPLE FOUND!
						}
					}
					return true
				}
				name := freeElems[idx]
				for v := 0; v < size; v++ {
					env[name] = v
					if !rec(idx + 1) {
						return false
					}
				}
				return true
			}
			return rec(0)
		}
		// Deterministic pseudo-random sampling when free-var space is large.
		state := uint64(0x9e3779b97f4a7c15)
		for trial := 0; trial < 512; trial++ {
			for _, name := range freeElems {
				state ^= state << 13
				state ^= state >> 7
				state ^= state << 17
				env[name] = int(state % uint64(size))
			}
			okLocal := true
			for _, lp := range localPrems {
				if !alEvalAlgPremise(lp, binVals, unaryVals, env) {
					okLocal = false
					break
				}
			}
			if !okLocal {
				continue
			}
			for _, g := range prob.Goals {
				if alEvalAlgTerm(g.LHS, binVals, unaryVals, env) != alEvalAlgTerm(g.RHS, binVals, unaryVals, env) {
					return false
				}
			}
		}
		return true
	}

	var recConst func(idx int) bool
	recConst = func(idx int) bool {
		if idx == len(constNames) {
			for _, qp := range quantPrems {
				if !alCheckQuantPremise(qp, size, binVals, unaryVals, env) {
					return true // Model does not satisfy axioms; skip.
				}
			}
			return checkFreeElems()
		}
		name := constNames[idx]
		for v := 0; v < size; v++ {
			env[name] = v
			if !recConst(idx + 1) {
				return false
			}
		}
		return true
	}
	return recConst(0)
}

func alAlgSoundnessCheck(prob *alAlgProblem, cat *alAlgCatalog) bool {
	// 1. Exhaustive 2-element algebra check (all 16 binary ops on {0,1} for 1-binop
	//    problems, with all 4 unary ops if 1 unary op is present).
	if len(prob.BinOps) == 1 && len(prob.UnaryOps) <= 1 {
		allUnaries := [][]int{{0, 0}, {0, 1}, {1, 0}, {1, 1}}
		for mask := 0; mask < 16; mask++ {
			bin := [][]int{
				{(mask >> 0) & 1, (mask >> 1) & 1},
				{(mask >> 2) & 1, (mask >> 3) & 1},
			}
			binVals := map[string][][]int{prob.BinOps[0]: bin}
			if len(prob.UnaryOps) == 0 {
				if !alTestSingleModelAssignment(prob, 2, binVals, nil) {
					return false
				}
			} else {
				for _, u := range allUnaries {
					uVals := map[string][]int{prob.UnaryOps[0]: u}
					if !alTestSingleModelAssignment(prob, 2, binVals, uVals) {
						return false
					}
				}
			}
		}
	}

	// 2. Curated finite algebraic structures.
	var models []alFiniteModel
	if len(prob.BinOps) == 1 {
		models = append(models,
			alMakeCyclicModel(2),
			alMakeCyclicModel(3),
			alMakeCyclicModel(4),
			alMakeCyclicModel(5),
			alMakeCyclicModel(7),
			alMakeS3Model(),
			alMakeD4Model(),
			alMakeNonAssocInvLoop3(),
		)
		if cat != nil && cat.Unrecognized > 0 {
			models = append(models, alMakeHeis3Model())
		}
	} else if len(prob.BinOps) == 2 {
		models = append(models,
			alMakeRingModel(2),
			alMakeRingModel(3),
			alMakeRingModel(4),
			alMakeRingModel(5),
			alMakeNonCommRing(2),
			alMakeNonCommRing(3),
		)
		models = append(models, alMakeNearRingModels()...)
		models = append(models, alMakeEHCountermodels()...)
	}

	for _, m := range models {
		// Assign binary operations (try both orders when 2 binary ops exist).
		var binAssigns []map[string][][]int
		if len(prob.BinOps) == 1 && len(m.Bins) >= 1 {
			for _, b := range m.Bins {
				binAssigns = append(binAssigns, map[string][][]int{prob.BinOps[0]: b})
			}
		} else if len(prob.BinOps) == 2 && len(m.Bins) >= 2 {
			binAssigns = append(binAssigns,
				map[string][][]int{prob.BinOps[0]: m.Bins[0], prob.BinOps[1]: m.Bins[1]},
				map[string][][]int{prob.BinOps[0]: m.Bins[1], prob.BinOps[1]: m.Bins[0]},
			)
		}
		for _, bv := range binAssigns {
			if len(prob.UnaryOps) == 0 {
				if !alTestSingleModelAssignment(prob, m.Size, bv, nil) {
					return false
				}
			} else if len(prob.UnaryOps) == 1 {
				for _, u := range m.Unaries {
					uv := map[string][]int{prob.UnaryOps[0]: u}
					if !alTestSingleModelAssignment(prob, m.Size, bv, uv) {
						return false
					}
				}
			} else if len(prob.UnaryOps) == 2 {
				for _, u0 := range m.Unaries {
					for _, u1 := range m.Unaries {
						uv := map[string][]int{prob.UnaryOps[0]: u0, prob.UnaryOps[1]: u1}
						if !alTestSingleModelAssignment(prob, m.Size, bv, uv) {
							return false
						}
					}
				}
			}
		}
	}
	return true
}

// --- A1 Structural Axiom Recognition ---

type alAxMatch struct {
	HypName string
	Flipped bool
}

type alIdAx struct {
	Op      string
	Elem    string
	HypName string
	Flipped bool
}

type alInvAx struct {
	Op      string
	Inv     string
	Elem    string
	HypName string
	Flipped bool
}

type alInterchangeAx struct {
	Op1     string
	Op2     string
	HypName string
	Flipped bool
}

type alDistribAx struct {
	Mul     string
	Add     string
	HypName string
	Flipped bool
}

type alAlgCatalog struct {
	Assoc        map[string]alAxMatch
	Comm         map[string]alAxMatch
	LeftIDs      []alIdAx
	RightIDs     []alIdAx
	LeftInvs     []alInvAx
	RightInvs    []alInvAx
	Involutions  []alIdAx // ∀ x, op x x = e
	Idempotents  []alIdAx // ∀ x, op x x = x
	SqDistrib    []alIdAx // ∀ x y, op (op x y) (op x y) = op (op x x) (op y y)
	LeftCancel   []alIdAx // ∀ x y z, op x y = op x z → y = z
	RightCancel  []alIdAx // ∀ x y z, op y x = op z x → y = z
	MulLeftZero  []alIdAx // ∀ x, mul zero x = zero
	MulRightZero []alIdAx // ∀ x, mul x zero = zero
	MulNegLeft   []alInvAx
	MulNegRight  []alInvAx
	Interchanges []alInterchangeAx
	LeftDistrib  []alDistribAx
	RightDistrib []alDistribAx
	Unrecognized int
	LocalHyps    int
}

func alIsBinCall(e *alExpr) (string, *alExpr, *alExpr, bool) {
	head, args := alUnapply(e)
	if head != nil && head.Kind == alEVar && len(args) == 2 {
		return head.Name, args[0], args[1], true
	}
	return "", nil, nil, false
}

func alIsUnaryCall(e *alExpr) (string, *alExpr, bool) {
	head, args := alUnapply(e)
	if head != nil && head.Kind == alEVar && len(args) == 1 {
		return head.Name, args[0], true
	}
	return "", nil, false
}

func alMatchAssocDir(lhs, rhs *alExpr, qset map[string]bool) (string, bool) {
	// op (op x y) z = op x (op y z) with x, y, z distinct bound vars.
	op1, l1, r1, ok1 := alIsBinCall(lhs)
	op2, l2, r2, ok2 := alIsBinCall(rhs)
	if !ok1 || !ok2 || op1 != op2 {
		return "", false
	}
	op1L, x1, y1, ok1L := alIsBinCall(l1)
	op2R, y2, z2, ok2R := alIsBinCall(r2)
	if !ok1L || !ok2R || op1L != op1 || op2R != op1 {
		return "", false
	}
	if x1.Kind != alEVar || y1.Kind != alEVar || r1.Kind != alEVar ||
		l2.Kind != alEVar || y2.Kind != alEVar || z2.Kind != alEVar {
		return "", false
	}
	x, y, z := x1.Name, y1.Name, r1.Name
	if x == y || y == z || x == z {
		return "", false
	}
	if !qset[x] || !qset[y] || !qset[z] {
		return "", false
	}
	if l2.Name == x && y2.Name == y && z2.Name == z {
		return op1, true
	}
	return "", false
}

func alMatchCommDir(lhs, rhs *alExpr, qset map[string]bool) (string, bool) {
	op1, a1, b1, ok1 := alIsBinCall(lhs)
	op2, a2, b2, ok2 := alIsBinCall(rhs)
	if !ok1 || !ok2 || op1 != op2 {
		return "", false
	}
	if a1.Kind != alEVar || b1.Kind != alEVar || a2.Kind != alEVar || b2.Kind != alEVar {
		return "", false
	}
	if a1.Name == b1.Name || !qset[a1.Name] || !qset[b1.Name] {
		return "", false
	}
	if a2.Name == b1.Name && b2.Name == a1.Name {
		return op1, true
	}
	return "", false
}

func alMatchLeftIDDir(lhs, rhs *alExpr, qset map[string]bool) (string, string, bool) {
	op, a, b, ok := alIsBinCall(lhs)
	if !ok || a.Kind != alEVar || b.Kind != alEVar || rhs.Kind != alEVar {
		return "", "", false
	}
	if !qset[a.Name] && qset[b.Name] && rhs.Name == b.Name {
		return op, a.Name, true
	}
	return "", "", false
}

func alMatchRightIDDir(lhs, rhs *alExpr, qset map[string]bool) (string, string, bool) {
	op, a, b, ok := alIsBinCall(lhs)
	if !ok || a.Kind != alEVar || b.Kind != alEVar || rhs.Kind != alEVar {
		return "", "", false
	}
	if qset[a.Name] && !qset[b.Name] && rhs.Name == a.Name {
		return op, b.Name, true
	}
	return "", "", false
}

func alMatchLeftInvDir(lhs, rhs *alExpr, qset map[string]bool) (string, string, string, bool) {
	op, a, b, ok := alIsBinCall(lhs)
	if !ok || b.Kind != alEVar || rhs.Kind != alEVar {
		return "", "", "", false
	}
	inv, arg, okU := alIsUnaryCall(a)
	if !okU || arg.Kind != alEVar {
		return "", "", "", false
	}
	if qset[b.Name] && arg.Name == b.Name && !qset[rhs.Name] {
		return op, inv, rhs.Name, true
	}
	return "", "", "", false
}

func alMatchRightInvDir(lhs, rhs *alExpr, qset map[string]bool) (string, string, string, bool) {
	op, a, b, ok := alIsBinCall(lhs)
	if !ok || a.Kind != alEVar || rhs.Kind != alEVar {
		return "", "", "", false
	}
	inv, arg, okU := alIsUnaryCall(b)
	if !okU || arg.Kind != alEVar {
		return "", "", "", false
	}
	if qset[a.Name] && arg.Name == a.Name && !qset[rhs.Name] {
		return op, inv, rhs.Name, true
	}
	return "", "", "", false
}

func alMatchInvolutionDir(lhs, rhs *alExpr, qset map[string]bool) (string, string, bool) {
	op, a, b, ok := alIsBinCall(lhs)
	if !ok || a.Kind != alEVar || b.Kind != alEVar || rhs.Kind != alEVar {
		return "", "", false
	}
	if qset[a.Name] && a.Name == b.Name && !qset[rhs.Name] {
		return op, rhs.Name, true
	}
	return "", "", false
}

func alMatchInterchangeDir(lhs, rhs *alExpr, qset map[string]bool) (string, string, bool) {
	// op1 (op2 a b) (op2 c d) = op2 (op1 a c) (op1 b d)
	op1, l1, r1, ok1 := alIsBinCall(lhs)
	op2, l2, r2, ok2 := alIsBinCall(rhs)
	if !ok1 || !ok2 {
		return "", "", false
	}
	op2a, a1, b1, okA := alIsBinCall(l1)
	op2b, c1, d1, okB := alIsBinCall(r1)
	op1a, a2, c2, okC := alIsBinCall(l2)
	op1b, b2, d2, okD := alIsBinCall(r2)
	if !okA || !okB || !okC || !okD {
		return "", "", false
	}
	if op2a != op2 || op2b != op2 || op1a != op1 || op1b != op1 {
		return "", "", false
	}
	if a1.Kind != alEVar || b1.Kind != alEVar || c1.Kind != alEVar || d1.Kind != alEVar ||
		a2.Kind != alEVar || c2.Kind != alEVar || b2.Kind != alEVar || d2.Kind != alEVar {
		return "", "", false
	}
	a, b, c, d := a1.Name, b1.Name, c1.Name, d1.Name
	if !qset[a] || !qset[b] || !qset[c] || !qset[d] {
		return "", "", false
	}
	if a == b || a == c || a == d || b == c || b == d || c == d {
		return "", "", false
	}
	if a2.Name == a && c2.Name == c && b2.Name == b && d2.Name == d {
		return op1, op2, true
	}
	return "", "", false
}

func alMatchLeftDistribDir(lhs, rhs *alExpr, qset map[string]bool) (string, string, bool) {
	// mul x (add y z) = add (mul x y) (mul x z)
	mul1, x1, sum1, ok1 := alIsBinCall(lhs)
	add2, p1, p2, ok2 := alIsBinCall(rhs)
	if !ok1 || !ok2 || x1.Kind != alEVar {
		return "", "", false
	}
	add1, y1, z1, okS := alIsBinCall(sum1)
	mul2a, x2a, y2, okP1 := alIsBinCall(p1)
	mul2b, x2b, z2, okP2 := alIsBinCall(p2)
	if !okS || !okP1 || !okP2 || add1 != add2 || mul2a != mul1 || mul2b != mul1 {
		return "", "", false
	}
	if y1.Kind != alEVar || z1.Kind != alEVar || x2a.Kind != alEVar || y2.Kind != alEVar || x2b.Kind != alEVar || z2.Kind != alEVar {
		return "", "", false
	}
	x, y, z := x1.Name, y1.Name, z1.Name
	if x == y || y == z || x == z || !qset[x] || !qset[y] || !qset[z] {
		return "", "", false
	}
	if x2a.Name == x && y2.Name == y && x2b.Name == x && z2.Name == z {
		return mul1, add1, true
	}
	return "", "", false
}

func alMatchRightDistribDir(lhs, rhs *alExpr, qset map[string]bool) (string, string, bool) {
	// mul (add x y) z = add (mul x z) (mul y z)
	mul1, sum1, z1, ok1 := alIsBinCall(lhs)
	add2, p1, p2, ok2 := alIsBinCall(rhs)
	if !ok1 || !ok2 || z1.Kind != alEVar {
		return "", "", false
	}
	add1, x1, y1, okS := alIsBinCall(sum1)
	mul2a, x2, z2a, okP1 := alIsBinCall(p1)
	mul2b, y2, z2b, okP2 := alIsBinCall(p2)
	if !okS || !okP1 || !okP2 || add1 != add2 || mul2a != mul1 || mul2b != mul1 {
		return "", "", false
	}
	if x1.Kind != alEVar || y1.Kind != alEVar || x2.Kind != alEVar || z2a.Kind != alEVar || y2.Kind != alEVar || z2b.Kind != alEVar {
		return "", "", false
	}
	x, y, z := x1.Name, y1.Name, z1.Name
	if x == y || y == z || x == z || !qset[x] || !qset[y] || !qset[z] {
		return "", "", false
	}
	if x2.Name == x && z2a.Name == z && y2.Name == y && z2b.Name == z {
		return mul1, add1, true
	}
	return "", "", false
}

func alMatchIdempotentDir(lhs, rhs *alExpr, qset map[string]bool) (string, bool) {
	op, a, b, ok := alIsBinCall(lhs)
	if !ok || a.Kind != alEVar || b.Kind != alEVar || rhs.Kind != alEVar {
		return "", false
	}
	if qset[a.Name] && a.Name == b.Name && rhs.Name == a.Name {
		return op, true
	}
	return "", false
}

func alMatchZeroAbsorbLDir(lhs, rhs *alExpr, qset map[string]bool) (string, string, bool) {
	op, a, b, ok := alIsBinCall(lhs)
	if !ok || a.Kind != alEVar || b.Kind != alEVar || rhs.Kind != alEVar {
		return "", "", false
	}
	if !qset[a.Name] && qset[b.Name] && rhs.Name == a.Name {
		return op, a.Name, true
	}
	return "", "", false
}

func alMatchZeroAbsorbRDir(lhs, rhs *alExpr, qset map[string]bool) (string, string, bool) {
	op, a, b, ok := alIsBinCall(lhs)
	if !ok || a.Kind != alEVar || b.Kind != alEVar || rhs.Kind != alEVar {
		return "", "", false
	}
	if qset[a.Name] && !qset[b.Name] && rhs.Name == b.Name {
		return op, b.Name, true
	}
	return "", "", false
}

func alMatchMulNegLDir(lhs, rhs *alExpr, qset map[string]bool) (string, string, bool) {
	// mul (neg x) y = neg (mul x y)
	op1, a1, b1, ok1 := alIsBinCall(lhs)
	neg2, inner2, ok2 := alIsUnaryCall(rhs)
	if !ok1 || !ok2 || b1.Kind != alEVar {
		return "", "", false
	}
	neg1, x1, okN := alIsUnaryCall(a1)
	op2, x2, y2, okP := alIsBinCall(inner2)
	if !okN || !okP || neg1 != neg2 || op1 != op2 || x1.Kind != alEVar || x2.Kind != alEVar || y2.Kind != alEVar {
		return "", "", false
	}
	if qset[x1.Name] && qset[b1.Name] && x1.Name != b1.Name && x2.Name == x1.Name && y2.Name == b1.Name {
		return op1, neg1, true
	}
	return "", "", false
}

func alMatchMulNegRDir(lhs, rhs *alExpr, qset map[string]bool) (string, string, bool) {
	// mul x (neg y) = neg (mul x y)
	op1, a1, b1, ok1 := alIsBinCall(lhs)
	neg2, inner2, ok2 := alIsUnaryCall(rhs)
	if !ok1 || !ok2 || a1.Kind != alEVar {
		return "", "", false
	}
	neg1, y1, okN := alIsUnaryCall(b1)
	op2, x2, y2, okP := alIsBinCall(inner2)
	if !okN || !okP || neg1 != neg2 || op1 != op2 || y1.Kind != alEVar || x2.Kind != alEVar || y2.Kind != alEVar {
		return "", "", false
	}
	if qset[a1.Name] && qset[y1.Name] && a1.Name != y1.Name && x2.Name == a1.Name && y2.Name == y1.Name {
		return op1, neg1, true
	}
	return "", "", false
}

func alFlattenSameOp(e *alExpr, op string, out *[]string) bool {
	if e == nil {
		return false
	}
	if e.Kind == alEVar {
		*out = append(*out, e.Name)
		return true
	}
	bop, l, r, ok := alIsBinCall(e)
	if !ok || bop != op {
		return false
	}
	return alFlattenSameOp(l, op, out) && alFlattenSameOp(r, op, out)
}

func alMatchSqDistribDir(lhs, rhs *alExpr, qset map[string]bool) (string, bool) {
	op1, _, _, ok1 := alIsBinCall(lhs)
	op2, _, _, ok2 := alIsBinCall(rhs)
	if !ok1 || !ok2 || op1 != op2 {
		return "", false
	}
	var wl, wr []string
	if !alFlattenSameOp(lhs, op1, &wl) || !alFlattenSameOp(rhs, op1, &wr) {
		return "", false
	}
	if len(wl) != 4 || len(wr) != 4 {
		return "", false
	}
	x, y := wl[0], wl[1]
	if x == y || !qset[x] || !qset[y] {
		return "", false
	}
	if wl[2] == x && wl[3] == y && wr[0] == x && wr[1] == x && wr[2] == y && wr[3] == y {
		return op1, true
	}
	return "", false
}

func alMatchCancelImpl(pr alAlgPremise, qset map[string]bool) (op string, isLeft bool, ok bool) {
	if !pr.IsImpl || pr.LHS.Kind != alEVar || pr.RHS.Kind != alEVar {
		return "", false, false
	}
	op1, l1, r1, ok1 := alIsBinCall(pr.ImpLHS)
	op2, l2, r2, ok2 := alIsBinCall(pr.ImpRHS)
	if !ok1 || !ok2 || op1 != op2 {
		return "", false, false
	}
	if l1.Kind != alEVar || r1.Kind != alEVar || l2.Kind != alEVar || r2.Kind != alEVar {
		return "", false, false
	}
	z1, z2 := pr.LHS.Name, pr.RHS.Name
	if z1 == z2 || !qset[z1] || !qset[z2] {
		return "", false, false
	}
	if l1.Name == l2.Name && qset[l1.Name] && l1.Name != z1 && l1.Name != z2 {
		if (r1.Name == z1 && r2.Name == z2) || (r1.Name == z2 && r2.Name == z1) {
			return op1, true, true
		}
	}
	if r1.Name == r2.Name && qset[r1.Name] && r1.Name != z1 && r1.Name != z2 {
		if (l1.Name == z1 && l2.Name == z2) || (l1.Name == z2 && l2.Name == z1) {
			return op1, false, true
		}
	}
	return "", false, false
}

func alCatalogAxioms(prob *alAlgProblem) *alAlgCatalog {
	cat := &alAlgCatalog{
		Assoc: make(map[string]alAxMatch),
		Comm:  make(map[string]alAxMatch),
	}
	for _, pr := range prob.Premises {
		if !pr.IsQuant {
			cat.LocalHyps++
			continue
		}
		qset := make(map[string]bool, len(pr.Quant))
		for _, q := range pr.Quant {
			qset[q] = true
		}
		matched := false
		if pr.IsImpl {
			if len(pr.Quant) == 3 {
				if op, isLeft, ok := alMatchCancelImpl(pr, qset); ok {
					if isLeft {
						cat.LeftCancel = append(cat.LeftCancel, alIdAx{Op: op, HypName: pr.Name})
					} else {
						cat.RightCancel = append(cat.RightCancel, alIdAx{Op: op, HypName: pr.Name})
					}
					matched = true
				}
			}
			if !matched {
				cat.Unrecognized++
			}
			continue
		}
		if len(pr.Quant) == 3 {
			if op, ok := alMatchAssocDir(pr.LHS, pr.RHS, qset); ok {
				cat.Assoc[op] = alAxMatch{HypName: pr.Name, Flipped: false}
				matched = true
			} else if op, ok := alMatchAssocDir(pr.RHS, pr.LHS, qset); ok {
				cat.Assoc[op] = alAxMatch{HypName: pr.Name, Flipped: true}
				matched = true
			} else if mul, add, ok := alMatchLeftDistribDir(pr.LHS, pr.RHS, qset); ok {
				cat.LeftDistrib = append(cat.LeftDistrib, alDistribAx{Mul: mul, Add: add, HypName: pr.Name, Flipped: false})
				matched = true
			} else if mul, add, ok := alMatchLeftDistribDir(pr.RHS, pr.LHS, qset); ok {
				cat.LeftDistrib = append(cat.LeftDistrib, alDistribAx{Mul: mul, Add: add, HypName: pr.Name, Flipped: true})
				matched = true
			} else if mul, add, ok := alMatchRightDistribDir(pr.LHS, pr.RHS, qset); ok {
				cat.RightDistrib = append(cat.RightDistrib, alDistribAx{Mul: mul, Add: add, HypName: pr.Name, Flipped: false})
				matched = true
			} else if mul, add, ok := alMatchRightDistribDir(pr.RHS, pr.LHS, qset); ok {
				cat.RightDistrib = append(cat.RightDistrib, alDistribAx{Mul: mul, Add: add, HypName: pr.Name, Flipped: true})
				matched = true
			}
		} else if len(pr.Quant) == 2 {
			if op, ok := alMatchCommDir(pr.LHS, pr.RHS, qset); ok {
				cat.Comm[op] = alAxMatch{HypName: pr.Name, Flipped: false}
				matched = true
			} else if op, ok := alMatchSqDistribDir(pr.LHS, pr.RHS, qset); ok {
				cat.SqDistrib = append(cat.SqDistrib, alIdAx{Op: op, HypName: pr.Name, Flipped: false})
				matched = true
			} else if op, ok := alMatchSqDistribDir(pr.RHS, pr.LHS, qset); ok {
				cat.SqDistrib = append(cat.SqDistrib, alIdAx{Op: op, HypName: pr.Name, Flipped: true})
				matched = true
			} else if op, neg, ok := alMatchMulNegLDir(pr.LHS, pr.RHS, qset); ok {
				cat.MulNegLeft = append(cat.MulNegLeft, alInvAx{Op: op, Inv: neg, HypName: pr.Name, Flipped: false})
				matched = true
			} else if op, neg, ok := alMatchMulNegLDir(pr.RHS, pr.LHS, qset); ok {
				cat.MulNegLeft = append(cat.MulNegLeft, alInvAx{Op: op, Inv: neg, HypName: pr.Name, Flipped: true})
				matched = true
			} else if op, neg, ok := alMatchMulNegRDir(pr.LHS, pr.RHS, qset); ok {
				cat.MulNegRight = append(cat.MulNegRight, alInvAx{Op: op, Inv: neg, HypName: pr.Name, Flipped: false})
				matched = true
			} else if op, neg, ok := alMatchMulNegRDir(pr.RHS, pr.LHS, qset); ok {
				cat.MulNegRight = append(cat.MulNegRight, alInvAx{Op: op, Inv: neg, HypName: pr.Name, Flipped: true})
				matched = true
			}
		} else if len(pr.Quant) == 1 {
			if op, e, ok := alMatchLeftIDDir(pr.LHS, pr.RHS, qset); ok {
				cat.LeftIDs = append(cat.LeftIDs, alIdAx{Op: op, Elem: e, HypName: pr.Name, Flipped: false})
				matched = true
			} else if op, e, ok := alMatchLeftIDDir(pr.RHS, pr.LHS, qset); ok {
				cat.LeftIDs = append(cat.LeftIDs, alIdAx{Op: op, Elem: e, HypName: pr.Name, Flipped: true})
				matched = true
			} else if op, e, ok := alMatchRightIDDir(pr.LHS, pr.RHS, qset); ok {
				cat.RightIDs = append(cat.RightIDs, alIdAx{Op: op, Elem: e, HypName: pr.Name, Flipped: false})
				matched = true
			} else if op, e, ok := alMatchRightIDDir(pr.RHS, pr.LHS, qset); ok {
				cat.RightIDs = append(cat.RightIDs, alIdAx{Op: op, Elem: e, HypName: pr.Name, Flipped: true})
				matched = true
			} else if op, z, ok := alMatchZeroAbsorbLDir(pr.LHS, pr.RHS, qset); ok {
				cat.MulLeftZero = append(cat.MulLeftZero, alIdAx{Op: op, Elem: z, HypName: pr.Name, Flipped: false})
				matched = true
			} else if op, z, ok := alMatchZeroAbsorbLDir(pr.RHS, pr.LHS, qset); ok {
				cat.MulLeftZero = append(cat.MulLeftZero, alIdAx{Op: op, Elem: z, HypName: pr.Name, Flipped: true})
				matched = true
			} else if op, z, ok := alMatchZeroAbsorbRDir(pr.LHS, pr.RHS, qset); ok {
				cat.MulRightZero = append(cat.MulRightZero, alIdAx{Op: op, Elem: z, HypName: pr.Name, Flipped: false})
				matched = true
			} else if op, z, ok := alMatchZeroAbsorbRDir(pr.RHS, pr.LHS, qset); ok {
				cat.MulRightZero = append(cat.MulRightZero, alIdAx{Op: op, Elem: z, HypName: pr.Name, Flipped: true})
				matched = true
			} else if op, inv, e, ok := alMatchLeftInvDir(pr.LHS, pr.RHS, qset); ok {
				cat.LeftInvs = append(cat.LeftInvs, alInvAx{Op: op, Inv: inv, Elem: e, HypName: pr.Name, Flipped: false})
				matched = true
			} else if op, inv, e, ok := alMatchLeftInvDir(pr.RHS, pr.LHS, qset); ok {
				cat.LeftInvs = append(cat.LeftInvs, alInvAx{Op: op, Inv: inv, Elem: e, HypName: pr.Name, Flipped: true})
				matched = true
			} else if op, inv, e, ok := alMatchRightInvDir(pr.LHS, pr.RHS, qset); ok {
				cat.RightInvs = append(cat.RightInvs, alInvAx{Op: op, Inv: inv, Elem: e, HypName: pr.Name, Flipped: false})
				matched = true
			} else if op, inv, e, ok := alMatchRightInvDir(pr.RHS, pr.LHS, qset); ok {
				cat.RightInvs = append(cat.RightInvs, alInvAx{Op: op, Inv: inv, Elem: e, HypName: pr.Name, Flipped: true})
				matched = true
			} else if op, e, ok := alMatchInvolutionDir(pr.LHS, pr.RHS, qset); ok {
				cat.Involutions = append(cat.Involutions, alIdAx{Op: op, Elem: e, HypName: pr.Name, Flipped: false})
				matched = true
			} else if op, e, ok := alMatchInvolutionDir(pr.RHS, pr.LHS, qset); ok {
				cat.Involutions = append(cat.Involutions, alIdAx{Op: op, Elem: e, HypName: pr.Name, Flipped: true})
				matched = true
			} else if op, ok := alMatchIdempotentDir(pr.LHS, pr.RHS, qset); ok {
				cat.Idempotents = append(cat.Idempotents, alIdAx{Op: op, HypName: pr.Name, Flipped: false})
				matched = true
			} else if op, ok := alMatchIdempotentDir(pr.RHS, pr.LHS, qset); ok {
				cat.Idempotents = append(cat.Idempotents, alIdAx{Op: op, HypName: pr.Name, Flipped: true})
				matched = true
			}
		} else if len(pr.Quant) == 4 {
			if op1, op2, ok := alMatchInterchangeDir(pr.LHS, pr.RHS, qset); ok {
				cat.Interchanges = append(cat.Interchanges, alInterchangeAx{Op1: op1, Op2: op2, HypName: pr.Name, Flipped: false})
				matched = true
			} else if op1, op2, ok := alMatchInterchangeDir(pr.RHS, pr.LHS, qset); ok {
				cat.Interchanges = append(cat.Interchanges, alInterchangeAx{Op1: op1, Op2: op2, HypName: pr.Name, Flipped: true})
				matched = true
			}
		}
		if !matched {
			cat.Unrecognized++
		}
	}
	return cat
}

// --- A1 Free-Group / Free-Abelian / Free-Monoid Word Decision Check ---

type alWordAtom struct {
	Name string
	Inv  bool
}

func alReduceFreeGroupWord(e *alExpr, op, inv, id string) ([]alWordAtom, bool) {
	if e == nil {
		return nil, false
	}
	if e.Kind == alEVar {
		if e.Name == id {
			return nil, true
		}
		return []alWordAtom{{Name: e.Name, Inv: false}}, true
	}
	if uName, arg, ok := alIsUnaryCall(e); ok && uName == inv {
		sub, ok := alReduceFreeGroupWord(arg, op, inv, id)
		if !ok {
			return nil, false
		}
		// Reverse and invert every letter.
		res := make([]alWordAtom, len(sub))
		for i := range sub {
			a := sub[len(sub)-1-i]
			res[i] = alWordAtom{Name: a.Name, Inv: !a.Inv}
		}
		return alCancelWord(res), true
	}
	if bName, l, r, ok := alIsBinCall(e); ok && bName == op {
		wl, okL := alReduceFreeGroupWord(l, op, inv, id)
		wr, okR := alReduceFreeGroupWord(r, op, inv, id)
		if !okL || !okR {
			return nil, false
		}
		combined := make([]alWordAtom, 0, len(wl)+len(wr))
		combined = append(combined, wl...)
		combined = append(combined, wr...)
		return alCancelWord(combined), true
	}
	return nil, false
}

func alCancelWord(w []alWordAtom) []alWordAtom {
	stack := make([]alWordAtom, 0, len(w))
	for _, a := range w {
		if len(stack) > 0 {
			top := stack[len(stack)-1]
			if top.Name == a.Name && top.Inv != a.Inv {
				stack = stack[:len(stack)-1]
				continue
			}
		}
		stack = append(stack, a)
	}
	return stack
}

func alFreeAlgebraCheck(prob *alAlgProblem, cat *alAlgCatalog) bool {
	// Only apply exact free-word decision check when there are NO local hyps,
	// NO unrecognized axioms, NO extra equational laws (sq-distrib/idemp/cancel),
	// and a single binary operation without rings/EH.
	if cat.LocalHyps > 0 || cat.Unrecognized > 0 || len(prob.BinOps) != 1 || len(cat.Interchanges) > 0 ||
		len(cat.SqDistrib) > 0 || len(cat.Idempotents) > 0 || len(cat.LeftCancel) > 0 || len(cat.RightCancel) > 0 {
		return true
	}
	op := prob.BinOps[0]
	_, hasAssoc := cat.Assoc[op]
	if !hasAssoc {
		return true
	}
	_, hasComm := cat.Comm[op]
	hasInvolution := len(cat.Involutions) > 0

	// Determine unique identity if any.
	idSet := make(map[string]bool)
	for _, x := range cat.LeftIDs {
		if x.Op == op {
			idSet[x.Elem] = true
		}
	}
	for _, x := range cat.RightIDs {
		if x.Op == op {
			idSet[x.Elem] = true
		}
	}
	if len(idSet) != 1 {
		return true
	}
	var id string
	for k := range idSet {
		id = k
	}

	// Determine unique inverse if any.
	inv := ""
	hasGroup := false
	for _, li := range cat.LeftInvs {
		if li.Op == op && li.Elem == id {
			inv = li.Inv
			hasGroup = true
		}
	}
	for _, ri := range cat.RightInvs {
		if ri.Op == op && ri.Elem == id {
			inv = ri.Inv
			hasGroup = true
		}
	}
	if !hasGroup && !hasInvolution {
		return true
	}

	for _, g := range prob.Goals {
		wl, okL := alReduceFreeGroupWord(g.LHS, op, inv, id)
		wr, okR := alReduceFreeGroupWord(g.RHS, op, inv, id)
		if !okL || !okR {
			return true
		}
		if hasInvolution {
			// Compare exponent vectors mod 2.
			vec := make(map[string]int)
			for _, a := range wl {
				vec[a.Name] ^= 1
			}
			for _, a := range wr {
				vec[a.Name] ^= 1
			}
			for _, v := range vec {
				if v != 0 {
					return false
				}
			}
		} else if hasComm {
			// Compare abelian exponent vectors in Z.
			vec := make(map[string]int)
			for _, a := range wl {
				if a.Inv {
					vec[a.Name]--
				} else {
					vec[a.Name]++
				}
			}
			for _, a := range wr {
				if a.Inv {
					vec[a.Name]++
				} else {
					vec[a.Name]--
				}
			}
			for _, v := range vec {
				if v != 0 {
					return false
				}
			}
		} else {
			// Exact non-abelian free group equality.
			if len(wl) != len(wr) {
				return false
			}
			for i := range wl {
				if wl[i] != wr[i] {
					return false
				}
			}
		}
	}
	return true
}

func alSynthAbstractAlgebra(tel *alTelescope) (string, bool) {
	prob, ok := alExtractAlgProblem(tel)
	if !ok {
		return alSynthGroupHom(tel)
	}
	cat := alCatalogAxioms(prob)

	// Require at least one recognized algebraic axiom or local equality hypothesis.
	hasStructure := len(cat.Assoc) > 0 || len(cat.Comm) > 0 ||
		len(cat.LeftIDs) > 0 || len(cat.RightIDs) > 0 ||
		len(cat.LeftInvs) > 0 || len(cat.RightInvs) > 0 ||
		len(cat.Involutions) > 0 || len(cat.Idempotents) > 0 ||
		len(cat.SqDistrib) > 0 || len(cat.LeftCancel) > 0 ||
		len(cat.RightCancel) > 0 || len(cat.Interchanges) > 0 ||
		len(cat.LeftDistrib) > 0 || len(cat.RightDistrib) > 0 ||
		cat.LocalHyps > 0
	if !hasStructure {
		return "", false
	}

	// Soundness guards FIRST: reject any false algebraic claim immediately!
	if !alAlgSoundnessCheck(prob, cat) {
		return "", false
	}
	if !alFreeAlgebraCheck(prob, cat) {
		return "", false
	}

	var sb strings.Builder
	fmt.Fprintf(&sb, "intro %s\n", strings.Join(prob.IntroSeq, " "))

	// Split any top-level conjunction premises via rcases, then project inner `∀ x, P ∧ Q`.
	for _, rp := range prob.RawPrems {
		if len(rp.TopConjs) > 1 {
			fmt.Fprintf(&sb, "rcases %s with ⟨%s⟩\n", rp.IntroName, strings.Join(rp.TopConjs, ", "))
		}
		for _, fp := range rp.Flattened {
			if fp.DerivTerm != "" {
				fmt.Fprintf(&sb, "have %s := %s\n", fp.Name, fp.DerivTerm)
			}
		}
	}

	fresh := func(base string) string { return alFreshName(prob.UsedNames, base) }
	vX := fresh("_al_x")
	vY := fresh("_al_y")
	vZ := fresh("_al_z")
	vU := fresh("_al_u")
	vV := fresh("_al_v")
	vW := fresh("_al_w")
	vH := fresh("_al_eq")

	// Normalized canonical axiom maps:
	assocH := make(map[string]string)   // op -> (∀ x y z, op (op x y) z = op x (op y z))
	commH := make(map[string]string)    // op -> (∀ x y, op x y = op y x)
	lidH := make(map[string]string)     // op+"|"+e -> (∀ x, op e x = x)
	ridH := make(map[string]string)     // op+"|"+e -> (∀ x, op x e = x)
	linvH := make(map[string]string)    // op+"|"+inv+"|"+e -> (∀ x, op (inv x) x = e)
	rinvH := make(map[string]string)    // op+"|"+inv+"|"+e -> (∀ x, op x (inv x) = e)
	sqH := make(map[string]string)      // op+"|"+e -> (∀ x, op x x = e)
	idemH := make(map[string]string)    // op -> (∀ x, op x x = x)
	sqdH := make(map[string]string)     // op -> (∀ x y, op (op x y) (op x y) = op (op x x) (op y y))
	ldistH := make(map[string]string)   // mul+"|"+add -> (∀ x y z, mul x (add y z) = add (mul x y) (mul x z))
	rdistH := make(map[string]string)   // mul+"|"+add -> (∀ x y z, mul (add x y) z = add (mul x z) (mul y z))
	lcancelH := make(map[string]string) // op -> (∀ u v w, op u v = op u w → v = w)
	rcancelH := make(map[string]string) // op -> (∀ u v w, op v u = op w u → v = w)
	invInvH := make(map[string]string)  // inv -> (∀ x, inv (inv x) = x)
	invMulH := make(map[string]string)  // op+"|"+inv -> (∀ x y, inv (op x y) = op (inv y) (inv x))
	mulLZH := make(map[string]string)   // mul+"|"+zero -> (∀ x, mul zero x = zero)
	mulRZH := make(map[string]string)   // mul+"|"+zero -> (∀ x, mul x zero = zero)
	mulNegLH := make(map[string]string) // mul+"|"+neg -> (∀ x y, mul (neg x) y = neg (mul x y))
	mulNegRH := make(map[string]string) // mul+"|"+neg -> (∀ x y, mul x (neg y) = neg (mul x y))

	for _, x := range cat.LeftCancel {
		// Normalize variable order to `∀ u v w, op u v = op u w → v = w`.
		nh := fresh("_al_lcancel")
		fmt.Fprintf(&sb, "have %s : ∀ %s %s %s, %s %s %s = %s %s %s → %s = %s := by intro %s %s %s %s; grind\n",
			nh, vU, vV, vW, x.Op, vU, vV, x.Op, vU, vW, vV, vW, vU, vV, vW, vH)
		lcancelH[x.Op] = nh
	}
	for _, x := range cat.RightCancel {
		nh := fresh("_al_rcancel")
		fmt.Fprintf(&sb, "have %s : ∀ %s %s %s, %s %s %s = %s %s %s → %s = %s := by intro %s %s %s %s; grind\n",
			nh, vU, vV, vW, x.Op, vV, vU, x.Op, vW, vU, vV, vW, vU, vV, vW, vH)
		rcancelH[x.Op] = nh
	}
	for _, x := range cat.Idempotents {
		if !x.Flipped {
			idemH[x.Op] = x.HypName
		} else {
			nh := fresh("_al_idem")
			fmt.Fprintf(&sb, "have %s : ∀ %s, %s %s %s = %s := fun %s => (%s %s).symm\n",
				nh, vX, x.Op, vX, vX, vX, vX, x.HypName, vX)
			idemH[x.Op] = nh
		}
	}
	for _, x := range cat.SqDistrib {
		if !x.Flipped {
			sqdH[x.Op] = x.HypName
		} else {
			nh := fresh("_al_sqd")
			fmt.Fprintf(&sb, "have %s : ∀ %s %s, %s (%s %s %s) (%s %s %s) = %s (%s %s %s) (%s %s %s) := by intro %s %s; grind\n",
				nh, vX, vY, x.Op, x.Op, vX, vY, x.Op, vX, vY, x.Op, x.Op, vX, vX, x.Op, vY, vY, vX, vY)
			sqdH[x.Op] = nh
		}
	}
	for _, x := range cat.MulLeftZero {
		key := x.Op + "|" + x.Elem
		if !x.Flipped {
			mulLZH[key] = x.HypName
		} else {
			nh := fresh("_al_mul_lz")
			fmt.Fprintf(&sb, "have %s : ∀ %s, %s %s %s = %s := fun %s => (%s %s).symm\n",
				nh, vX, x.Op, x.Elem, vX, x.Elem, vX, x.HypName, vX)
			mulLZH[key] = nh
		}
	}
	for _, x := range cat.MulRightZero {
		key := x.Op + "|" + x.Elem
		if !x.Flipped {
			mulRZH[key] = x.HypName
		} else {
			nh := fresh("_al_mul_rz")
			fmt.Fprintf(&sb, "have %s : ∀ %s, %s %s %s = %s := fun %s => (%s %s).symm\n",
				nh, vX, x.Op, vX, x.Elem, x.Elem, vX, x.HypName, vX)
			mulRZH[key] = nh
		}
	}
	for _, x := range cat.MulNegLeft {
		key := x.Op + "|" + x.Inv
		if !x.Flipped {
			mulNegLH[key] = x.HypName
		} else {
			nh := fresh("_al_mul_neg_l")
			fmt.Fprintf(&sb, "have %s : ∀ %s %s, %s (%s %s) %s = %s (%s %s %s) := fun %s %s => (%s %s %s).symm\n",
				nh, vX, vY, x.Op, x.Inv, vX, vY, x.Inv, x.Op, vX, vY, vX, vY, x.HypName, vX, vY)
			mulNegLH[key] = nh
		}
	}
	for _, x := range cat.MulNegRight {
		key := x.Op + "|" + x.Inv
		if !x.Flipped {
			mulNegRH[key] = x.HypName
		} else {
			nh := fresh("_al_mul_neg_r")
			fmt.Fprintf(&sb, "have %s : ∀ %s %s, %s %s (%s %s) = %s (%s %s %s) := fun %s %s => (%s %s %s).symm\n",
				nh, vX, vY, x.Op, vX, x.Inv, vY, x.Inv, x.Op, vX, vY, vX, vY, x.HypName, vX, vY)
			mulNegRH[key] = nh
		}
	}

	for op, m := range cat.Assoc {
		if !m.Flipped {
			assocH[op] = m.HypName
		} else {
			nh := fresh("_al_assoc")
			fmt.Fprintf(&sb, "have %s : ∀ %s %s %s, %s (%s %s %s) %s = %s %s (%s %s %s) := fun %s %s %s => (%s %s %s %s).symm\n",
				nh, vX, vY, vZ, op, op, vX, vY, vZ, op, vX, op, vY, vZ, vX, vY, vZ, m.HypName, vX, vY, vZ)
			assocH[op] = nh
		}
	}
	for op, m := range cat.Comm {
		commH[op] = m.HypName
	}
	for _, x := range cat.LeftIDs {
		key := x.Op + "|" + x.Elem
		if !x.Flipped {
			lidH[key] = x.HypName
		} else {
			nh := fresh("_al_lid")
			fmt.Fprintf(&sb, "have %s : ∀ %s, %s %s %s = %s := fun %s => (%s %s).symm\n",
				nh, vX, x.Op, x.Elem, vX, vX, vX, x.HypName, vX)
			lidH[key] = nh
		}
	}
	for _, x := range cat.RightIDs {
		key := x.Op + "|" + x.Elem
		if !x.Flipped {
			ridH[key] = x.HypName
		} else {
			nh := fresh("_al_rid")
			fmt.Fprintf(&sb, "have %s : ∀ %s, %s %s %s = %s := fun %s => (%s %s).symm\n",
				nh, vX, x.Op, vX, x.Elem, vX, vX, x.HypName, vX)
			ridH[key] = nh
		}
	}
	for _, x := range cat.LeftInvs {
		key := x.Op + "|" + x.Inv + "|" + x.Elem
		if !x.Flipped {
			linvH[key] = x.HypName
		} else {
			nh := fresh("_al_linv")
			fmt.Fprintf(&sb, "have %s : ∀ %s, %s (%s %s) %s = %s := fun %s => (%s %s).symm\n",
				nh, vX, x.Op, x.Inv, vX, vX, x.Elem, vX, x.HypName, vX)
			linvH[key] = nh
		}
	}
	for _, x := range cat.RightInvs {
		key := x.Op + "|" + x.Inv + "|" + x.Elem
		if !x.Flipped {
			rinvH[key] = x.HypName
		} else {
			nh := fresh("_al_rinv")
			fmt.Fprintf(&sb, "have %s : ∀ %s, %s %s (%s %s) = %s := fun %s => (%s %s).symm\n",
				nh, vX, x.Op, vX, x.Inv, vX, x.Elem, vX, x.HypName, vX)
			rinvH[key] = nh
		}
	}
	for _, x := range cat.Involutions {
		key := x.Op + "|" + x.Elem
		if !x.Flipped {
			sqH[key] = x.HypName
		} else {
			nh := fresh("_al_sq")
			fmt.Fprintf(&sb, "have %s : ∀ %s, %s %s %s = %s := fun %s => (%s %s).symm\n",
				nh, vX, x.Op, vX, vX, x.Elem, vX, x.HypName, vX)
			sqH[key] = nh
		}
	}
	for _, x := range cat.LeftDistrib {
		key := x.Mul + "|" + x.Add
		if !x.Flipped {
			ldistH[key] = x.HypName
		} else {
			nh := fresh("_al_ldist")
			fmt.Fprintf(&sb, "have %s : ∀ %s %s %s, %s %s (%s %s %s) = %s (%s %s %s) (%s %s %s) := fun %s %s %s => (%s %s %s %s).symm\n",
				nh, vX, vY, vZ, x.Mul, vX, x.Add, vY, vZ, x.Add, x.Mul, vX, vY, x.Mul, vX, vZ, vX, vY, vZ, x.HypName, vX, vY, vZ)
			ldistH[key] = nh
		}
	}
	for _, x := range cat.RightDistrib {
		key := x.Mul + "|" + x.Add
		if !x.Flipped {
			rdistH[key] = x.HypName
		} else {
			nh := fresh("_al_rdist")
			fmt.Fprintf(&sb, "have %s : ∀ %s %s %s, %s (%s %s %s) %s = %s (%s %s %s) (%s %s %s) := fun %s %s %s => (%s %s %s %s).symm\n",
				nh, vX, vY, vZ, x.Mul, x.Add, vX, vY, vZ, x.Add, x.Mul, vX, vZ, x.Mul, vY, vZ, vX, vY, vZ, x.HypName, vX, vY, vZ)
			rdistH[key] = nh
		}
	}

	// Step 1: Derive symmetric axioms from commutativity where available.
	for _, op := range prob.BinOps {
		hc, ok := commH[op]
		if !ok {
			continue
		}
		for _, e := range prob.Elems {
			key := op + "|" + e
			if hl, hasL := lidH[key]; hasL {
				if _, hasR := ridH[key]; !hasR {
					nh := fresh("_al_rid")
					fmt.Fprintf(&sb, "have %s : ∀ %s, %s %s %s = %s := by intro %s; rw [%s, %s]\n",
						nh, vX, op, vX, e, vX, vX, hc, hl)
					ridH[key] = nh
				}
			}
			if hr, hasR := ridH[key]; hasR {
				if _, hasL := lidH[key]; !hasL {
					nh := fresh("_al_lid")
					fmt.Fprintf(&sb, "have %s : ∀ %s, %s %s %s = %s := by intro %s; rw [%s, %s]\n",
						nh, vX, op, e, vX, vX, vX, hc, hr)
					lidH[key] = nh
				}
			}
			for _, inv := range prob.UnaryOps {
				ikey := op + "|" + inv + "|" + e
				if hl, hasL := linvH[ikey]; hasL {
					if _, hasR := rinvH[ikey]; !hasR {
						nh := fresh("_al_rinv")
						fmt.Fprintf(&sb, "have %s : ∀ %s, %s %s (%s %s) = %s := by intro %s; rw [%s, %s]\n",
							nh, vX, op, vX, inv, vX, e, vX, hc, hl)
						rinvH[ikey] = nh
					}
				}
				if hr, hasR := rinvH[ikey]; hasR {
					if _, hasL := linvH[ikey]; !hasL {
						nh := fresh("_al_linv")
						fmt.Fprintf(&sb, "have %s : ∀ %s, %s (%s %s) %s = %s := by intro %s; rw [%s, %s]\n",
							nh, vX, op, inv, vX, vX, e, vX, hc, hr)
						linvH[ikey] = nh
					}
				}
			}
		}
		// Commutative mul bridges left/right distributivity.
		for _, add := range prob.BinOps {
			if add == op {
				continue
			}
			dkey := op + "|" + add
			if hld, hasL := ldistH[dkey]; hasL {
				if _, hasR := rdistH[dkey]; !hasR {
					nh := fresh("_al_rdist")
					fmt.Fprintf(&sb, "have %s : ∀ %s %s %s, %s (%s %s %s) %s = %s (%s %s %s) (%s %s %s) := by intro %s %s %s; rw [%s (%s %s %s) %s, %s, %s %s %s, %s %s %s]\n",
						nh, vX, vY, vZ, op, add, vX, vY, vZ, add, op, vX, vZ, op, vY, vZ,
						vX, vY, vZ, hc, add, vX, vY, vZ, hld, hc, vZ, vX, hc, vZ, vY)
					rdistH[dkey] = nh
				}
			}
			if hrd, hasR := rdistH[dkey]; hasR {
				if _, hasL := ldistH[dkey]; !hasL {
					nh := fresh("_al_ldist")
					fmt.Fprintf(&sb, "have %s : ∀ %s %s %s, %s %s (%s %s %s) = %s (%s %s %s) (%s %s %s) := by intro %s %s %s; rw [%s %s (%s %s %s), %s, %s %s %s, %s %s %s]\n",
						nh, vX, vY, vZ, op, vX, add, vY, vZ, add, op, vX, vY, op, vX, vZ,
						vX, vY, vZ, hc, vX, add, vY, vZ, hrd, hc, vY, vX, hc, vZ, vX)
					ldistH[dkey] = nh
				}
			}
		}
	}

	// Step 2: Identity uniqueness whenever left_id(op, e1) and right_id(op, e2) coexist.
	for _, li := range cat.LeftIDs {
		for _, ri := range cat.RightIDs {
			if li.Op == ri.Op && li.Elem != ri.Elem {
				hl := lidH[li.Op+"|"+li.Elem]
				hr := ridH[ri.Op+"|"+ri.Elem]
				nh := fresh("_al_id_eq")
				fmt.Fprintf(&sb, "have %s : %s = %s := by\n", nh, li.Elem, ri.Elem)
				fmt.Fprintf(&sb, "  calc %s = %s %s %s := (%s %s).symm\n", li.Elem, li.Op, li.Elem, ri.Elem, hr, li.Elem)
				fmt.Fprintf(&sb, "    _ = %s := %s %s\n", ri.Elem, hl, ri.Elem)
			}
		}
	}

	// Step 2.5: Monoid left/right inverse coincidence (`op l x = e ∧ op x r = e → l = r`).
	for _, op := range prob.BinOps {
		ha, hasAssoc := assocH[op]
		if !hasAssoc {
			continue
		}
		for _, e := range prob.Elems {
			hlid, hasLid := lidH[op+"|"+e]
			hrid, hasRid := ridH[op+"|"+e]
			if !hasLid || !hasRid {
				continue
			}
			nh := fresh("_al_lr_inv")
			vL := fresh("_al_l")
			vR := fresh("_al_r")
			h1 := fresh("_al_h1")
			h2 := fresh("_al_h2")
			fmt.Fprintf(&sb, "have %s : ∀ %s %s %s, %s %s %s = %s → %s %s %s = %s → %s = %s := by\n",
				nh, vL, vX, vR, op, vL, vX, e, op, vX, vR, e, vL, vR)
			fmt.Fprintf(&sb, "  intro %s %s %s %s %s\n", vL, vX, vR, h1, h2)
			fmt.Fprintf(&sb, "  calc %s = %s %s %s := (%s %s).symm\n", vL, op, vL, e, hrid, vL)
			fmt.Fprintf(&sb, "    _ = %s %s (%s %s %s) := by rw [← %s]\n", op, vL, op, vX, vR, h2)
			fmt.Fprintf(&sb, "    _ = %s (%s %s %s) %s := (%s _ _ _).symm\n", op, op, vL, vX, vR, ha)
			fmt.Fprintf(&sb, "    _ = %s %s %s := by rw [%s]\n", op, e, vR, h1)
			fmt.Fprintf(&sb, "    _ = %s := %s %s\n", vR, hlid, vR)
		}
	}

	// Step 3: Group derivations (left-sided or right-sided) for each binary op.
	for _, op := range prob.BinOps {
		ha, hasAssoc := assocH[op]
		if !hasAssoc {
			continue
		}
		for _, e := range prob.Elems {
			idKey := op + "|" + e
			for _, inv := range prob.UnaryOps {
				invKey := op + "|" + inv + "|" + e
				hlid, hasLid := lidH[idKey]
				hrid, hasRid := ridH[idKey]
				hlinv, hasLinv := linvH[invKey]
				hrinv, hasRinv := rinvH[invKey]

				if hasLid && hasLinv && !hasRinv {
					nh := fresh("_al_rinv")
					h1 := fresh("_al_t")
					fmt.Fprintf(&sb, "have %s : ∀ %s, %s %s (%s %s) = %s := by\n", nh, vX, op, vX, inv, vX, e)
					fmt.Fprintf(&sb, "  intro %s\n", vX)
					fmt.Fprintf(&sb, "  have %s := %s (%s %s)\n", h1, hlinv, inv, vX)
					fmt.Fprintf(&sb, "  calc %s %s (%s %s) = %s %s (%s %s (%s %s)) := (%s _).symm\n", op, vX, inv, vX, op, e, op, vX, inv, vX, hlid)
					fmt.Fprintf(&sb, "    _ = %s (%s (%s (%s %s)) (%s %s)) (%s %s (%s %s)) := by rw [%s]\n", op, op, inv, inv, vX, inv, vX, op, vX, inv, vX, h1)
					fmt.Fprintf(&sb, "    _ = %s (%s (%s %s)) (%s (%s %s) (%s %s (%s %s))) := %s _ _ _\n", op, inv, inv, vX, op, inv, vX, op, vX, inv, vX, ha)
					fmt.Fprintf(&sb, "    _ = %s (%s (%s %s)) (%s (%s (%s %s) %s) (%s %s)) := by rw [← %s (%s %s) %s (%s %s)]\n", op, inv, inv, vX, op, op, inv, vX, vX, inv, vX, ha, inv, vX, vX, inv, vX)
					fmt.Fprintf(&sb, "    _ = %s (%s (%s %s)) (%s %s (%s %s)) := by rw [%s %s]\n", op, inv, inv, vX, op, e, inv, vX, hlinv, vX)
					fmt.Fprintf(&sb, "    _ = %s (%s (%s %s)) (%s %s) := by rw [%s (%s %s)]\n", op, inv, inv, vX, inv, vX, hlid, inv, vX)
					fmt.Fprintf(&sb, "    _ = %s := %s\n", e, h1)
					hrinv = nh
					hasRinv = true
					rinvH[invKey] = nh
				}
				if hasRid && hasRinv && !hasLinv {
					nh := fresh("_al_linv")
					h1 := fresh("_al_t")
					fmt.Fprintf(&sb, "have %s : ∀ %s, %s (%s %s) %s = %s := by\n", nh, vX, op, inv, vX, vX, e)
					fmt.Fprintf(&sb, "  intro %s\n", vX)
					fmt.Fprintf(&sb, "  have %s := %s (%s %s)\n", h1, hrinv, inv, vX)
					fmt.Fprintf(&sb, "  calc %s (%s %s) %s = %s (%s (%s %s) %s) %s := (%s _).symm\n", op, inv, vX, vX, op, op, inv, vX, vX, e, hrid)
					fmt.Fprintf(&sb, "    _ = %s (%s (%s %s) %s) (%s (%s %s) (%s (%s %s))) := by rw [%s]\n", op, op, inv, vX, vX, op, inv, vX, inv, inv, vX, h1)
					fmt.Fprintf(&sb, "    _ = %s (%s (%s (%s %s) %s) (%s %s)) (%s (%s %s)) := (%s _ _ _).symm\n", op, op, op, inv, vX, vX, inv, vX, inv, inv, vX, ha)
					fmt.Fprintf(&sb, "    _ = %s (%s (%s %s) (%s %s (%s %s))) (%s (%s %s)) := by rw [%s (%s %s) %s (%s %s)]\n", op, op, inv, vX, op, vX, inv, vX, inv, inv, vX, ha, inv, vX, vX, inv, vX)
					fmt.Fprintf(&sb, "    _ = %s (%s (%s %s) %s) (%s (%s %s)) := by rw [%s %s]\n", op, op, inv, vX, e, inv, inv, vX, hrinv, vX)
					fmt.Fprintf(&sb, "    _ = %s (%s %s) (%s (%s %s)) := by rw [%s (%s %s)]\n", op, inv, vX, inv, inv, vX, hrid, inv, vX)
					fmt.Fprintf(&sb, "    _ = %s := %s\n", e, h1)
					hlinv = nh
					hasLinv = true
					linvH[invKey] = nh
				}
				if hasLid && hasLinv && hasRinv && !hasRid {
					nh := fresh("_al_rid")
					fmt.Fprintf(&sb, "have %s : ∀ %s, %s %s %s = %s := by\n", nh, vX, op, vX, e, vX)
					fmt.Fprintf(&sb, "  intro %s\n", vX)
					fmt.Fprintf(&sb, "  calc %s %s %s = %s %s (%s (%s %s) %s) := by rw [%s %s]\n", op, vX, e, op, vX, op, inv, vX, vX, hlinv, vX)
					fmt.Fprintf(&sb, "    _ = %s (%s %s (%s %s)) %s := (%s _ _ _).symm\n", op, op, vX, inv, vX, vX, ha)
					fmt.Fprintf(&sb, "    _ = %s %s %s := by rw [%s %s]\n", op, e, vX, hrinv, vX)
					fmt.Fprintf(&sb, "    _ = %s := %s %s\n", vX, hlid, vX)
					hrid = nh
					hasRid = true
					ridH[idKey] = nh
				}
				if hasRid && hasRinv && hasLinv && !hasLid {
					nh := fresh("_al_lid")
					fmt.Fprintf(&sb, "have %s : ∀ %s, %s %s %s = %s := by\n", nh, vX, op, e, vX, vX)
					fmt.Fprintf(&sb, "  intro %s\n", vX)
					fmt.Fprintf(&sb, "  calc %s %s %s = %s (%s %s (%s %s)) %s := by rw [%s %s]\n", op, e, vX, op, op, vX, inv, vX, vX, hrinv, vX)
					fmt.Fprintf(&sb, "    _ = %s %s (%s (%s %s) %s) := %s _ _ _\n", op, vX, op, inv, vX, vX, ha)
					fmt.Fprintf(&sb, "    _ = %s %s %s := by rw [%s %s]\n", op, vX, e, hlinv, vX)
					fmt.Fprintf(&sb, "    _ = %s := %s %s\n", vX, hrid, vX)
					hlid = nh
					hasLid = true
					lidH[idKey] = nh
				}

				if hasLid && hasRid && hasLinv && hasRinv {
					if _, exists := lcancelH[op]; !exists {
						nh := fresh("_al_lcancel")
						fmt.Fprintf(&sb, "have %s : ∀ %s %s %s, %s %s %s = %s %s %s → %s = %s := by\n",
							nh, vU, vV, vW, op, vU, vV, op, vU, vW, vV, vW)
						fmt.Fprintf(&sb, "  intro %s %s %s %s\n", vU, vV, vW, vH)
						fmt.Fprintf(&sb, "  calc %s = %s %s %s := (%s %s).symm\n", vV, op, e, vV, hlid, vV)
						fmt.Fprintf(&sb, "    _ = %s (%s (%s %s) %s) %s := by rw [%s %s]\n", op, op, inv, vU, vU, vV, hlinv, vU)
						fmt.Fprintf(&sb, "    _ = %s (%s %s) (%s %s %s) := %s _ _ _\n", op, inv, vU, op, vU, vV, ha)
						fmt.Fprintf(&sb, "    _ = %s (%s %s) (%s %s %s) := by rw [%s]\n", op, inv, vU, op, vU, vW, vH)
						fmt.Fprintf(&sb, "    _ = %s (%s (%s %s) %s) %s := (%s _ _ _).symm\n", op, op, inv, vU, vU, vW, ha)
						fmt.Fprintf(&sb, "    _ = %s %s %s := by rw [%s %s]\n", op, e, vW, hlinv, vU)
						fmt.Fprintf(&sb, "    _ = %s := %s %s\n", vW, hlid, vW)
						lcancelH[op] = nh
					}
					if _, exists := rcancelH[op]; !exists {
						nh := fresh("_al_rcancel")
						fmt.Fprintf(&sb, "have %s : ∀ %s %s %s, %s %s %s = %s %s %s → %s = %s := by\n",
							nh, vU, vV, vW, op, vV, vU, op, vW, vU, vV, vW)
						fmt.Fprintf(&sb, "  intro %s %s %s %s\n", vU, vV, vW, vH)
						fmt.Fprintf(&sb, "  calc %s = %s %s %s := (%s %s).symm\n", vV, op, vV, e, hrid, vV)
						fmt.Fprintf(&sb, "    _ = %s %s (%s %s (%s %s)) := by rw [%s %s]\n", op, vV, op, vU, inv, vU, hrinv, vU)
						fmt.Fprintf(&sb, "    _ = %s (%s %s %s) (%s %s) := (%s _ _ _).symm\n", op, op, vV, vU, inv, vU, ha)
						fmt.Fprintf(&sb, "    _ = %s (%s %s %s) (%s %s) := by rw [%s]\n", op, op, vW, vU, inv, vU, vH)
						fmt.Fprintf(&sb, "    _ = %s %s (%s %s (%s %s)) := %s _ _ _\n", op, vW, op, vU, inv, vU, ha)
						fmt.Fprintf(&sb, "    _ = %s %s %s := by rw [%s %s]\n", op, vW, e, hrinv, vU)
						fmt.Fprintf(&sb, "    _ = %s := %s %s\n", vW, hrid, vW)
						rcancelH[op] = nh
					}
					hlc := lcancelH[op]
					hrc := rcancelH[op]

					// Double inverse: inv (inv x) = x
					if _, exists := invInvH[inv]; !exists {
						nh := fresh("_al_inv_inv")
						fmt.Fprintf(&sb, "have %s : ∀ %s, %s (%s %s) = %s := by\n", nh, vX, inv, inv, vX, vX)
						fmt.Fprintf(&sb, "  intro %s; exact %s (%s %s) (%s (%s %s)) %s (by rw [%s, %s])\n",
							vX, hlc, inv, vX, inv, inv, vX, vX, hrinv, hlinv)
						invInvH[inv] = nh
					}
					// inv e = e
					{
						nh := fresh("_al_inv_e")
						fmt.Fprintf(&sb, "have %s : %s %s = %s := %s %s (%s %s) %s (by rw [%s, %s])\n",
							nh, inv, e, e, hlc, e, inv, e, e, hrinv, hlid)
					}
					// Unique inverse (right & left)
					{
						nhR := fresh("_al_uniq_inv_r")
						fmt.Fprintf(&sb, "have %s : ∀ %s %s, %s %s %s = %s → %s = %s %s := by\n",
							nhR, vX, vY, op, vX, vY, e, vY, inv, vX)
						fmt.Fprintf(&sb, "  intro %s %s %s; exact %s %s %s (%s %s) (by rw [%s, %s])\n",
							vX, vY, vH, hlc, vX, vY, inv, vX, vH, hrinv)
						nhL := fresh("_al_uniq_inv_l")
						fmt.Fprintf(&sb, "have %s : ∀ %s %s, %s %s %s = %s → %s = %s %s := by\n",
							nhL, vX, vY, op, vX, vY, e, vX, inv, vY)
						fmt.Fprintf(&sb, "  intro %s %s %s; exact %s %s %s (%s %s) (by rw [%s, %s])\n",
							vX, vY, vH, hrc, vY, vX, inv, vY, vH, hlinv)
					}
					// Shoe-sock law: inv (op x y) = op (inv y) (inv x)
					{
						nh := fresh("_al_inv_mul")
						fmt.Fprintf(&sb, "have %s : ∀ %s %s, %s (%s %s %s) = %s (%s %s) (%s %s) := by\n",
							nh, vX, vY, inv, op, vX, vY, op, inv, vY, inv, vX)
						fmt.Fprintf(&sb, "  intro %s %s\n", vX, vY)
						fmt.Fprintf(&sb, "  apply %s (%s %s %s)\n", hlc, op, vX, vY)
						fmt.Fprintf(&sb, "  calc %s (%s %s %s) (%s (%s %s %s)) = %s := %s (%s %s %s)\n",
							op, op, vX, vY, inv, op, vX, vY, e, hrinv, op, vX, vY)
						fmt.Fprintf(&sb, "    _ = %s %s (%s %s) := (%s %s).symm\n", op, vX, inv, vX, hrinv, vX)
						fmt.Fprintf(&sb, "    _ = %s %s (%s %s (%s %s)) := by rw [%s (%s %s)]\n", op, vX, op, e, inv, vX, hlid, inv, vX)
						fmt.Fprintf(&sb, "    _ = %s %s (%s (%s %s (%s %s)) (%s %s)) := by rw [%s %s]\n", op, vX, op, op, vY, inv, vY, inv, vX, hrinv, vY)
						fmt.Fprintf(&sb, "    _ = %s %s (%s %s (%s (%s %s) (%s %s))) := by rw [%s %s (%s %s) (%s %s)]\n",
							op, vX, op, vY, op, inv, vY, inv, vX, ha, vY, inv, vY, inv, vX)
						fmt.Fprintf(&sb, "    _ = %s (%s %s %s) (%s (%s %s) (%s %s)) := (%s _ _ _).symm\n",
							op, op, vX, vY, op, inv, vY, inv, vX, ha)
						invMulH[op+"|"+inv] = nh
					}

					// Step 3.5a: Group square-distributivity `(xy)^2 = x^2 y^2` ⇒ abelian.
					if hsqd, hasSqd := sqdH[op]; hasSqd {
						if _, hasComm := commH[op]; !hasComm {
							nhNorm := fresh("_al_sqd_norm")
							hT := fresh("_al_t")
							fmt.Fprintf(&sb, "have %s : ∀ %s %s, %s %s (%s %s (%s %s %s)) = %s %s (%s %s (%s %s %s)) := by\n",
								nhNorm, vX, vY, op, vX, op, vY, op, vX, vY, op, vX, op, vX, op, vY, vY)
							fmt.Fprintf(&sb, "  intro %s %s; have %s := %s %s %s; simp only [%s] at %s; exact %s\n",
								vX, vY, hT, hsqd, vX, vY, ha, hT, hT)
							nhComm := fresh("_al_sqd_comm")
							hT1 := fresh("_al_t1")
							hT2 := fresh("_al_t2")
							fmt.Fprintf(&sb, "have %s : ∀ %s %s, %s %s %s = %s %s %s := by\n",
								nhComm, vX, vY, op, vX, vY, op, vY, vX)
							fmt.Fprintf(&sb, "  intro %s %s\n", vX, vY)
							fmt.Fprintf(&sb, "  have %s : %s %s (%s %s %s) = %s %s (%s %s %s) := %s %s _ _ (%s %s %s)\n",
								hT1, op, vY, op, vX, vY, op, vX, op, vY, vY, hlc, vX, nhNorm, vX, vY)
							fmt.Fprintf(&sb, "  have %s : %s (%s %s %s) %s = %s (%s %s %s) %s := by\n",
								hT2, op, op, vY, vX, vY, op, op, vX, vY, vY)
							fmt.Fprintf(&sb, "    calc %s (%s %s %s) %s = %s %s (%s %s %s) := %s %s %s %s\n",
								op, op, vY, vX, vY, op, vY, op, vX, vY, ha, vY, vX, vY)
							fmt.Fprintf(&sb, "      _ = %s %s (%s %s %s) := %s\n", op, vX, op, vY, vY, hT1)
							fmt.Fprintf(&sb, "      _ = %s (%s %s %s) %s := (%s %s %s %s).symm\n",
								op, op, vX, vY, vY, ha, vX, vY, vY)
							fmt.Fprintf(&sb, "  exact (%s %s _ _ %s).symm\n", hrc, vY, hT2)
							commH[op] = nhComm
						}
					}

					// Step 3.5b: Braid/quaternion local relations `u(vu)=v, v(uv)=u ⇒ u^2=v^2 ∧ (u^2)^2=e`.
					if hinvMul, hasIM := invMulH[op+"|"+inv]; hasIM {
						type localABA struct {
							u, v string
							hyp  string
						}
						var abas []localABA
						for _, pr := range prob.Premises {
							if pr.IsQuant || pr.IsImpl {
								continue
							}
							if u, v, ok := alMatchABARelation(pr.LHS, pr.RHS, op); ok {
								abas = append(abas, localABA{u: u, v: v, hyp: pr.Name})
							} else if u, v, ok := alMatchABARelation(pr.RHS, pr.LHS, op); ok {
								nhFlip := fresh("_al_aba_f")
								fmt.Fprintf(&sb, "have %s := %s.symm\n", nhFlip, pr.Name)
								abas = append(abas, localABA{u: u, v: v, hyp: nhFlip})
							}
						}
						for i := 0; i < len(abas); i++ {
							for j := i + 1; j < len(abas); j++ {
								if abas[i].u == abas[j].v && abas[i].v == abas[j].u {
									u, v := abas[i].u, abas[i].v
									h1n := fresh("_al_aba1")
									h2n := fresh("_al_aba2")
									hSqEq := fresh("_al_aba_sq")
									hConjU := fresh("_al_aba_cu")
									hConjSq := fresh("_al_aba_csq")
									hInvSq := fresh("_al_aba_isq")
									hOrd4U := fresh("_al_aba_o4u")
									hOrd4V := fresh("_al_aba_o4v")
									hTmp := fresh("_al_t")
									fmt.Fprintf(&sb, "have %s : %s %s (%s %s %s) = %s := by have %s := %s; (try simp only [%s] at %s); exact %s\n",
										h1n, op, u, op, v, u, v, hTmp, abas[i].hyp, ha, hTmp, hTmp)
									fmt.Fprintf(&sb, "have %s : %s %s (%s %s %s) = %s := by have %s := %s; (try simp only [%s] at %s); exact %s\n",
										h2n, op, v, op, u, v, u, hTmp, abas[j].hyp, ha, hTmp, hTmp)
									fmt.Fprintf(&sb, "have %s : %s %s %s = %s %s %s := by\n", hSqEq, op, u, u, op, v, v)
									fmt.Fprintf(&sb, "  calc %s %s %s = %s (%s %s (%s %s %s)) %s := by rw [%s]\n", op, u, u, op, op, v, op, u, v, u, h2n)
									fmt.Fprintf(&sb, "    _ = %s %s (%s %s (%s %s %s)) := by simp only [%s]\n", op, v, op, u, op, v, u, ha)
									fmt.Fprintf(&sb, "    _ = %s %s %s := by rw [%s]\n", op, v, v, h1n)
									fmt.Fprintf(&sb, "have %s : %s (%s %s) (%s (%s %s) %s) = %s := by\n", hConjU, op, inv, v, op, inv, u, v, u)
									fmt.Fprintf(&sb, "  apply %s %s\n", hlc, v)
									fmt.Fprintf(&sb, "  calc %s %s (%s (%s %s) (%s (%s %s) %s)) = %s (%s %s (%s %s)) (%s (%s %s) %s) := (%s _ _ _).symm\n",
										op, v, op, inv, v, op, inv, u, v, op, op, v, inv, v, op, inv, u, v, ha)
									fmt.Fprintf(&sb, "    _ = %s %s (%s (%s %s) %s) := by rw [%s %s]\n", op, e, op, inv, u, v, hrinv, v)
									fmt.Fprintf(&sb, "    _ = %s (%s %s) %s := %s _\n", op, inv, u, v, hlid)
									fmt.Fprintf(&sb, "    _ = %s (%s %s) (%s %s (%s %s %s)) := congrArg (%s (%s %s)) %s.symm\n", op, inv, u, op, u, op, v, u, op, inv, u, h1n)
									fmt.Fprintf(&sb, "    _ = %s (%s (%s %s) %s) (%s %s %s) := (%s _ _ _).symm\n", op, op, inv, u, u, op, v, u, ha)
									fmt.Fprintf(&sb, "    _ = %s %s (%s %s %s) := by rw [%s %s]\n", op, e, op, v, u, hlinv, u)
									fmt.Fprintf(&sb, "    _ = %s %s %s := %s _\n", op, v, u, hlid)
									fmt.Fprintf(&sb, "have %s : %s (%s %s) (%s (%s (%s %s %s)) %s) = %s %s %s := by\n",
										hConjSq, op, inv, v, op, inv, op, u, u, v, op, u, u)
									fmt.Fprintf(&sb, "  calc %s (%s %s) (%s (%s (%s %s %s)) %s)\n", op, inv, v, op, inv, op, u, u, v)
									fmt.Fprintf(&sb, "      = %s (%s %s) (%s (%s (%s %s) (%s %s)) %s) := by rw [%s %s %s]\n",
										op, inv, v, op, op, inv, u, inv, u, v, hinvMul, u, u)
									fmt.Fprintf(&sb, "    _ = %s (%s %s) (%s (%s %s) (%s (%s %s) %s)) := by rw [%s]\n",
										op, inv, v, op, inv, u, op, inv, u, v, ha)
									fmt.Fprintf(&sb, "    _ = %s (%s %s) (%s (%s %s) (%s %s (%s (%s %s) %s))) := congrArg (%s (%s %s)) (congrArg (%s (%s %s)) (%s (%s (%s %s) %s)).symm)\n",
										op, inv, v, op, inv, u, op, e, op, inv, u, v, op, inv, v, op, inv, u, hlid, op, inv, u, v)
									fmt.Fprintf(&sb, "    _ = %s (%s %s) (%s (%s %s) (%s (%s %s (%s %s)) (%s (%s %s) %s))) := congrArg (%s (%s %s)) (congrArg (%s (%s %s)) (congrArg (fun _z => %s _z (%s (%s %s) %s)) (%s %s).symm))\n",
										op, inv, v, op, inv, u, op, op, v, inv, v, op, inv, u, v, op, inv, v, op, inv, u, op, op, inv, u, v, hrinv, v)
									fmt.Fprintf(&sb, "    _ = %s (%s (%s %s) (%s (%s %s) %s)) (%s (%s %s) (%s (%s %s) %s)) := by simp only [%s]\n",
										op, op, inv, v, op, inv, u, v, op, inv, v, op, inv, u, v, ha)
									fmt.Fprintf(&sb, "    _ = %s %s %s := by rw [%s]\n", op, u, u, hConjU)
									fmt.Fprintf(&sb, "have %s : %s (%s %s %s) = %s %s %s := by\n", hInvSq, inv, op, u, u, op, u, u)
									fmt.Fprintf(&sb, "  calc %s (%s %s %s) = %s (%s %s %s) := by rw [%s]\n", inv, op, u, u, inv, op, v, v, hSqEq)
									fmt.Fprintf(&sb, "    _ = %s (%s %s) (%s %s) := %s %s %s\n", op, inv, v, inv, v, hinvMul, v, v)
									fmt.Fprintf(&sb, "    _ = %s (%s %s) (%s (%s %s) %s) := by rw [%s]\n", op, inv, v, op, inv, v, e, hrid)
									fmt.Fprintf(&sb, "    _ = %s (%s %s) (%s (%s %s) (%s (%s %s) %s)) := by rw [← %s %s]\n", op, inv, v, op, inv, v, op, inv, v, v, hlinv, v)
									fmt.Fprintf(&sb, "    _ = %s (%s %s) (%s (%s (%s %s) (%s %s)) %s) := by simp only [%s]\n", op, inv, v, op, op, inv, v, inv, v, v, ha)
									fmt.Fprintf(&sb, "    _ = %s (%s %s) (%s (%s (%s %s %s)) %s) := by rw [← %s %s %s]\n", op, inv, v, op, inv, op, v, v, v, hinvMul, v, v)
									fmt.Fprintf(&sb, "    _ = %s (%s %s) (%s (%s (%s %s %s)) %s) := by rw [← %s]\n", op, inv, v, op, inv, op, u, u, v, hSqEq)
									fmt.Fprintf(&sb, "    _ = %s %s %s := %s\n", op, u, u, hConjSq)
									fmt.Fprintf(&sb, "have %s : %s (%s %s %s) (%s %s %s) = %s := by\n  calc %s (%s %s %s) (%s %s %s) = %s (%s %s %s) (%s (%s %s %s)) := by rw [%s]\n    _ = %s := %s (%s %s %s)\n",
										hOrd4U, op, op, u, u, op, u, u, e, op, op, u, u, op, u, u, op, op, u, u, inv, op, u, u, hInvSq, e, hrinv, op, u, u)
									fmt.Fprintf(&sb, "have %s : %s (%s %s %s) (%s %s %s) = %s := by rw [← %s]; exact %s\n",
										hOrd4V, op, op, v, v, op, v, v, e, hSqEq, hOrd4U)
								}
							}
						}
					}
				}
			}

			// Step 4: Involution Group (assoc + id + ∀ x, op x x = e) ⇒ Abelian!
			if hsq, hasSq := sqH[idKey]; hasSq {
				hlid, hasLid := lidH[idKey]
				hrid, hasRid := ridH[idKey]
				if hasLid && !hasRid {
					nh := fresh("_al_rid")
					fmt.Fprintf(&sb, "have %s : ∀ %s, %s %s %s = %s := by\n", nh, vX, op, vX, e, vX)
					fmt.Fprintf(&sb, "  intro %s\n", vX)
					fmt.Fprintf(&sb, "  calc %s %s %s = %s %s (%s %s %s) := by rw [%s %s]\n", op, vX, e, op, vX, op, vX, vX, hsq, vX)
					fmt.Fprintf(&sb, "    _ = %s (%s %s %s) %s := (%s _ _ _).symm\n", op, op, vX, vX, vX, ha)
					fmt.Fprintf(&sb, "    _ = %s %s %s := by rw [%s %s]\n", op, e, vX, hsq, vX)
					fmt.Fprintf(&sb, "    _ = %s := %s %s\n", vX, hlid, vX)
					hrid = nh
					hasRid = true
					ridH[idKey] = nh
				}
				if hasRid && !hasLid {
					nh := fresh("_al_lid")
					fmt.Fprintf(&sb, "have %s : ∀ %s, %s %s %s = %s := by\n", nh, vX, op, e, vX, vX)
					fmt.Fprintf(&sb, "  intro %s\n", vX)
					fmt.Fprintf(&sb, "  calc %s %s %s = %s (%s %s %s) %s := by rw [%s %s]\n", op, e, vX, op, op, vX, vX, vX, hsq, vX)
					fmt.Fprintf(&sb, "    _ = %s %s (%s %s %s) := %s _ _ _\n", op, vX, op, vX, vX, ha)
					fmt.Fprintf(&sb, "    _ = %s %s %s := by rw [%s %s]\n", op, vX, e, hsq, vX)
					fmt.Fprintf(&sb, "    _ = %s := %s %s\n", vX, hrid, vX)
					hlid = nh
					hasLid = true
					lidH[idKey] = nh
				}
				if hasLid && hasRid {
					if _, exists := lcancelH[op]; !exists {
						nh := fresh("_al_lcancel")
						fmt.Fprintf(&sb, "have %s : ∀ %s %s %s, %s %s %s = %s %s %s → %s = %s := by\n",
							nh, vU, vV, vW, op, vU, vV, op, vU, vW, vV, vW)
						fmt.Fprintf(&sb, "  intro %s %s %s %s\n", vU, vV, vW, vH)
						fmt.Fprintf(&sb, "  calc %s = %s %s %s := (%s %s).symm\n", vV, op, e, vV, hlid, vV)
						fmt.Fprintf(&sb, "    _ = %s (%s %s %s) %s := by rw [%s %s]\n", op, op, vU, vU, vV, hsq, vU)
						fmt.Fprintf(&sb, "    _ = %s %s (%s %s %s) := %s _ _ _\n", op, vU, op, vU, vV, ha)
						fmt.Fprintf(&sb, "    _ = %s %s (%s %s %s) := by rw [%s]\n", op, vU, op, vU, vW, vH)
						fmt.Fprintf(&sb, "    _ = %s (%s %s %s) %s := (%s _ _ _).symm\n", op, op, vU, vU, vW, ha)
						fmt.Fprintf(&sb, "    _ = %s %s %s := by rw [%s %s]\n", op, e, vW, hsq, vU)
						fmt.Fprintf(&sb, "    _ = %s := %s %s\n", vW, hlid, vW)
						lcancelH[op] = nh
					}
					hlc := lcancelH[op]
					if _, hasComm := commH[op]; !hasComm {
						nh := fresh("_al_comm")
						fmt.Fprintf(&sb, "have %s : ∀ %s %s, %s %s %s = %s %s %s := by\n",
							nh, vX, vY, op, vX, vY, op, vY, vX)
						fmt.Fprintf(&sb, "  intro %s %s\n", vX, vY)
						fmt.Fprintf(&sb, "  apply %s (%s %s %s)\n", hlc, op, vX, vY)
						fmt.Fprintf(&sb, "  calc %s (%s %s %s) (%s %s %s) = %s := %s (%s %s %s)\n",
							op, op, vX, vY, op, vX, vY, e, hsq, op, vX, vY)
						fmt.Fprintf(&sb, "    _ = %s %s %s := (%s %s).symm\n", op, vX, vX, hsq, vX)
						fmt.Fprintf(&sb, "    _ = %s %s (%s %s %s) := by rw [%s %s]\n", op, vX, op, e, vX, hlid, vX)
						fmt.Fprintf(&sb, "    _ = %s %s (%s (%s %s %s) %s) := by rw [%s %s]\n", op, vX, op, op, vY, vY, vX, hsq, vY)
						fmt.Fprintf(&sb, "    _ = %s %s (%s %s (%s %s %s)) := by rw [%s %s %s %s]\n", op, vX, op, vY, op, vY, vX, ha, vY, vY, vX)
						fmt.Fprintf(&sb, "    _ = %s (%s %s %s) (%s %s %s) := (%s _ _ _).symm\n", op, op, vX, vY, op, vY, vX, ha)
						commH[op] = nh
					}
					for _, inv := range prob.UnaryOps {
						if hrinv, ok := rinvH[op+"|"+inv+"|"+e]; ok {
							nh := fresh("_al_inv_eq")
							fmt.Fprintf(&sb, "have %s : ∀ %s, %s %s = %s := by\n", nh, vX, inv, vX, vX)
							fmt.Fprintf(&sb, "  intro %s; exact %s %s (%s %s) %s (by rw [%s, %s])\n",
								vX, hlc, vX, inv, vX, vX, hrinv, hsq)
						}
					}
				}
			}
		}
	}

	// Step 5: Eckmann–Hilton (two unital ops + interchange law ⇒ e1 = e2, op1 = op2, comm, assoc).
	for _, ic := range cat.Interchanges {
		op1, op2 := ic.Op1, ic.Op2
		hint := ic.HypName
		if ic.Flipped {
			nh := fresh("_al_interchange")
			vA := fresh("_al_a")
			vB := fresh("_al_b")
			vC := fresh("_al_c")
			vD := fresh("_al_d")
			fmt.Fprintf(&sb, "have %s : ∀ %s %s %s %s, %s (%s %s %s) (%s %s %s) = %s (%s %s %s) (%s %s %s) := fun %s %s %s %s => (%s %s %s %s %s).symm\n",
				nh, vA, vB, vC, vD, op1, op2, vA, vB, op2, vC, vD, op2, op1, vA, vC, op1, vB, vD,
				vA, vB, vC, vD, ic.HypName, vA, vB, vC, vD)
			hint = nh
		}
		for _, e1 := range prob.Elems {
			hl1, okL1 := lidH[op1+"|"+e1]
			hr1, okR1 := ridH[op1+"|"+e1]
			if !okL1 || !okR1 {
				continue
			}
			for _, e2 := range prob.Elems {
				hl2, okL2 := lidH[op2+"|"+e2]
				hr2, okR2 := ridH[op2+"|"+e2]
				if !okL2 || !okR2 {
					continue
				}
				rwID := ""
				if e1 != e2 {
					hid := fresh("_al_eh_id")
					fmt.Fprintf(&sb, "have %s : %s = %s := by\n", hid, e1, e2)
					fmt.Fprintf(&sb, "  calc %s = %s %s %s := (%s %s).symm\n", e1, op1, e1, e1, hl1, e1)
					fmt.Fprintf(&sb, "    _ = %s (%s %s %s) (%s %s %s) := by rw [%s %s, %s %s]\n", op1, op2, e1, e2, op2, e2, e1, hr2, e1, hl2, e1)
					fmt.Fprintf(&sb, "    _ = %s (%s %s %s) (%s %s %s) := %s %s %s %s %s\n", op2, op1, e1, e2, op1, e2, e1, hint, e1, e2, e2, e1)
					fmt.Fprintf(&sb, "    _ = %s %s %s := by rw [%s %s, %s %s]\n", op2, e2, e2, hl1, e2, hr1, e2)
					fmt.Fprintf(&sb, "    _ = %s := %s %s\n", e2, hl2, e2)
					rwID = "← " + hid + ", "
				}
				heq := fresh("_al_eh_eq")
				fmt.Fprintf(&sb, "have %s : ∀ %s %s, %s %s %s = %s %s %s := by\n", heq, vX, vY, op1, vX, vY, op2, vX, vY)
				fmt.Fprintf(&sb, "  intro %s %s\n", vX, vY)
				fmt.Fprintf(&sb, "  calc %s %s %s = %s (%s %s %s) (%s %s %s) := by rw [%s %s, %s %s]\n", op1, vX, vY, op1, op2, vX, e2, op2, e2, vY, hr2, vX, hl2, vY)
				fmt.Fprintf(&sb, "    _ = %s (%s %s %s) (%s %s %s) := %s %s %s %s %s\n", op2, op1, vX, e2, op1, e2, vY, hint, vX, e2, e2, vY)
				fmt.Fprintf(&sb, "    _ = %s %s %s := by rw [%s%s %s, %s %s]\n", op2, vX, vY, rwID, hr1, vX, hl1, vY)

				hcomm1 := fresh("_al_eh_comm1")
				fmt.Fprintf(&sb, "have %s : ∀ %s %s, %s %s %s = %s %s %s := by\n", hcomm1, vX, vY, op1, vX, vY, op1, vY, vX)
				fmt.Fprintf(&sb, "  intro %s %s\n", vX, vY)
				fmt.Fprintf(&sb, "  calc %s %s %s = %s (%s %s %s) (%s %s %s) := by rw [%s %s, %s %s]\n", op1, vX, vY, op1, op2, e2, vX, op2, vY, e2, hl2, vX, hr2, vY)
				fmt.Fprintf(&sb, "    _ = %s (%s %s %s) (%s %s %s) := %s %s %s %s %s\n", op2, op1, e2, vY, op1, vX, e2, hint, e2, vX, vY, e2)
				fmt.Fprintf(&sb, "    _ = %s %s %s := by rw [%s%s %s, %s %s]\n", op2, vY, vX, rwID, hl1, vY, hr1, vX)
				fmt.Fprintf(&sb, "    _ = %s %s %s := (%s %s %s).symm\n", op1, vY, vX, heq, vY, vX)

				hassoc1 := fresh("_al_eh_assoc1")
				fmt.Fprintf(&sb, "have %s : ∀ %s %s %s, %s (%s %s %s) %s = %s %s (%s %s %s) := by\n",
					hassoc1, vX, vY, vZ, op1, op1, vX, vY, vZ, op1, vX, op1, vY, vZ)
				fmt.Fprintf(&sb, "  intro %s %s %s\n", vX, vY, vZ)
				fmt.Fprintf(&sb, "  calc %s (%s %s %s) %s = %s (%s %s %s) (%s %s %s) := by rw [%s %s %s, %s %s]\n",
					op1, op1, vX, vY, vZ, op1, op2, vX, vY, op2, e2, vZ, heq, vX, vY, hl2, vZ)
				fmt.Fprintf(&sb, "    _ = %s (%s %s %s) (%s %s %s) := %s %s %s %s %s\n",
					op2, op1, vX, e2, op1, vY, vZ, hint, vX, vY, e2, vZ)
				fmt.Fprintf(&sb, "    _ = %s %s (%s %s %s) := by rw [%s%s %s]\n", op2, vX, op1, vY, vZ, rwID, hr1, vX)
				fmt.Fprintf(&sb, "    _ = %s %s (%s %s %s) := (%s %s (%s %s %s)).symm\n", op1, vX, op1, vY, vZ, heq, vX, op1, vY, vZ)
			}
		}
	}

	// Step 6: Abstract Ring / Boolean-Ring / Near-Ring derivations (`add` group/cancellative monoid + `mul` distributivity).
	var ringSimpLemmas []string
	var ringAddSimpLemmas []string
	for _, mul := range prob.BinOps {
		for _, add := range prob.BinOps {
			if mul == add {
				continue
			}
			dkey := mul + "|" + add
			hld, hasLD := ldistH[dkey]
			hrd, hasRD := rdistH[dkey]
			if !hasLD && !hasRD {
				continue
			}
			hlc, hasLC := lcancelH[add]
			if !hasLC {
				continue
			}
			haddA, hasAddA := assocH[add]
			haddC, hasAddC := commH[add]
			haddLC := ""
			if hasAddA && hasAddC {
				haddLC = fresh("_al_add_lc")
				fmt.Fprintf(&sb, "have %s : ∀ %s %s %s, %s %s (%s %s %s) = %s %s (%s %s %s) := by\n",
					haddLC, vX, vY, vZ, add, vX, add, vY, vZ, add, vY, add, vX, vZ)
				fmt.Fprintf(&sb, "  intro %s %s %s; rw [← %s, %s %s %s, %s]\n", vX, vY, vZ, haddA, haddC, vX, vY, haddA)
			}

			for _, z := range prob.Elems {
				hlid, okL := lidH[add+"|"+z]
				hrid, okR := ridH[add+"|"+z]
				if !okL || !okR {
					continue
				}
				// Step 6a: Boolean ring (`x * x = x` with additive comm + assoc + zero + lcancel + ldist + rdist) ⇒ comm!
				if hidem, hasIdem := idemH[mul]; hasIdem && hasLD && hasRD && hasAddA && hasAddC && haddLC != "" {
					hChar2 := fresh("_al_char2")
					fmt.Fprintf(&sb, "have %s : ∀ %s, %s %s %s = %s := by\n", hChar2, vX, add, vX, vX, z)
					fmt.Fprintf(&sb, "  intro %s; apply %s (%s %s %s)\n", vX, hlc, add, vX, vX)
					fmt.Fprintf(&sb, "  calc %s (%s %s %s) (%s %s %s)\n", add, add, vX, vX, add, vX, vX)
					fmt.Fprintf(&sb, "      = %s (%s (%s %s %s) (%s %s %s)) (%s (%s %s %s) (%s %s %s)) := by rw [%s %s]\n",
						add, add, mul, vX, vX, mul, vX, vX, add, mul, vX, vX, mul, vX, vX, hidem, vX)
					fmt.Fprintf(&sb, "    _ = %s (%s (%s %s %s) %s) (%s (%s %s %s) %s) := by rw [← %s %s %s %s]\n",
						add, mul, add, vX, vX, vX, mul, add, vX, vX, vX, hrd, vX, vX, vX)
					fmt.Fprintf(&sb, "    _ = %s (%s %s %s) (%s %s %s) := by rw [← %s (%s %s %s) %s %s]\n",
						mul, add, vX, vX, add, vX, vX, hld, add, vX, vX, vX, vX)
					fmt.Fprintf(&sb, "    _ = %s %s %s := %s (%s %s %s)\n", add, vX, vX, hidem, add, vX, vX)
					fmt.Fprintf(&sb, "    _ = %s (%s %s %s) %s := (%s (%s %s %s)).symm\n", add, add, vX, vX, z, hrid, add, vX, vX)
					if _, hasMulComm := commH[mul]; !hasMulComm {
						hMulComm := fresh("_al_bool_comm")
						hSum := fresh("_al_bool_sum")
						fmt.Fprintf(&sb, "have %s : ∀ %s %s, %s %s %s = %s %s %s := by\n",
							hMulComm, vX, vY, mul, vX, vY, mul, vY, vX)
						fmt.Fprintf(&sb, "  intro %s %s\n", vX, vY)
						fmt.Fprintf(&sb, "  have %s : %s (%s %s %s) (%s %s %s) = %s := by\n",
							hSum, add, mul, vX, vY, mul, vY, vX, z)
						fmt.Fprintf(&sb, "    apply %s (%s %s %s)\n", hlc, add, vX, vY)
						fmt.Fprintf(&sb, "    calc %s (%s %s %s) (%s (%s %s %s) (%s %s %s))\n",
							add, add, vX, vY, add, mul, vX, vY, mul, vY, vX)
						fmt.Fprintf(&sb, "        = %s (%s (%s %s %s) (%s %s %s)) (%s (%s %s %s) (%s %s %s)) := by rw [%s %s, %s %s]\n",
							add, add, mul, vX, vX, mul, vY, vY, add, mul, vX, vY, mul, vY, vX, hidem, vX, hidem, vY)
						fmt.Fprintf(&sb, "      _ = %s (%s (%s %s %s) (%s %s %s)) (%s (%s %s %s) (%s %s %s)) := by simp only [%s, %s, %s]\n",
							add, add, mul, vX, vX, mul, vX, vY, add, mul, vY, vX, mul, vY, vY, haddA, haddLC, haddC)
						fmt.Fprintf(&sb, "      _ = %s (%s %s (%s %s %s)) (%s %s (%s %s %s)) := by rw [← %s %s %s %s, ← %s %s %s %s]\n",
							add, mul, vX, add, vX, vY, mul, vY, add, vX, vY, hld, vX, vX, vY, hld, vY, vX, vY)
						fmt.Fprintf(&sb, "      _ = %s (%s %s %s) (%s %s %s) := by rw [← %s %s %s (%s %s %s)]\n",
							mul, add, vX, vY, add, vX, vY, hrd, vX, vY, add, vX, vY)
						fmt.Fprintf(&sb, "      _ = %s %s %s := %s (%s %s %s)\n", add, vX, vY, hidem, add, vX, vY)
						fmt.Fprintf(&sb, "      _ = %s (%s %s %s) %s := (%s (%s %s %s)).symm\n", add, add, vX, vY, z, hrid, add, vX, vY)
						fmt.Fprintf(&sb, "  apply %s (%s %s %s)\n", hlc, mul, vY, vX)
						fmt.Fprintf(&sb, "  calc %s (%s %s %s) (%s %s %s) = %s (%s %s %s) (%s %s %s) := %s _ _\n",
							add, mul, vY, vX, mul, vX, vY, add, mul, vX, vY, mul, vY, vX, haddC)
						fmt.Fprintf(&sb, "    _ = %s := %s\n", z, hSum)
						fmt.Fprintf(&sb, "    _ = %s (%s %s %s) (%s %s %s) := (%s (%s %s %s)).symm\n",
							add, mul, vY, vX, mul, vY, vX, hChar2, mul, vY, vX)
						commH[mul] = hMulComm
					}
				}

				hmulRZ := mulRZH[mul+"|"+z]
				hmulLZ := mulLZH[mul+"|"+z]
				if hasLD && hmulRZ == "" {
					hmulRZ = fresh("_al_mul_rz")
					fmt.Fprintf(&sb, "have %s : ∀ %s, %s %s %s = %s := by\n", hmulRZ, vX, mul, vX, z, z)
					fmt.Fprintf(&sb, "  intro %s; apply %s (%s %s %s)\n", vX, hlc, mul, vX, z)
					fmt.Fprintf(&sb, "  calc %s (%s %s %s) (%s %s %s) = %s %s (%s %s %s) := (%s %s %s %s).symm\n",
						add, mul, vX, z, mul, vX, z, mul, vX, add, z, z, hld, vX, z, z)
					fmt.Fprintf(&sb, "    _ = %s %s %s := by rw [%s %s]\n", mul, vX, z, hlid, z)
					fmt.Fprintf(&sb, "    _ = %s (%s %s %s) %s := (%s _).symm\n", add, mul, vX, z, z, hrid)
					mulRZH[mul+"|"+z] = hmulRZ
				}
				if hasRD && hmulLZ == "" {
					hmulLZ = fresh("_al_mul_lz")
					fmt.Fprintf(&sb, "have %s : ∀ %s, %s %s %s = %s := by\n", hmulLZ, vX, mul, z, vX, z)
					fmt.Fprintf(&sb, "  intro %s; apply %s (%s %s %s)\n", vX, hlc, mul, z, vX)
					fmt.Fprintf(&sb, "  calc %s (%s %s %s) (%s %s %s) = %s (%s %s %s) %s := (%s %s %s %s).symm\n",
						add, mul, z, vX, mul, z, vX, mul, add, z, z, vX, hrd, z, z, vX)
					fmt.Fprintf(&sb, "    _ = %s %s %s := by rw [%s %s]\n", mul, z, vX, hlid, z)
					fmt.Fprintf(&sb, "    _ = %s (%s %s %s) %s := (%s _).symm\n", add, mul, z, vX, z, hrid)
					mulLZH[mul+"|"+z] = hmulLZ
				}
				for _, neg := range prob.UnaryOps {
					hlinv, okLI := linvH[add+"|"+neg+"|"+z]
					hrinv, okRI := rinvH[add+"|"+neg+"|"+z]
					if !okRI {
						continue
					}
					hmulNegR := mulNegRH[mul+"|"+neg]
					hmulNegL := mulNegLH[mul+"|"+neg]
					if hasLD && hmulRZ != "" && hmulNegR == "" {
						hmulNegR = fresh("_al_mul_neg_r")
						fmt.Fprintf(&sb, "have %s : ∀ %s %s, %s %s (%s %s) = %s (%s %s %s) := by\n",
							hmulNegR, vX, vY, mul, vX, neg, vY, neg, mul, vX, vY)
						fmt.Fprintf(&sb, "  intro %s %s; apply %s (%s %s %s)\n", vX, vY, hlc, mul, vX, vY)
						fmt.Fprintf(&sb, "  calc %s (%s %s %s) (%s %s (%s %s)) = %s %s (%s %s (%s %s)) := (%s %s %s (%s %s)).symm\n",
							add, mul, vX, vY, mul, vX, neg, vY, mul, vX, add, vY, neg, vY, hld, vX, vY, neg, vY)
						fmt.Fprintf(&sb, "    _ = %s %s %s := by rw [%s %s]\n", mul, vX, z, hrinv, vY)
						fmt.Fprintf(&sb, "    _ = %s := %s %s\n", z, hmulRZ, vX)
						fmt.Fprintf(&sb, "    _ = %s (%s %s %s) (%s (%s %s %s)) := (%s _).symm\n",
							add, mul, vX, vY, neg, mul, vX, vY, hrinv)
						mulNegRH[mul+"|"+neg] = hmulNegR
					}
					if hasRD && hmulLZ != "" && hmulNegL == "" {
						hmulNegL = fresh("_al_mul_neg_l")
						fmt.Fprintf(&sb, "have %s : ∀ %s %s, %s (%s %s) %s = %s (%s %s %s) := by\n",
							hmulNegL, vX, vY, mul, neg, vX, vY, neg, mul, vX, vY)
						fmt.Fprintf(&sb, "  intro %s %s; apply %s (%s %s %s)\n", vX, vY, hlc, mul, vX, vY)
						fmt.Fprintf(&sb, "  calc %s (%s %s %s) (%s (%s %s) %s) = %s (%s %s (%s %s)) %s := (%s %s (%s %s) %s).symm\n",
							add, mul, vX, vY, mul, neg, vX, vY, mul, add, vX, neg, vX, vY, hrd, vX, neg, vX, vY)
						fmt.Fprintf(&sb, "    _ = %s %s %s := by rw [%s %s]\n", mul, z, vY, hrinv, vX)
						fmt.Fprintf(&sb, "    _ = %s := %s %s\n", z, hmulLZ, vY)
						fmt.Fprintf(&sb, "    _ = %s (%s %s %s) (%s (%s %s %s)) := (%s _).symm\n",
							add, mul, vX, vY, neg, mul, vX, vY, hrinv)
						mulNegLH[mul+"|"+neg] = hmulNegL
					}
					if hmulNegL != "" && hmulNegR != "" {
						if hnn, okNN := invInvH[neg]; okNN {
							nh := fresh("_al_mul_neg_neg")
							fmt.Fprintf(&sb, "have %s : ∀ %s %s, %s (%s %s) (%s %s) = %s %s %s := by\n",
								nh, vX, vY, mul, neg, vX, neg, vY, mul, vX, vY)
							fmt.Fprintf(&sb, "  intro %s %s; rw [%s, %s, %s]\n", vX, vY, hmulNegL, hmulNegR, hnn)
						}
					}
					// Step 6b: Collect full ring expansion + abelian cancellation simp lemmas.
					if hasLD && hasRD && hasAddA && hasAddC && haddLC != "" && okLI && hmulRZ != "" && hmulLZ != "" && hmulNegL != "" && hmulNegR != "" {
						hAddNegLC := fresh("_al_add_neg_lc")
						hNegAddLC := fresh("_al_neg_add_lc")
						hNegZero := fresh("_al_neg_z")
						hNegAdd := fresh("_al_neg_add")
						fmt.Fprintf(&sb, "have %s : ∀ %s %s, %s %s (%s (%s %s) %s) = %s := by intro %s %s; rw [← %s, %s %s, %s]\n",
							hAddNegLC, vX, vY, add, vX, add, neg, vX, vY, vY, vX, vY, haddA, hrinv, vX, hlid)
						fmt.Fprintf(&sb, "have %s : ∀ %s %s, %s (%s %s) (%s %s %s) = %s := by intro %s %s; rw [← %s, %s %s, %s]\n",
							hNegAddLC, vX, vY, add, neg, vX, add, vX, vY, vY, vX, vY, haddA, hlinv, vX, hlid)
						fmt.Fprintf(&sb, "have %s : %s %s = %s := by apply %s %s; rw [%s %s, %s %s]\n",
							hNegZero, neg, z, z, hlc, z, hrinv, z, hlid, z)
						fmt.Fprintf(&sb, "have %s : ∀ %s %s, %s (%s %s %s) = %s (%s %s) (%s %s) := by\n",
							hNegAdd, vX, vY, neg, add, vX, vY, add, neg, vX, neg, vY)
						fmt.Fprintf(&sb, "  intro %s %s; apply %s (%s %s %s)\n", vX, vY, hlc, add, vX, vY)
						fmt.Fprintf(&sb, "  rw [%s (%s %s %s)]\n", hrinv, add, vX, vY)
						fmt.Fprintf(&sb, "  calc %s = %s %s %s := (%s %s).symm\n", z, add, z, z, hlid, z)
						fmt.Fprintf(&sb, "    _ = %s (%s %s (%s %s)) (%s %s (%s %s)) := by rw [%s %s, %s %s]\n",
							add, add, vX, neg, vX, add, vY, neg, vY, hrinv, vX, hrinv, vY)
						fmt.Fprintf(&sb, "    _ = %s (%s %s %s) (%s (%s %s) (%s %s)) := by simp only [%s, %s]\n",
							add, add, vX, vY, add, neg, vX, neg, vY, haddA, haddLC)
						ringSimpLemmas = append(ringSimpLemmas, hld, hrd, hmulNegR, hmulNegL, hmulLZ, hmulRZ, hNegZero, hNegAdd)
						if hnn, okNN := invInvH[neg]; okNN {
							ringSimpLemmas = append(ringSimpLemmas, hnn)
						}
						if hma, hasMA := assocH[mul]; hasMA {
							ringSimpLemmas = append(ringSimpLemmas, hma)
						}
						for _, one := range prob.Elems {
							if hl1, ok1 := lidH[mul+"|"+one]; ok1 {
								ringSimpLemmas = append(ringSimpLemmas, hl1)
							}
							if hr1, ok1 := ridH[mul+"|"+one]; ok1 {
								ringSimpLemmas = append(ringSimpLemmas, hr1)
							}
						}
						for _, pr := range prob.Premises {
							if !pr.IsQuant && !pr.IsImpl {
								ringSimpLemmas = append(ringSimpLemmas, pr.Name)
							}
						}
						// Exclude haddC from rw loop (would cycle); grind handles remaining AC reordering silently.
						ringAddSimpLemmas = append(ringAddSimpLemmas, haddA, hlid, hrid, hlinv, hrinv, hAddNegLC, hNegAddLC)
					}
				}
			}
		}
	}

	if len(ringSimpLemmas) > 0 && len(ringAddSimpLemmas) > 0 {
		dedup := func(xs []string) []string {
			seen := make(map[string]bool, len(xs))
			var out []string
			for _, x := range xs {
				if !seen[x] {
					seen[x] = true
					out = append(out, x)
				}
			}
			return out
		}
		buildRwAlts := func(xs []string) string {
			alts := make([]string, len(xs))
			for i, x := range xs {
				alts[i] = "rw [" + x + "]"
			}
			return strings.Join(alts, " | ")
		}
		expAlts := buildRwAlts(dedup(ringSimpLemmas))
		addAlts := buildRwAlts(dedup(ringAddSimpLemmas))
		fmt.Fprintf(&sb, "first | grind | (repeat (first | %s); repeat (first | %s); first | rfl | grind)", expAlts, addAlts)
		return sb.String(), true
	}

	// Free-group confluent KB normalizer fallback (handles conjunctions & local involutions
	// where grind hits its default E-matching instance threshold).
	var grpRw []string
	for _, op := range prob.BinOps {
		ha, hasA := assocH[op]
		if !hasA {
			continue
		}
		for _, e := range prob.Elems {
			hlid, hasL := lidH[op+"|"+e]
			hrid, hasR := ridH[op+"|"+e]
			if !hasL || !hasR {
				continue
			}
			for _, inv := range prob.UnaryOps {
				hlinv, hasLI := linvH[op+"|"+inv+"|"+e]
				hrinv, hasRI := rinvH[op+"|"+inv+"|"+e]
				hlc, hasLC := lcancelH[op]
				if !hasLI || !hasRI || !hasLC {
					continue
				}
				hLCI := fresh("_al_lci")
				hRCI := fresh("_al_rci")
				fmt.Fprintf(&sb, "have %s : ∀ %s %s, %s (%s %s) (%s %s %s) = %s := by intro %s %s; rw [← %s, %s %s, %s]\n",
					hLCI, vX, vY, op, inv, vX, op, vX, vY, vY, vX, vY, ha, hlinv, vX, hlid)
				fmt.Fprintf(&sb, "have %s : ∀ %s %s, %s %s (%s (%s %s) %s) = %s := by intro %s %s; rw [← %s, %s %s, %s]\n",
					hRCI, vX, vY, op, vX, op, inv, vX, vY, vY, vX, vY, ha, hrinv, vX, hlid)
				// For any local involution hypothesis `op g g = e`, derive `inv g = g` and `op g (op g y) = y`.
				for _, pr := range prob.Premises {
					if pr.IsQuant || pr.IsImpl {
						continue
					}
					bop, a1, a2, okB := alIsBinCall(pr.LHS)
					if okB && bop == op && a1.Kind == alEVar && a2.Kind == alEVar && a1.Name == a2.Name &&
						pr.RHS.Kind == alEVar && pr.RHS.Name == e {
						g := a1.Name
						hInvG := fresh("_al_inv_self")
						hGGY := fresh("_al_ggy")
						fmt.Fprintf(&sb, "have %s : %s %s = %s := (%s %s %s (%s %s) (by rw [%s, %s])).symm\n",
							hInvG, inv, g, g, hlc, g, g, inv, g, pr.Name, hrinv)
						fmt.Fprintf(&sb, "have %s : ∀ %s, %s %s (%s %s %s) = %s := by intro %s; rw [← %s, %s, %s]\n",
							hGGY, vY, op, g, op, g, vY, vY, vY, ha, pr.Name, hlid)
						grpRw = append(grpRw, hInvG, hGGY, pr.Name)
					}
				}
				grpRw = append(grpRw, ha, hLCI, hRCI, hlinv, hrinv, hlid, hrid)
				if hnn, okNN := invInvH[inv]; okNN {
					grpRw = append(grpRw, hnn)
				}
				if him, okIM := invMulH[op+"|"+inv]; okIM {
					grpRw = append(grpRw, him)
				}
			}
		}
	}
	if len(grpRw) > 0 {
		alts := make([]string, len(grpRw))
		for i, r := range grpRw {
			alts[i] = "rw [" + r + "]"
		}
		rwLoop := strings.Join(alts, " | ")
		fmt.Fprintf(&sb, "first | grind | (repeat (first | %s); first | rfl | (repeat constructor <;> rfl) | grind)", rwLoop)
		return sb.String(), true
	}

	sb.WriteString("grind")
	return sb.String(), true
}

func alMatchABARelation(lhs, rhs *alExpr, op string) (string, string, bool) {
	if rhs == nil || rhs.Kind != alEVar {
		return "", "", false
	}
	var w []string
	if !alFlattenSameOp(lhs, op, &w) {
		return "", "", false
	}
	if len(w) == 3 && w[0] == w[2] && w[0] != w[1] && rhs.Name == w[1] {
		return w[0], w[1], true
	}
	return "", "", false
}

// alSynthGroupHom proves universal homomorphism properties between two groups
// `(G, mulG, eG, invG)` and `(H, mulH, eH, invH)` with `φ : G → H` satisfying
// `∀ x y : G, φ (mulG x y) = mulH (φ x) (φ y)` (e.g. `φ eG = eH`, `φ (invG x) = invH (φ x)`).
func alSynthGroupHom(tel *alTelescope) (string, bool) {
	var carriers []string
	for _, b := range tel.Binders {
		if b.Type != nil && b.Type.Kind == alTType {
			carriers = append(carriers, b.Name)
		}
		if b.Type != nil && b.Type.Kind == alTList {
			return "", false
		}
	}
	if len(carriers) != 2 {
		return "", false
	}
	cG, cH := carriers[0], carriers[1]

	type grpSig struct {
		carrier string
		op      string
		id      string
		inv     string
		roles   map[string]alAlgRole
	}
	g := grpSig{carrier: cG, roles: make(map[string]alAlgRole)}
	h := grpSig{carrier: cH, roles: make(map[string]alAlgRole)}
	homName := ""

	for _, b := range tel.Binders {
		if b.Type != nil && b.Type.Kind == alTType {
			continue
		}
		if b.Type != nil && b.Type.Kind == alTFun && b.Type.From != nil && b.Type.To != nil &&
			b.Type.From.Kind == alTPrim && b.Type.To.Kind == alTPrim {
			if b.Type.From.Name == cG && b.Type.To.Name == cH {
				if homName != "" {
					return "", false
				}
				homName = b.Name
				continue
			}
			if b.Type.From.Name == cH && b.Type.To.Name == cG {
				if homName != "" {
					return "", false
				}
				cG, cH = cH, cG
				g, h = h, g
				homName = b.Name
				continue
			}
		}
		if r, ok := alClassifyCarrierType(b.Type, cG); ok {
			g.roles[b.Name] = r
			switch r {
			case alAlgBinary:
				if g.op != "" {
					return "", false
				}
				g.op = b.Name
			case alAlgUnary:
				if g.inv != "" {
					return "", false
				}
				g.inv = b.Name
			case alAlgElem:
				if g.id != "" {
					return "", false
				}
				g.id = b.Name
			}
			continue
		}
		if r, ok := alClassifyCarrierType(b.Type, cH); ok {
			h.roles[b.Name] = r
			switch r {
			case alAlgBinary:
				if h.op != "" {
					return "", false
				}
				h.op = b.Name
			case alAlgUnary:
				if h.inv != "" {
					return "", false
				}
				h.inv = b.Name
			case alAlgElem:
				if h.id != "" {
					return "", false
				}
				h.id = b.Name
			}
			continue
		}
		return "", false
	}
	if homName == "" || g.op == "" || g.id == "" || h.op == "" || h.id == "" {
		return "", false
	}

	used := make(map[string]bool, len(tel.UsedNames)+32)
	for k, v := range tel.UsedNames {
		used[k] = v
	}
	fresh := func(base string) string { return alFreshName(used, base) }

	var introSeq []string
	type flatHomPrem struct {
		name      string
		derivTerm string
		quant     []string
		lhs, rhs  *alExpr
		isG, isH  bool
		isHom     bool
	}
	var allPrems []flatHomPrem
	var rawPrems []struct {
		introName string
		topConjs  []string
		flat      []flatHomPrem
	}

	isHomEq := func(lhs, rhs *alExpr, qset map[string]bool) bool {
		hf, arg, okH := alIsUnaryCall(lhs)
		if !okH || hf != homName {
			return false
		}
		opG, x1, y1, okG := alIsBinCall(arg)
		opH, rx, ry, okR := alIsBinCall(rhs)
		if !okG || !okR || opG != g.op || opH != h.op {
			return false
		}
		if x1.Kind != alEVar || y1.Kind != alEVar || x1.Name == y1.Name || !qset[x1.Name] || !qset[y1.Name] {
			return false
		}
		hf1, a1, ok1 := alIsUnaryCall(rx)
		hf2, a2, ok2 := alIsUnaryCall(ry)
		return ok1 && ok2 && hf1 == homName && hf2 == homName &&
			a1.Kind == alEVar && a2.Kind == alEVar && a1.Name == x1.Name && a2.Name == y1.Name
	}

	for _, item := range tel.Items {
		if !item.IsPremise {
			introSeq = append(introSeq, item.Binder.Name)
			continue
		}
		hName := fresh("_al_h")
		introSeq = append(introSeq, hName)
		conjs := alSplitConj(item.Premise)
		var topConjs []string
		var flat []flatHomPrem
		for ci, c := range conjs {
			baseName := hName
			if len(conjs) > 1 {
				baseName = fresh(fmt.Sprintf("%s_%d", hName, ci))
				topConjs = append(topConjs, baseName)
			}
			cur := c
			var qvars []string
			bound := make(map[string]bool)
			for cur != nil && cur.Kind == alEForall {
				for _, b := range cur.Binders {
					qvars = append(qvars, b.Name)
					bound[b.Name] = true
				}
				cur = cur.Body
			}
			inner := alSplitConjWithProj(cur, "")
			for ii, ic := range inner {
				pName := baseName
				deriv := ""
				if len(inner) > 1 {
					pName = fresh(fmt.Sprintf("%s_%d", baseName, ii))
					if len(qvars) > 0 {
						qv := strings.Join(qvars, " ")
						deriv = fmt.Sprintf("fun %s => (%s %s)%s", qv, baseName, qv, ic.proj)
					} else {
						deriv = baseName + ic.proj
					}
				}
				if ic.expr == nil || ic.expr.Kind != alEBin || ic.expr.Op != "=" {
					return "", false
				}
				qset := make(map[string]bool, len(qvars))
				for _, q := range qvars {
					qset[q] = true
				}
				fp := flatHomPrem{name: pName, derivTerm: deriv, quant: qvars, lhs: ic.expr.Left, rhs: ic.expr.Right}
				switch {
				case len(qvars) == 2 && (isHomEq(ic.expr.Left, ic.expr.Right, qset) || isHomEq(ic.expr.Right, ic.expr.Left, qset)):
					fp.isHom = true
				case alParseAlgTerm(ic.expr.Left, g.roles, bound) && alParseAlgTerm(ic.expr.Right, g.roles, bound):
					fp.isG = true
				case alParseAlgTerm(ic.expr.Left, h.roles, bound) && alParseAlgTerm(ic.expr.Right, h.roles, bound):
					fp.isH = true
				default:
					return "", false
				}
				flat = append(flat, fp)
				allPrems = append(allPrems, fp)
			}
		}
		rawPrems = append(rawPrems, struct {
			introName string
			topConjs  []string
			flat      []flatHomPrem
		}{introName: hName, topConjs: topConjs, flat: flat})
	}

	buildCat := func(sig grpSig, isG bool) *alAlgCatalog {
		p := &alAlgProblem{Carrier: sig.carrier, Roles: sig.roles}
		for _, fp := range allPrems {
			if (isG && fp.isG) || (!isG && fp.isH) {
				p.Premises = append(p.Premises, alAlgPremise{
					Name:    fp.name,
					Quant:   fp.quant,
					LHS:     fp.lhs,
					RHS:     fp.rhs,
					IsQuant: len(fp.quant) > 0,
				})
			}
		}
		return alCatalogAxioms(p)
	}
	catG := buildCat(g, true)
	catH := buildCat(h, false)

	homHyp := ""
	homFlipped := false
	for _, fp := range allPrems {
		if fp.isHom {
			qset := map[string]bool{fp.quant[0]: true, fp.quant[1]: true}
			homHyp = fp.name
			homFlipped = !isHomEq(fp.lhs, fp.rhs, qset)
			break
		}
	}
	if homHyp == "" {
		return "", false
	}

	// Verify that both G and H have at least assoc + identity + (inverse for inv conclusion).
	findID := func(cat *alAlgCatalog, op, id string) (lid, rid alIdAx, hasL, hasR bool) {
		for _, x := range cat.LeftIDs {
			if x.Op == op && x.Elem == id {
				lid, hasL = x, true
			}
		}
		for _, x := range cat.RightIDs {
			if x.Op == op && x.Elem == id {
				rid, hasR = x, true
			}
		}
		return
	}
	_, hasAssocG := catG.Assoc[g.op]
	_, hasAssocH := catH.Assoc[h.op]
	lidG, ridG, hasLidG, hasRidG := findID(catG, g.op, g.id)
	lidH, ridH, hasLidH, hasRidH := findID(catH, h.op, h.id)
	if !hasAssocG || !hasAssocH || (!hasLidG && !hasRidG) || (!hasLidH && !hasRidH) {
		return "", false
	}
	findInv := func(cat *alAlgCatalog, op, inv, id string) (linv, rinv alInvAx, hasL, hasR bool) {
		if inv == "" {
			return
		}
		for _, x := range cat.LeftInvs {
			if x.Op == op && x.Inv == inv && x.Elem == id {
				linv, hasL = x, true
			}
		}
		for _, x := range cat.RightInvs {
			if x.Op == op && x.Inv == inv && x.Elem == id {
				rinv, hasR = x, true
			}
		}
		return
	}
	linvG, rinvG, hasLinvG, hasRinvG := findInv(catG, g.op, g.inv, g.id)
	linvH, rinvH, hasLinvH, hasRinvH := findInv(catH, h.op, h.inv, h.id)
	if (!hasLinvH && !hasRinvH) || (!hasLinvG && !hasRinvG) {
		return "", false
	}

	// Only accept goal conjuncts that are `φ eG = eH` (or flipped) or `∀ x : G, φ (invG x) = invH (φ x)` (or flipped).
	goals := alSplitConj(tel.Conclusion)
	var goalKinds []string
	for _, goal := range goals {
		cur := goal
		var qv string
		if cur.Kind == alEForall && len(cur.Binders) == 1 && cur.Body != nil {
			qv = cur.Binders[0].Name
			cur = cur.Body
		}
		if cur == nil || cur.Kind != alEBin || cur.Op != "=" {
			return "", false
		}
		if qv == "" {
			hf, arg, ok := alIsUnaryCall(cur.Left)
			if ok && hf == homName && arg.Kind == alEVar && arg.Name == g.id && cur.Right.Kind == alEVar && cur.Right.Name == h.id {
				goalKinds = append(goalKinds, "id")
				continue
			}
			hf, arg, ok = alIsUnaryCall(cur.Right)
			if ok && hf == homName && arg.Kind == alEVar && arg.Name == g.id && cur.Left.Kind == alEVar && cur.Left.Name == h.id {
				goalKinds = append(goalKinds, "id_symm")
				continue
			}
			return "", false
		}
		matchInvGoal := func(l, r *alExpr) bool {
			hf, arg, ok := alIsUnaryCall(l)
			if !ok || hf != homName {
				return false
			}
			ig, ax, okIG := alIsUnaryCall(arg)
			if !okIG || ig != g.inv || ax.Kind != alEVar || ax.Name != qv {
				return false
			}
			ih, ah, okIH := alIsUnaryCall(r)
			if !okIH || ih != h.inv {
				return false
			}
			hf2, ax2, ok2 := alIsUnaryCall(ah)
			return ok2 && hf2 == homName && ax2.Kind == alEVar && ax2.Name == qv
		}
		if matchInvGoal(cur.Left, cur.Right) {
			goalKinds = append(goalKinds, "inv")
			continue
		}
		if matchInvGoal(cur.Right, cur.Left) {
			goalKinds = append(goalKinds, "inv_symm")
			continue
		}
		return "", false
	}

	var sb strings.Builder
	fmt.Fprintf(&sb, "intro %s\n", strings.Join(introSeq, " "))
	for _, rp := range rawPrems {
		if len(rp.topConjs) > 1 {
			fmt.Fprintf(&sb, "rcases %s with ⟨%s⟩\n", rp.introName, strings.Join(rp.topConjs, ", "))
		}
		for _, fp := range rp.flat {
			if fp.derivTerm != "" {
				fmt.Fprintf(&sb, "have %s := %s\n", fp.name, fp.derivTerm)
			}
		}
	}

	vX := fresh("_al_x")
	vU := fresh("_al_u")
	vV := fresh("_al_v")
	vW := fresh("_al_w")
	vE := fresh("_al_eq")

	emitNormAssoc := func(ax alAxMatch, op string) string {
		if !ax.Flipped {
			return ax.HypName
		}
		nh := fresh("_al_assoc")
		fmt.Fprintf(&sb, "have %s : ∀ %s %s %s, %s (%s %s %s) %s = %s %s (%s %s %s) := fun %s %s %s => (%s %s %s %s).symm\n",
			nh, vU, vV, vW, op, op, vU, vV, vW, op, vU, op, vV, vW, vU, vV, vW, ax.HypName, vU, vV, vW)
		return nh
	}
	haH := emitNormAssoc(catH.Assoc[h.op], h.op)
	hHom := homHyp
	if homFlipped {
		nh := fresh("_al_hom")
		fmt.Fprintf(&sb, "have %s : ∀ %s %s, %s (%s %s %s) = %s (%s %s) (%s %s) := fun %s %s => (%s %s %s).symm\n",
			nh, vU, vV, homName, g.op, vU, vV, h.op, homName, vU, homName, vV, vU, vV, homHyp, vU, vV)
		hHom = nh
	}

	normID := func(ax alIdAx, op, e string, isLeft bool) string {
		if !ax.Flipped {
			return ax.HypName
		}
		nh := fresh("_al_id")
		if isLeft {
			fmt.Fprintf(&sb, "have %s : ∀ %s, %s %s %s = %s := fun %s => (%s %s).symm\n", nh, vX, op, e, vX, vX, vX, ax.HypName, vX)
		} else {
			fmt.Fprintf(&sb, "have %s : ∀ %s, %s %s %s = %s := fun %s => (%s %s).symm\n", nh, vX, op, vX, e, vX, vX, ax.HypName, vX)
		}
		return nh
	}
	normInv := func(ax alInvAx, op, inv, e string, isLeft bool) string {
		if !ax.Flipped {
			return ax.HypName
		}
		nh := fresh("_al_inv")
		if isLeft {
			fmt.Fprintf(&sb, "have %s : ∀ %s, %s (%s %s) %s = %s := fun %s => (%s %s).symm\n", nh, vX, op, inv, vX, vX, e, vX, ax.HypName, vX)
		} else {
			fmt.Fprintf(&sb, "have %s : ∀ %s, %s %s (%s %s) = %s := fun %s => (%s %s).symm\n", nh, vX, op, vX, inv, vX, e, vX, ax.HypName, vX)
		}
		return nh
	}

	var idGProof string
	if hasLidG {
		idGProof = normID(lidG, g.op, g.id, true)
	} else {
		idGProof = normID(ridG, g.op, g.id, false)
	}
	var hlidH, hridH, hlinvH, hrinvH string
	if hasLidH {
		hlidH = normID(lidH, h.op, h.id, true)
	}
	if hasRidH {
		hridH = normID(ridH, h.op, h.id, false)
	}
	if hasLinvH {
		hlinvH = normInv(linvH, h.op, h.inv, h.id, true)
	}
	if hasRinvH {
		hrinvH = normInv(rinvH, h.op, h.inv, h.id, false)
	}
	// Derive missing one-sided group axioms on H.
	if hlinvH != "" && hlidH != "" && hrinvH == "" {
		hrinvH = fresh("_al_rinvH")
		hT := fresh("_al_t")
		fmt.Fprintf(&sb, "have %s : ∀ %s, %s %s (%s %s) = %s := by\n", hrinvH, vX, h.op, vX, h.inv, vX, h.id)
		fmt.Fprintf(&sb, "  intro %s; have %s := %s (%s %s)\n", vX, hT, hlinvH, h.inv, vX)
		fmt.Fprintf(&sb, "  calc %s %s (%s %s) = %s %s (%s %s (%s %s)) := (%s _).symm\n", h.op, vX, h.inv, vX, h.op, h.id, h.op, vX, h.inv, vX, hlidH)
		fmt.Fprintf(&sb, "    _ = %s (%s (%s (%s %s)) (%s %s)) (%s %s (%s %s)) := by rw [%s]\n", h.op, h.op, h.inv, h.inv, vX, h.inv, vX, h.op, vX, h.inv, vX, hT)
		fmt.Fprintf(&sb, "    _ = %s (%s (%s %s)) (%s (%s %s) (%s %s (%s %s))) := %s _ _ _\n", h.op, h.inv, h.inv, vX, h.op, h.inv, vX, h.op, vX, h.inv, vX, haH)
		fmt.Fprintf(&sb, "    _ = %s (%s (%s %s)) (%s (%s (%s %s) %s) (%s %s)) := by rw [← %s (%s %s) %s (%s %s)]\n", h.op, h.inv, h.inv, vX, h.op, h.op, h.inv, vX, vX, h.inv, vX, haH, h.inv, vX, vX, h.inv, vX)
		fmt.Fprintf(&sb, "    _ = %s (%s (%s %s)) (%s %s (%s %s)) := by rw [%s %s]\n", h.op, h.inv, h.inv, vX, h.op, h.id, h.inv, vX, hlinvH, vX)
		fmt.Fprintf(&sb, "    _ = %s (%s (%s %s)) (%s %s) := by rw [%s (%s %s)]\n", h.op, h.inv, h.inv, vX, h.inv, vX, hlidH, h.inv, vX)
		fmt.Fprintf(&sb, "    _ = %s := %s\n", h.id, hT)
	}
	if hrinvH != "" && hridH != "" && hlinvH == "" {
		hlinvH = fresh("_al_linvH")
		hT := fresh("_al_t")
		fmt.Fprintf(&sb, "have %s : ∀ %s, %s (%s %s) %s = %s := by\n", hlinvH, vX, h.op, h.inv, vX, vX, h.id)
		fmt.Fprintf(&sb, "  intro %s; have %s := %s (%s %s)\n", vX, hT, hrinvH, h.inv, vX)
		fmt.Fprintf(&sb, "  calc %s (%s %s) %s = %s (%s (%s %s) %s) %s := (%s _).symm\n", h.op, h.inv, vX, vX, h.op, h.op, h.inv, vX, vX, h.id, hridH)
		fmt.Fprintf(&sb, "    _ = %s (%s (%s %s) %s) (%s (%s %s) (%s (%s %s))) := by rw [%s]\n", h.op, h.op, h.inv, vX, vX, h.op, h.inv, vX, h.inv, h.inv, vX, hT)
		fmt.Fprintf(&sb, "    _ = %s (%s (%s (%s %s) %s) (%s %s)) (%s (%s %s)) := (%s _ _ _).symm\n", h.op, h.op, h.op, h.inv, vX, vX, h.inv, vX, h.inv, h.inv, vX, haH)
		fmt.Fprintf(&sb, "    _ = %s (%s (%s %s) (%s %s (%s %s))) (%s (%s %s)) := by rw [%s (%s %s) %s (%s %s)]\n", h.op, h.op, h.inv, vX, h.op, vX, h.inv, vX, h.inv, h.inv, vX, haH, h.inv, vX, vX, h.inv, vX)
		fmt.Fprintf(&sb, "    _ = %s (%s (%s %s) %s) (%s (%s %s)) := by rw [%s %s]\n", h.op, h.op, h.inv, vX, h.id, h.inv, h.inv, vX, hrinvH, vX)
		fmt.Fprintf(&sb, "    _ = %s (%s %s) (%s (%s %s)) := by rw [%s (%s %s)]\n", h.op, h.inv, vX, h.inv, h.inv, vX, hridH, h.inv, vX)
		fmt.Fprintf(&sb, "    _ = %s := %s\n", h.id, hT)
	}
	if hlidH != "" && hlinvH != "" && hrinvH != "" && hridH == "" {
		hridH = fresh("_al_ridH")
		fmt.Fprintf(&sb, "have %s : ∀ %s, %s %s %s = %s := by\n", hridH, vX, h.op, vX, h.id, vX)
		fmt.Fprintf(&sb, "  intro %s\n", vX)
		fmt.Fprintf(&sb, "  calc %s %s %s = %s %s (%s (%s %s) %s) := by rw [← %s %s]\n", h.op, vX, h.id, h.op, vX, h.op, h.inv, vX, vX, hlinvH, vX)
		fmt.Fprintf(&sb, "    _ = %s (%s %s (%s %s)) %s := (%s _ _ _).symm\n", h.op, h.op, vX, h.inv, vX, vX, haH)
		fmt.Fprintf(&sb, "    _ = %s %s %s := by rw [%s %s]\n", h.op, h.id, vX, hrinvH, vX)
		fmt.Fprintf(&sb, "    _ = %s := %s %s\n", vX, hlidH, vX)
	}
	if hridH != "" && hrinvH != "" && hlinvH != "" && hlidH == "" {
		hlidH = fresh("_al_lidH")
		fmt.Fprintf(&sb, "have %s : ∀ %s, %s %s %s = %s := by\n", hlidH, vX, h.op, h.id, vX, vX)
		fmt.Fprintf(&sb, "  intro %s\n", vX)
		fmt.Fprintf(&sb, "  calc %s %s %s = %s (%s %s (%s %s)) %s := by rw [← %s %s]\n", h.op, h.id, vX, h.op, h.op, vX, h.inv, vX, vX, hrinvH, vX)
		fmt.Fprintf(&sb, "    _ = %s %s (%s (%s %s) %s) := %s _ _ _\n", h.op, vX, h.op, h.inv, vX, vX, haH)
		fmt.Fprintf(&sb, "    _ = %s %s %s := by rw [%s %s]\n", h.op, vX, h.id, hlinvH, vX)
		fmt.Fprintf(&sb, "    _ = %s := %s %s\n", vX, hridH, vX)
	}
	if hlidH == "" || hridH == "" || hlinvH == "" || hrinvH == "" {
		return "", false
	}

	hlcH := fresh("_al_lcH")
	fmt.Fprintf(&sb, "have %s : ∀ %s %s %s, %s %s %s = %s %s %s → %s = %s := by\n",
		hlcH, vU, vV, vW, h.op, vU, vV, h.op, vU, vW, vV, vW)
	fmt.Fprintf(&sb, "  intro %s %s %s %s\n", vU, vV, vW, vE)
	fmt.Fprintf(&sb, "  calc %s = %s %s %s := (%s %s).symm\n", vV, h.op, h.id, vV, hlidH, vV)
	fmt.Fprintf(&sb, "    _ = %s (%s (%s %s) %s) %s := by rw [%s %s]\n", h.op, h.op, h.inv, vU, vU, vV, hlinvH, vU)
	fmt.Fprintf(&sb, "    _ = %s (%s %s) (%s %s %s) := %s _ _ _\n", h.op, h.inv, vU, h.op, vU, vV, haH)
	fmt.Fprintf(&sb, "    _ = %s (%s %s) (%s %s %s) := by rw [%s]\n", h.op, h.inv, vU, h.op, vU, vW, vE)
	fmt.Fprintf(&sb, "    _ = %s (%s (%s %s) %s) %s := (%s _ _ _).symm\n", h.op, h.op, h.inv, vU, vU, vW, haH)
	fmt.Fprintf(&sb, "    _ = %s %s %s := by rw [%s %s]\n", h.op, h.id, vW, hlinvH, vU)
	fmt.Fprintf(&sb, "    _ = %s := %s %s\n", vW, hlidH, vW)

	hHomID := fresh("_al_hom_id")
	fmt.Fprintf(&sb, "have %s : %s %s = %s := by\n", hHomID, homName, g.id, h.id)
	fmt.Fprintf(&sb, "  apply %s (%s %s)\n", hlcH, homName, g.id)
	fmt.Fprintf(&sb, "  calc %s (%s %s) (%s %s) = %s (%s %s %s) := (%s %s %s).symm\n", h.op, homName, g.id, homName, g.id, homName, g.op, g.id, g.id, hHom, g.id, g.id)
	fmt.Fprintf(&sb, "    _ = %s %s := by rw [%s %s]\n", homName, g.id, idGProof, g.id)
	fmt.Fprintf(&sb, "    _ = %s (%s %s) %s := (%s _).symm\n", h.op, homName, g.id, h.id, hridH)

	hHomInv := fresh("_al_hom_inv")
	var invSideG string
	if hasRinvG {
		invSideG = normInv(rinvG, g.op, g.inv, g.id, false)
		fmt.Fprintf(&sb, "have %s : ∀ %s, %s (%s %s) = %s (%s %s) := by\n", hHomInv, vX, homName, g.inv, vX, h.inv, homName, vX)
		fmt.Fprintf(&sb, "  intro %s; apply %s (%s %s)\n", vX, hlcH, homName, vX)
		fmt.Fprintf(&sb, "  calc %s (%s %s) (%s (%s %s)) = %s (%s %s (%s %s)) := (%s %s (%s %s)).symm\n",
			h.op, homName, vX, homName, g.inv, vX, homName, g.op, vX, g.inv, vX, hHom, vX, g.inv, vX)
		fmt.Fprintf(&sb, "    _ = %s %s := by rw [%s %s]\n", homName, g.id, invSideG, vX)
		fmt.Fprintf(&sb, "    _ = %s := %s\n", h.id, hHomID)
		fmt.Fprintf(&sb, "    _ = %s (%s %s) (%s (%s %s)) := (%s _).symm\n", h.op, homName, vX, h.inv, homName, vX, hrinvH)
	} else {
		invSideG = normInv(linvG, g.op, g.inv, g.id, true)
		fmt.Fprintf(&sb, "have %s : ∀ %s, %s (%s %s) = %s (%s %s) := by\n", hHomInv, vX, homName, g.inv, vX, h.inv, homName, vX)
		fmt.Fprintf(&sb, "  intro %s; apply %s (%s %s)\n", vX, hlcH, homName, vX)
		fmt.Fprintf(&sb, "  have _h_comm_inv : %s (%s (%s %s)) (%s %s) = %s := by rw [← %s, %s %s, %s]\n",
			h.op, homName, g.inv, vX, homName, vX, h.id, hHom, invSideG, vX, hHomID)
		fmt.Fprintf(&sb, "  have _h_eq : %s (%s %s) = %s (%s %s) := by\n", homName, g.inv, vX, h.inv, homName, vX)
		fmt.Fprintf(&sb, "    calc %s (%s %s) = %s (%s (%s %s)) %s := (%s _).symm\n", homName, g.inv, vX, h.op, homName, g.inv, vX, h.id, hridH)
		fmt.Fprintf(&sb, "      _ = %s (%s (%s %s)) (%s (%s %s) (%s (%s %s))) := by rw [%s]\n", h.op, homName, g.inv, vX, h.op, homName, vX, h.inv, homName, vX, hrinvH)
		fmt.Fprintf(&sb, "      _ = %s (%s (%s (%s %s)) (%s %s)) (%s (%s %s)) := (%s _ _ _).symm\n", h.op, h.op, homName, g.inv, vX, homName, vX, h.inv, homName, vX, haH)
		fmt.Fprintf(&sb, "      _ = %s %s (%s (%s %s)) := by rw [_h_comm_inv]\n", h.op, h.id, h.inv, homName, vX)
		fmt.Fprintf(&sb, "      _ = %s (%s %s) := %s _\n", h.inv, homName, vX, hlidH)
		fmt.Fprintf(&sb, "  rw [_h_eq]\n")
	}

	var terms []string
	for _, gk := range goalKinds {
		switch gk {
		case "id":
			terms = append(terms, hHomID)
		case "id_symm":
			terms = append(terms, hHomID+".symm")
		case "inv":
			terms = append(terms, hHomInv)
		case "inv_symm":
			terms = append(terms, fmt.Sprintf("fun %s => (%s %s).symm", vX, hHomInv, vX))
		}
	}
	if len(terms) == 1 {
		fmt.Fprintf(&sb, "exact %s", terms[0])
	} else {
		fmt.Fprintf(&sb, "exact ⟨%s⟩", strings.Join(terms, ", "))
	}
	return sb.String(), true
}

// ============================================================================
// Engine A2 — Structural `List` & Polymorphic Data-Structure Induction
// ============================================================================

type alListValKind int

const (
	alLVInt alListValKind = iota
	alLVBool
	alLVList
	alLVFn1 // func(alListVal) (alListVal, bool)
	alLVFn2 // func(alListVal, alListVal) (alListVal, bool)
)

type alListVal struct {
	Kind       alListValKind
	Int        int64
	Signed     bool // true for Lean Int values; false for Lean Nat (saturating subtraction)
	ElemSigned bool // true for List Int values; false for List Nat / polymorphic List α
	Bool       bool
	List       []alListVal
	Fn1        func(alListVal) (alListVal, bool)
	Fn2        func(alListVal, alListVal) (alListVal, bool)
}

func alListValsEqual(a, b alListVal) bool {
	if a.Kind != b.Kind {
		return false
	}
	switch a.Kind {
	case alLVInt:
		return a.Int == b.Int
	case alLVBool:
		return a.Bool == b.Bool
	case alLVList:
		if len(a.List) != len(b.List) {
			return false
		}
		for i := range a.List {
			if !alListValsEqual(a.List[i], b.List[i]) {
				return false
			}
		}
		return true
	default:
		return false
	}
}

type alListEnv struct {
	Vars map[string]alListVal
}

func (e alListEnv) with(name string, v alListVal) alListEnv {
	cp := make(map[string]alListVal, len(e.Vars)+1)
	for k, val := range e.Vars {
		cp[k] = val
	}
	cp[name] = v
	return alListEnv{Vars: cp}
}

// alLeanIntEdivMod computes exact Lean 4 core Euclidean Int.ediv and Int.emod
// (b != 0), where remainder is always in [0, |b|) and a = q*b + r.
func alLeanIntEdivMod(a, b int64) (int64, int64) {
	q := a / b
	r := a % b
	if r < 0 {
		if b > 0 {
			q--
			r += b
		} else {
			q++
			r -= b
		}
	}
	return q, r
}

func alEvalListExpr(ex *alExpr, env alListEnv) (alListVal, bool) {
	if ex == nil {
		return alListVal{}, false
	}
	switch ex.Kind {
	case alEInt:
		if !ex.IntVal.IsInt64() {
			return alListVal{}, false
		}
		return alListVal{Kind: alLVInt, Int: ex.IntVal.Int64(), Signed: false}, true
	case alEBool:
		return alListVal{Kind: alLVBool, Bool: ex.BoolVal}, true
	case alEVar:
		if ex.Name == "List.nil" {
			return alListVal{Kind: alLVList, List: nil}, true
		}
		v, ok := env.Vars[ex.Name]
		return v, ok
	case alEListLit:
		items := make([]alListVal, len(ex.Items))
		elemSigned := false
		for i, it := range ex.Items {
			v, ok := alEvalListExpr(it, env)
			if !ok {
				return alListVal{}, false
			}
			if v.Kind == alLVInt && v.Signed {
				elemSigned = true
			}
			items[i] = v
		}
		return alListVal{Kind: alLVList, List: items, ElemSigned: elemSigned}, true
	case alEAscribe:
		v, ok := alEvalListExpr(ex.Arg, env)
		if !ok {
			return alListVal{}, false
		}
		if ex.TypeAnn != nil {
			if ex.TypeAnn.Kind == alTPrim && v.Kind == alLVInt {
				if ex.TypeAnn.Name == "Int" {
					v.Signed = true
				} else if ex.TypeAnn.Name == "Nat" {
					v.Signed = false
				}
			} else if ex.TypeAnn.Kind == alTList && v.Kind == alLVList && ex.TypeAnn.Elem != nil && ex.TypeAnn.Elem.Kind == alTPrim {
				if ex.TypeAnn.Elem.Name == "Int" {
					v.ElemSigned = true
				} else if ex.TypeAnn.Elem.Name == "Nat" {
					v.ElemSigned = false
				}
			}
		}
		return v, true
	case alEIf:
		c, ok := alEvalListExpr(ex.Cond, env)
		if !ok || c.Kind != alLVBool {
			return alListVal{}, false
		}
		if c.Bool {
			return alEvalListExpr(ex.Then, env)
		}
		return alEvalListExpr(ex.Else, env)
	case alELam:
		if len(ex.Binders) == 1 {
			pName := ex.Binders[0].Name
			pTy := ex.Binders[0].Type
			body := ex.Body
			captured := env
			return alListVal{
				Kind: alLVFn1,
				Fn1: func(x alListVal) (alListVal, bool) {
					if pTy != nil && pTy.Kind == alTPrim && x.Kind == alLVInt {
						if pTy.Name == "Int" {
							x.Signed = true
						} else if pTy.Name == "Nat" {
							x.Signed = false
						}
					}
					return alEvalListExpr(body, captured.with(pName, x))
				},
			}, true
		}
		if len(ex.Binders) == 2 {
			p1, p2 := ex.Binders[0].Name, ex.Binders[1].Name
			body := ex.Body
			captured := env
			return alListVal{
				Kind: alLVFn2,
				Fn2: func(x, y alListVal) (alListVal, bool) {
					return alEvalListExpr(body, captured.with(p1, x).with(p2, y))
				},
			}, true
		}
		return alListVal{}, false
	case alEUnary:
		v, ok := alEvalListExpr(ex.Arg, env)
		if !ok {
			return alListVal{}, false
		}
		switch ex.Op {
		case "-":
			if v.Kind != alLVInt {
				return alListVal{}, false
			}
			return alListVal{Kind: alLVInt, Int: -v.Int, Signed: true}, true
		case "!", "¬":
			if v.Kind != alLVBool {
				return alListVal{}, false
			}
			return alListVal{Kind: alLVBool, Bool: !v.Bool}, true
		}
		return alListVal{}, false
	case alEBin:
		lv, okL := alEvalListExpr(ex.Left, env)
		rv, okR := alEvalListExpr(ex.Right, env)
		if !okL || !okR {
			return alListVal{}, false
		}
		switch ex.Op {
		case "++":
			if lv.Kind != alLVList || rv.Kind != alLVList {
				return alListVal{}, false
			}
			out := make([]alListVal, 0, len(lv.List)+len(rv.List))
			out = append(out, lv.List...)
			out = append(out, rv.List...)
			return alListVal{Kind: alLVList, List: out, ElemSigned: lv.ElemSigned || rv.ElemSigned}, true
		case "::":
			if rv.Kind != alLVList {
				return alListVal{}, false
			}
			out := make([]alListVal, 0, 1+len(rv.List))
			out = append(out, lv)
			out = append(out, rv.List...)
			return alListVal{Kind: alLVList, List: out, ElemSigned: rv.ElemSigned || (lv.Kind == alLVInt && lv.Signed)}, true
		case "+":
			if lv.Kind != alLVInt || rv.Kind != alLVInt {
				return alListVal{}, false
			}
			return alListVal{Kind: alLVInt, Int: lv.Int + rv.Int, Signed: lv.Signed || rv.Signed}, true
		case "-":
			if lv.Kind != alLVInt || rv.Kind != alLVInt {
				return alListVal{}, false
			}
			signed := lv.Signed || rv.Signed
			d := lv.Int - rv.Int
			if !signed && d < 0 {
				d = 0 // Lean Nat saturating subtraction.
			}
			return alListVal{Kind: alLVInt, Int: d, Signed: signed}, true
		case "*":
			if lv.Kind != alLVInt || rv.Kind != alLVInt {
				return alListVal{}, false
			}
			return alListVal{Kind: alLVInt, Int: lv.Int * rv.Int, Signed: lv.Signed || rv.Signed}, true
		case "/":
			if lv.Kind != alLVInt || rv.Kind != alLVInt {
				return alListVal{}, false
			}
			signed := lv.Signed || rv.Signed
			if rv.Int == 0 {
				return alListVal{Kind: alLVInt, Int: 0, Signed: signed}, true
			}
			if signed {
				q, _ := alLeanIntEdivMod(lv.Int, rv.Int)
				return alListVal{Kind: alLVInt, Int: q, Signed: true}, true
			}
			return alListVal{Kind: alLVInt, Int: lv.Int / rv.Int, Signed: false}, true
		case "%":
			if lv.Kind != alLVInt || rv.Kind != alLVInt {
				return alListVal{}, false
			}
			signed := lv.Signed || rv.Signed
			if rv.Int == 0 {
				return alListVal{Kind: alLVInt, Int: lv.Int, Signed: signed}, true
			}
			if signed {
				_, r := alLeanIntEdivMod(lv.Int, rv.Int)
				return alListVal{Kind: alLVInt, Int: r, Signed: true}, true
			}
			return alListVal{Kind: alLVInt, Int: lv.Int % rv.Int, Signed: false}, true
		case "^":
			if lv.Kind != alLVInt || rv.Kind != alLVInt || rv.Int < 0 || rv.Int > 10 {
				return alListVal{}, false
			}
			p := int64(1)
			for i := int64(0); i < rv.Int; i++ {
				p *= lv.Int
			}
			return alListVal{Kind: alLVInt, Int: p, Signed: lv.Signed}, true
		case "=", "==":
			return alListVal{Kind: alLVBool, Bool: alListValsEqual(lv, rv)}, true
		case "≠":
			return alListVal{Kind: alLVBool, Bool: !alListValsEqual(lv, rv)}, true
		case "≤":
			if lv.Kind != alLVInt || rv.Kind != alLVInt {
				return alListVal{}, false
			}
			return alListVal{Kind: alLVBool, Bool: lv.Int <= rv.Int}, true
		case "<":
			if lv.Kind != alLVInt || rv.Kind != alLVInt {
				return alListVal{}, false
			}
			return alListVal{Kind: alLVBool, Bool: lv.Int < rv.Int}, true
		case "≥":
			if lv.Kind != alLVInt || rv.Kind != alLVInt {
				return alListVal{}, false
			}
			return alListVal{Kind: alLVBool, Bool: lv.Int >= rv.Int}, true
		case ">":
			if lv.Kind != alLVInt || rv.Kind != alLVInt {
				return alListVal{}, false
			}
			return alListVal{Kind: alLVBool, Bool: lv.Int > rv.Int}, true
		case "∧", "&&":
			if lv.Kind != alLVBool || rv.Kind != alLVBool {
				return alListVal{}, false
			}
			return alListVal{Kind: alLVBool, Bool: lv.Bool && rv.Bool}, true
		case "∨", "||":
			if lv.Kind != alLVBool || rv.Kind != alLVBool {
				return alListVal{}, false
			}
			return alListVal{Kind: alLVBool, Bool: lv.Bool || rv.Bool}, true
		case "→":
			if lv.Kind != alLVBool || rv.Kind != alLVBool {
				return alListVal{}, false
			}
			return alListVal{Kind: alLVBool, Bool: !lv.Bool || rv.Bool}, true
		}
		return alListVal{}, false
	case alEApp:
		head, args := alUnapply(ex)
		if head == nil {
			return alListVal{}, false
		}
		if head.Kind == alEVar {
			switch head.Name {
			case "List.reverse":
				if len(args) != 1 {
					return alListVal{}, false
				}
				lv, ok := alEvalListExpr(args[0], env)
				if !ok || lv.Kind != alLVList {
					return alListVal{}, false
				}
				n := len(lv.List)
				rev := make([]alListVal, n)
				for i := 0; i < n; i++ {
					rev[i] = lv.List[n-1-i]
				}
				return alListVal{Kind: alLVList, List: rev, ElemSigned: lv.ElemSigned}, true
			case "List.length":
				if len(args) != 1 {
					return alListVal{}, false
				}
				lv, ok := alEvalListExpr(args[0], env)
				if !ok || lv.Kind != alLVList {
					return alListVal{}, false
				}
				// List.length ALWAYS returns Nat (unsigned saturating subtraction).
				return alListVal{Kind: alLVInt, Int: int64(len(lv.List)), Signed: false}, true
			case "List.sum":
				if len(args) != 1 {
					return alListVal{}, false
				}
				lv, ok := alEvalListExpr(args[0], env)
				if !ok || lv.Kind != alLVList {
					return alListVal{}, false
				}
				var sum int64
				signed := lv.ElemSigned
				for _, x := range lv.List {
					if x.Kind != alLVInt {
						return alListVal{}, false
					}
					if x.Signed {
						signed = true
					}
					sum += x.Int
				}
				return alListVal{Kind: alLVInt, Int: sum, Signed: signed}, true
			case "List.map":
				if len(args) != 2 {
					return alListVal{}, false
				}
				fv, okF := alEvalListExpr(args[0], env)
				lv, okL := alEvalListExpr(args[1], env)
				if !okF || !okL || fv.Kind != alLVFn1 || lv.Kind != alLVList {
					return alListVal{}, false
				}
				out := make([]alListVal, len(lv.List))
				elemSigned := lv.ElemSigned
				for i, x := range lv.List {
					y, ok := fv.Fn1(x)
					if !ok {
						return alListVal{}, false
					}
					if i == 0 && y.Kind == alLVInt {
						elemSigned = y.Signed
					}
					out[i] = y
				}
				return alListVal{Kind: alLVList, List: out, ElemSigned: elemSigned}, true
			case "List.filter":
				if len(args) != 2 {
					return alListVal{}, false
				}
				pv, okP := alEvalListExpr(args[0], env)
				lv, okL := alEvalListExpr(args[1], env)
				if !okP || !okL || pv.Kind != alLVFn1 || lv.Kind != alLVList {
					return alListVal{}, false
				}
				var out []alListVal
				for _, x := range lv.List {
					keep, ok := pv.Fn1(x)
					if !ok || keep.Kind != alLVBool {
						return alListVal{}, false
					}
					if keep.Bool {
						out = append(out, x)
					}
				}
				return alListVal{Kind: alLVList, List: out, ElemSigned: lv.ElemSigned}, true
			case "List.foldl":
				if len(args) != 3 {
					return alListVal{}, false
				}
				fv, okF := alEvalListExpr(args[0], env)
				acc, okI := alEvalListExpr(args[1], env)
				lv, okL := alEvalListExpr(args[2], env)
				if !okF || !okI || !okL || fv.Kind != alLVFn2 || lv.Kind != alLVList {
					return alListVal{}, false
				}
				for _, x := range lv.List {
					var ok bool
					acc, ok = fv.Fn2(acc, x)
					if !ok {
						return alListVal{}, false
					}
				}
				return acc, true
			case "List.foldr":
				if len(args) != 3 {
					return alListVal{}, false
				}
				fv, okF := alEvalListExpr(args[0], env)
				acc, okI := alEvalListExpr(args[1], env)
				lv, okL := alEvalListExpr(args[2], env)
				if !okF || !okI || !okL || fv.Kind != alLVFn2 || lv.Kind != alLVList {
					return alListVal{}, false
				}
				for i := len(lv.List) - 1; i >= 0; i-- {
					var ok bool
					acc, ok = fv.Fn2(lv.List[i], acc)
					if !ok {
						return alListVal{}, false
					}
				}
				return acc, true
			case "List.replicate":
				if len(args) != 2 {
					return alListVal{}, false
				}
				nv, okN := alEvalListExpr(args[0], env)
				xv, okX := alEvalListExpr(args[1], env)
				if !okN || !okX || nv.Kind != alLVInt || nv.Int < 0 || nv.Int > 300 {
					return alListVal{}, false
				}
				out := make([]alListVal, nv.Int)
				for i := range out {
					out[i] = xv
				}
				return alListVal{Kind: alLVList, List: out, ElemSigned: xv.Kind == alLVInt && xv.Signed}, true
			case "List.take":
				if len(args) != 2 {
					return alListVal{}, false
				}
				nv, okN := alEvalListExpr(args[0], env)
				lv, okL := alEvalListExpr(args[1], env)
				if !okN || !okL || nv.Kind != alLVInt || nv.Int < 0 || lv.Kind != alLVList {
					return alListVal{}, false
				}
				k := int(nv.Int)
				if k > len(lv.List) {
					k = len(lv.List)
				}
				out := make([]alListVal, k)
				copy(out, lv.List[:k])
				return alListVal{Kind: alLVList, List: out, ElemSigned: lv.ElemSigned}, true
			case "List.drop":
				if len(args) != 2 {
					return alListVal{}, false
				}
				nv, okN := alEvalListExpr(args[0], env)
				lv, okL := alEvalListExpr(args[1], env)
				if !okN || !okL || nv.Kind != alLVInt || nv.Int < 0 || lv.Kind != alLVList {
					return alListVal{}, false
				}
				k := int(nv.Int)
				if k > len(lv.List) {
					k = len(lv.List)
				}
				out := make([]alListVal, len(lv.List)-k)
				copy(out, lv.List[k:])
				return alListVal{Kind: alLVList, List: out, ElemSigned: lv.ElemSigned}, true
			case "List.append":
				if len(args) != 2 {
					return alListVal{}, false
				}
				lv, okL := alEvalListExpr(args[0], env)
				rv, okR := alEvalListExpr(args[1], env)
				if !okL || !okR || lv.Kind != alLVList || rv.Kind != alLVList {
					return alListVal{}, false
				}
				out := make([]alListVal, 0, len(lv.List)+len(rv.List))
				out = append(out, lv.List...)
				out = append(out, rv.List...)
				return alListVal{Kind: alLVList, List: out, ElemSigned: lv.ElemSigned || rv.ElemSigned}, true
			case "List.cons":
				if len(args) != 2 {
					return alListVal{}, false
				}
				hv, okH := alEvalListExpr(args[0], env)
				tv, okT := alEvalListExpr(args[1], env)
				if !okH || !okT || tv.Kind != alLVList {
					return alListVal{}, false
				}
				out := make([]alListVal, 0, 1+len(tv.List))
				out = append(out, hv)
				out = append(out, tv.List...)
				return alListVal{Kind: alLVList, List: out, ElemSigned: tv.ElemSigned || (hv.Kind == alLVInt && hv.Signed)}, true
			case "min", "max":
				if len(args) != 2 {
					return alListVal{}, false
				}
				a, okA := alEvalListExpr(args[0], env)
				b, okB := alEvalListExpr(args[1], env)
				if !okA || !okB || a.Kind != alLVInt || b.Kind != alLVInt {
					return alListVal{}, false
				}
				signed := a.Signed || b.Signed
				if head.Name == "min" {
					if a.Int < b.Int {
						a.Signed = signed
						return a, true
					}
					b.Signed = signed
					return b, true
				}
				if a.Int > b.Int {
					a.Signed = signed
					return a, true
				}
				b.Signed = signed
				return b, true
			}
		}
		// User-bound function application (unary or binary).
		fv, okF := alEvalListExpr(head, env)
		if !okF {
			return alListVal{}, false
		}
		if fv.Kind == alLVFn1 && len(args) == 1 {
			av, okA := alEvalListExpr(args[0], env)
			if !okA {
				return alListVal{}, false
			}
			return fv.Fn1(av)
		}
		if fv.Kind == alLVFn2 && len(args) == 2 {
			a1, ok1 := alEvalListExpr(args[0], env)
			a2, ok2 := alEvalListExpr(args[1], env)
			if !ok1 || !ok2 {
				return alListVal{}, false
			}
			return fv.Fn2(a1, a2)
		}
		return alListVal{}, false
	}
	return alListVal{}, false
}

func alMakeIntList(xs ...int64) alListVal {
	items := make([]alListVal, len(xs))
	for i, x := range xs {
		items[i] = alListVal{Kind: alLVInt, Int: x, Signed: false}
	}
	return alListVal{Kind: alLVList, List: items, ElemSigned: false}
}

func alMakeSignedIntList(xs ...int64) alListVal {
	items := make([]alListVal, len(xs))
	for i, x := range xs {
		items[i] = alListVal{Kind: alLVInt, Int: x, Signed: true}
	}
	return alListVal{Kind: alLVList, List: items, ElemSigned: true}
}

type alListAnalysis struct {
	HasList         bool
	HasFilter       bool
	HasReverse      bool
	HasTakeDrop     bool
	HasFoldl        bool
	HasReplicate    bool
	RevInsideRev    bool
	RevInsideLen    bool
	RevInsideSum    bool
	RevInsideMap    bool
	MapFuncsOnRev   []*alExpr
	TakeDropNVars   map[string]bool
	FoldlInitVars   map[string]bool
	ListScores      map[string]int
	ReplicateNVars  []string
	UsesIntList     bool
	FoldlSumAddZero bool
	FoldlSumVar     string
	FoldlSumElemTy  string
}

func alAnalyzeListExpr(e *alExpr, a *alListAnalysis, listVars map[string]bool, natVars map[string]bool, inRev bool) {
	if e == nil {
		return
	}
	switch e.Kind {
	case alEBin:
		if e.Op == "++" || e.Op == "::" {
			a.HasList = true
		}
		if e.Op == "++" && e.Left != nil && e.Left.Kind == alEVar && listVars[e.Left.Name] {
			a.ListScores[e.Left.Name] += 12
		}
		alAnalyzeListExpr(e.Left, a, listVars, natVars, inRev)
		alAnalyzeListExpr(e.Right, a, listVars, natVars, inRev)
	case alEListLit:
		a.HasList = true
		for _, it := range e.Items {
			alAnalyzeListExpr(it, a, listVars, natVars, inRev)
		}
	case alEApp:
		head, args := alUnapply(e)
		if head != nil && head.Kind == alEVar {
			switch head.Name {
			case "List.reverse":
				a.HasList = true
				a.HasReverse = true
				if len(args) == 1 {
					if alContainsOp(args[0], "List.reverse") {
						a.RevInsideRev = true
					}
					if args[0].Kind == alEVar && listVars[args[0].Name] {
						a.ListScores[args[0].Name] += 9
					}
					alAnalyzeListExpr(args[0], a, listVars, natVars, true)
					return
				}
			case "List.length":
				a.HasList = true
				if len(args) == 1 {
					if alContainsOp(args[0], "List.reverse") {
						a.RevInsideLen = true
					}
					if args[0].Kind == alEVar && listVars[args[0].Name] {
						a.ListScores[args[0].Name] += 8
					}
				}
			case "List.sum":
				a.HasList = true
				if len(args) == 1 {
					if alContainsOp(args[0], "List.reverse") {
						a.RevInsideSum = true
					}
					if args[0].Kind == alEVar && listVars[args[0].Name] {
						a.ListScores[args[0].Name] += 8
					}
				}
			case "List.map":
				a.HasList = true
				if len(args) == 2 {
					if alContainsOp(args[1], "List.reverse") {
						a.RevInsideMap = true
						a.MapFuncsOnRev = append(a.MapFuncsOnRev, args[0])
					}
					if args[1].Kind == alEVar && listVars[args[1].Name] {
						a.ListScores[args[1].Name] += 8
					}
				}
			case "List.filter":
				a.HasList = true
				a.HasFilter = true
				if len(args) == 2 && args[1].Kind == alEVar && listVars[args[1].Name] {
					a.ListScores[args[1].Name] += 9
				}
			case "List.take", "List.drop":
				a.HasList = true
				a.HasTakeDrop = true
				if len(args) == 2 {
					if args[0].Kind == alEVar && natVars[args[0].Name] {
						a.TakeDropNVars[args[0].Name] = true
					}
					if args[1].Kind == alEVar && listVars[args[1].Name] {
						a.ListScores[args[1].Name] += 10
					}
				}
			case "List.foldl":
				a.HasList = true
				a.HasFoldl = true
				if len(args) == 3 {
					if args[1].Kind == alEVar {
						a.FoldlInitVars[args[1].Name] = true
					}
					if args[2].Kind == alEVar && listVars[args[2].Name] {
						a.ListScores[args[2].Name] += 10
					}
					// Detect additive foldl starting at constant 0: `List.foldl (fun acc x => acc + x) 0 xs`
					if args[0].Kind == alELam && len(args[0].Binders) == 2 &&
						args[0].Body != nil && args[0].Body.Kind == alEBin && args[0].Body.Op == "+" &&
						args[1].Kind == alEInt && args[1].IntVal.Sign() == 0 &&
						args[2].Kind == alEVar && listVars[args[2].Name] {
						b0, b1 := args[0].Binders[0].Name, args[0].Binders[1].Name
						bl, br := args[0].Body.Left, args[0].Body.Right
						if bl != nil && br != nil && bl.Kind == alEVar && br.Kind == alEVar &&
							((bl.Name == b0 && br.Name == b1) || (bl.Name == b1 && br.Name == b0)) {
							a.FoldlSumAddZero = true
							a.FoldlSumVar = args[2].Name
						}
					}
				}
			case "List.foldr":
				a.HasList = true
				if len(args) == 3 && args[2].Kind == alEVar && listVars[args[2].Name] {
					a.ListScores[args[2].Name] += 10
				}
			case "List.replicate":
				a.HasList = true
				a.HasReplicate = true
				if len(args) == 2 && args[0].Kind == alEVar && natVars[args[0].Name] {
					a.ReplicateNVars = append(a.ReplicateNVars, args[0].Name)
				}
			}
		}
		alAnalyzeListExpr(e.Fn, a, listVars, natVars, inRev)
		alAnalyzeListExpr(e.Arg, a, listVars, natVars, inRev)
	case alEUnary, alEAscribe:
		alAnalyzeListExpr(e.Arg, a, listVars, natVars, inRev)
	case alELam, alEForall:
		alAnalyzeListExpr(e.Body, a, listVars, natVars, inRev)
	case alEIf:
		alAnalyzeListExpr(e.Cond, a, listVars, natVars, inRev)
		alAnalyzeListExpr(e.Then, a, listVars, natVars, inRev)
		alAnalyzeListExpr(e.Else, a, listVars, natVars, inRev)
	}
}

func alContainsOp(e *alExpr, opName string) bool {
	if e == nil {
		return false
	}
	if e.Kind == alEVar && e.Name == opName {
		return true
	}
	switch e.Kind {
	case alEApp:
		return alContainsOp(e.Fn, opName) || alContainsOp(e.Arg, opName)
	case alEBin:
		return alContainsOp(e.Left, opName) || alContainsOp(e.Right, opName)
	case alEUnary, alEAscribe:
		return alContainsOp(e.Arg, opName)
	case alEListLit:
		for _, it := range e.Items {
			if alContainsOp(it, opName) {
				return true
			}
		}
	case alELam, alEForall:
		return alContainsOp(e.Body, opName)
	case alEIf:
		return alContainsOp(e.Cond, opName) || alContainsOp(e.Then, opName) || alContainsOp(e.Else, opName)
	}
	return false
}

func alListSoundnessCheck(tel *alTelescope, typeVars map[string]bool) bool {
	type domainSlot struct {
		Name string
		Vals []alListVal
	}
	var slots []domainSlot

	unaryFns := []alListVal{
		{Kind: alLVFn1, Fn1: func(x alListVal) (alListVal, bool) {
			if x.Kind != alLVInt {
				return alListVal{}, false
			}
			return alListVal{Kind: alLVInt, Int: x.Int + 1, Signed: x.Signed}, true
		}},
		{Kind: alLVFn1, Fn1: func(x alListVal) (alListVal, bool) {
			if x.Kind != alLVInt {
				return alListVal{}, false
			}
			return alListVal{Kind: alLVInt, Int: 2 * x.Int, Signed: x.Signed}, true
		}},
		{Kind: alLVFn1, Fn1: func(x alListVal) (alListVal, bool) {
			if x.Kind != alLVInt {
				return alListVal{}, false
			}
			return alListVal{Kind: alLVInt, Int: 2*x.Int + 1, Signed: x.Signed}, true
		}},
	}
	predFns := []alListVal{
		{Kind: alLVFn1, Fn1: func(x alListVal) (alListVal, bool) {
			if x.Kind != alLVInt {
				return alListVal{}, false
			}
			return alListVal{Kind: alLVBool, Bool: x.Int%2 == 0}, true
		}},
		{Kind: alLVFn1, Fn1: func(x alListVal) (alListVal, bool) {
			return alListVal{Kind: alLVBool, Bool: false}, true
		}},
		{Kind: alLVFn1, Fn1: func(x alListVal) (alListVal, bool) {
			return alListVal{Kind: alLVBool, Bool: true}, true
		}},
		{Kind: alLVFn1, Fn1: func(x alListVal) (alListVal, bool) {
			if x.Kind != alLVInt {
				return alListVal{}, false
			}
			return alListVal{Kind: alLVBool, Bool: x.Int > 0}, true
		}},
	}
	binFns := []alListVal{
		// Non-commutative, non-associative binary function!
		{Kind: alLVFn2, Fn2: func(a, b alListVal) (alListVal, bool) {
			if a.Kind != alLVInt || b.Kind != alLVInt {
				return alListVal{}, false
			}
			return alListVal{Kind: alLVInt, Int: 3*a.Int + b.Int + 1, Signed: a.Signed || b.Signed}, true
		}},
		{Kind: alLVFn2, Fn2: func(a, b alListVal) (alListVal, bool) {
			if a.Kind != alLVInt || b.Kind != alLVInt {
				return alListVal{}, false
			}
			return alListVal{Kind: alLVInt, Int: a.Int + 2*b.Int, Signed: a.Signed || b.Signed}, true
		}},
	}

	natLists := []alListVal{
		alMakeIntList(),
		alMakeIntList(0),
		alMakeIntList(1),
		alMakeIntList(0, 1),
		alMakeIntList(1, 0),
		alMakeIntList(1, 2, 3),
	}
	intLists := []alListVal{
		alMakeSignedIntList(),
		alMakeSignedIntList(0),
		alMakeSignedIntList(-1),
		alMakeSignedIntList(1, -2),
		alMakeSignedIntList(-1, 2, -3),
		alMakeSignedIntList(2, 0, -1),
	}

	// Build candidate domains for every non-Type binder.
	fnIdx := 0
	for _, b := range tel.Binders {
		if b.Type == nil {
			return false
		}
		if b.Type.Kind == alTType {
			continue
		}
		switch b.Type.Kind {
		case alTList:
			if b.Type.Elem != nil && b.Type.Elem.Kind == alTPrim && b.Type.Elem.Name == "Int" {
				slots = append(slots, domainSlot{Name: b.Name, Vals: intLists})
			} else if b.Type.Elem != nil && b.Type.Elem.Kind == alTPrim && b.Type.Elem.Name == "Bool" {
				slots = append(slots, domainSlot{Name: b.Name, Vals: []alListVal{
					{Kind: alLVList},
					{Kind: alLVList, List: []alListVal{{Kind: alLVBool, Bool: true}}},
					{Kind: alLVList, List: []alListVal{{Kind: alLVBool, Bool: false}}},
					{Kind: alLVList, List: []alListVal{{Kind: alLVBool, Bool: true}, {Kind: alLVBool, Bool: false}}},
				}})
			} else {
				slots = append(slots, domainSlot{Name: b.Name, Vals: natLists})
			}
		case alTPrim:
			switch {
			case b.Type.Name == "Nat":
				slots = append(slots, domainSlot{Name: b.Name, Vals: []alListVal{
					{Kind: alLVInt, Int: 0}, {Kind: alLVInt, Int: 1}, {Kind: alLVInt, Int: 2}, {Kind: alLVInt, Int: 3},
				}})
			case b.Type.Name == "Int":
				slots = append(slots, domainSlot{Name: b.Name, Vals: []alListVal{
					{Kind: alLVInt, Int: 0, Signed: true},
					{Kind: alLVInt, Int: 1, Signed: true},
					{Kind: alLVInt, Int: -1, Signed: true},
					{Kind: alLVInt, Int: 2, Signed: true},
					{Kind: alLVInt, Int: -2, Signed: true},
				}})
			case b.Type.Name == "Bool":
				slots = append(slots, domainSlot{Name: b.Name, Vals: []alListVal{
					{Kind: alLVBool, Bool: false}, {Kind: alLVBool, Bool: true},
				}})
			case typeVars[b.Type.Name]:
				slots = append(slots, domainSlot{Name: b.Name, Vals: []alListVal{
					{Kind: alLVInt, Int: 0}, {Kind: alLVInt, Int: 1}, {Kind: alLVInt, Int: 2},
				}})
			default:
				return false
			}
		case alTFun:
			if b.Type.To != nil && b.Type.To.Kind == alTPrim && b.Type.To.Name == "Bool" {
				slots = append(slots, domainSlot{Name: b.Name, Vals: predFns})
			} else if b.Type.To != nil && b.Type.To.Kind == alTFun {
				// Binary function (e.g. for foldl / foldr).
				slots = append(slots, domainSlot{Name: b.Name, Vals: binFns})
			} else {
				// Rotate unary functions across multiple function binders so f ≠ g.
				rot := make([]alListVal, len(unaryFns))
				for i := range unaryFns {
					rot[i] = unaryFns[(i+fnIdx)%len(unaryFns)]
				}
				fnIdx++
				slots = append(slots, domainSlot{Name: b.Name, Vals: rot})
			}
		default:
			return false
		}
	}

	if len(slots) == 0 {
		return false
	}

	// Cap Cartesian product cleanly so runtime is always < 1ms.
	total := 1
	for _, s := range slots {
		total *= len(s.Vals)
		if total > 2500 {
			break
		}
	}

	env := alListEnv{Vars: make(map[string]alListVal, len(slots))}
	validCount := 0

	evalOne := func() (okEval bool, holds bool) {
		for _, pr := range tel.Premises {
			pv, ok := alEvalListExpr(pr, env)
			if !ok || pv.Kind != alLVBool {
				return false, false
			}
			if !pv.Bool {
				return true, true // Premise not satisfied; vacuously passes this assignment.
			}
		}
		validCount++
		cv, ok := alEvalListExpr(tel.Conclusion, env)
		if !ok || cv.Kind != alLVBool {
			return false, false
		}
		return true, cv.Bool
	}

	if total <= 2500 {
		var rec func(idx int) bool
		rec = func(idx int) bool {
			if idx == len(slots) {
				okE, holds := evalOne()
				return okE && holds
			}
			for _, v := range slots[idx].Vals {
				env.Vars[slots[idx].Name] = v
				if !rec(idx + 1) {
					return false
				}
			}
			return true
		}
		if !rec(0) {
			return false
		}
	} else {
		// Deterministic mixed-radix + PRNG coverage when product > 2500.
		state := uint64(0x2545f4914f6cdd1d)
		for trial := 0; trial < 1024; trial++ {
			for i, s := range slots {
				if trial < 32 {
					env.Vars[s.Name] = s.Vals[(trial+i)%len(s.Vals)]
				} else {
					state ^= state << 13
					state ^= state >> 7
					state ^= state << 17
					env.Vars[s.Name] = s.Vals[state%uint64(len(s.Vals))]
				}
			}
			okE, holds := evalOne()
			if !okE || !holds {
				return false
			}
		}
	}
	if validCount == 0 {
		return false
	}

	// Bounded-constant stress pass: defeat claims like `List.length xs < 10`,
	// `List.sum xs < 100`, `List.sum xs ≤ 10 * List.length xs`, or giant magic
	// upper bounds like `List.length xs < 1000000`.
	maxLit, hasIneq := int64(0), false
	for _, pr := range tel.Premises {
		alScanListIntBounds(pr, &maxLit, &hasIneq)
	}
	alScanListIntBounds(tel.Conclusion, &maxLit, &hasIneq)
	if hasIneq && maxLit > 256 {
		return false
	}
	longLen := int(maxLit) + 2
	if longLen < 16 {
		longLen = 16
	}
	if longLen > 260 {
		longLen = 260
	}
	longNatItems := make([]alListVal, longLen)
	longIntItems := make([]alListVal, longLen)
	longBoolItems := make([]alListVal, longLen)
	for i := 0; i < longLen; i++ {
		longNatItems[i] = alListVal{Kind: alLVInt, Int: int64(i + 1), Signed: false}
		if i%2 == 0 {
			longIntItems[i] = alListVal{Kind: alLVInt, Int: int64(i + 1), Signed: true}
		} else {
			longIntItems[i] = alListVal{Kind: alLVInt, Int: -int64(i + 1), Signed: true}
		}
		longBoolItems[i] = alListVal{Kind: alLVBool, Bool: i%2 == 0}
	}
	longNatList := alListVal{Kind: alLVList, List: longNatItems, ElemSigned: false}
	longIntList := alListVal{Kind: alLVList, List: longIntItems, ElemSigned: true}
	longBoolList := alListVal{Kind: alLVList, List: longBoolItems}
	hugeNatList := alMakeIntList(1000007, 2000003)
	hugeIntList := alMakeSignedIntList(-1000007, 2000003, -3000011)
	safeStressBin := alListVal{Kind: alLVFn2, Fn2: func(a, b alListVal) (alListVal, bool) {
		if a.Kind != alLVInt || b.Kind != alLVInt {
			return alListVal{}, false
		}
		return alListVal{Kind: alLVInt, Int: a.Int + b.Int + 1, Signed: a.Signed || b.Signed}, true
	}}

	for mode := 0; mode < 4; mode++ {
		for _, b := range tel.Binders {
			if b.Type == nil || b.Type.Kind == alTType {
				continue
			}
			switch b.Type.Kind {
			case alTList:
				if b.Type.Elem != nil && b.Type.Elem.Kind == alTPrim && b.Type.Elem.Name == "Int" {
					if mode%2 == 0 {
						env.Vars[b.Name] = longIntList
					} else {
						env.Vars[b.Name] = hugeIntList
					}
				} else if b.Type.Elem != nil && b.Type.Elem.Kind == alTPrim && b.Type.Elem.Name == "Bool" {
					env.Vars[b.Name] = longBoolList
				} else {
					if mode%2 == 0 {
						env.Vars[b.Name] = longNatList
					} else {
						env.Vars[b.Name] = hugeNatList
					}
				}
			case alTPrim:
				switch {
				case b.Type.Name == "Nat":
					env.Vars[b.Name] = alListVal{Kind: alLVInt, Int: int64(longLen), Signed: false}
				case b.Type.Name == "Int":
					if mode%2 == 0 {
						env.Vars[b.Name] = alListVal{Kind: alLVInt, Int: int64(longLen), Signed: true}
					} else {
						env.Vars[b.Name] = alListVal{Kind: alLVInt, Int: -1000007, Signed: true}
					}
				case b.Type.Name == "Bool":
					env.Vars[b.Name] = alListVal{Kind: alLVBool, Bool: mode%2 == 0}
				default:
					env.Vars[b.Name] = alListVal{Kind: alLVInt, Int: 1000007, Signed: false}
				}
			case alTFun:
				if b.Type.To != nil && b.Type.To.Kind == alTPrim && b.Type.To.Name == "Bool" {
					env.Vars[b.Name] = predFns[mode%len(predFns)]
				} else if b.Type.To != nil && b.Type.To.Kind == alTFun {
					env.Vars[b.Name] = safeStressBin
				} else {
					env.Vars[b.Name] = unaryFns[mode%len(unaryFns)]
				}
			}
		}
		okE, holds := evalOne()
		if !okE || !holds {
			return false
		}
	}
	return true
}

func alScanListIntBounds(e *alExpr, maxLit *int64, hasIneq *bool) {
	if e == nil {
		return
	}
	switch e.Kind {
	case alEInt:
		if e.IntVal != nil {
			v := new(big.Int).Abs(e.IntVal)
			if !v.IsInt64() {
				*maxLit = 1 << 30
			} else if v.Int64() > *maxLit {
				*maxLit = v.Int64()
			}
		}
	case alEBin:
		if e.Op == "≤" || e.Op == "<" || e.Op == "≥" || e.Op == ">" {
			*hasIneq = true
		}
		alScanListIntBounds(e.Left, maxLit, hasIneq)
		alScanListIntBounds(e.Right, maxLit, hasIneq)
	case alEApp:
		alScanListIntBounds(e.Fn, maxLit, hasIneq)
		alScanListIntBounds(e.Arg, maxLit, hasIneq)
	case alEUnary, alEAscribe:
		alScanListIntBounds(e.Arg, maxLit, hasIneq)
	case alEListLit:
		for _, it := range e.Items {
			alScanListIntBounds(it, maxLit, hasIneq)
		}
	case alELam, alEForall:
		alScanListIntBounds(e.Body, maxLit, hasIneq)
	case alEIf:
		alScanListIntBounds(e.Cond, maxLit, hasIneq)
		alScanListIntBounds(e.Then, maxLit, hasIneq)
		alScanListIntBounds(e.Else, maxLit, hasIneq)
	}
}

func alRenderExprSimple(e *alExpr) (string, bool) {
	if e == nil {
		return "", false
	}
	switch e.Kind {
	case alEVar:
		return e.Name, true
	case alEInt:
		return e.IntVal.String(), true
	case alEBool:
		if e.BoolVal {
			return "true", true
		}
		return "false", true
	case alEApp:
		f, okF := alRenderExprSimple(e.Fn)
		a, okA := alRenderExprSimple(e.Arg)
		if !okF || !okA {
			return "", false
		}
		return fmt.Sprintf("(%s %s)", f, a), true
	case alEBin:
		l, okL := alRenderExprSimple(e.Left)
		r, okR := alRenderExprSimple(e.Right)
		if !okL || !okR {
			return "", false
		}
		return fmt.Sprintf("(%s %s %s)", l, e.Op, r), true
	case alELam:
		var bs []string
		for _, b := range e.Binders {
			bs = append(bs, b.Name)
		}
		body, ok := alRenderExprSimple(e.Body)
		if !ok {
			return "", false
		}
		return fmt.Sprintf("(fun %s => %s)", strings.Join(bs, " "), body), true
	default:
		return "", false
	}
}

func alSynthStructuralList(tel *alTelescope) (string, bool) {
	typeVars := make(map[string]bool)
	listVars := make(map[string]bool)
	listElemTypes := make(map[string]*alType)
	natVars := make(map[string]bool)
	var listOrder []string
	usesInt := false

	for _, b := range tel.Binders {
		if b.Type == nil {
			return "", false
		}
		switch b.Type.Kind {
		case alTType:
			typeVars[b.Name] = true
		case alTList:
			listVars[b.Name] = true
			listElemTypes[b.Name] = b.Type.Elem
			listOrder = append(listOrder, b.Name)
			if b.Type.Elem != nil && b.Type.Elem.Kind == alTPrim && b.Type.Elem.Name == "Int" {
				usesInt = true
			}
		case alTPrim:
			if b.Type.Name == "Nat" {
				natVars[b.Name] = true
			} else if b.Type.Name == "Int" {
				usesInt = true
			} else if b.Type.Name == "Rat" {
				return "", false
			}
		}
	}

	analysis := &alListAnalysis{
		TakeDropNVars: make(map[string]bool),
		FoldlInitVars: make(map[string]bool),
		ListScores:    make(map[string]int),
		UsesIntList:   usesInt,
	}
	for _, pr := range tel.Premises {
		alAnalyzeListExpr(pr, analysis, listVars, natVars, false)
	}
	alAnalyzeListExpr(tel.Conclusion, analysis, listVars, natVars, false)

	if !analysis.HasList && len(listVars) == 0 {
		return "", false
	}

	// Score bonus for variables appearing on both sides of the conclusion.
	if tel.Conclusion.Kind == alEBin {
		for lv := range listVars {
			if alExprContainsVar(tel.Conclusion.Left, lv) && alExprContainsVar(tel.Conclusion.Right, lv) {
				analysis.ListScores[lv] += 5
			}
		}
	}

	// Soundness check in Go FIRST!
	if !alListSoundnessCheck(tel, typeVars) {
		return "", false
	}

	used := make(map[string]bool, len(tel.UsedNames)+16)
	for k, v := range tel.UsedNames {
		used[k] = v
	}
	fresh := func(base string) string { return alFreshName(used, base) }

	// Build exact intro sequence.
	var intros []string
	for _, item := range tel.Items {
		if !item.IsPremise {
			intros = append(intros, item.Binder.Name)
		} else {
			intros = append(intros, fresh("_al_h"))
		}
	}

	var sb strings.Builder
	fmt.Fprintf(&sb, "intro %s\n", strings.Join(intros, " "))

	// Special clean generalization for additive `List.foldl (fun acc x => acc + x) 0 xs = List.sum xs`.
	if analysis.FoldlSumAddZero && len(tel.Premises) == 0 {
		if tel.Conclusion.Kind == alEBin && tel.Conclusion.Op == "=" {
			elemTy := "Nat"
			if et := listElemTypes[analysis.FoldlSumVar]; et != nil && et.Kind == alTPrim && et.Name == "Int" {
				elemTy = "Int"
			}
			vInit := fresh("_al_init")
			vHd := fresh("_al_hd")
			vTl := fresh("_al_tl")
			vIh := fresh("_al_ih")
			vAcc := fresh("_al_acc")
			vElem := fresh("_al_el")
			hGen := fresh("_al_foldl_gen")
			fmt.Fprintf(&sb, "have %s : ∀ (%s : %s), List.foldl (fun %s %s => %s + %s) %s %s = %s + List.sum %s := by\n",
				hGen, vInit, elemTy, vAcc, vElem, vAcc, vElem, vInit, analysis.FoldlSumVar, vInit, analysis.FoldlSumVar)
			fmt.Fprintf(&sb, "  induction %s with\n", analysis.FoldlSumVar)
			fmt.Fprintf(&sb, "  | nil => intro %s; simp\n", vInit)
			fmt.Fprintf(&sb, "  | cons %s %s %s => intro %s; simp_all; try omega\n", vHd, vTl, vIh, vInit)
			fmt.Fprintf(&sb, "have %s := %s 0\n", fresh("_al_foldl_zero"), hGen)
			fmt.Fprintf(&sb, "first | (simp_all; done) | (simp_all; omega) | (simp_all; grind)")
			return sb.String(), true
		}
	}

	// Pick induction target: best-scoring List variable, or Nat arg of List.replicate.
	indVar := ""
	indIsNat := false
	if len(listOrder) > 0 {
		bestScore := -1
		for _, lv := range listOrder {
			sc := analysis.ListScores[lv]
			if sc > bestScore {
				bestScore = sc
				indVar = lv
			}
		}
	} else if len(analysis.ReplicateNVars) > 0 {
		indVar = analysis.ReplicateNVars[0]
		indIsNat = true
	} else {
		return "", false
	}

	// Emit inline helper lemmas when `List.reverse` is nested inside `reverse`/`length`/`sum`/`map`.
	if !indIsNat {
		elemTy := listElemTypes[indVar]
		if elemTy != nil {
			elemTyStr := elemTy.String()
			listTyStr := "List " + elemTyStr
			if elemTy.Kind == alTFun || elemTy.Kind == alTList {
				listTyStr = "List (" + elemTyStr + ")"
			}
			if analysis.RevInsideRev {
				hl := fresh("_al_rev_app")
				a1, a2 := fresh("_al_xs"), fresh("_al_ys")
				hd, tl, ih := fresh("_al_hd"), fresh("_al_tl"), fresh("_al_ih")
				fmt.Fprintf(&sb, "have %s : ∀ (%s %s : %s), List.reverse (%s ++ %s) = List.reverse %s ++ List.reverse %s := by\n",
					hl, a1, a2, listTyStr, a1, a2, a2, a1)
				fmt.Fprintf(&sb, "  intro %s %s\n", a1, a2)
				fmt.Fprintf(&sb, "  induction %s with\n", a1)
				fmt.Fprintf(&sb, "  | nil => simp\n")
				fmt.Fprintf(&sb, "  | cons %s %s %s => simp_all\n", hd, tl, ih)
			}
			if analysis.RevInsideLen {
				hl := fresh("_al_len_app")
				a1, a2 := fresh("_al_xs"), fresh("_al_ys")
				hd, tl, ih := fresh("_al_hd"), fresh("_al_tl"), fresh("_al_ih")
				fmt.Fprintf(&sb, "have %s : ∀ (%s %s : %s), List.length (%s ++ %s) = List.length %s + List.length %s := by\n",
					hl, a1, a2, listTyStr, a1, a2, a1, a2)
				fmt.Fprintf(&sb, "  intro %s %s\n", a1, a2)
				fmt.Fprintf(&sb, "  induction %s with\n", a1)
				fmt.Fprintf(&sb, "  | nil => simp\n")
				fmt.Fprintf(&sb, "  | cons %s %s %s => simp_all; try omega\n", hd, tl, ih)
			}
			if analysis.RevInsideSum && (elemTyStr == "Nat" || elemTyStr == "Int") {
				hl := fresh("_al_sum_app")
				a1, a2 := fresh("_al_xs"), fresh("_al_ys")
				hd, tl, ih := fresh("_al_hd"), fresh("_al_tl"), fresh("_al_ih")
				fmt.Fprintf(&sb, "have %s : ∀ (%s %s : %s), List.sum (%s ++ %s) = List.sum %s + List.sum %s := by\n",
					hl, a1, a2, listTyStr, a1, a2, a1, a2)
				fmt.Fprintf(&sb, "  intro %s %s\n", a1, a2)
				fmt.Fprintf(&sb, "  induction %s with\n", a1)
				fmt.Fprintf(&sb, "  | nil => simp\n")
				fmt.Fprintf(&sb, "  | cons %s %s %s => simp_all; try omega\n", hd, tl, ih)
			}
			if analysis.RevInsideMap && len(analysis.MapFuncsOnRev) > 0 {
				if fnStr, ok := alRenderExprSimple(analysis.MapFuncsOnRev[0]); ok {
					hl := fresh("_al_map_app")
					a1, a2 := fresh("_al_xs"), fresh("_al_ys")
					hd, tl, ih := fresh("_al_hd"), fresh("_al_tl"), fresh("_al_ih")
					fmt.Fprintf(&sb, "have %s : ∀ (%s %s : %s), List.map %s (%s ++ %s) = List.map %s %s ++ List.map %s %s := by\n",
						hl, a1, a2, listTyStr, fnStr, a1, a2, fnStr, a1, fnStr, a2)
					fmt.Fprintf(&sb, "  intro %s %s\n", a1, a2)
					fmt.Fprintf(&sb, "  induction %s with\n", a1)
					fmt.Fprintf(&sb, "  | nil => simp\n")
					fmt.Fprintf(&sb, "  | cons %s %s %s => simp_all\n", hd, tl, ih)
				}
			}
		}
	}

	closeTac := "first | rfl | (simp_all; done) | (simp_all; omega) | (simp_all; grind)"
	consCloseTac := "first | (simp_all; done) | (simp_all; omega) | (simp_all; grind)"
	if analysis.HasFilter {
		consCloseTac = "first | (simp_all; done) | (simp_all; omega) | (simp_all; grind) | (try simp_all; repeat rw [List.filter_cons]; split <;> first | (simp_all; done) | (simp_all; omega) | (simp_all; grind))"
	}

	if indIsNat {
		vK := fresh("_al_k")
		vIh := fresh("_al_ih")
		fmt.Fprintf(&sb, "induction %s with\n", indVar)
		fmt.Fprintf(&sb, "| zero => %s\n", closeTac)
		fmt.Fprintf(&sb, "| succ %s %s => %s", vK, vIh, consCloseTac)
		return sb.String(), true
	}

	// Collect generalizing variables (take/drop Nat vars and foldl init vars).
	genSet := make(map[string]bool)
	var takeDropVars []string
	for nv := range analysis.TakeDropNVars {
		if nv != indVar {
			genSet[nv] = true
			takeDropVars = append(takeDropVars, nv)
		}
	}
	sort.Strings(takeDropVars)
	for iv := range analysis.FoldlInitVars {
		if iv != indVar {
			genSet[iv] = true
		}
	}
	var genVars []string
	for gv := range genSet {
		genVars = append(genVars, gv)
	}
	sort.Strings(genVars)

	vHd := fresh("_al_hd")
	vTl := fresh("_al_tl")
	vIh := fresh("_al_ih")
	if len(genVars) > 0 {
		fmt.Fprintf(&sb, "induction %s generalizing %s with\n", indVar, strings.Join(genVars, " "))
	} else {
		fmt.Fprintf(&sb, "induction %s with\n", indVar)
	}
	fmt.Fprintf(&sb, "| nil => %s\n", closeTac)
	if len(takeDropVars) > 0 {
		nv := takeDropVars[0]
		vK := fresh("_al_k")
		fmt.Fprintf(&sb, "| cons %s %s %s =>\n", vHd, vTl, vIh)
		fmt.Fprintf(&sb, "  cases %s with\n", nv)
		fmt.Fprintf(&sb, "  | zero => %s\n", closeTac)
		fmt.Fprintf(&sb, "  | succ %s => %s", vK, consCloseTac)
	} else {
		fmt.Fprintf(&sb, "| cons %s %s %s => %s", vHd, vTl, vIh, consCloseTac)
	}

	return sb.String(), true
}

// ============================================================================
// Engine A3 — Componentwise Matrix Algebra over `Int` and `Rat`
// ============================================================================

// alPolyCheck validates that `e` is a pure polynomial over `vars` (no division,
// no modulo, no unknown symbols) and returns its total polynomial degree.
func alPolyCheck(e *alExpr, vars map[string]bool, domain string) (int, bool) {
	if e == nil {
		return 0, false
	}
	switch e.Kind {
	case alEInt:
		return 0, true
	case alEVar:
		if vars[e.Name] {
			return 1, true
		}
		return 0, false
	case alEAscribe:
		if e.TypeAnn == nil || e.TypeAnn.Kind != alTPrim || e.TypeAnn.Name != domain {
			return 0, false
		}
		return alPolyCheck(e.Arg, vars, domain)
	case alEUnary:
		if e.Op != "-" {
			return 0, false
		}
		return alPolyCheck(e.Arg, vars, domain)
	case alEBin:
		switch e.Op {
		case "+", "-":
			dl, okL := alPolyCheck(e.Left, vars, domain)
			dr, okR := alPolyCheck(e.Right, vars, domain)
			if !okL || !okR {
				return 0, false
			}
			if dl > dr {
				return dl, true
			}
			return dr, true
		case "*":
			dl, okL := alPolyCheck(e.Left, vars, domain)
			dr, okR := alPolyCheck(e.Right, vars, domain)
			if !okL || !okR {
				return 0, false
			}
			if dl+dr > 12 {
				return 0, false
			}
			return dl + dr, true
		case "^":
			dl, okL := alPolyCheck(e.Left, vars, domain)
			if !okL || e.Right == nil || e.Right.Kind != alEInt || !e.Right.IntVal.IsInt64() {
				return 0, false
			}
			exp := e.Right.IntVal.Int64()
			if exp < 0 || exp > 6 {
				return 0, false
			}
			if dl*int(exp) > 12 {
				return 0, false
			}
			return dl * int(exp), true
		}
		return 0, false
	default:
		return 0, false
	}
}

func alEvalPolyRat(e *alExpr, vals map[string]*big.Rat) (*big.Rat, bool) {
	if e == nil {
		return nil, false
	}
	switch e.Kind {
	case alEInt:
		return new(big.Rat).SetInt(e.IntVal), true
	case alEVar:
		v, ok := vals[e.Name]
		if !ok {
			return nil, false
		}
		return new(big.Rat).Set(v), true
	case alEAscribe:
		return alEvalPolyRat(e.Arg, vals)
	case alEUnary:
		if e.Op != "-" {
			return nil, false
		}
		v, ok := alEvalPolyRat(e.Arg, vals)
		if !ok {
			return nil, false
		}
		return v.Neg(v), true
	case alEBin:
		lv, okL := alEvalPolyRat(e.Left, vals)
		rv, okR := alEvalPolyRat(e.Right, vals)
		if !okL || !okR {
			return nil, false
		}
		switch e.Op {
		case "+":
			return lv.Add(lv, rv), true
		case "-":
			return lv.Sub(lv, rv), true
		case "*":
			return lv.Mul(lv, rv), true
		case "^":
			if e.Right.Kind != alEInt || !e.Right.IntVal.IsInt64() {
				return nil, false
			}
			exp := int(e.Right.IntVal.Int64())
			res := big.NewRat(1, 1)
			for i := 0; i < exp; i++ {
				res.Mul(res, lv)
			}
			return res, true
		}
		return nil, false
	default:
		return nil, false
	}
}

type alPolyEq struct {
	LHS *alExpr
	RHS *alExpr
}

// alEvalPolyDiff returns LHS - RHS as an exact *big.Rat.
func alEvalPolyDiff(eq alPolyEq, vals map[string]*big.Rat) (*big.Rat, bool) {
	l, okL := alEvalPolyRat(eq.LHS, vals)
	r, okR := alEvalPolyRat(eq.RHS, vals)
	if !okL || !okR {
		return nil, false
	}
	return l.Sub(l, r), true
}

// alSolveLinearPivot checks if `eq` is affine in `varName` given all other
// variables in `vals`: diff(v) = P*v + Q. If so and P ≠ 0, returns (-Q/P, true).
// For domain == "Int", additionally requires that -Q/P is an exact integer.
func alSolveLinearPivot(eq alPolyEq, varName string, vals map[string]*big.Rat, domain string) (*big.Rat, bool) {
	saved := vals[varName]
	defer func() { vals[varName] = saved }()

	vals[varName] = big.NewRat(0, 1)
	d0, ok0 := alEvalPolyDiff(eq, vals)
	vals[varName] = big.NewRat(1, 1)
	d1, ok1 := alEvalPolyDiff(eq, vals)
	vals[varName] = big.NewRat(2, 1)
	d2, ok2 := alEvalPolyDiff(eq, vals)
	if !ok0 || !ok1 || !ok2 {
		return nil, false
	}
	// Verify affine: (d2 - d1) == (d1 - d0).
	slope1 := new(big.Rat).Sub(d1, d0)
	slope2 := new(big.Rat).Sub(d2, d1)
	if slope1.Cmp(slope2) != 0 || slope1.Sign() == 0 {
		return nil, false
	}
	// Solution: v = -d0 / slope1.
	sol := new(big.Rat).Neg(d0)
	sol.Quo(sol, slope1)
	if domain == "Int" && !sol.IsInt() {
		return nil, false
	}
	return sol, true
}

type alPolyEnv struct {
	vars    map[string]bool
	domain  string
	letVals map[string]*alExpr
	letFuns map[string]*alExpr
	degMemo map[string]int
	ratMemo map[string]*big.Rat
	nzKeys  map[string]bool
}

func alExprCanonKey(e *alExpr) string {
	if e == nil {
		return ""
	}
	switch e.Kind {
	case alEVar:
		return e.Name
	case alEInt:
		return e.IntVal.String()
	case alEAscribe:
		return alExprCanonKey(e.Arg)
	case alEUnary:
		return "(" + e.Op + alExprCanonKey(e.Arg) + ")"
	case alEBin:
		return "(" + alExprCanonKey(e.Left) + e.Op + alExprCanonKey(e.Right) + ")"
	case alEApp:
		return "(" + alExprCanonKey(e.Fn) + " " + alExprCanonKey(e.Arg) + ")"
	default:
		return ""
	}
}

func alPolyCheckEnv(e *alExpr, env *alPolyEnv, allowDiv bool, depth int) (int, bool) {
	if e == nil || depth > 16 {
		return 0, false
	}
	switch e.Kind {
	case alEInt:
		return 0, true
	case alEVar:
		if env.vars[e.Name] {
			return 1, true
		}
		if env.letVals != nil {
			if lv, ok := env.letVals[e.Name]; ok {
				if d, cached := env.degMemo[e.Name]; cached {
					return d, true
				}
				d, okD := alPolyCheckEnv(lv, env, allowDiv, depth+1)
				if !okD {
					return 0, false
				}
				env.degMemo[e.Name] = d
				return d, true
			}
		}
		return 0, false
	case alEAscribe:
		if e.TypeAnn == nil || e.TypeAnn.Kind != alTPrim || e.TypeAnn.Name != env.domain {
			return 0, false
		}
		return alPolyCheckEnv(e.Arg, env, allowDiv, depth+1)
	case alEUnary:
		if e.Op != "-" {
			return 0, false
		}
		return alPolyCheckEnv(e.Arg, env, allowDiv, depth+1)
	case alEApp:
		head, args := alUnapply(e)
		if head == nil || head.Kind != alEVar || env.letFuns == nil {
			return 0, false
		}
		lam, ok := env.letFuns[head.Name]
		if !ok || lam.Kind != alELam || len(lam.Binders) != len(args) {
			return 0, false
		}
		child := &alPolyEnv{
			vars:    make(map[string]bool, len(env.vars)+len(args)),
			domain:  env.domain,
			letVals: make(map[string]*alExpr, len(env.letVals)+len(args)),
			letFuns: env.letFuns,
			degMemo: make(map[string]int, len(args)),
			nzKeys:  env.nzKeys,
		}
		for k, v := range env.vars {
			child.vars[k] = v
		}
		for k, v := range env.letVals {
			child.letVals[k] = v
		}
		for i, b := range lam.Binders {
			da, okA := alPolyCheckEnv(args[i], env, allowDiv, depth+1)
			if !okA {
				return 0, false
			}
			delete(child.vars, b.Name)
			child.letVals[b.Name] = args[i]
			child.degMemo[b.Name] = da
		}
		return alPolyCheckEnv(lam.Body, child, allowDiv, depth+1)
	case alEBin:
		switch e.Op {
		case "+", "-":
			dl, okL := alPolyCheckEnv(e.Left, env, allowDiv, depth+1)
			dr, okR := alPolyCheckEnv(e.Right, env, allowDiv, depth+1)
			if !okL || !okR {
				return 0, false
			}
			if dl > dr {
				return dl, true
			}
			return dr, true
		case "*":
			dl, okL := alPolyCheckEnv(e.Left, env, allowDiv, depth+1)
			dr, okR := alPolyCheckEnv(e.Right, env, allowDiv, depth+1)
			if !okL || !okR {
				return 0, false
			}
			if dl+dr > 12 {
				return 0, false
			}
			return dl + dr, true
		case "/":
			if !allowDiv || env.domain != "Rat" {
				return 0, false
			}
			dl, okL := alPolyCheckEnv(e.Left, env, allowDiv, depth+1)
			dr, okR := alPolyCheckEnv(e.Right, env, allowDiv, depth+1)
			if !okL || !okR {
				return 0, false
			}
			if !alDenomProvenNonZero(e.Right, env.nzKeys) {
				return 0, false
			}
			if dl+dr > 12 {
				return 0, false
			}
			return dl, true
		case "^":
			dl, okL := alPolyCheckEnv(e.Left, env, allowDiv, depth+1)
			if !okL || e.Right == nil || e.Right.Kind != alEInt || !e.Right.IntVal.IsInt64() {
				return 0, false
			}
			exp := e.Right.IntVal.Int64()
			if exp < 0 || exp > 6 {
				return 0, false
			}
			if dl*int(exp) > 12 {
				return 0, false
			}
			return dl * int(exp), true
		}
		return 0, false
	default:
		return 0, false
	}
}

func alDenomProvenNonZero(d *alExpr, nzKeys map[string]bool) bool {
	if d == nil {
		return false
	}
	if d.Kind == alEInt {
		return d.IntVal.Sign() != 0
	}
	if d.Kind == alEAscribe {
		return alDenomProvenNonZero(d.Arg, nzKeys)
	}
	if nzKeys[alExprCanonKey(d)] {
		return true
	}
	if d.Kind == alEBin && d.Op == "*" {
		return alDenomProvenNonZero(d.Left, nzKeys) && alDenomProvenNonZero(d.Right, nzKeys)
	}
	if d.Kind == alEBin && d.Op == "^" {
		return alDenomProvenNonZero(d.Left, nzKeys)
	}
	return false
}

func alEvalPolyRatEnv(e *alExpr, vals map[string]*big.Rat, env *alPolyEnv, depth int) (*big.Rat, bool) {
	if e == nil || depth > 16 {
		return nil, false
	}
	switch e.Kind {
	case alEInt:
		return new(big.Rat).SetInt(e.IntVal), true
	case alEVar:
		if v, ok := vals[e.Name]; ok {
			return new(big.Rat).Set(v), true
		}
		if env != nil && env.letVals != nil {
			if cached, ok := env.ratMemo[e.Name]; ok {
				return new(big.Rat).Set(cached), true
			}
			if lv, ok := env.letVals[e.Name]; ok {
				v, okV := alEvalPolyRatEnv(lv, vals, env, depth+1)
				if !okV {
					return nil, false
				}
				if env.ratMemo != nil {
					env.ratMemo[e.Name] = new(big.Rat).Set(v)
				}
				return v, true
			}
		}
		return nil, false
	case alEAscribe:
		return alEvalPolyRatEnv(e.Arg, vals, env, depth+1)
	case alEUnary:
		if e.Op != "-" {
			return nil, false
		}
		v, ok := alEvalPolyRatEnv(e.Arg, vals, env, depth+1)
		if !ok {
			return nil, false
		}
		return v.Neg(v), true
	case alEApp:
		head, args := alUnapply(e)
		if head == nil || head.Kind != alEVar || env == nil || env.letFuns == nil {
			return nil, false
		}
		lam, ok := env.letFuns[head.Name]
		if !ok || lam.Kind != alELam || len(lam.Binders) != len(args) {
			return nil, false
		}
		childVals := make(map[string]*big.Rat, len(vals)+len(args))
		for k, v := range vals {
			childVals[k] = v
		}
		for i, b := range lam.Binders {
			av, okA := alEvalPolyRatEnv(args[i], vals, env, depth+1)
			if !okA {
				return nil, false
			}
			childVals[b.Name] = av
		}
		childEnv := &alPolyEnv{
			vars:    env.vars,
			domain:  env.domain,
			letVals: env.letVals,
			letFuns: env.letFuns,
			ratMemo: nil,
			nzKeys:  env.nzKeys,
		}
		return alEvalPolyRatEnv(lam.Body, childVals, childEnv, depth+1)
	case alEBin:
		lv, okL := alEvalPolyRatEnv(e.Left, vals, env, depth+1)
		rv, okR := alEvalPolyRatEnv(e.Right, vals, env, depth+1)
		if !okL || !okR {
			return nil, false
		}
		switch e.Op {
		case "+":
			return lv.Add(lv, rv), true
		case "-":
			return lv.Sub(lv, rv), true
		case "*":
			return lv.Mul(lv, rv), true
		case "/":
			if rv.Sign() == 0 {
				return nil, false
			}
			return lv.Quo(lv, rv), true
		case "^":
			if e.Right.Kind != alEInt || !e.Right.IntVal.IsInt64() {
				return nil, false
			}
			exp := int(e.Right.IntVal.Int64())
			res := big.NewRat(1, 1)
			for i := 0; i < exp; i++ {
				res.Mul(res, lv)
			}
			return res, true
		}
		return nil, false
	default:
		return nil, false
	}
}

func alEvalPolyDiffEnv(eq alPolyEq, vals map[string]*big.Rat, env *alPolyEnv) (*big.Rat, bool) {
	l, okL := alEvalPolyRatEnv(eq.LHS, vals, env, 0)
	r, okR := alEvalPolyRatEnv(eq.RHS, vals, env, 0)
	if !okL || !okR {
		return nil, false
	}
	return l.Sub(l, r), true
}

func alSynthMatrixAlgebra(tel *alTelescope) (string, bool) {
	// Support 4..36 scalar variables all of the same type (`Int` or `Rat`).
	if len(tel.Binders) < 4 || len(tel.Binders) > 36 {
		return "", false
	}
	domain := ""
	vars := make(map[string]bool, len(tel.Binders))
	var varOrder []string
	for _, b := range tel.Binders {
		if b.Type == nil || b.Type.Kind != alTPrim {
			return "", false
		}
		if b.Type.Name != "Int" && b.Type.Name != "Rat" {
			return "", false
		}
		if domain == "" {
			domain = b.Type.Name
		} else if domain != b.Type.Name {
			return "", false
		}
		vars[b.Name] = true
		varOrder = append(varOrder, b.Name)
	}

	env := &alPolyEnv{
		vars:    vars,
		domain:  domain,
		letVals: make(map[string]*alExpr),
		letFuns: make(map[string]*alExpr),
		degMemo: make(map[string]int),
		nzKeys:  make(map[string]bool),
	}

	// Unwrap leading `let` bindings and any `→` premises appearing after them.
	rawPrems := append([]*alExpr{}, tel.Premises...)
	cur := tel.Conclusion
	for cur != nil {
		if cur.Kind == alELet {
			if cur.Val != nil && cur.Val.Kind == alELam {
				env.letFuns[cur.Name] = cur.Val
			} else if cur.Val != nil {
				env.letVals[cur.Name] = cur.Val
			} else {
				return "", false
			}
			cur = cur.Body
			continue
		}
		if cur.Kind == alEBin && cur.Op == "→" {
			rawPrems = append(rawPrems, cur.Left)
			cur = cur.Right
			continue
		}
		break
	}
	if cur == nil {
		return "", false
	}

	// Validate let value definitions (allow division only when domain == "Rat" and denominator is guarded).
	// Collect equality and nonzero premises first so nzKeys is populated before checking goal divisions.
	var hyps []alPolyEq
	var nzPrems []alPolyEq
	maxDeg := 0
	for _, rawP := range rawPrems {
		for _, pr := range alSplitConj(rawP) {
			if pr == nil || pr.Kind != alEBin {
				return "", false
			}
			if pr.Op == "≠" && domain == "Rat" {
				if pr.Right != nil && pr.Right.Kind == alEInt && pr.Right.IntVal.Sign() == 0 {
					env.nzKeys[alExprCanonKey(pr.Left)] = true
				} else if pr.Left != nil && pr.Left.Kind == alEInt && pr.Left.IntVal.Sign() == 0 {
					env.nzKeys[alExprCanonKey(pr.Right)] = true
				}
				nzPrems = append(nzPrems, alPolyEq{LHS: pr.Left, RHS: pr.Right})
				continue
			}
			if pr.Op != "=" {
				return "", false
			}
			hyps = append(hyps, alPolyEq{LHS: pr.Left, RHS: pr.Right})
		}
	}

	for _, nz := range nzPrems {
		dl, okL := alPolyCheckEnv(nz.LHS, env, false, 0)
		dr, okR := alPolyCheckEnv(nz.RHS, env, false, 0)
		if !okL || !okR {
			return "", false
		}
		if dl > maxDeg {
			maxDeg = dl
		}
		if dr > maxDeg {
			maxDeg = dr
		}
	}
	for _, h := range hyps {
		dl, okL := alPolyCheckEnv(h.LHS, env, domain == "Rat", 0)
		dr, okR := alPolyCheckEnv(h.RHS, env, domain == "Rat", 0)
		if !okL || !okR {
			return "", false
		}
		if dl > maxDeg {
			maxDeg = dl
		}
		if dr > maxDeg {
			maxDeg = dr
		}
	}

	// Parse polynomial/rational equality conclusions (single or conjunction).
	var goals []alPolyEq
	for _, g := range alSplitConj(cur) {
		if g == nil || g.Kind != alEBin || g.Op != "=" {
			return "", false
		}
		dl, okL := alPolyCheckEnv(g.Left, env, domain == "Rat", 0)
		dr, okR := alPolyCheckEnv(g.Right, env, domain == "Rat", 0)
		if !okL || !okR {
			return "", false
		}
		if dl > maxDeg {
			maxDeg = dl
		}
		if dr > maxDeg {
			maxDeg = dr
		}
		goals = append(goals, alPolyEq{LHS: g.Left, RHS: g.Right})
	}
	if len(goals) == 0 || maxDeg < 2 {
		// Reject linear Int/Rat identities so escalation & linear tests stay untouched.
		return "", false
	}

	// Deterministic pseudo-random exact *big.Rat verification grid.
	state := uint64(0x6a09e667f3bcc909)
	nextRand := func() int64 {
		state ^= state << 13
		state ^= state >> 7
		state ^= state << 17
		return int64(state%199) - 99
	}

	if len(hyps) == 0 {
		// Unconstrained (or nonzero-guarded Rat) identity: >= 16 exact trials.
		validTrials := 0
		for attempt := 0; attempt < 240 && validTrials < 16; attempt++ {
			vals := make(map[string]*big.Rat, len(varOrder))
			for _, vn := range varOrder {
				num := nextRand()
				if num == 0 {
					num = int64(attempt + 2)
				}
				if domain == "Rat" {
					den := int64((state>>11)%7) + 1
					vals[vn] = big.NewRat(num, den)
				} else {
					vals[vn] = big.NewRat(num, 1)
				}
			}
			env.ratMemo = make(map[string]*big.Rat, len(env.letVals))
			nzOK := true
			for _, nz := range nzPrems {
				d, ok := alEvalPolyDiffEnv(nz, vals, env)
				if !ok || d.Sign() == 0 {
					nzOK = false
					break
				}
			}
			if !nzOK {
				continue
			}
			validTrials++
			for _, g := range goals {
				diff, ok := alEvalPolyDiffEnv(g, vals, env)
				if !ok || diff.Sign() != 0 {
					return "", false
				}
			}
		}
		if validTrials < 12 {
			return "", false
		}
		return "intros; grind", true
	}

	// Constrained polynomial identity (e.g. SL_2: det(A)=1, det(B)=1 -> det(AB)=1):
	// Construct >= 12 exact satisfying points on the hypothesis variety via
	// sequential linear-pivot solving, and verify EVERY conclusion equation!
	hypVars := make([][]string, len(hyps))
	for i, h := range hyps {
		for _, vn := range varOrder {
			if alExprContainsVar(h.LHS, vn) || alExprContainsVar(h.RHS, vn) {
				hypVars[i] = append(hypVars[i], vn)
			}
		}
	}

	validTrials := 0
	for attempt := 0; attempt < 240 && validTrials < 16; attempt++ {
		vals := make(map[string]*big.Rat, len(varOrder))
		for idx, vn := range varOrder {
			if domain == "Int" && attempt%2 == 0 && (idx == 3 || idx == 7 || idx == len(varOrder)-1) {
				if (attempt/2+idx)%2 == 0 {
					vals[vn] = big.NewRat(1, 1)
				} else {
					vals[vn] = big.NewRat(-1, 1)
				}
				continue
			}
			num := nextRand()
			if domain == "Int" {
				if attempt < 80 {
					num = (num % 9)
				}
				if num == 0 && attempt%3 != 0 {
					num = 1
				}
				vals[vn] = big.NewRat(num, 1)
			} else {
				den := int64((state>>9)%5) + 1
				if num == 0 {
					num = 1
				}
				vals[vn] = big.NewRat(num, den)
			}
		}

		// Sequentially solve each hypothesis for a pivot variable not locked by earlier hypotheses.
		locked := make(map[string]bool)
		solvedAll := true
		for hi, h := range hyps {
			candVars := hypVars[hi]
			solved := false
			for off := 0; off < len(candVars); off++ {
				vn := candVars[(attempt+off)%len(candVars)]
				if locked[vn] {
					continue
				}
				clobbers := false
				for prev := 0; prev < hi; prev++ {
					if alExprContainsVar(hyps[prev].LHS, vn) || alExprContainsVar(hyps[prev].RHS, vn) {
						clobbers = true
						break
					}
				}
				if clobbers {
					continue
				}
				if sol, ok := alSolveLinearPivot(h, vn, vals, domain); ok {
					vals[vn] = sol
					locked[vn] = true
					solved = true
					break
				}
			}
			if !solved {
				env.ratMemo = make(map[string]*big.Rat, len(env.letVals))
				d, ok := alEvalPolyDiffEnv(h, vals, env)
				if !ok || d.Sign() != 0 {
					solvedAll = false
					break
				}
			}
		}
		if !solvedAll {
			continue
		}

		env.ratMemo = make(map[string]*big.Rat, len(env.letVals))
		allHypsHold := true
		for _, h := range hyps {
			d, ok := alEvalPolyDiffEnv(h, vals, env)
			if !ok || d.Sign() != 0 {
				allHypsHold = false
				break
			}
		}
		if allHypsHold {
			for _, nz := range nzPrems {
				d, ok := alEvalPolyDiffEnv(nz, vals, env)
				if !ok || d.Sign() == 0 {
					allHypsHold = false
					break
				}
			}
		}
		if !allHypsHold {
			continue
		}

		validTrials++
		for _, g := range goals {
			d, ok := alEvalPolyDiffEnv(g, vals, env)
			if !ok || d.Sign() != 0 {
				return "", false
			}
		}
	}

	if validTrials < 12 {
		return "", false
	}
	return "intros; grind", true
}

// ============================================================================
// Engine A2b — General `let rec` List Algorithm Structural Induction
// ============================================================================

type alLetRecClause struct {
	Pats []string
	RHS  string
	Expr *alExpr
}

type alLetRecDecl struct {
	Name     string
	TypeStr  string
	ArgTypes []*alType
	RetType  *alType
	Clauses  []alLetRecClause
}

func alSplitTypeArrows(t *alType) ([]*alType, *alType) {
	var args []*alType
	cur := t
	for cur != nil && cur.Kind == alTFun {
		args = append(args, cur.From)
		cur = cur.To
	}
	return args, cur
}

func alSplitTopLevelByte(s string, sep byte) []string {
	var parts []string
	depth := 0
	start := 0
	for i := 0; i < len(s); i++ {
		switch s[i] {
		case '(', '[', '{':
			depth++
		case ')', ']', '}':
			if depth > 0 {
				depth--
			}
		default:
			if depth == 0 && s[i] == sep {
				if sep == '|' && ((i+1 < len(s) && s[i+1] == '|') || (i > 0 && s[i-1] == '|')) {
					continue
				}
				parts = append(parts, strings.TrimSpace(s[start:i]))
				start = i + 1
			}
		}
	}
	parts = append(parts, strings.TrimSpace(s[start:]))
	return parts
}

func alParseLetRecDecls(stmt string) ([]alLetRecDecl, string, bool) {
	// Normalize newlines into `; ` only if caller passed raw multi-line `let rec`.
	flat := normalizeBenchmarkStatement(stmt)
	segs := alSplitTopLevelByte(flat, ';')
	if len(segs) < 2 {
		return nil, "", false
	}
	var decls []alLetRecDecl
	bodyStart := -1
	for i, seg := range segs {
		if strings.HasPrefix(seg, "let rec ") {
			rest := strings.TrimSpace(strings.TrimPrefix(seg, "let rec "))
			colonIdx := strings.IndexByte(rest, ':')
			pipeIdx := strings.IndexByte(rest, '|')
			if colonIdx <= 0 || pipeIdx <= colonIdx {
				return nil, "", false
			}
			name := strings.TrimSpace(rest[:colonIdx])
			if ValidateLeanIdent(name) != nil {
				return nil, "", false
			}
			typeStr := strings.TrimSpace(rest[colonIdx+1 : pipeIdx])
			tToks, ok := alLex(typeStr)
			if !ok {
				return nil, "", false
			}
			tp := &alParser{toks: tToks}
			fullTy, ok := tp.parseType()
			if !ok || tp.peek().Kind != alTokEOF {
				return nil, "", false
			}
			argTypes, retType := alSplitTypeArrows(fullTy)
			if len(argTypes) == 0 || retType == nil {
				return nil, "", false
			}
			rawClauses := alSplitTopLevelByte(rest[pipeIdx+1:], '|')
			var clauses []alLetRecClause
			for _, rc := range rawClauses {
				arrowIdx := strings.Index(rc, "=>")
				if arrowIdx <= 0 {
					return nil, "", false
				}
				patStr := strings.TrimSpace(rc[:arrowIdx])
				rhsStr := strings.TrimSpace(rc[arrowIdx+2:])
				pats := alSplitTopLevelByte(patStr, ',')
				if len(pats) != len(argTypes) {
					return nil, "", false
				}
				rToks, ok := alLex(rhsStr)
				if !ok {
					return nil, "", false
				}
				rp := &alParser{toks: rToks}
				rhsExpr, ok := rp.parseExpr()
				if !ok || rp.peek().Kind != alTokEOF {
					return nil, "", false
				}
				clauses = append(clauses, alLetRecClause{Pats: pats, RHS: rhsStr, Expr: rhsExpr})
			}
			if len(clauses) == 0 {
				return nil, "", false
			}
			decls = append(decls, alLetRecDecl{
				Name:     name,
				TypeStr:  typeStr,
				ArgTypes: argTypes,
				RetType:  retType,
				Clauses:  clauses,
			})
		} else {
			bodyStart = i
			break
		}
	}
	if len(decls) == 0 || bodyStart < 0 {
		return nil, "", false
	}
	body := strings.TrimSpace(strings.Join(segs[bodyStart:], "; "))
	if body == "" {
		return nil, "", false
	}
	return decls, body, true
}

func alMatchLetRecPat(pat string, val alListVal, env map[string]alListVal) bool {
	pat = strings.TrimSpace(pat)
	if pat == "_" {
		return true
	}
	if pat == "[]" {
		return val.Kind == alLVList && len(val.List) == 0
	}
	if idx := strings.Index(pat, "::"); idx >= 0 {
		if val.Kind != alLVList || len(val.List) == 0 {
			return false
		}
		hdPat := strings.TrimSpace(pat[:idx])
		tlPat := strings.TrimSpace(pat[idx+2:])
		tlVal := alListVal{Kind: alLVList, ElemSigned: val.ElemSigned, List: val.List[1:]}
		return alMatchLetRecPat(hdPat, val.List[0], env) && alMatchLetRecPat(tlPat, tlVal, env)
	}
	if ValidateLeanIdent(pat) == nil {
		env[pat] = val
		return true
	}
	return false
}

func alEvalLetRecExpr(e *alExpr, env map[string]alListVal, decls map[string]alLetRecDecl, signed bool, fuel int) (alListVal, bool) {
	if e == nil || fuel <= 0 {
		return alListVal{}, false
	}
	switch e.Kind {
	case alEInt:
		if !e.IntVal.IsInt64() {
			return alListVal{}, false
		}
		return alListVal{Kind: alLVInt, Int: e.IntVal.Int64(), Signed: signed}, true
	case alEBool:
		return alListVal{Kind: alLVBool, Bool: e.BoolVal}, true
	case alEVar:
		v, ok := env[e.Name]
		return v, ok
	case alEListLit:
		items := make([]alListVal, len(e.Items))
		for i, it := range e.Items {
			v, ok := alEvalLetRecExpr(it, env, decls, signed, fuel-1)
			if !ok {
				return alListVal{}, false
			}
			items[i] = v
		}
		return alListVal{Kind: alLVList, ElemSigned: signed, List: items}, true
	case alEIf:
		cv, ok := alEvalLetRecExpr(e.Cond, env, decls, signed, fuel-1)
		if !ok || cv.Kind != alLVBool {
			return alListVal{}, false
		}
		if cv.Bool {
			return alEvalLetRecExpr(e.Then, env, decls, signed, fuel-1)
		}
		return alEvalLetRecExpr(e.Else, env, decls, signed, fuel-1)
	case alEUnary:
		v, ok := alEvalLetRecExpr(e.Arg, env, decls, signed, fuel-1)
		if !ok {
			return alListVal{}, false
		}
		if e.Op == "-" && v.Kind == alLVInt && signed {
			return alListVal{Kind: alLVInt, Int: -v.Int, Signed: true}, true
		}
		if e.Op == "!" && v.Kind == alLVBool {
			return alListVal{Kind: alLVBool, Bool: !v.Bool}, true
		}
		return alListVal{}, false
	case alEBin:
		lv, okL := alEvalLetRecExpr(e.Left, env, decls, signed, fuel-1)
		rv, okR := alEvalLetRecExpr(e.Right, env, decls, signed, fuel-1)
		if !okL || !okR {
			return alListVal{}, false
		}
		switch e.Op {
		case "::":
			if rv.Kind != alLVList {
				return alListVal{}, false
			}
			nl := make([]alListVal, 0, len(rv.List)+1)
			nl = append(nl, lv)
			nl = append(nl, rv.List...)
			return alListVal{Kind: alLVList, ElemSigned: rv.ElemSigned, List: nl}, true
		case "++":
			if lv.Kind != alLVList || rv.Kind != alLVList {
				return alListVal{}, false
			}
			nl := make([]alListVal, 0, len(lv.List)+len(rv.List))
			nl = append(nl, lv.List...)
			nl = append(nl, rv.List...)
			return alListVal{Kind: alLVList, ElemSigned: lv.ElemSigned, List: nl}, true
		case "+":
			if lv.Kind == alLVInt && rv.Kind == alLVInt {
				return alListVal{Kind: alLVInt, Int: lv.Int + rv.Int, Signed: lv.Signed || rv.Signed}, true
			}
		case "-":
			if lv.Kind == alLVInt && rv.Kind == alLVInt {
				isS := lv.Signed || rv.Signed
				res := lv.Int - rv.Int
				if !isS && res < 0 {
					res = 0
				}
				return alListVal{Kind: alLVInt, Int: res, Signed: isS}, true
			}
		case "*":
			if lv.Kind == alLVInt && rv.Kind == alLVInt {
				return alListVal{Kind: alLVInt, Int: lv.Int * rv.Int, Signed: lv.Signed || rv.Signed}, true
			}
		case "≤":
			if lv.Kind == alLVInt && rv.Kind == alLVInt {
				return alListVal{Kind: alLVBool, Bool: lv.Int <= rv.Int}, true
			}
		case "<":
			if lv.Kind == alLVInt && rv.Kind == alLVInt {
				return alListVal{Kind: alLVBool, Bool: lv.Int < rv.Int}, true
			}
		case "≥":
			if lv.Kind == alLVInt && rv.Kind == alLVInt {
				return alListVal{Kind: alLVBool, Bool: lv.Int >= rv.Int}, true
			}
		case ">":
			if lv.Kind == alLVInt && rv.Kind == alLVInt {
				return alListVal{Kind: alLVBool, Bool: lv.Int > rv.Int}, true
			}
		case "=":
			return alListVal{Kind: alLVBool, Bool: alListValsEqual(lv, rv)}, true
		case "≠":
			return alListVal{Kind: alLVBool, Bool: !alListValsEqual(lv, rv)}, true
		case "∧", "&&":
			if lv.Kind == alLVBool && rv.Kind == alLVBool {
				return alListVal{Kind: alLVBool, Bool: lv.Bool && rv.Bool}, true
			}
		case "∨", "||":
			if lv.Kind == alLVBool && rv.Kind == alLVBool {
				return alListVal{Kind: alLVBool, Bool: lv.Bool || rv.Bool}, true
			}
		}
		return alListVal{}, false
	case alEApp:
		head, args := alUnapply(e)
		if head == nil || head.Kind != alEVar {
			return alListVal{}, false
		}
		evalArgs := make([]alListVal, len(args))
		for i, a := range args {
			av, ok := alEvalLetRecExpr(a, env, decls, signed, fuel-1)
			if !ok {
				return alListVal{}, false
			}
			evalArgs[i] = av
		}
		if len(evalArgs) == 1 && evalArgs[0].Kind == alLVList {
			switch head.Name {
			case "List.length":
				return alListVal{Kind: alLVInt, Int: int64(len(evalArgs[0].List)), Signed: false}, true
			case "List.sum":
				var sum int64
				for _, it := range evalArgs[0].List {
					if it.Kind != alLVInt {
						return alListVal{}, false
					}
					sum += it.Int
				}
				return alListVal{Kind: alLVInt, Int: sum, Signed: evalArgs[0].ElemSigned}, true
			case "List.reverse":
				n := len(evalArgs[0].List)
				rev := make([]alListVal, n)
				for i := 0; i < n; i++ {
					rev[i] = evalArgs[0].List[n-1-i]
				}
				return alListVal{Kind: alLVList, ElemSigned: evalArgs[0].ElemSigned, List: rev}, true
			}
		}
		if d, ok := decls[head.Name]; ok && len(evalArgs) == len(d.ArgTypes) {
			return alEvalLetRecCall(d, evalArgs, decls, signed, fuel-1)
		}
		return alListVal{}, false
	}
	return alListVal{}, false
}

func alEvalLetRecCall(d alLetRecDecl, args []alListVal, decls map[string]alLetRecDecl, signed bool, fuel int) (alListVal, bool) {
	if fuel <= 0 {
		return alListVal{}, false
	}
	for _, cl := range d.Clauses {
		local := make(map[string]alListVal, len(args)+2)
		matched := true
		for i, pat := range cl.Pats {
			if !alMatchLetRecPat(pat, args[i], local) {
				matched = false
				break
			}
		}
		if matched {
			return alEvalLetRecExpr(cl.Expr, local, decls, signed, fuel-1)
		}
	}
	return alListVal{}, false
}

func alParseConsPat(pat string) (hd, tl string, ok bool) {
	idx := strings.Index(pat, "::")
	if idx <= 0 {
		return "", "", false
	}
	hd = strings.TrimSpace(pat[:idx])
	tl = strings.TrimSpace(pat[idx+2:])
	if ValidateLeanIdent(hd) != nil || ValidateLeanIdent(tl) != nil || hd == tl {
		return "", "", false
	}
	return hd, tl, true
}

func alSynthLetRecList(thmName, stmt string) (string, bool) {
	if thmName == "" || ValidateLeanIdent(thmName) != nil {
		return "", false
	}
	decls, bodyStmt, ok := alParseLetRecDecls(stmt)
	if !ok {
		return "", false
	}
	tel, ok := alParseTelescope(bodyStmt)
	if !ok || tel == nil || tel.Conclusion == nil {
		return "", false
	}
	declMap := make(map[string]alLetRecDecl, len(decls))
	for _, d := range decls {
		declMap[d.Name] = d
	}

	// Only accept statements whose types involve Int/Nat/List (skip Rat/other).
	for _, b := range tel.Binders {
		if b.Type == nil {
			return "", false
		}
		if b.Type.Kind == alTPrim && b.Type.Name != "Int" && b.Type.Name != "Nat" {
			return "", false
		}
		if b.Type.Kind == alTList && (b.Type.Elem == nil || b.Type.Elem.Kind != alTPrim || (b.Type.Elem.Name != "Int" && b.Type.Elem.Name != "Nat")) {
			return "", false
		}
	}

	stmtPrefix := thmName + "__stmt."
	used := make(map[string]bool, len(tel.UsedNames)+32)
	for k, v := range tel.UsedNames {
		used[k] = v
	}
	for _, d := range decls {
		used[d.Name] = true
	}
	fresh := func(base string) string { return alFreshName(used, base) }

	if body, ok := alTryStackedListMorphism(decls, declMap, tel, stmtPrefix, fresh); ok {
		return body, true
	}
	if body, ok := alTryTailRecListFold(decls, declMap, tel, stmtPrefix, fresh); ok {
		return body, true
	}
	return "", false
}

// alTryStackedListMorphism proves invariants (length/sum preservation) of a
// list-to-list recursive function `g : List T → List T` built atop a helper
// `h : T → List T → List T` (or `List T → T → List T`).
func alTryStackedListMorphism(decls []alLetRecDecl, declMap map[string]alLetRecDecl, tel *alTelescope, stmtPrefix string, fresh func(string) string) (string, bool) {
	if len(decls) < 2 || len(tel.Premises) != 0 || len(tel.Binders) != 1 {
		return "", false
	}
	listB := tel.Binders[0]
	if listB.Type == nil || listB.Type.Kind != alTList || listB.Type.Elem == nil || listB.Type.Elem.Kind != alTPrim {
		return "", false
	}
	elemTy := listB.Type.Elem.Name
	if elemTy != "Int" && elemTy != "Nat" {
		return "", false
	}
	signed := elemTy == "Int"

	isListTy := func(t *alType) bool {
		return t != nil && t.Kind == alTList && t.Elem != nil && t.Elem.Kind == alTPrim && t.Elem.Name == elemTy
	}
	isElemTy := func(t *alType) bool {
		return t != nil && t.Kind == alTPrim && t.Name == elemTy
	}

	// Find main g : List T → List T calling helper h in its cons branch.
	var mainD, helperD alLetRecDecl
	helperElemFirst := true
	found := false
	for _, g := range decls {
		if len(g.ArgTypes) != 1 || !isListTy(g.ArgTypes[0]) || !isListTy(g.RetType) || len(g.Clauses) != 2 {
			continue
		}
		var nilCl, consCl *alLetRecClause
		for i := range g.Clauses {
			if g.Clauses[i].Pats[0] == "[]" {
				nilCl = &g.Clauses[i]
			} else if _, _, ok := alParseConsPat(g.Clauses[i].Pats[0]); ok {
				consCl = &g.Clauses[i]
			}
		}
		if nilCl == nil || consCl == nil {
			continue
		}
		if nilCl.Expr == nil || nilCl.Expr.Kind != alEListLit || len(nilCl.Expr.Items) != 0 {
			continue
		}
		hd, tl, _ := alParseConsPat(consCl.Pats[0])
		head, args := alUnapply(consCl.Expr)
		if head == nil || head.Kind != alEVar || len(args) != 2 {
			continue
		}
		h, exists := declMap[head.Name]
		if !exists || h.Name == g.Name || len(h.ArgTypes) != 2 || !isListTy(h.RetType) {
			continue
		}
		isRecG := func(e *alExpr) bool {
			fh, fa := alUnapply(e)
			return fh != nil && fh.Kind == alEVar && fh.Name == g.Name && len(fa) == 1 && fa[0].Kind == alEVar && fa[0].Name == tl
		}
		isHd := func(e *alExpr) bool {
			return e != nil && e.Kind == alEVar && e.Name == hd
		}
		if isElemTy(h.ArgTypes[0]) && isListTy(h.ArgTypes[1]) && isHd(args[0]) && isRecG(args[1]) {
			mainD, helperD, helperElemFirst, found = g, h, true, true
			break
		}
		if isListTy(h.ArgTypes[0]) && isElemTy(h.ArgTypes[1]) && isRecG(args[0]) && isHd(args[1]) {
			mainD, helperD, helperElemFirst, found = g, h, false, true
			break
		}
	}
	if !found {
		return "", false
	}

	// Soundness-check both the theorem goal and candidate helper invariants in Go.
	var testLists [][]int64
	if signed {
		testLists = [][]int64{{}, {0}, {1}, {-1}, {2, 1}, {-3, 2, -1}, {4, 1, 3, 2}, {5, -2, 0, 3, -4}}
	} else {
		testLists = [][]int64{{}, {0}, {1}, {2, 1}, {3, 0, 2}, {4, 1, 3, 2}, {5, 2, 0, 3, 4}}
	}
	makeListVal := func(xs []int64) alListVal {
		items := make([]alListVal, len(xs))
		for i, x := range xs {
			items[i] = alListVal{Kind: alLVInt, Int: x, Signed: signed}
		}
		return alListVal{Kind: alLVList, ElemSigned: signed, List: items}
	}
	for _, tl := range testLists {
		lv := makeListVal(tl)
		env := map[string]alListVal{listB.Name: lv}
		res, ok := alEvalLetRecExpr(tel.Conclusion, env, declMap, signed, 128)
		if !ok || res.Kind != alLVBool || !res.Bool {
			return "", false
		}
	}

	// Test helper invariants: length +1 and sum +x.
	var testElems []int64
	if signed {
		testElems = []int64{-3, 0, 1, 4}
	} else {
		testElems = []int64{0, 1, 4}
	}
	lenOK, sumOK := true, true
	for _, el := range testElems {
		ev := alListVal{Kind: alLVInt, Int: el, Signed: signed}
		for _, tl := range testLists {
			lv := makeListVal(tl)
			var callArgs []alListVal
			if helperElemFirst {
				callArgs = []alListVal{ev, lv}
			} else {
				callArgs = []alListVal{lv, ev}
			}
			out, ok := alEvalLetRecCall(helperD, callArgs, declMap, signed, 128)
			if !ok || out.Kind != alLVList {
				return "", false
			}
			if len(out.List) != len(tl)+1 {
				lenOK = false
			}
			var sIn, sOut int64
			for _, v := range tl {
				sIn += v
			}
			for _, v := range out.List {
				sOut += v.Int
			}
			if sOut != el+sIn {
				sumOK = false
			}
		}
	}
	if !lenOK && !sumOK {
		return "", false
	}

	qH := stmtPrefix + helperD.Name
	qG := stmtPrefix + mainD.Name
	vX := fresh("_al_x")
	vY := fresh("_al_y")
	vYs := fresh("_al_ys")
	vIh := fresh("_al_ih")
	vAux := fresh("_al_haux")
	vT := fresh("_al_t")

	callH := fmt.Sprintf("(%s %s %s)", qH, vX, vYs)
	if !helperElemFirst {
		callH = fmt.Sprintf("(%s %s %s)", qH, vYs, vX)
	}
	var auxConjs []string
	if lenOK {
		auxConjs = append(auxConjs, fmt.Sprintf("%s.length = %s.length + 1", callH, vYs))
	}
	if sumOK {
		auxConjs = append(auxConjs, fmt.Sprintf("%s.sum = %s + %s.sum", callH, vX, vYs))
	}
	callG := fmt.Sprintf("(%s %s)", qG, vYs)
	hAuxApp := fmt.Sprintf("%s %s %s", vAux, vX, callG)

	var sb strings.Builder
	fmt.Fprintf(&sb, "intro %s\n", listB.Name)
	fmt.Fprintf(&sb, "have %s : ∀ (%s : %s) (%s : List %s), %s := by\n",
		vAux, vX, elemTy, vYs, elemTy, strings.Join(auxConjs, " ∧ "))
	fmt.Fprintf(&sb, "  intro %s %s\n", vX, vYs)
	fmt.Fprintf(&sb, "  induction %s with\n", vYs)
	fmt.Fprintf(&sb, "  | nil => simp [%s]\n", qH)
	fmt.Fprintf(&sb, "  | cons %s %s %s =>\n", vY, vYs, vIh)
	fmt.Fprintf(&sb, "    simp only [%s]\n", qH)
	fmt.Fprintf(&sb, "    first | (split <;> first | (simp_all; done) | (simp_all; omega)) | (simp_all; done) | (simp_all; omega)\n")
	fmt.Fprintf(&sb, "induction %s with\n", listB.Name)
	fmt.Fprintf(&sb, "| nil => simp [%s]\n", qG)
	fmt.Fprintf(&sb, "| cons %s %s %s =>\n", vX, vYs, vIh)
	fmt.Fprintf(&sb, "  simp only [%s]\n", qG)
	fmt.Fprintf(&sb, "  have %s := %s\n", vT, hAuxApp)
	fmt.Fprintf(&sb, "  first | (simp_all; done) | (simp_all; omega) | (simp_all; grind)")
	return sb.String(), true
}

// alTryTailRecListFold proves invariants of tail-recursive accumulator-passing
// folds `f : List T → T → T` (or `T → List T → T`) with `| [], acc => acc` and
// `| x :: xs, acc => f xs <stepExpr>`.
func alTryTailRecListFold(decls []alLetRecDecl, declMap map[string]alLetRecDecl, tel *alTelescope, stmtPrefix string, fresh func(string) string) (string, bool) {
	if len(tel.Binders) != 2 {
		return "", false
	}
	var listB, accB alBinder
	hasList, hasAcc := false, false
	for _, b := range tel.Binders {
		if b.Type != nil && b.Type.Kind == alTList && b.Type.Elem != nil && b.Type.Elem.Kind == alTPrim {
			listB = b
			hasList = true
		} else if b.Type != nil && b.Type.Kind == alTPrim && (b.Type.Name == "Int" || b.Type.Name == "Nat") {
			accB = b
			hasAcc = true
		} else {
			return "", false
		}
	}
	if !hasList || !hasAcc || listB.Type.Elem.Name != accB.Type.Name {
		return "", false
	}
	elemTy := accB.Type.Name
	signed := elemTy == "Int"

	isListTy := func(t *alType) bool {
		return t != nil && t.Kind == alTList && t.Elem != nil && t.Elem.Kind == alTPrim && t.Elem.Name == elemTy
	}
	isElemTy := func(t *alType) bool {
		return t != nil && t.Kind == alTPrim && t.Name == elemTy
	}

	var targetD alLetRecDecl
	var hdVar, tlVar, accPatVar string
	var stepExpr *alExpr
	listFirst := true
	found := false

	for _, d := range decls {
		if len(d.ArgTypes) != 2 || !isElemTy(d.RetType) || len(d.Clauses) != 2 {
			continue
		}
		var lIdx, aIdx int
		if isListTy(d.ArgTypes[0]) && isElemTy(d.ArgTypes[1]) {
			lIdx, aIdx, listFirst = 0, 1, true
		} else if isElemTy(d.ArgTypes[0]) && isListTy(d.ArgTypes[1]) {
			lIdx, aIdx, listFirst = 1, 0, false
		} else {
			continue
		}
		var nilCl, consCl *alLetRecClause
		for i := range d.Clauses {
			if d.Clauses[i].Pats[lIdx] == "[]" && ValidateLeanIdent(d.Clauses[i].Pats[aIdx]) == nil {
				nilCl = &d.Clauses[i]
			} else if _, _, ok := alParseConsPat(d.Clauses[i].Pats[lIdx]); ok && ValidateLeanIdent(d.Clauses[i].Pats[aIdx]) == nil {
				consCl = &d.Clauses[i]
			}
		}
		if nilCl == nil || consCl == nil {
			continue
		}
		if nilCl.Expr == nil || nilCl.Expr.Kind != alEVar || nilCl.Expr.Name != nilCl.Pats[aIdx] {
			continue
		}
		hd, tl, _ := alParseConsPat(consCl.Pats[lIdx])
		aPat := consCl.Pats[aIdx]
		head, args := alUnapply(consCl.Expr)
		if head == nil || head.Kind != alEVar || head.Name != d.Name || len(args) != 2 {
			continue
		}
		if args[lIdx].Kind != alEVar || args[lIdx].Name != tl {
			continue
		}
		step := args[aIdx]
		if step == nil || alContainsOp(step, d.Name) {
			continue
		}
		targetD = d
		hdVar, tlVar, accPatVar = hd, tl, aPat
		stepExpr = step
		found = true
		break
	}
	if !found {
		return "", false
	}

	// Soundness-check precondition inductivity AND postcondition across test inputs.
	var testLists [][]int64
	var testAccs []int64
	var testElems []int64
	if signed {
		testLists = [][]int64{{}, {0}, {1}, {-1}, {2, -1}, {-3, 2, -1}, {4, -10, 3, 2}, {-5, -2, -1}}
		testAccs = []int64{-3, -1, 0, 1, 2, 5}
		testElems = []int64{-5, -2, -1, 0, 1, 2, 5}
	} else {
		testLists = [][]int64{{}, {0}, {1}, {2, 1}, {3, 0, 2}, {4, 1, 3, 2}}
		testAccs = []int64{0, 1, 2, 5}
		testElems = []int64{0, 1, 2, 5}
	}

	makeListVal := func(xs []int64) alListVal {
		items := make([]alListVal, len(xs))
		for i, x := range xs {
			items[i] = alListVal{Kind: alLVInt, Int: x, Signed: signed}
		}
		return alListVal{Kind: alLVList, ElemSigned: signed, List: items}
	}
	preHolds := func(acc int64) bool {
		env := map[string]alListVal{accB.Name: {Kind: alLVInt, Int: acc, Signed: signed}}
		for _, pr := range tel.Premises {
			v, ok := alEvalLetRecExpr(pr, env, declMap, signed, 64)
			if !ok || v.Kind != alLVBool || !v.Bool {
				return false
			}
		}
		return true
	}

	// Reject preconditions that mention listB (must be pure accumulator invariant)
	// and verify pre(acc) -> pre(step(acc, x)).
	for _, pr := range tel.Premises {
		if alExprContainsVar(pr, listB.Name) {
			return "", false
		}
	}
	satCount := 0
	for _, acc := range testAccs {
		if !preHolds(acc) {
			continue
		}
		satCount++
		for _, el := range testElems {
			stepEnv := map[string]alListVal{
				accPatVar: {Kind: alLVInt, Int: acc, Signed: signed},
				hdVar:     {Kind: alLVInt, Int: el, Signed: signed},
			}
			nxt, ok := alEvalLetRecExpr(stepExpr, stepEnv, declMap, signed, 64)
			if !ok || nxt.Kind != alLVInt || !preHolds(nxt.Int) {
				return "", false
			}
		}
		for _, tl := range testLists {
			env := map[string]alListVal{
				listB.Name: makeListVal(tl),
				accB.Name:  {Kind: alLVInt, Int: acc, Signed: signed},
			}
			res, ok := alEvalLetRecExpr(tel.Conclusion, env, declMap, signed, 128)
			if !ok || res.Kind != alLVBool || !res.Bool {
				return "", false
			}
		}
	}
	if satCount == 0 {
		return "", false
	}

	stepStr, ok := alRenderExprLetRec(stepExpr)
	if !ok {
		return "", false
	}

	// Build generalized lemma `∀ xs acc, pre(acc) → concl` (qualifying targetD with stmtPrefix).
	qF := stmtPrefix + targetD.Name
	ren := map[string]string{targetD.Name: qF}
	var preStrs []string
	for _, pr := range tel.Premises {
		ps, ok := alRenderExprRenamed(pr, ren)
		if !ok {
			return "", false
		}
		preStrs = append(preStrs, ps)
	}
	conclStr, ok := alRenderExprRenamed(tel.Conclusion, ren)
	if !ok {
		return "", false
	}

	var introNames []string
	var preHypNames []string
	for _, item := range tel.Items {
		if !item.IsPremise {
			introNames = append(introNames, item.Binder.Name)
		} else {
			hn := fresh("_al_hp")
			introNames = append(introNames, hn)
			preHypNames = append(preHypNames, hn)
		}
	}

	vGen := fresh("_al_hgen")
	vStep := fresh("_al_hstep")
	vIh := fresh("_al_ih")
	vX := hdVar
	vXs := tlVar
	vAcc := accPatVar
	if vX == vGen || vX == vStep || vX == vIh || vX == targetD.Name {
		return "", false
	}
	if vXs == vGen || vXs == vStep || vXs == vIh || vXs == targetD.Name {
		return "", false
	}
	if vAcc == vGen || vAcc == vStep || vAcc == vIh || vAcc == targetD.Name {
		return "", false
	}

	var genPreHypNames []string
	var genTypeParts []string
	for _, ps := range preStrs {
		genTypeParts = append(genTypeParts, ps)
		genPreHypNames = append(genPreHypNames, fresh("_al_gpre"))
	}
	genTypeParts = append(genTypeParts, conclStr)

	var nilSimps, consSimps []string
	nilSimps = append(nilSimps, qF)
	if strings.Contains(conclStr, "List.sum") {
		nilSimps = append(nilSimps, "List.sum_nil")
		consSimps = append(consSimps, "List.sum_cons")
	}
	if strings.Contains(conclStr, "List.length") {
		nilSimps = append(nilSimps, "List.length_nil")
		consSimps = append(consSimps, "List.length_cons")
	}

	var sb strings.Builder
	fmt.Fprintf(&sb, "intro %s\n", strings.Join(introNames, " "))
	fmt.Fprintf(&sb, "have %s : ∀ (%s : List %s) (%s : %s), %s := by\n",
		vGen, listB.Name, elemTy, accB.Name, elemTy, strings.Join(genTypeParts, " → "))
	fmt.Fprintf(&sb, "  intro %s\n", listB.Name)
	fmt.Fprintf(&sb, "  induction %s with\n", listB.Name)
	if len(genPreHypNames) > 0 {
		fmt.Fprintf(&sb, "  | nil => intro %s %s; simp only [%s]; first | (simp_all; done) | omega | grind\n",
			accB.Name, strings.Join(genPreHypNames, " "), strings.Join(nilSimps, ", "))
	} else {
		fmt.Fprintf(&sb, "  | nil => intro %s; simp only [%s]; first | (simp_all; done) | omega | grind\n",
			accB.Name, strings.Join(nilSimps, ", "))
	}
	preArg := ""
	if len(genPreHypNames) > 0 {
		preArg = " (by first | omega | ((repeat split) <;> omega))"
		if len(genPreHypNames) > 1 {
			parts := make([]string, len(genPreHypNames))
			for i := range parts {
				parts[i] = "(by first | omega | ((repeat split) <;> omega))"
			}
			preArg = " " + strings.Join(parts, " ")
		}
	}
	stepCall := fmt.Sprintf("(%s)", stepStr)
	_ = listFirst
	fmt.Fprintf(&sb, "  | cons %s %s %s =>\n", vX, vXs, vIh)
	if len(genPreHypNames) > 0 {
		fmt.Fprintf(&sb, "    intro %s %s\n", vAcc, strings.Join(genPreHypNames, " "))
	} else {
		fmt.Fprintf(&sb, "    intro %s\n", vAcc)
	}
	fmt.Fprintf(&sb, "    simp only [%s]\n", qF)
	fmt.Fprintf(&sb, "    have %s := %s %s%s\n", vStep, vIh, stepCall, preArg)
	if len(consSimps) > 0 {
		fmt.Fprintf(&sb, "    simp only [%s]\n", strings.Join(consSimps, ", "))
	}
	if stepExpr.Kind == alEIf {
		fmt.Fprintf(&sb, "    split at %s <;> first | (simp_all; done) | (simp_all; omega) | (simp_all; grind)\n", vStep)
	} else {
		fmt.Fprintf(&sb, "    first | (simp_all; done) | (simp_all; omega) | (simp_all; grind)\n")
	}
	if len(preHypNames) > 0 {
		fmt.Fprintf(&sb, "exact %s %s %s %s", vGen, listB.Name, accB.Name, strings.Join(preHypNames, " "))
	} else {
		fmt.Fprintf(&sb, "exact %s %s %s", vGen, listB.Name, accB.Name)
	}
	return sb.String(), true
}

func alRenderExprLetRec(e *alExpr) (string, bool) {
	return alRenderExprRenamed(e, nil)
}

func alRenderExprRenamed(e *alExpr, ren map[string]string) (string, bool) {
	if e == nil {
		return "", false
	}
	switch e.Kind {
	case alEVar:
		if ren != nil {
			if r, ok := ren[e.Name]; ok {
				return r, true
			}
		}
		return e.Name, true
	case alEInt:
		return e.IntVal.String(), true
	case alEBool:
		if e.BoolVal {
			return "true", true
		}
		return "false", true
	case alEUnary:
		a, ok := alRenderExprRenamed(e.Arg, ren)
		if !ok {
			return "", false
		}
		return fmt.Sprintf("(%s %s)", e.Op, a), true
	case alEApp:
		f, okF := alRenderExprRenamed(e.Fn, ren)
		a, okA := alRenderExprRenamed(e.Arg, ren)
		if !okF || !okA {
			return "", false
		}
		return fmt.Sprintf("(%s %s)", f, a), true
	case alEBin:
		l, okL := alRenderExprRenamed(e.Left, ren)
		r, okR := alRenderExprRenamed(e.Right, ren)
		if !okL || !okR {
			return "", false
		}
		return fmt.Sprintf("(%s %s %s)", l, e.Op, r), true
	case alEIf:
		c, okC := alRenderExprRenamed(e.Cond, ren)
		t, okT := alRenderExprRenamed(e.Then, ren)
		el, okE := alRenderExprRenamed(e.Else, ren)
		if !okC || !okT || !okE {
			return "", false
		}
		return fmt.Sprintf("(if %s then %s else %s)", c, t, el), true
	case alEAscribe:
		a, ok := alRenderExprRenamed(e.Arg, ren)
		if !ok || e.TypeAnn == nil {
			return "", false
		}
		return fmt.Sprintf("(%s : %s)", a, e.TypeAnn.String()), true
	default:
		return "", false
	}
}
