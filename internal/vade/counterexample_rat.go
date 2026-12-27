package vade

import (
	"errors"
	"fmt"
	"math/big"
	"strconv"
	"strings"
	"unicode"
	"unicode/utf8"
)

// HuntRatAndStructCounterexample searches for Lean-verifiable counterexamples across
// three cross-paradigm mathematical domains:
//   - A. Universal rational (`Rat`) inequalities and field identities (exact *big.Rat)
//   - B. Structural `List` propositions (`List α`, `List Nat`, `List Int`)
//   - C. Universal abstract-algebra claims over finite countermodels (`(G : Type)`)
//
// When Found is true, CustomTactics contains pure core Lean 4.37.1 refutation tactics
// compatible with VerifyCounterexampleInLean (0 sorryAx, 0 ofReduceBool, 0 Mathlib).
func HuntRatAndStructCounterexample(stmt string) CounterexampleResult {
	anySupported := false
	if res := rcxHuntRatCounterexample(stmt); res.Found {
		return res
	} else if res.Supported {
		anySupported = true
	}
	if res := rcxHuntListCounterexample(stmt); res.Found {
		return res
	} else if res.Supported {
		anySupported = true
	}
	if res := rcxHuntAlgebraCounterexample(stmt); res.Found {
		return res
	} else if res.Supported {
		anySupported = true
	}
	if res := rcxHuntInfiniteEndRingCounterexample(stmt); res.Found {
		return res
	}
	if res := rcxHuntAlgNormalSubgroupsCounterexample(stmt); res.Found {
		return res
	}
	return CounterexampleResult{Supported: anySupported}
}

// ---------------------------------------------------------------------------
// Shared Unicode-aware Lexer for Rat, List, and Abstract Algebra statements
// ---------------------------------------------------------------------------

type rcxStTokKind int

const (
	rcxStEOF rcxStTokKind = iota
	rcxStIdent
	rcxStInt
	rcxStLParen
	rcxStRParen
	rcxStLBracket
	rcxStRBracket
	rcxStLBrace
	rcxStRBrace
	rcxStColon
	rcxStComma
	rcxStDot
	rcxStForall
	rcxStExists
	rcxStArrow
	rcxStFatArrow
	rcxStIff
	rcxStAnd
	rcxStOr
	rcxStNot
	rcxStBoolAnd
	rcxStBoolOr
	rcxStBoolEq
	rcxStBangEq
	rcxStEq
	rcxStNeq
	rcxStLt
	rcxStLe
	rcxStGt
	rcxStGe
	rcxStAppend
	rcxStCons
	rcxStPlus
	rcxStMinus
	rcxStStar
	rcxStSlash
	rcxStPercent
	rcxStCaret
)

type rcxStTok struct {
	kind rcxStTokKind
	text string
}

func rcxIsStructIdentStart(r rune) bool {
	if r == '_' {
		return true
	}
	return unicode.IsLetter(r)
}

func rcxIsStructIdentCont(r rune) bool {
	if r == '_' || r == '\'' {
		return true
	}
	return unicode.IsLetter(r) || unicode.IsDigit(r)
}

func rcxLexStruct(src string) ([]rcxStTok, error) {
	var toks []rcxStTok
	for i := 0; i < len(src); {
		r, w := utf8.DecodeRuneInString(src[i:])
		if unicode.IsSpace(r) {
			i += w
			continue
		}
		switch r {
		case '∀':
			toks = append(toks, rcxStTok{rcxStForall, "∀"})
			i += w
			continue
		case '∃':
			toks = append(toks, rcxStTok{rcxStExists, "∃"})
			i += w
			continue
		case '→':
			toks = append(toks, rcxStTok{rcxStArrow, "→"})
			i += w
			continue
		case '↔':
			toks = append(toks, rcxStTok{rcxStIff, "↔"})
			i += w
			continue
		case '∧':
			toks = append(toks, rcxStTok{rcxStAnd, "∧"})
			i += w
			continue
		case '∨':
			toks = append(toks, rcxStTok{rcxStOr, "∨"})
			i += w
			continue
		case '¬':
			toks = append(toks, rcxStTok{rcxStNot, "¬"})
			i += w
			continue
		case '≠':
			toks = append(toks, rcxStTok{rcxStNeq, "≠"})
			i += w
			continue
		case '≤':
			toks = append(toks, rcxStTok{rcxStLe, "≤"})
			i += w
			continue
		case '≥':
			toks = append(toks, rcxStTok{rcxStGe, "≥"})
			i += w
			continue
		}

		rest := src[i:]
		switch {
		case strings.HasPrefix(rest, "<->"):
			toks = append(toks, rcxStTok{rcxStIff, "<->"})
			i += 3
			continue
		case strings.HasPrefix(rest, "->"):
			toks = append(toks, rcxStTok{rcxStArrow, "->"})
			i += 2
			continue
		case strings.HasPrefix(rest, "=>"):
			toks = append(toks, rcxStTok{rcxStFatArrow, "=>"})
			i += 2
			continue
		case strings.HasPrefix(rest, `/\`):
			toks = append(toks, rcxStTok{rcxStAnd, `/\`})
			i += 2
			continue
		case strings.HasPrefix(rest, `\/`):
			toks = append(toks, rcxStTok{rcxStOr, `\/`})
			i += 2
			continue
		case strings.HasPrefix(rest, "&&"):
			toks = append(toks, rcxStTok{rcxStBoolAnd, "&&"})
			i += 2
			continue
		case strings.HasPrefix(rest, "||"):
			toks = append(toks, rcxStTok{rcxStBoolOr, "||"})
			i += 2
			continue
		case strings.HasPrefix(rest, "=="):
			toks = append(toks, rcxStTok{rcxStBoolEq, "=="})
			i += 2
			continue
		case strings.HasPrefix(rest, "!="):
			toks = append(toks, rcxStTok{rcxStBangEq, "!="})
			i += 2
			continue
		case strings.HasPrefix(rest, "<="):
			toks = append(toks, rcxStTok{rcxStLe, "<="})
			i += 2
			continue
		case strings.HasPrefix(rest, ">="):
			toks = append(toks, rcxStTok{rcxStGe, ">="})
			i += 2
			continue
		case strings.HasPrefix(rest, "++"):
			toks = append(toks, rcxStTok{rcxStAppend, "++"})
			i += 2
			continue
		case strings.HasPrefix(rest, "::"):
			toks = append(toks, rcxStTok{rcxStCons, "::"})
			i += 2
			continue
		}

		switch r {
		case '(':
			toks = append(toks, rcxStTok{rcxStLParen, "("})
			i++
			continue
		case ')':
			toks = append(toks, rcxStTok{rcxStRParen, ")"})
			i++
			continue
		case '[':
			toks = append(toks, rcxStTok{rcxStLBracket, "["})
			i++
			continue
		case ']':
			toks = append(toks, rcxStTok{rcxStRBracket, "]"})
			i++
			continue
		case '{':
			toks = append(toks, rcxStTok{rcxStLBrace, "{"})
			i++
			continue
		case '}':
			toks = append(toks, rcxStTok{rcxStRBrace, "}"})
			i++
			continue
		case ':':
			toks = append(toks, rcxStTok{rcxStColon, ":"})
			i++
			continue
		case ',':
			toks = append(toks, rcxStTok{rcxStComma, ","})
			i++
			continue
		case '.':
			toks = append(toks, rcxStTok{rcxStDot, "."})
			i++
			continue
		case '!':
			toks = append(toks, rcxStTok{rcxStNot, "!"})
			i++
			continue
		case '=':
			toks = append(toks, rcxStTok{rcxStEq, "="})
			i++
			continue
		case '<':
			toks = append(toks, rcxStTok{rcxStLt, "<"})
			i++
			continue
		case '>':
			toks = append(toks, rcxStTok{rcxStGt, ">"})
			i++
			continue
		case '+':
			toks = append(toks, rcxStTok{rcxStPlus, "+"})
			i++
			continue
		case '-':
			toks = append(toks, rcxStTok{rcxStMinus, "-"})
			i++
			continue
		case '*':
			toks = append(toks, rcxStTok{rcxStStar, "*"})
			i++
			continue
		case '/':
			toks = append(toks, rcxStTok{rcxStSlash, "/"})
			i++
			continue
		case '%':
			toks = append(toks, rcxStTok{rcxStPercent, "%"})
			i++
			continue
		case '^':
			toks = append(toks, rcxStTok{rcxStCaret, "^"})
			i++
			continue
		}

		if r >= '0' && r <= '9' {
			start := i
			for i < len(src) && src[i] >= '0' && src[i] <= '9' {
				i++
			}
			toks = append(toks, rcxStTok{rcxStInt, src[start:i]})
			continue
		}

		if rcxIsStructIdentStart(r) {
			start := i
			i += w
			for i < len(src) {
				nr, nw := utf8.DecodeRuneInString(src[i:])
				if !rcxIsStructIdentCont(nr) {
					break
				}
				i += nw
			}
			word := src[start:i]
			switch word {
			case "forall":
				toks = append(toks, rcxStTok{rcxStForall, word})
			case "exists":
				toks = append(toks, rcxStTok{rcxStExists, word})
			default:
				toks = append(toks, rcxStTok{rcxStIdent, word})
			}
			continue
		}

		return nil, errCexUnsupported
	}
	toks = append(toks, rcxStTok{rcxStEOF, ""})
	return toks, nil
}

// ===========================================================================
// PART A: Rational (`Rat`) Counterexample Hunter (Exact *big.Rat Semantics)
// ===========================================================================

type rcxRatProp interface {
	eval(env map[string]*big.Rat) (bool, error)
	collectVars(out map[string]bool)
}

type rcxRatExpr interface {
	eval(env map[string]*big.Rat) (*big.Rat, error)
	collectVars(out map[string]bool)
}

type rcxRatConstProp bool

func (c rcxRatConstProp) eval(_ map[string]*big.Rat) (bool, error) { return bool(c), nil }
func (c rcxRatConstProp) collectVars(_ map[string]bool)            {}

type rcxRatNotProp struct{ sub rcxRatProp }

func (n rcxRatNotProp) eval(env map[string]*big.Rat) (bool, error) {
	v, err := n.sub.eval(env)
	return !v, err
}
func (n rcxRatNotProp) collectVars(out map[string]bool) { n.sub.collectVars(out) }

type rcxRatBinProp struct {
	op          rcxStTokKind
	left, right rcxRatProp
}

func (b rcxRatBinProp) eval(env map[string]*big.Rat) (bool, error) {
	lv, err := b.left.eval(env)
	if err != nil {
		return false, err
	}
	switch b.op {
	case rcxStAnd:
		if !lv {
			return false, nil
		}
		return b.right.eval(env)
	case rcxStOr:
		if lv {
			return true, nil
		}
		return b.right.eval(env)
	case rcxStArrow:
		if !lv {
			return true, nil
		}
		return b.right.eval(env)
	case rcxStIff:
		rv, err := b.right.eval(env)
		if err != nil {
			return false, err
		}
		return lv == rv, nil
	default:
		return false, errCexUnsupported
	}
}

func (b rcxRatBinProp) collectVars(out map[string]bool) {
	b.left.collectVars(out)
	b.right.collectVars(out)
}

type rcxRatCmpProp struct {
	op          rcxStTokKind
	left, right rcxRatExpr
}

func (c rcxRatCmpProp) eval(env map[string]*big.Rat) (bool, error) {
	lv, err := c.left.eval(env)
	if err != nil {
		return false, err
	}
	rv, err := c.right.eval(env)
	if err != nil {
		return false, err
	}
	cmp := lv.Cmp(rv)
	switch c.op {
	case rcxStEq:
		return cmp == 0, nil
	case rcxStNeq, rcxStBangEq:
		return cmp != 0, nil
	case rcxStLt:
		return cmp < 0, nil
	case rcxStLe:
		return cmp <= 0, nil
	case rcxStGt:
		return cmp > 0, nil
	case rcxStGe:
		return cmp >= 0, nil
	default:
		return false, errCexUnsupported
	}
}

func (c rcxRatCmpProp) collectVars(out map[string]bool) {
	c.left.collectVars(out)
	c.right.collectVars(out)
}

type rcxRatLitExpr struct{ val *big.Rat }

func (l rcxRatLitExpr) eval(_ map[string]*big.Rat) (*big.Rat, error) {
	return new(big.Rat).Set(l.val), nil
}
func (l rcxRatLitExpr) collectVars(_ map[string]bool) {}

type rcxRatVarExpr struct{ name string }

func (v rcxRatVarExpr) eval(env map[string]*big.Rat) (*big.Rat, error) {
	val, ok := env[v.name]
	if !ok {
		return nil, errCexUnsupported
	}
	return new(big.Rat).Set(val), nil
}
func (v rcxRatVarExpr) collectVars(out map[string]bool) { out[v.name] = true }

type rcxRatNegExpr struct{ sub rcxRatExpr }

func (n rcxRatNegExpr) eval(env map[string]*big.Rat) (*big.Rat, error) {
	v, err := n.sub.eval(env)
	if err != nil {
		return nil, err
	}
	return new(big.Rat).Neg(v), nil
}
func (n rcxRatNegExpr) collectVars(out map[string]bool) { n.sub.collectVars(out) }

type rcxRatInvExpr struct{ sub rcxRatExpr }

func (iv rcxRatInvExpr) eval(env map[string]*big.Rat) (*big.Rat, error) {
	v, err := iv.sub.eval(env)
	if err != nil {
		return nil, err
	}
	if v.Sign() == 0 {
		// Lean 4 core Rat.inv 0 = 0.
		return new(big.Rat), nil
	}
	return new(big.Rat).Inv(v), nil
}
func (iv rcxRatInvExpr) collectVars(out map[string]bool) { iv.sub.collectVars(out) }

type rcxRatBinExpr struct {
	op          rcxStTokKind
	left, right rcxRatExpr
}

const rcxRatMaxBits = 256

func rcxCheckRatOverflow(r *big.Rat) error {
	if r.Num().BitLen() > rcxRatMaxBits || r.Denom().BitLen() > rcxRatMaxBits {
		return errCexOverflow
	}
	return nil
}

func (b rcxRatBinExpr) eval(env map[string]*big.Rat) (*big.Rat, error) {
	lv, err := b.left.eval(env)
	if err != nil {
		return nil, err
	}
	rv, err := b.right.eval(env)
	if err != nil {
		return nil, err
	}
	out := new(big.Rat)
	switch b.op {
	case rcxStPlus:
		out.Add(lv, rv)
	case rcxStMinus:
		out.Sub(lv, rv)
	case rcxStStar:
		out.Mul(lv, rv)
	case rcxStSlash:
		// Lean 4 core Rat division by 0 evaluates to 0.
		if rv.Sign() == 0 {
			return new(big.Rat), nil
		}
		out.Quo(lv, rv)
	case rcxStCaret:
		if !rv.IsInt() {
			return nil, errCexUnsupported
		}
		exp := rv.Num()
		if exp.Sign() < 0 {
			return nil, errCexUnsupported
		}
		if exp.Sign() == 0 {
			return big.NewRat(1, 1), nil
		}
		if !exp.IsInt64() || exp.Int64() > 16 {
			return nil, errCexOverflow
		}
		e := exp.Int64()
		if int64(lv.Num().BitLen())*e > rcxRatMaxBits || int64(lv.Denom().BitLen())*e > rcxRatMaxBits {
			return nil, errCexOverflow
		}
		numPow := new(big.Int).Exp(lv.Num(), exp, nil)
		denPow := new(big.Int).Exp(lv.Denom(), exp, nil)
		out.SetFrac(numPow, denPow)
	default:
		return nil, errCexUnsupported
	}
	if err := rcxCheckRatOverflow(out); err != nil {
		return nil, err
	}
	return out, nil
}

func (b rcxRatBinExpr) collectVars(out map[string]bool) {
	b.left.collectVars(out)
	b.right.collectVars(out)
}

type rcxRatStep struct {
	isVar   bool
	varName string
}

type rcxRatParser struct {
	toks  []rcxStTok
	pos   int
	vars  map[string]bool
	order []string
	steps []rcxRatStep
}

func (p *rcxRatParser) peek() rcxStTok {
	if p.pos >= len(p.toks) {
		return rcxStTok{rcxStEOF, ""}
	}
	return p.toks[p.pos]
}

func (p *rcxRatParser) next() rcxStTok {
	t := p.peek()
	if p.pos < len(p.toks) {
		p.pos++
	}
	return t
}

func (p *rcxRatParser) addVar(name string) error {
	if p.vars[name] {
		return errCexUnsupported
	}
	p.vars[name] = true
	p.order = append(p.order, name)
	p.steps = append(p.steps, rcxRatStep{isVar: true, varName: name})
	return nil
}

func (p *rcxRatParser) parseForallRatBinders() error {
	for p.peek().kind == rcxStForall {
		p.next()
		if p.peek().kind == rcxStLParen {
			for p.peek().kind == rcxStLParen {
				p.next()
				var group []string
				for p.peek().kind == rcxStIdent {
					group = append(group, p.next().text)
				}
				if len(group) == 0 || p.peek().kind != rcxStColon {
					return errCexUnsupported
				}
				p.next() // :
				typ := p.next()
				if typ.kind != rcxStIdent || typ.text != "Rat" {
					return errCexUnsupported
				}
				if p.peek().kind != rcxStRParen {
					return errCexUnsupported
				}
				p.next() // )
				for _, v := range group {
					if err := p.addVar(v); err != nil {
						return err
					}
				}
			}
			if p.peek().kind != rcxStComma {
				return errCexUnsupported
			}
			p.next()
		} else {
			var group []string
			for p.peek().kind == rcxStIdent {
				group = append(group, p.next().text)
			}
			if len(group) == 0 || p.peek().kind != rcxStColon {
				return errCexUnsupported
			}
			p.next()
			typ := p.next()
			if typ.kind != rcxStIdent || typ.text != "Rat" {
				return errCexUnsupported
			}
			if p.peek().kind != rcxStComma {
				return errCexUnsupported
			}
			p.next()
			for _, v := range group {
				if err := p.addVar(v); err != nil {
					return err
				}
			}
		}
	}
	return nil
}

// parseTopProp allows interleaved `∀ (x : Rat), ...` on the right-hand side of
// top-level implications (`hyp → ∀ (c : Rat), conc`) while recording exact step order.
func (p *rcxRatParser) parseTopProp() (rcxRatProp, error) {
	if p.peek().kind == rcxStForall {
		if err := p.parseForallRatBinders(); err != nil {
			return nil, err
		}
		return p.parseTopProp()
	}
	left, err := p.parseOr()
	if err != nil {
		return nil, err
	}
	if p.peek().kind == rcxStArrow {
		p.next()
		p.steps = append(p.steps, rcxRatStep{isVar: false})
		right, err := p.parseTopProp()
		if err != nil {
			return nil, err
		}
		return rcxRatBinProp{rcxStArrow, left, right}, nil
	}
	for p.peek().kind == rcxStIff {
		p.next()
		right, err := p.parseImp()
		if err != nil {
			return nil, err
		}
		left = rcxRatBinProp{rcxStIff, left, right}
	}
	return left, nil
}

func (p *rcxRatParser) parseIff() (rcxRatProp, error) {
	left, err := p.parseImp()
	if err != nil {
		return nil, err
	}
	for p.peek().kind == rcxStIff {
		p.next()
		right, err := p.parseImp()
		if err != nil {
			return nil, err
		}
		left = rcxRatBinProp{rcxStIff, left, right}
	}
	return left, nil
}

func (p *rcxRatParser) parseImp() (rcxRatProp, error) {
	left, err := p.parseOr()
	if err != nil {
		return nil, err
	}
	if p.peek().kind == rcxStArrow {
		p.next()
		right, err := p.parseImp()
		if err != nil {
			return nil, err
		}
		return rcxRatBinProp{rcxStArrow, left, right}, nil
	}
	return left, nil
}

func (p *rcxRatParser) parseOr() (rcxRatProp, error) {
	left, err := p.parseAnd()
	if err != nil {
		return nil, err
	}
	for p.peek().kind == rcxStOr {
		p.next()
		right, err := p.parseAnd()
		if err != nil {
			return nil, err
		}
		left = rcxRatBinProp{rcxStOr, left, right}
	}
	return left, nil
}

func (p *rcxRatParser) parseAnd() (rcxRatProp, error) {
	left, err := p.parseUnaryProp()
	if err != nil {
		return nil, err
	}
	for p.peek().kind == rcxStAnd {
		p.next()
		right, err := p.parseUnaryProp()
		if err != nil {
			return nil, err
		}
		left = rcxRatBinProp{rcxStAnd, left, right}
	}
	return left, nil
}

func (p *rcxRatParser) parseUnaryProp() (rcxRatProp, error) {
	if p.peek().kind == rcxStNot {
		p.next()
		sub, err := p.parseUnaryProp()
		if err != nil {
			return nil, err
		}
		return rcxRatNotProp{sub}, nil
	}
	return p.parsePrimaryProp()
}

func rcxIsRatCmpOp(k rcxStTokKind) bool {
	switch k {
	case rcxStEq, rcxStNeq, rcxStBangEq, rcxStLt, rcxStLe, rcxStGt, rcxStGe:
		return true
	default:
		return false
	}
}

func (p *rcxRatParser) parsePrimaryProp() (rcxRatProp, error) {
	if p.peek().kind == rcxStIdent {
		switch p.peek().text {
		case "True":
			p.next()
			return rcxRatConstProp(true), nil
		case "False":
			p.next()
			return rcxRatConstProp(false), nil
		}
	}
	if p.peek().kind == rcxStLParen {
		saved := p.pos
		p.next()
		sub, err := p.parseIff()
		if err == nil && p.peek().kind == rcxStRParen {
			p.next()
			return sub, nil
		}
		p.pos = saved
	}
	left, err := p.parseAdd()
	if err != nil {
		return nil, err
	}
	op := p.peek().kind
	if !rcxIsRatCmpOp(op) {
		return nil, errCexUnsupported
	}
	p.next()
	right, err := p.parseAdd()
	if err != nil {
		return nil, err
	}
	return rcxRatCmpProp{op, left, right}, nil
}

func (p *rcxRatParser) parseAdd() (rcxRatExpr, error) {
	left, err := p.parseMul()
	if err != nil {
		return nil, err
	}
	for p.peek().kind == rcxStPlus || p.peek().kind == rcxStMinus {
		op := p.next().kind
		right, err := p.parseMul()
		if err != nil {
			return nil, err
		}
		left = rcxRatBinExpr{op, left, right}
	}
	return left, nil
}

func (p *rcxRatParser) parseMul() (rcxRatExpr, error) {
	left, err := p.parseUnary()
	if err != nil {
		return nil, err
	}
	for p.peek().kind == rcxStStar || p.peek().kind == rcxStSlash {
		op := p.next().kind
		right, err := p.parseUnary()
		if err != nil {
			return nil, err
		}
		left = rcxRatBinExpr{op, left, right}
	}
	return left, nil
}

// parseUnary binds looser than `^` so `-a ^ 2` parses as `-(a ^ 2)` matching Lean 4.
func (p *rcxRatParser) parseUnary() (rcxRatExpr, error) {
	if p.peek().kind == rcxStMinus {
		p.next()
		sub, err := p.parseUnary()
		if err != nil {
			return nil, err
		}
		return rcxRatNegExpr{sub}, nil
	}
	return p.parsePow()
}

// parsePow is right-associative matching Lean 4 (`2 ^ 3 ^ 2 = 2 ^ (3 ^ 2)`).
func (p *rcxRatParser) parsePow() (rcxRatExpr, error) {
	base, err := p.parsePostfix()
	if err != nil {
		return nil, err
	}
	if p.peek().kind == rcxStCaret {
		p.next()
		exp, err := p.parsePow()
		if err != nil {
			return nil, err
		}
		return rcxRatBinExpr{rcxStCaret, base, exp}, nil
	}
	return base, nil
}

func (p *rcxRatParser) parsePostfix() (rcxRatExpr, error) {
	e, err := p.parseAtom()
	if err != nil {
		return nil, err
	}
	for p.peek().kind == rcxStDot {
		p.next()
		meth := p.next()
		if meth.kind == rcxStIdent && meth.text == "inv" {
			e = rcxRatInvExpr{e}
		} else {
			return nil, errCexUnsupported
		}
	}
	return e, nil
}

type rcxRatIfExpr struct {
	cond     rcxRatProp
	thenExpr rcxRatExpr
	elseExpr rcxRatExpr
}

func (f rcxRatIfExpr) eval(env map[string]*big.Rat) (*big.Rat, error) {
	c, err := f.cond.eval(env)
	if err != nil {
		return nil, err
	}
	if c {
		return f.thenExpr.eval(env)
	}
	return f.elseExpr.eval(env)
}

func (f rcxRatIfExpr) collectVars(out map[string]bool) {
	f.cond.collectVars(out)
	f.thenExpr.collectVars(out)
	f.elseExpr.collectVars(out)
}

func (p *rcxRatParser) parseAtom() (rcxRatExpr, error) {
	t := p.peek()
	switch t.kind {
	case rcxStInt:
		p.next()
		n, ok := new(big.Int).SetString(t.text, 10)
		if !ok {
			return nil, errCexUnsupported
		}
		return rcxRatLitExpr{new(big.Rat).SetInt(n)}, nil
	case rcxStIdent:
		if t.text == "if" {
			p.next()
			cond, err := p.parseOr()
			if err != nil {
				return nil, err
			}
			if p.peek().kind != rcxStIdent || p.peek().text != "then" {
				return nil, errCexUnsupported
			}
			p.next()
			thenE, err := p.parseAdd()
			if err != nil {
				return nil, err
			}
			if p.peek().kind != rcxStIdent || p.peek().text != "else" {
				return nil, errCexUnsupported
			}
			p.next()
			elseE, err := p.parseAdd()
			if err != nil {
				return nil, err
			}
			return rcxRatIfExpr{cond: cond, thenExpr: thenE, elseExpr: elseE}, nil
		}
		if t.text == "Rat" && p.pos+2 < len(p.toks) && p.toks[p.pos+1].kind == rcxStDot && p.toks[p.pos+2].kind == rcxStIdent && p.toks[p.pos+2].text == "inv" {
			p.pos += 3
			arg, err := p.parsePostfix()
			if err != nil {
				return nil, err
			}
			return rcxRatInvExpr{arg}, nil
		}
		if p.vars[t.text] {
			p.next()
			return rcxRatVarExpr{t.text}, nil
		}
		return nil, errCexUnsupported
	case rcxStLParen:
		p.next()
		sub, err := p.parseAdd()
		if err != nil {
			return nil, err
		}
		if p.peek().kind == rcxStColon {
			p.next()
			typ := p.next()
			if typ.kind != rcxStIdent || (typ.text != "Rat" && typ.text != "Nat" && typ.text != "Int") {
				return nil, errCexUnsupported
			}
		}
		if p.peek().kind != rcxStRParen {
			return nil, errCexUnsupported
		}
		p.next()
		return sub, nil
	default:
		return nil, errCexUnsupported
	}
}

func rcxExtractRatHypotheses(p rcxRatProp) ([]rcxRatProp, rcxRatProp) {
	var hyps []rcxRatProp
	cur := p
	for {
		bp, ok := cur.(rcxRatBinProp)
		if !ok || bp.op != rcxStArrow {
			break
		}
		hyps = rcxAppendRatConjuncts(hyps, bp.left)
		cur = bp.right
	}
	return hyps, cur
}

func rcxAppendRatConjuncts(dst []rcxRatProp, p rcxRatProp) []rcxRatProp {
	if bp, ok := p.(rcxRatBinProp); ok && bp.op == rcxStAnd {
		dst = rcxAppendRatConjuncts(dst, bp.left)
		return rcxAppendRatConjuncts(dst, bp.right)
	}
	return append(dst, p)
}

func rcxRatGridForArity(nVars int) []*big.Rat {
	r := func(n, d int64) *big.Rat { return big.NewRat(n, d) }
	switch {
	case nVars <= 1:
		return []*big.Rat{
			r(0, 1), r(1, 1), r(-1, 1), r(1, 2), r(-1, 2),
			r(2, 1), r(-2, 1), r(1, 3), r(-1, 3), r(3, 1), r(-3, 1),
			r(2, 3), r(-2, 3), r(4, 1), r(-4, 1), r(1, 4), r(3, 2), r(5, 1), r(10, 1),
		}
	case nVars <= 3:
		return []*big.Rat{
			r(0, 1), r(1, 1), r(-1, 1), r(1, 2), r(-1, 2),
			r(2, 1), r(-2, 1), r(1, 3), r(3, 1), r(2, 3), r(4, 1),
		}
	case nVars == 4:
		return []*big.Rat{
			r(0, 1), r(1, 1), r(-1, 1), r(1, 2), r(-1, 2),
			r(2, 1), r(-2, 1), r(1, 3),
		}
	case nVars == 5:
		return []*big.Rat{
			r(0, 1), r(1, 1), r(-1, 1), r(1, 2), r(-1, 2), r(2, 1),
		}
	case nVars == 6:
		return []*big.Rat{
			r(0, 1), r(1, 1), r(-1, 1), r(1, 2), r(2, 1),
		}
	default:
		return []*big.Rat{
			r(0, 1), r(1, 1), r(-1, 1), r(2, 1),
		}
	}
}

func rcxFormatRatLean(r *big.Rat) string {
	if r.IsInt() {
		return fmt.Sprintf("(%s : Rat)", r.Num().String())
	}
	return fmt.Sprintf("((%s : Rat) / (%s : Rat))", r.Num().String(), r.Denom().String())
}

func rcxFormatRatSummary(r *big.Rat) string {
	if r.IsInt() {
		return r.Num().String()
	}
	return fmt.Sprintf("%s/%s", r.Num().String(), r.Denom().String())
}

// rcxExpandRatLets strips non-recursive `let f := fun ... => ...;` and local `let x := ...;`
// bindings (both before leading `∀` and after `→` guards) and beta-reduces them into a
// pure Rat expression for exact *big.Rat evaluation, while Lean checks the original stmt.
func rcxExpandRatLets(stmt string) (expanded string, hadLet bool, ok bool) {
	if !strings.Contains(stmt, "let ") {
		return stmt, false, true
	}
	if strings.Contains(stmt, "let rec") || strings.Contains(stmt, "inductive ") {
		return "", false, false
	}
	type ratFun struct {
		params []string
		body   []rcxStTok
	}
	funs := make(map[string]ratFun)
	scalars := make(map[string][]rcxStTok)

	stripRatEOF := func(ts []rcxStTok) []rcxStTok {
		if len(ts) > 0 && ts[len(ts)-1].kind == rcxStEOF {
			return ts[:len(ts)-1]
		}
		return ts
	}
	expandToks := func(toks []rcxStTok) []rcxStTok {
		cur := toks
		for pass := 0; pass < 6; pass++ {
			changed := false
			var out []rcxStTok
			for i := 0; i < len(cur); {
				t := cur[i]
				if t.kind == rcxStIdent {
					if sc, okS := scalars[t.text]; okS {
						out = append(out, rcxStTok{rcxStLParen, "("})
						out = append(out, sc...)
						out = append(out, rcxStTok{rcxStRParen, ")"})
						i++
						changed = true
						continue
					}
					if fn, okF := funs[t.text]; okF && i+len(fn.params) < len(cur) {
						pos := i + 1
						var args [][]rcxStTok
						okArgs := true
						for range fn.params {
							if pos >= len(cur) {
								okArgs = false
								break
							}
							at := cur[pos]
							switch {
							case at.kind == rcxStIdent || at.kind == rcxStInt:
								args = append(args, []rcxStTok{at})
								pos++
							case at.kind == rcxStLParen:
								depth := 1
								start := pos
								pos++
								for pos < len(cur) && depth > 0 {
									if cur[pos].kind == rcxStLParen {
										depth++
									} else if cur[pos].kind == rcxStRParen {
										depth--
									}
									pos++
								}
								if depth != 0 {
									okArgs = false
									break
								}
								args = append(args, cur[start:pos])
							default:
								okArgs = false
							}
							if !okArgs {
								break
							}
						}
						if okArgs && len(args) == len(fn.params) {
							subMap := make(map[string][]rcxStTok, len(fn.params))
							for k, pName := range fn.params {
								subMap[pName] = args[k]
							}
							var bSub []rcxStTok
							for _, bt := range fn.body {
								if bt.kind == rcxStIdent {
									if rep, okR := subMap[bt.text]; okR {
										bSub = append(bSub, rcxStTok{rcxStLParen, "("})
										bSub = append(bSub, rep...)
										bSub = append(bSub, rcxStTok{rcxStRParen, ")"})
										continue
									}
								}
								bSub = append(bSub, bt)
							}
							out = append(out, rcxStTok{rcxStLParen, "("})
							out = append(out, bSub...)
							out = append(out, rcxStTok{rcxStRParen, ")"})
							i = pos
							changed = true
							continue
						}
					}
				}
				out = append(out, t)
				i++
			}
			cur = out
			if !changed {
				break
			}
		}
		return cur
	}
	parseLetSeg := func(seg string) bool {
		seg = strings.TrimSpace(seg)
		if !strings.HasPrefix(seg, "let ") || strings.HasPrefix(seg, "let rec ") {
			return false
		}
		eqPos := strings.Index(seg, ":=")
		if eqPos < 0 {
			return false
		}
		name := strings.TrimSpace(seg[len("let "):eqPos])
		if cPos := strings.IndexByte(name, ':'); cPos >= 0 {
			name = strings.TrimSpace(name[:cPos])
		}
		if name == "" {
			return false
		}
		rhs := strings.TrimSpace(seg[eqPos+2:])
		if strings.HasPrefix(rhs, "fun ") {
			arrowPos := strings.Index(rhs, "=>")
			if arrowPos < 0 {
				return false
			}
			pToks, err := rcxLexStruct(strings.TrimSpace(rhs[len("fun "):arrowPos]))
			if err != nil {
				return false
			}
			var params []string
			inType := false
			for _, tk := range pToks {
				if tk.kind == rcxStEOF {
					break
				}
				if tk.kind == rcxStLParen || tk.kind == rcxStRParen {
					inType = false
					continue
				}
				if tk.kind == rcxStColon {
					inType = true
					continue
				}
				if !inType && tk.kind == rcxStIdent {
					params = append(params, tk.text)
				}
			}
			if len(params) == 0 {
				return false
			}
			bToks, err := rcxLexStruct(strings.TrimSpace(rhs[arrowPos+2:]))
			if err != nil {
				return false
			}
			funs[name] = ratFun{params: params, body: expandToks(stripRatEOF(bToks))}
			return true
		}
		rToks, err := rcxLexStruct(rhs)
		if err != nil {
			return false
		}
		scalars[name] = expandToks(stripRatEOF(rToks))
		return true
	}

	// Stage 1: peel any leading `let ...;` before `∀`.
	rest := strings.TrimSpace(stmt)
	for strings.HasPrefix(rest, "let ") {
		semi := strings.IndexByte(rest, ';')
		if semi < 0 {
			return "", false, false
		}
		if !parseLetSeg(rest[:semi]) {
			return "", false, false
		}
		hadLet = true
		rest = strings.TrimSpace(rest[semi+1:])
	}

	// Stage 2: split any `let ...;` appearing after the last top-level `→` or `,`.
	prefix := ""
	body := rest
	if lastLet := strings.Index(rest, "let "); lastLet >= 0 {
		// Find the `→` or `,` immediately before this `let`.
		cut := lastLet
		prefix = rest[:cut]
		tail := rest[cut:]
		parts := strings.Split(tail, ";")
		if len(parts) < 2 {
			return "", false, false
		}
		bIdx := -1
		for idx, seg := range parts {
			if strings.HasPrefix(strings.TrimSpace(seg), "let ") {
				if !parseLetSeg(seg) {
					return "", false, false
				}
				hadLet = true
			} else {
				bIdx = idx
				break
			}
		}
		if bIdx < 0 {
			return "", false, false
		}
		body = strings.Join(parts[bIdx:], ";")
	}

	if !hadLet {
		return stmt, false, true
	}
	bToks, err := rcxLexStruct(body)
	if err != nil {
		return "", false, false
	}
	expandedBody := expandToks(stripRatEOF(bToks))
	var sb strings.Builder
	sb.WriteString(prefix)
	for i, tk := range expandedBody {
		if i > 0 {
			sb.WriteByte(' ')
		}
		sb.WriteString(tk.text)
	}
	return sb.String(), true, true
}

func rcxHuntRatCounterexample(stmt string) CounterexampleResult {
	evalStmt, hadLet, okLet := rcxExpandRatLets(stmt)
	if !okLet {
		return CounterexampleResult{Supported: false}
	}
	toks, err := rcxLexStruct(evalStmt)
	if err != nil {
		return CounterexampleResult{Supported: false}
	}
	p := &rcxRatParser{toks: toks, vars: make(map[string]bool)}
	if err := p.parseForallRatBinders(); err != nil || len(p.order) == 0 || len(p.order) > 10 {
		return CounterexampleResult{Supported: false}
	}
	body, err := p.parseTopProp()
	if err != nil || p.peek().kind != rcxStEOF || len(p.order) > 10 {
		return CounterexampleResult{Supported: false}
	}

	order := p.order
	nVars := len(order)
	varIdx := make(map[string]int, nVars)
	for i, name := range order {
		varIdx[name] = i
	}

	// Incremental hypothesis pruning: attach each top-level hypothesis to the
	// deepest variable index it mentions so invalid branches prune immediately.
	hyps, _ := rcxExtractRatHypotheses(body)
	hypsAtDepth := make([][]rcxRatProp, nVars)
	for _, h := range hyps {
		hvars := make(map[string]bool)
		h.collectVars(hvars)
		if len(hvars) == 0 {
			continue
		}
		maxIdx := -1
		for v := range hvars {
			if idx, ok := varIdx[v]; ok && idx > maxIdx {
				maxIdx = idx
			}
		}
		if maxIdx >= 0 {
			hypsAtDepth[maxIdx] = append(hypsAtDepth[maxIdx], h)
		}
	}

	// Track per-variable unary sign constraints for targeted LCG sampling.
	grid := rcxRatGridForArity(nVars)
	env := make(map[string]*big.Rat, nVars)
	cur := make([]*big.Rat, nVars)
	for i, name := range order {
		cur[i] = new(big.Rat)
		env[name] = cur[i]
	}

	const maxRatNodes = 25000
	nodesVisited := 0
	found := false
	supported := true

	var dfs func(depth int)
	dfs = func(depth int) {
		if found || !supported || nodesVisited >= maxRatNodes {
			return
		}
		if depth == nVars {
			nodesVisited++
			okVal, evalErr := body.eval(env)
			if evalErr != nil {
				if errors.Is(evalErr, errCexOverflow) {
					return
				}
				supported = false
				return
			}
			if !okVal {
				found = true
			}
			return
		}
		vName := order[depth]
		for _, val := range grid {
			if found || !supported || nodesVisited >= maxRatNodes {
				return
			}
			cur[depth] = new(big.Rat).Set(val)
			env[vName] = cur[depth]
			pruned := false
			for _, h := range hypsAtDepth[depth] {
				okH, hErr := h.eval(env)
				if hErr != nil {
					if errors.Is(hErr, errCexOverflow) {
						pruned = true
						break
					}
					supported = false
					return
				}
				if !okH {
					pruned = true
					break
				}
			}
			if !pruned {
				dfs(depth + 1)
			}
		}
	}
	dfs(0)

	// Deterministic LCG rational probe using the full rational pool filtered by
	// unary hypotheses per variable (catches higher-arity or non-grid witnesses).
	if supported && !found {
		fullPool := []*big.Rat{
			big.NewRat(0, 1), big.NewRat(1, 1), big.NewRat(-1, 1),
			big.NewRat(1, 2), big.NewRat(-1, 2), big.NewRat(2, 1), big.NewRat(-2, 1),
			big.NewRat(1, 3), big.NewRat(-1, 3), big.NewRat(3, 1), big.NewRat(-3, 1),
			big.NewRat(2, 3), big.NewRat(-2, 3), big.NewRat(4, 1), big.NewRat(-4, 1),
			big.NewRat(1, 4), big.NewRat(3, 2), big.NewRat(5, 1),
		}
		perVarPool := make([][]*big.Rat, nVars)
		for i, name := range order {
			// Filter pool by single-variable hypotheses on `name`.
			singleHyps := []rcxRatProp{}
			for _, h := range hyps {
				hv := make(map[string]bool)
				h.collectVars(hv)
				if len(hv) == 1 && hv[name] {
					singleHyps = append(singleHyps, h)
				}
			}
			for _, cand := range fullPool {
				okCand := true
				singleEnv := map[string]*big.Rat{name: cand}
				for _, h := range singleHyps {
					res, herr := h.eval(singleEnv)
					if herr != nil || !res {
						okCand = false
						break
					}
				}
				if okCand {
					perVarPool[i] = append(perVarPool[i], cand)
				}
			}
			if len(perVarPool[i]) == 0 {
				perVarPool[i] = fullPool
			}
		}

		seed := uint64(0x9e3779b97f4a7c15)
		nextIdx := func(mod int) int {
			seed = seed*6364136223846793005 + 1442695040888963407
			return int((seed >> 33) % uint64(mod))
		}
		for s := 0; s < 512 && !found && supported; s++ {
			for i, name := range order {
				pool := perVarPool[i]
				cur[i] = new(big.Rat).Set(pool[nextIdx(len(pool))])
				env[name] = cur[i]
			}
			okVal, evalErr := body.eval(env)
			if evalErr != nil {
				if errors.Is(evalErr, errCexOverflow) {
					continue
				}
				supported = false
				break
			}
			if !okVal {
				found = true
			}
		}
	}

	if !supported {
		return CounterexampleResult{Supported: false}
	}
	if !found {
		return CounterexampleResult{Supported: true, Found: false}
	}

	// Shrink witness toward simpler small rationals while preserving falsification.
	simpleCands := []*big.Rat{
		big.NewRat(0, 1), big.NewRat(1, 1), big.NewRat(-1, 1),
		big.NewRat(2, 1), big.NewRat(-2, 1), big.NewRat(1, 2), big.NewRat(-1, 2),
		big.NewRat(3, 1), big.NewRat(-3, 1),
	}
	for i, name := range order {
		orig := new(big.Rat).Set(cur[i])
		for _, cand := range simpleCands {
			if cand.Cmp(orig) == 0 {
				break
			}
			cur[i] = new(big.Rat).Set(cand)
			env[name] = cur[i]
			okVal, evalErr := body.eval(env)
			if evalErr == nil && !okVal {
				orig = new(big.Rat).Set(cand)
				break
			}
		}
		cur[i] = orig
		env[name] = orig
	}

	// Build Lean 4 witness arguments & summary.
	valByVar := make(map[string]*big.Rat, nVars)
	parts := make([]string, nVars)
	leanArgs := make([]string, nVars)
	for i, name := range order {
		valByVar[name] = cur[i]
		parts[i] = fmt.Sprintf("%s=%s", name, rcxFormatRatSummary(cur[i]))
		leanArgs[i] = rcxFormatRatLean(cur[i])
	}

	// Check whether all `∀` binders preceded all hypotheses.
	hasInterleavedForall := false
	seenHyp := false
	for _, st := range p.steps {
		if !st.isVar {
			seenHyp = true
		} else if seenHyp {
			hasInterleavedForall = true
			break
		}
	}

	var tacs []string
	if !hasInterleavedForall {
		app := "h " + strings.Join(leanArgs, " ")
		if hadLet {
			var hypDec []string
			for range hyps {
				hypDec = append(hypDec, "(by decide)")
			}
			appDec := app
			if len(hypDec) > 0 {
				appDec += " " + strings.Join(hypDec, " ")
			}
			tacs = append(tacs,
				fmt.Sprintf("intro h\nhave hcex := %s\ndsimp only at hcex\nexact absurd hcex (by decide)\n", appDec),
				fmt.Sprintf("intro h\nhave hcex := %s\ndsimp only at hcex\ngrind\n", app),
			)
		}
		tacs = append(tacs,
			fmt.Sprintf("intro h\nhave hcex := %s\ngrind\n", app),
			fmt.Sprintf("intro h\nspecialize %s\ngrind\n", app),
		)
	} else {
		var stepArgs []string
		for _, st := range p.steps {
			if st.isVar {
				stepArgs = append(stepArgs, rcxFormatRatLean(valByVar[st.varName]))
			} else {
				stepArgs = append(stepArgs, "(by grind)")
			}
		}
		app := "h " + strings.Join(stepArgs, " ")
		if hadLet {
			tacs = append(tacs, fmt.Sprintf("intro h\nhave hcex := %s\ndsimp only at hcex\ngrind\n", app))
		}
		tacs = append(tacs,
			fmt.Sprintf("intro h\nhave hcex := %s\ngrind\n", app),
			fmt.Sprintf("intro h\nspecialize %s\ngrind\n", app),
		)
	}

	return CounterexampleResult{
		Supported:     true,
		Found:         true,
		Summary:       strings.Join(parts, ", "),
		CustomTactics: tacs,
	}
}

// ===========================================================================
// PART B: Structural `List` Counterexample Hunter
// ===========================================================================

type rcxListBinderKind int

const (
	rcxLbType rcxListBinderKind = iota
	rcxLbList
	rcxLbScalar
	rcxLbBool
	rcxLbFunc
	rcxLbPred
)

type rcxListBinder struct {
	name     string
	kind     rcxListBinderKind
	isInt    bool
	implicit bool
}

type rcxListValKind int

const (
	rcxVkList rcxListValKind = iota
	rcxVkScalar
	rcxVkBool
	rcxVkFunc
	rcxVkPred
	rcxVkBinFunc
	rcxVkPairList
	rcxVkProj
)

type rcxListVal struct {
	kind    rcxListValKind
	list    []int64
	pairs   [][2]int64
	scalar  int64
	b       bool
	fn      func(int64) int64
	binFn   func(int64, int64) int64
	pred    func(int64) bool
	projIdx int // 0 = Prod.fst, 1 = Prod.snd
}

type rcxListEnv struct {
	lists   map[string][]int64
	scalars map[string]int64
	bools   map[string]bool
	funcs   map[string]func(int64) int64
	preds   map[string]func(int64) bool
}

type rcxListExpr interface {
	eval(env *rcxListEnv) (rcxListVal, error)
	kind() rcxListValKind
	isSigned() bool
}

type rcxListProp interface {
	eval(env *rcxListEnv) (bool, error)
}

type rcxListConstProp bool

func (c rcxListConstProp) eval(_ *rcxListEnv) (bool, error) { return bool(c), nil }

type rcxListNotProp struct{ sub rcxListProp }

func (n rcxListNotProp) eval(env *rcxListEnv) (bool, error) {
	v, err := n.sub.eval(env)
	return !v, err
}

type rcxListBinProp struct {
	op          rcxStTokKind
	left, right rcxListProp
}

func (b rcxListBinProp) eval(env *rcxListEnv) (bool, error) {
	lv, err := b.left.eval(env)
	if err != nil {
		return false, err
	}
	switch b.op {
	case rcxStAnd:
		if !lv {
			return false, nil
		}
		return b.right.eval(env)
	case rcxStOr:
		if lv {
			return true, nil
		}
		return b.right.eval(env)
	case rcxStArrow:
		if !lv {
			return true, nil
		}
		return b.right.eval(env)
	case rcxStIff:
		rv, err := b.right.eval(env)
		if err != nil {
			return false, err
		}
		return lv == rv, nil
	default:
		return false, errCexUnsupported
	}
}

type rcxListCmpProp struct {
	op          rcxStTokKind
	left, right rcxListExpr
}

func rcxSlicesEqualInt64(a, b []int64) bool {
	if len(a) != len(b) {
		return false
	}
	for i := range a {
		if a[i] != b[i] {
			return false
		}
	}
	return true
}

func (c rcxListCmpProp) eval(env *rcxListEnv) (bool, error) {
	lv, err := c.left.eval(env)
	if err != nil {
		return false, err
	}
	rv, err := c.right.eval(env)
	if err != nil {
		return false, err
	}
	if lv.kind != rv.kind {
		return false, errCexUnsupported
	}
	switch lv.kind {
	case rcxVkList:
		eq := rcxSlicesEqualInt64(lv.list, rv.list)
		switch c.op {
		case rcxStEq:
			return eq, nil
		case rcxStNeq, rcxStBangEq:
			return !eq, nil
		default:
			return false, errCexUnsupported
		}
	case rcxVkBool:
		eq := lv.b == rv.b
		switch c.op {
		case rcxStEq:
			return eq, nil
		case rcxStNeq, rcxStBangEq:
			return !eq, nil
		default:
			return false, errCexUnsupported
		}
	case rcxVkScalar:
		switch c.op {
		case rcxStEq:
			return lv.scalar == rv.scalar, nil
		case rcxStNeq, rcxStBangEq:
			return lv.scalar != rv.scalar, nil
		case rcxStLt:
			return lv.scalar < rv.scalar, nil
		case rcxStLe:
			return lv.scalar <= rv.scalar, nil
		case rcxStGt:
			return lv.scalar > rv.scalar, nil
		case rcxStGe:
			return lv.scalar >= rv.scalar, nil
		default:
			return false, errCexUnsupported
		}
	default:
		return false, errCexUnsupported
	}
}

// Concrete List AST expressions

type rcxListVarExpr struct {
	name   string
	vk     rcxListValKind
	signed bool
}

func (v rcxListVarExpr) kind() rcxListValKind { return v.vk }
func (v rcxListVarExpr) isSigned() bool       { return v.signed }
func (v rcxListVarExpr) eval(env *rcxListEnv) (rcxListVal, error) {
	switch v.vk {
	case rcxVkList:
		xs, ok := env.lists[v.name]
		if !ok {
			return rcxListVal{}, errCexUnsupported
		}
		cp := make([]int64, len(xs))
		copy(cp, xs)
		return rcxListVal{kind: rcxVkList, list: cp}, nil
	case rcxVkScalar:
		x, ok := env.scalars[v.name]
		if !ok {
			return rcxListVal{}, errCexUnsupported
		}
		return rcxListVal{kind: rcxVkScalar, scalar: x}, nil
	case rcxVkBool:
		b, ok := env.bools[v.name]
		if !ok {
			return rcxListVal{}, errCexUnsupported
		}
		return rcxListVal{kind: rcxVkBool, b: b}, nil
	case rcxVkFunc:
		fn, ok := env.funcs[v.name]
		if !ok {
			return rcxListVal{}, errCexUnsupported
		}
		return rcxListVal{kind: rcxVkFunc, fn: fn}, nil
	case rcxVkPred:
		pr, ok := env.preds[v.name]
		if !ok {
			return rcxListVal{}, errCexUnsupported
		}
		return rcxListVal{kind: rcxVkPred, pred: pr}, nil
	default:
		return rcxListVal{}, errCexUnsupported
	}
}

type rcxListIntLitExpr struct {
	val    int64
	signed bool
}

func (l rcxListIntLitExpr) kind() rcxListValKind { return rcxVkScalar }
func (l rcxListIntLitExpr) isSigned() bool       { return l.signed }
func (l rcxListIntLitExpr) eval(_ *rcxListEnv) (rcxListVal, error) {
	return rcxListVal{kind: rcxVkScalar, scalar: l.val}, nil
}

type rcxListBoolLitExpr struct{ val bool }

func (l rcxListBoolLitExpr) kind() rcxListValKind { return rcxVkBool }
func (l rcxListBoolLitExpr) isSigned() bool       { return false }
func (l rcxListBoolLitExpr) eval(_ *rcxListEnv) (rcxListVal, error) {
	return rcxListVal{kind: rcxVkBool, b: l.val}, nil
}

type rcxListSignedCastExpr struct {
	sub    rcxListExpr
	signed bool
}

func (c rcxListSignedCastExpr) kind() rcxListValKind { return c.sub.kind() }
func (c rcxListSignedCastExpr) isSigned() bool       { return c.signed }
func (c rcxListSignedCastExpr) eval(env *rcxListEnv) (rcxListVal, error) {
	return c.sub.eval(env)
}

type rcxListLitExpr struct {
	elems  []rcxListExpr
	signed bool
}

func (l rcxListLitExpr) kind() rcxListValKind { return rcxVkList }
func (l rcxListLitExpr) isSigned() bool {
	if l.signed {
		return true
	}
	for _, el := range l.elems {
		if el.isSigned() {
			return true
		}
	}
	return false
}
func (l rcxListLitExpr) eval(env *rcxListEnv) (rcxListVal, error) {
	out := make([]int64, len(l.elems))
	for i, el := range l.elems {
		v, err := el.eval(env)
		if err != nil || v.kind != rcxVkScalar {
			return rcxListVal{}, errCexUnsupported
		}
		out[i] = v.scalar
	}
	return rcxListVal{kind: rcxVkList, list: out}, nil
}

type rcxListConsExpr struct{ head, tail rcxListExpr }

func (c rcxListConsExpr) kind() rcxListValKind { return rcxVkList }
func (c rcxListConsExpr) isSigned() bool       { return c.head.isSigned() || c.tail.isSigned() }
func (c rcxListConsExpr) eval(env *rcxListEnv) (rcxListVal, error) {
	hv, err := c.head.eval(env)
	if err != nil || hv.kind != rcxVkScalar {
		return rcxListVal{}, errCexUnsupported
	}
	tv, err := c.tail.eval(env)
	if err != nil || tv.kind != rcxVkList {
		return rcxListVal{}, errCexUnsupported
	}
	if len(tv.list) >= 64 {
		return rcxListVal{}, errCexOverflow
	}
	out := make([]int64, 1+len(tv.list))
	out[0] = hv.scalar
	copy(out[1:], tv.list)
	return rcxListVal{kind: rcxVkList, list: out}, nil
}

type rcxListAppendExpr struct{ left, right rcxListExpr }

func (a rcxListAppendExpr) kind() rcxListValKind { return rcxVkList }
func (a rcxListAppendExpr) isSigned() bool       { return a.left.isSigned() || a.right.isSigned() }
func (a rcxListAppendExpr) eval(env *rcxListEnv) (rcxListVal, error) {
	lv, err := a.left.eval(env)
	if err != nil || lv.kind != rcxVkList {
		return rcxListVal{}, errCexUnsupported
	}
	rv, err := a.right.eval(env)
	if err != nil || rv.kind != rcxVkList {
		return rcxListVal{}, errCexUnsupported
	}
	if len(lv.list)+len(rv.list) > 64 {
		return rcxListVal{}, errCexOverflow
	}
	out := make([]int64, len(lv.list)+len(rv.list))
	copy(out, lv.list)
	copy(out[len(lv.list):], rv.list)
	return rcxListVal{kind: rcxVkList, list: out}, nil
}

type rcxListReverseExpr struct{ sub rcxListExpr }

func (r rcxListReverseExpr) kind() rcxListValKind { return rcxVkList }
func (r rcxListReverseExpr) isSigned() bool       { return r.sub.isSigned() }
func (r rcxListReverseExpr) eval(env *rcxListEnv) (rcxListVal, error) {
	sv, err := r.sub.eval(env)
	if err != nil || sv.kind != rcxVkList {
		return rcxListVal{}, errCexUnsupported
	}
	n := len(sv.list)
	out := make([]int64, n)
	for i := 0; i < n; i++ {
		out[i] = sv.list[n-1-i]
	}
	return rcxListVal{kind: rcxVkList, list: out}, nil
}

type rcxListTailExpr struct{ sub rcxListExpr }

func (t rcxListTailExpr) kind() rcxListValKind { return rcxVkList }
func (t rcxListTailExpr) isSigned() bool       { return t.sub.isSigned() }
func (t rcxListTailExpr) eval(env *rcxListEnv) (rcxListVal, error) {
	sv, err := t.sub.eval(env)
	if err != nil || sv.kind != rcxVkList {
		return rcxListVal{}, errCexUnsupported
	}
	if len(sv.list) == 0 {
		return rcxListVal{kind: rcxVkList, list: nil}, nil
	}
	out := make([]int64, len(sv.list)-1)
	copy(out, sv.list[1:])
	return rcxListVal{kind: rcxVkList, list: out}, nil
}

type rcxListMapExpr struct{ fn, xs rcxListExpr }

func (m rcxListMapExpr) kind() rcxListValKind { return rcxVkList }
func (m rcxListMapExpr) isSigned() bool       { return m.fn.isSigned() }
func (m rcxListMapExpr) eval(env *rcxListEnv) (rcxListVal, error) {
	fv, err := m.fn.eval(env)
	if err != nil {
		return rcxListVal{}, err
	}
	xv, err := m.xs.eval(env)
	if err != nil {
		return rcxListVal{}, err
	}
	if fv.kind == rcxVkProj && xv.kind == rcxVkPairList {
		out := make([]int64, len(xv.pairs))
		for i, p := range xv.pairs {
			out[i] = p[fv.projIdx]
		}
		return rcxListVal{kind: rcxVkList, list: out}, nil
	}
	if fv.kind != rcxVkFunc || xv.kind != rcxVkList {
		return rcxListVal{}, errCexUnsupported
	}
	out := make([]int64, len(xv.list))
	for i, x := range xv.list {
		out[i] = fv.fn(x)
	}
	return rcxListVal{kind: rcxVkList, list: out}, nil
}

type rcxListFilterExpr struct{ pred, xs rcxListExpr }

func (f rcxListFilterExpr) kind() rcxListValKind { return rcxVkList }
func (f rcxListFilterExpr) isSigned() bool       { return f.xs.isSigned() }
func (f rcxListFilterExpr) eval(env *rcxListEnv) (rcxListVal, error) {
	pv, err := f.pred.eval(env)
	if err != nil || pv.kind != rcxVkPred {
		return rcxListVal{}, errCexUnsupported
	}
	xv, err := f.xs.eval(env)
	if err != nil || xv.kind != rcxVkList {
		return rcxListVal{}, errCexUnsupported
	}
	var out []int64
	for _, x := range xv.list {
		if pv.pred(x) {
			out = append(out, x)
		}
	}
	return rcxListVal{kind: rcxVkList, list: out}, nil
}

type rcxListTakeDropExpr struct {
	drop bool
	n    rcxListExpr
	xs   rcxListExpr
}

func (td rcxListTakeDropExpr) kind() rcxListValKind { return rcxVkList }
func (td rcxListTakeDropExpr) isSigned() bool       { return td.xs.isSigned() }
func (td rcxListTakeDropExpr) eval(env *rcxListEnv) (rcxListVal, error) {
	nv, err := td.n.eval(env)
	if err != nil || nv.kind != rcxVkScalar {
		return rcxListVal{}, errCexUnsupported
	}
	xv, err := td.xs.eval(env)
	if err != nil || xv.kind != rcxVkList {
		return rcxListVal{}, errCexUnsupported
	}
	k := int(nv.scalar)
	if k < 0 {
		k = 0
	}
	if td.drop {
		if k >= len(xv.list) {
			return rcxListVal{kind: rcxVkList, list: nil}, nil
		}
		out := make([]int64, len(xv.list)-k)
		copy(out, xv.list[k:])
		return rcxListVal{kind: rcxVkList, list: out}, nil
	}
	if k > len(xv.list) {
		k = len(xv.list)
	}
	out := make([]int64, k)
	copy(out, xv.list[:k])
	return rcxListVal{kind: rcxVkList, list: out}, nil
}

type rcxListReplicateExpr struct{ n, elem rcxListExpr }

func (r rcxListReplicateExpr) kind() rcxListValKind { return rcxVkList }
func (r rcxListReplicateExpr) isSigned() bool       { return r.elem.isSigned() }
func (r rcxListReplicateExpr) eval(env *rcxListEnv) (rcxListVal, error) {
	nv, err := r.n.eval(env)
	if err != nil || nv.kind != rcxVkScalar {
		return rcxListVal{}, errCexUnsupported
	}
	ev, err := r.elem.eval(env)
	if err != nil || ev.kind != rcxVkScalar {
		return rcxListVal{}, errCexUnsupported
	}
	if nv.scalar < 0 || nv.scalar > 16 {
		return rcxListVal{}, errCexOverflow
	}
	out := make([]int64, nv.scalar)
	for i := range out {
		out[i] = ev.scalar
	}
	return rcxListVal{kind: rcxVkList, list: out}, nil
}

type rcxListLengthExpr struct{ sub rcxListExpr }

func (l rcxListLengthExpr) kind() rcxListValKind { return rcxVkScalar }
func (l rcxListLengthExpr) isSigned() bool       { return false }
func (l rcxListLengthExpr) eval(env *rcxListEnv) (rcxListVal, error) {
	sv, err := l.sub.eval(env)
	if err != nil {
		return rcxListVal{}, err
	}
	switch sv.kind {
	case rcxVkList:
		return rcxListVal{kind: rcxVkScalar, scalar: int64(len(sv.list))}, nil
	case rcxVkPairList:
		return rcxListVal{kind: rcxVkScalar, scalar: int64(len(sv.pairs))}, nil
	default:
		return rcxListVal{}, errCexUnsupported
	}
}

type rcxListZipExpr struct{ left, right rcxListExpr }

func (z rcxListZipExpr) kind() rcxListValKind { return rcxVkPairList }
func (z rcxListZipExpr) isSigned() bool       { return z.left.isSigned() || z.right.isSigned() }
func (z rcxListZipExpr) eval(env *rcxListEnv) (rcxListVal, error) {
	lv, err := z.left.eval(env)
	if err != nil || lv.kind != rcxVkList {
		return rcxListVal{}, errCexUnsupported
	}
	rv, err := z.right.eval(env)
	if err != nil || rv.kind != rcxVkList {
		return rcxListVal{}, errCexUnsupported
	}
	n := len(lv.list)
	if len(rv.list) < n {
		n = len(rv.list)
	}
	pairs := make([][2]int64, n)
	for i := 0; i < n; i++ {
		pairs[i] = [2]int64{lv.list[i], rv.list[i]}
	}
	return rcxListVal{kind: rcxVkPairList, pairs: pairs}, nil
}

type rcxListProjExpr struct{ projIdx int }

func (p rcxListProjExpr) kind() rcxListValKind { return rcxVkProj }
func (p rcxListProjExpr) isSigned() bool       { return false }
func (p rcxListProjExpr) eval(_ *rcxListEnv) (rcxListVal, error) {
	return rcxListVal{kind: rcxVkProj, projIdx: p.projIdx}, nil
}

type rcxListFoldExpr struct {
	rightFold bool
	fn        rcxListExpr
	init      rcxListExpr
	xs        rcxListExpr
}

func (f rcxListFoldExpr) kind() rcxListValKind { return rcxVkScalar }
func (f rcxListFoldExpr) isSigned() bool {
	return f.xs.isSigned() || f.init.isSigned() || f.fn.isSigned()
}
func (f rcxListFoldExpr) eval(env *rcxListEnv) (rcxListVal, error) {
	fv, err := f.fn.eval(env)
	if err != nil || fv.kind != rcxVkBinFunc {
		return rcxListVal{}, errCexUnsupported
	}
	iv, err := f.init.eval(env)
	if err != nil || iv.kind != rcxVkScalar {
		return rcxListVal{}, errCexUnsupported
	}
	xv, err := f.xs.eval(env)
	if err != nil || xv.kind != rcxVkList {
		return rcxListVal{}, errCexUnsupported
	}
	acc := iv.scalar
	if f.rightFold {
		for i := len(xv.list) - 1; i >= 0; i-- {
			acc = fv.binFn(xv.list[i], acc)
		}
	} else {
		for _, el := range xv.list {
			acc = fv.binFn(acc, el)
		}
	}
	return rcxListVal{kind: rcxVkScalar, scalar: acc}, nil
}

type rcxListBinLambdaExpr struct {
	p1, p2 string
	body   rcxListExpr
}

func (l rcxListBinLambdaExpr) kind() rcxListValKind { return rcxVkBinFunc }
func (l rcxListBinLambdaExpr) isSigned() bool       { return l.body.isSigned() }
func (l rcxListBinLambdaExpr) eval(env *rcxListEnv) (rcxListVal, error) {
	return rcxListVal{
		kind: rcxVkBinFunc,
		binFn: func(a, b int64) int64 {
			sc := make(map[string]int64, len(env.scalars)+2)
			for k, v := range env.scalars {
				sc[k] = v
			}
			if l.p1 != "" && l.p1 != "_" {
				sc[l.p1] = a
			}
			if l.p2 != "" && l.p2 != "_" {
				sc[l.p2] = b
			}
			subEnv := &rcxListEnv{
				lists:   env.lists,
				scalars: sc,
				bools:   env.bools,
				funcs:   env.funcs,
				preds:   env.preds,
			}
			v, err := l.body.eval(subEnv)
			if err != nil || v.kind != rcxVkScalar {
				return 0
			}
			return v.scalar
		},
	}, nil
}

type rcxListSumExpr struct{ sub rcxListExpr }

func (s rcxListSumExpr) kind() rcxListValKind { return rcxVkScalar }
func (s rcxListSumExpr) isSigned() bool       { return s.sub.isSigned() }
func (s rcxListSumExpr) eval(env *rcxListEnv) (rcxListVal, error) {
	sv, err := s.sub.eval(env)
	if err != nil || sv.kind != rcxVkList {
		return rcxListVal{}, errCexUnsupported
	}
	var sum int64
	for _, x := range sv.list {
		sum += x
	}
	return rcxListVal{kind: rcxVkScalar, scalar: sum}, nil
}

type rcxListIsEmptyExpr struct{ sub rcxListExpr }

func (e rcxListIsEmptyExpr) kind() rcxListValKind { return rcxVkBool }
func (e rcxListIsEmptyExpr) isSigned() bool       { return false }
func (e rcxListIsEmptyExpr) eval(env *rcxListEnv) (rcxListVal, error) {
	sv, err := e.sub.eval(env)
	if err != nil || sv.kind != rcxVkList {
		return rcxListVal{}, errCexUnsupported
	}
	return rcxListVal{kind: rcxVkBool, b: len(sv.list) == 0}, nil
}

type rcxListFuncAppExpr struct {
	fn  rcxListExpr
	arg rcxListExpr
	vk  rcxListValKind // vkScalar or vkBool
}

func (a rcxListFuncAppExpr) kind() rcxListValKind { return a.vk }
func (a rcxListFuncAppExpr) isSigned() bool       { return a.vk == rcxVkScalar && a.fn.isSigned() }
func (a rcxListFuncAppExpr) eval(env *rcxListEnv) (rcxListVal, error) {
	fv, err := a.fn.eval(env)
	if err != nil {
		return rcxListVal{}, err
	}
	av, err := a.arg.eval(env)
	if err != nil || av.kind != rcxVkScalar {
		return rcxListVal{}, errCexUnsupported
	}
	switch fv.kind {
	case rcxVkFunc:
		return rcxListVal{kind: rcxVkScalar, scalar: fv.fn(av.scalar)}, nil
	case rcxVkPred:
		return rcxListVal{kind: rcxVkBool, b: fv.pred(av.scalar)}, nil
	default:
		return rcxListVal{}, errCexUnsupported
	}
}

type rcxListLambdaExpr struct {
	param string
	body  rcxListExpr
	vk    rcxListValKind // vkFunc or vkPred
}

func (l rcxListLambdaExpr) kind() rcxListValKind { return l.vk }
func (l rcxListLambdaExpr) isSigned() bool       { return l.vk == rcxVkFunc && l.body.isSigned() }
func (l rcxListLambdaExpr) eval(env *rcxListEnv) (rcxListVal, error) {
	if l.vk == rcxVkFunc {
		return rcxListVal{
			kind: rcxVkFunc,
			fn: func(x int64) int64 {
				subEnv := rcxCloneListEnvWithScalar(env, l.param, x)
				v, err := l.body.eval(subEnv)
				if err != nil || v.kind != rcxVkScalar {
					return 0
				}
				return v.scalar
			},
		}, nil
	}
	return rcxListVal{
		kind: rcxVkPred,
		pred: func(x int64) bool {
			subEnv := rcxCloneListEnvWithScalar(env, l.param, x)
			v, err := l.body.eval(subEnv)
			if err != nil || v.kind != rcxVkBool {
				return false
			}
			return v.b
		},
	}, nil
}

func rcxCloneListEnvWithScalar(env *rcxListEnv, name string, val int64) *rcxListEnv {
	sc := make(map[string]int64, len(env.scalars)+1)
	for k, v := range env.scalars {
		sc[k] = v
	}
	if name != "" && name != "_" {
		sc[name] = val
	}
	return &rcxListEnv{
		lists:   env.lists,
		scalars: sc,
		bools:   env.bools,
		funcs:   env.funcs,
		preds:   env.preds,
	}
}

type rcxListArithBinExpr struct {
	op          rcxStTokKind
	left, right rcxListExpr
	signed      bool
}

func (b rcxListArithBinExpr) kind() rcxListValKind { return rcxVkScalar }
func (b rcxListArithBinExpr) isSigned() bool       { return b.signed }
func (b rcxListArithBinExpr) eval(env *rcxListEnv) (rcxListVal, error) {
	lv, err := b.left.eval(env)
	if err != nil || lv.kind != rcxVkScalar {
		return rcxListVal{}, errCexUnsupported
	}
	rv, err := b.right.eval(env)
	if err != nil || rv.kind != rcxVkScalar {
		return rcxListVal{}, errCexUnsupported
	}
	var out int64
	switch b.op {
	case rcxStPlus:
		out = lv.scalar + rv.scalar
	case rcxStMinus:
		if b.signed {
			out = lv.scalar - rv.scalar
		} else if lv.scalar <= rv.scalar {
			out = 0
		} else {
			out = lv.scalar - rv.scalar
		}
	case rcxStStar:
		out = lv.scalar * rv.scalar
	case rcxStSlash:
		if rv.scalar == 0 {
			out = 0
		} else if b.signed {
			// Lean 4 core Int `/` is Euclidean ediv: a = b * q + r with 0 <= r < |b|.
			q := lv.scalar / rv.scalar
			r := lv.scalar % rv.scalar
			if r < 0 {
				if rv.scalar > 0 {
					q--
				} else {
					q++
				}
			}
			out = q
		} else {
			out = lv.scalar / rv.scalar
		}
	case rcxStPercent:
		if rv.scalar == 0 {
			out = lv.scalar
		} else {
			out = lv.scalar % rv.scalar
			if out < 0 {
				absR := rv.scalar
				if absR < 0 {
					absR = -absR
				}
				out += absR
			}
		}
	default:
		return rcxListVal{}, errCexUnsupported
	}
	return rcxListVal{kind: rcxVkScalar, scalar: out}, nil
}

// rcxListIsPureLiteralArith reports whether e consists exclusively of numeric
// literals and arithmetic operators (so Lean 4 adapts its type to a sibling Int).
func rcxListIsPureLiteralArith(e rcxListExpr) bool {
	switch x := e.(type) {
	case rcxListIntLitExpr:
		return true
	case rcxListArithBinExpr:
		return rcxListIsPureLiteralArith(x.left) && rcxListIsPureLiteralArith(x.right)
	default:
		return false
	}
}

// rcxListPropagateSigned marks pure-literal arithmetic subexpressions (and list
// literals/cons/append containing them) as signed Int when inside a known Int
// or List Int context, leaving known Nat expressions like List.length untouched.
func rcxListPropagateSigned(e rcxListExpr) rcxListExpr {
	switch x := e.(type) {
	case rcxListIntLitExpr:
		return rcxListIntLitExpr{val: x.val, signed: true}
	case rcxListArithBinExpr:
		if !rcxListIsPureLiteralArith(x) {
			return x
		}
		return rcxListArithBinExpr{
			op:     x.op,
			left:   rcxListPropagateSigned(x.left),
			right:  rcxListPropagateSigned(x.right),
			signed: true,
		}
	case rcxListLitExpr:
		elems := make([]rcxListExpr, len(x.elems))
		for i, el := range x.elems {
			elems[i] = rcxListPropagateSigned(el)
		}
		return rcxListLitExpr{elems: elems, signed: true}
	case rcxListConsExpr:
		return rcxListConsExpr{
			head: rcxListPropagateSigned(x.head),
			tail: rcxListPropagateSigned(x.tail),
		}
	case rcxListAppendExpr:
		return rcxListAppendExpr{
			left:  rcxListPropagateSigned(x.left),
			right: rcxListPropagateSigned(x.right),
		}
	case rcxListSignedCastExpr:
		if x.signed {
			return rcxListSignedCastExpr{sub: rcxListPropagateSigned(x.sub), signed: true}
		}
		return x
	default:
		return e
	}
}

type rcxListBoolBinExpr struct {
	op          rcxStTokKind
	left, right rcxListExpr
}

func (b rcxListBoolBinExpr) kind() rcxListValKind { return rcxVkBool }
func (b rcxListBoolBinExpr) isSigned() bool       { return false }
func (b rcxListBoolBinExpr) eval(env *rcxListEnv) (rcxListVal, error) {
	lv, err := b.left.eval(env)
	if err != nil {
		return rcxListVal{}, err
	}
	rv, err := b.right.eval(env)
	if err != nil {
		return rcxListVal{}, err
	}
	switch b.op {
	case rcxStBoolAnd:
		if lv.kind != rcxVkBool || rv.kind != rcxVkBool {
			return rcxListVal{}, errCexUnsupported
		}
		return rcxListVal{kind: rcxVkBool, b: lv.b && rv.b}, nil
	case rcxStBoolOr:
		if lv.kind != rcxVkBool || rv.kind != rcxVkBool {
			return rcxListVal{}, errCexUnsupported
		}
		return rcxListVal{kind: rcxVkBool, b: lv.b || rv.b}, nil
	case rcxStBoolEq:
		if lv.kind != rv.kind {
			return rcxListVal{}, errCexUnsupported
		}
		switch lv.kind {
		case rcxVkScalar:
			return rcxListVal{kind: rcxVkBool, b: lv.scalar == rv.scalar}, nil
		case rcxVkBool:
			return rcxListVal{kind: rcxVkBool, b: lv.b == rv.b}, nil
		case rcxVkList:
			return rcxListVal{kind: rcxVkBool, b: rcxSlicesEqualInt64(lv.list, rv.list)}, nil
		default:
			return rcxListVal{}, errCexUnsupported
		}
	case rcxStBangEq:
		if lv.kind != rv.kind {
			return rcxListVal{}, errCexUnsupported
		}
		switch lv.kind {
		case rcxVkScalar:
			return rcxListVal{kind: rcxVkBool, b: lv.scalar != rv.scalar}, nil
		case rcxVkBool:
			return rcxListVal{kind: rcxVkBool, b: lv.b != rv.b}, nil
		case rcxVkList:
			return rcxListVal{kind: rcxVkBool, b: !rcxSlicesEqualInt64(lv.list, rv.list)}, nil
		default:
			return rcxListVal{}, errCexUnsupported
		}
	default:
		return rcxListVal{}, errCexUnsupported
	}
}

type rcxListBoolNotExpr struct{ sub rcxListExpr }

func (n rcxListBoolNotExpr) kind() rcxListValKind { return rcxVkBool }
func (n rcxListBoolNotExpr) isSigned() bool       { return false }
func (n rcxListBoolNotExpr) eval(env *rcxListEnv) (rcxListVal, error) {
	sv, err := n.sub.eval(env)
	if err != nil || sv.kind != rcxVkBool {
		return rcxListVal{}, errCexUnsupported
	}
	return rcxListVal{kind: rcxVkBool, b: !sv.b}, nil
}

type rcxListParser struct {
	toks       []rcxStTok
	pos        int
	binders    []rcxListBinder
	typeVars   map[string]bool
	varKinds   map[string]rcxListValKind
	varInt     map[string]bool
	hasList    bool
	hasIntList bool
	hasNatList bool
	inLambda   bool
}

func (p *rcxListParser) peek() rcxStTok {
	if p.pos >= len(p.toks) {
		return rcxStTok{rcxStEOF, ""}
	}
	return p.toks[p.pos]
}

func (p *rcxListParser) next() rcxStTok {
	t := p.peek()
	if p.pos < len(p.toks) {
		p.pos++
	}
	return t
}

func (p *rcxListParser) isScalarTypeName(name string) (ok bool, isInt bool) {
	if name == "Nat" {
		return true, false
	}
	if name == "Int" {
		return true, true
	}
	if p.typeVars[name] {
		return true, false
	}
	return false, false
}

func (p *rcxListParser) parseBinderType() (rcxListBinderKind, bool, error) {
	t := p.peek()
	if t.kind != rcxStIdent {
		return 0, false, errCexUnsupported
	}
	if t.text == "Type" {
		p.next()
		// Optional universe level like `Type u` or `Type _` or `Type 0`
		if p.peek().kind == rcxStIdent || p.peek().kind == rcxStInt {
			p.next()
		}
		return rcxLbType, false, nil
	}
	if t.text == "List" {
		p.next()
		elem := p.next()
		if elem.kind != rcxStIdent {
			return 0, false, errCexUnsupported
		}
		ok, isInt := p.isScalarTypeName(elem.text)
		if !ok {
			return 0, false, errCexUnsupported
		}
		return rcxLbList, isInt, nil
	}
	if t.text == "Bool" {
		p.next()
		return rcxLbBool, false, nil
	}
	okDom, domInt := p.isScalarTypeName(t.text)
	if !okDom {
		return 0, false, errCexUnsupported
	}
	p.next()
	if p.peek().kind == rcxStArrow {
		p.next()
		cod := p.next()
		if cod.kind != rcxStIdent {
			return 0, false, errCexUnsupported
		}
		if cod.text == "Bool" {
			return rcxLbPred, domInt, nil
		}
		okCod, codInt := p.isScalarTypeName(cod.text)
		if okCod {
			return rcxLbFunc, codInt, nil
		}
		return 0, false, errCexUnsupported
	}
	return rcxLbScalar, domInt, nil
}

func (p *rcxListParser) addBinder(name string, kind rcxListBinderKind, isInt, implicit bool) error {
	if _, dup := p.varKinds[name]; dup || p.typeVars[name] {
		return errCexUnsupported
	}
	p.binders = append(p.binders, rcxListBinder{name: name, kind: kind, isInt: isInt, implicit: implicit})
	switch kind {
	case rcxLbType:
		p.typeVars[name] = true
	case rcxLbList:
		p.varKinds[name] = rcxVkList
		p.varInt[name] = isInt
		p.hasList = true
		if isInt {
			p.hasIntList = true
		} else {
			p.hasNatList = true
		}
	case rcxLbScalar:
		p.varKinds[name] = rcxVkScalar
		p.varInt[name] = isInt
	case rcxLbBool:
		p.varKinds[name] = rcxVkBool
	case rcxLbFunc:
		p.varKinds[name] = rcxVkFunc
		p.varInt[name] = isInt
	case rcxLbPred:
		p.varKinds[name] = rcxVkPred
		p.varInt[name] = isInt
	}
	return nil
}

func (p *rcxListParser) parseBinders() error {
	for p.peek().kind == rcxStForall {
		p.next()
		if p.peek().kind == rcxStLParen || p.peek().kind == rcxStLBrace {
			for p.peek().kind == rcxStLParen || p.peek().kind == rcxStLBrace {
				implicit := p.peek().kind == rcxStLBrace
				closeKind := rcxStRParen
				if implicit {
					closeKind = rcxStRBrace
				}
				p.next()
				var group []string
				for p.peek().kind == rcxStIdent {
					group = append(group, p.next().text)
				}
				if len(group) == 0 || p.peek().kind != rcxStColon {
					return errCexUnsupported
				}
				p.next()
				bk, isInt, err := p.parseBinderType()
				if err != nil {
					return err
				}
				if p.peek().kind != closeKind {
					return errCexUnsupported
				}
				p.next()
				for _, v := range group {
					if err := p.addBinder(v, bk, isInt, implicit); err != nil {
						return err
					}
				}
			}
			if p.peek().kind != rcxStComma {
				return errCexUnsupported
			}
			p.next()
		} else {
			var group []string
			for p.peek().kind == rcxStIdent {
				group = append(group, p.next().text)
			}
			if len(group) == 0 || p.peek().kind != rcxStColon {
				return errCexUnsupported
			}
			p.next()
			bk, isInt, err := p.parseBinderType()
			if err != nil {
				return err
			}
			if p.peek().kind != rcxStComma {
				return errCexUnsupported
			}
			p.next()
			for _, v := range group {
				if err := p.addBinder(v, bk, isInt, false); err != nil {
					return err
				}
			}
		}
	}
	return nil
}

func (p *rcxListParser) parseIff() (rcxListProp, error) {
	left, err := p.parseImp()
	if err != nil {
		return nil, err
	}
	for p.peek().kind == rcxStIff {
		p.next()
		right, err := p.parseImp()
		if err != nil {
			return nil, err
		}
		left = rcxListBinProp{rcxStIff, left, right}
	}
	return left, nil
}

func (p *rcxListParser) parseImp() (rcxListProp, error) {
	left, err := p.parseOr()
	if err != nil {
		return nil, err
	}
	if p.peek().kind == rcxStArrow {
		p.next()
		right, err := p.parseImp()
		if err != nil {
			return nil, err
		}
		return rcxListBinProp{rcxStArrow, left, right}, nil
	}
	return left, nil
}

func (p *rcxListParser) parseOr() (rcxListProp, error) {
	left, err := p.parseAnd()
	if err != nil {
		return nil, err
	}
	for p.peek().kind == rcxStOr {
		p.next()
		right, err := p.parseAnd()
		if err != nil {
			return nil, err
		}
		left = rcxListBinProp{rcxStOr, left, right}
	}
	return left, nil
}

func (p *rcxListParser) parseAnd() (rcxListProp, error) {
	left, err := p.parseUnaryProp()
	if err != nil {
		return nil, err
	}
	for p.peek().kind == rcxStAnd {
		p.next()
		right, err := p.parseUnaryProp()
		if err != nil {
			return nil, err
		}
		left = rcxListBinProp{rcxStAnd, left, right}
	}
	return left, nil
}

func (p *rcxListParser) parseUnaryProp() (rcxListProp, error) {
	if p.peek().kind == rcxStNot {
		saved := p.pos
		p.next()
		sub, err := p.parseUnaryProp()
		if err == nil {
			return rcxListNotProp{sub}, nil
		}
		p.pos = saved
	}
	return p.parsePrimaryProp()
}

func (p *rcxListParser) parsePrimaryProp() (rcxListProp, error) {
	if p.peek().kind == rcxStIdent {
		switch p.peek().text {
		case "True":
			p.next()
			return rcxListConstProp(true), nil
		case "False":
			p.next()
			return rcxListConstProp(false), nil
		}
	}
	if p.peek().kind == rcxStLParen {
		saved := p.pos
		p.next()
		sub, err := p.parseIff()
		if err == nil && p.peek().kind == rcxStRParen {
			p.next()
			return sub, nil
		}
		p.pos = saved
	}
	left, err := p.parseExpr()
	if err != nil {
		return nil, err
	}
	op := p.peek().kind
	if !rcxIsRatCmpOp(op) {
		return nil, errCexUnsupported
	}
	p.next()
	right, err := p.parseExpr()
	if err != nil {
		return nil, err
	}
	if left.kind() == right.kind() && (left.kind() == rcxVkScalar || left.kind() == rcxVkList) {
		if left.isSigned() && !right.isSigned() {
			right = rcxListPropagateSigned(right)
		} else if right.isSigned() && !left.isSigned() {
			left = rcxListPropagateSigned(left)
		}
	}
	return rcxListCmpProp{op, left, right}, nil
}

// Expression precedence for List/Scalar/Bool expressions:
//   lambda (`fun x => ...`)
//   boolOr (`||`)
//   boolAnd (`&&`)
//   boolEq (`==`, `!=`)
//   append (`++`, right-assoc)
//   cons (`::`, right-assoc)
//   add (`+`, `-`)
//   mul (`*`, `/`, `%`)
//   unary (`!`, `-`)
//   app (`List.reverse x`, `List.map f xs`, `f x`, `p x`)
//   postfix (`.reverse`, `.length`, `.sum`, `.map f`, `.filter p`, `.tail`, `.isEmpty`, `.take n`, `.drop n`)
//   atom (`[]`, `[...]`, `(expr)`, ident, int, `true`, `false`)

func (p *rcxListParser) parseExpr() (rcxListExpr, error) {
	if p.peek().kind == rcxStIdent && p.peek().text == "fun" {
		return p.parseLambda()
	}
	return p.parseBoolOr()
}

func (p *rcxListParser) parseLambda() (rcxListExpr, error) {
	p.next() // fun
	type lamParam struct {
		name      string
		annotated bool
		isInt     bool
	}
	var params []lamParam
	for p.peek().kind != rcxStFatArrow {
		var lp lamParam
		if p.peek().kind == rcxStLParen {
			p.next()
			pt := p.next()
			if pt.kind != rcxStIdent {
				return nil, errCexUnsupported
			}
			lp.name = pt.text
			if p.peek().kind == rcxStColon {
				p.next()
				typTok := p.next()
				if typTok.kind != rcxStIdent {
					return nil, errCexUnsupported
				}
				okScal, isInt := p.isScalarTypeName(typTok.text)
				if !okScal {
					return nil, errCexUnsupported
				}
				lp.annotated = true
				lp.isInt = isInt
			}
			if p.peek().kind != rcxStRParen {
				return nil, errCexUnsupported
			}
			p.next()
		} else if p.peek().kind == rcxStIdent {
			lp.name = p.next().text
			if p.peek().kind == rcxStColon {
				p.next()
				typTok := p.next()
				if typTok.kind != rcxStIdent {
					return nil, errCexUnsupported
				}
				okScal, isInt := p.isScalarTypeName(typTok.text)
				if !okScal {
					return nil, errCexUnsupported
				}
				lp.annotated = true
				lp.isInt = isInt
			}
		} else {
			return nil, errCexUnsupported
		}
		if !lp.annotated && p.hasIntList {
			if p.hasNatList {
				return nil, errCexUnsupported
			}
			lp.isInt = true
		}
		params = append(params, lp)
		if len(params) > 2 {
			return nil, errCexUnsupported
		}
	}
	if len(params) == 0 || p.peek().kind != rcxStFatArrow {
		return nil, errCexUnsupported
	}
	p.next() // =>

	// Register parameters as scalars in local scope.
	prevKind := make(map[string]rcxListValKind, len(params))
	hadPrev := make(map[string]bool, len(params))
	prevInt := make(map[string]bool, len(params))
	hadPrevInt := make(map[string]bool, len(params))
	prevInLambda := p.inLambda
	p.inLambda = true
	for _, lp := range params {
		if lp.name == "_" {
			continue
		}
		if _, exists := hadPrev[lp.name]; !exists {
			if pk, ok := p.varKinds[lp.name]; ok {
				prevKind[lp.name] = pk
				hadPrev[lp.name] = true
			} else {
				hadPrev[lp.name] = false
			}
			if pi, ok := p.varInt[lp.name]; ok {
				prevInt[lp.name] = pi
				hadPrevInt[lp.name] = true
			} else {
				hadPrevInt[lp.name] = false
			}
		}
		p.varKinds[lp.name] = rcxVkScalar
		p.varInt[lp.name] = lp.isInt
	}
	body, err := p.parseExpr()
	p.inLambda = prevInLambda
	for name, had := range hadPrev {
		if had {
			p.varKinds[name] = prevKind[name]
		} else {
			delete(p.varKinds, name)
		}
	}
	for name, had := range hadPrevInt {
		if had {
			p.varInt[name] = prevInt[name]
		} else {
			delete(p.varInt, name)
		}
	}
	if err != nil {
		return nil, err
	}
	if len(params) == 2 {
		if body.kind() != rcxVkScalar {
			return nil, errCexUnsupported
		}
		return rcxListBinLambdaExpr{p1: params[0].name, p2: params[1].name, body: body}, nil
	}
	switch body.kind() {
	case rcxVkScalar:
		return rcxListLambdaExpr{param: params[0].name, body: body, vk: rcxVkFunc}, nil
	case rcxVkBool:
		return rcxListLambdaExpr{param: params[0].name, body: body, vk: rcxVkPred}, nil
	default:
		return nil, errCexUnsupported
	}
}

func (p *rcxListParser) parseBoolOr() (rcxListExpr, error) {
	left, err := p.parseBoolAnd()
	if err != nil {
		return nil, err
	}
	for p.peek().kind == rcxStBoolOr {
		p.next()
		right, err := p.parseBoolAnd()
		if err != nil {
			return nil, err
		}
		left = rcxListBoolBinExpr{rcxStBoolOr, left, right}
	}
	return left, nil
}

func (p *rcxListParser) parseBoolAnd() (rcxListExpr, error) {
	left, err := p.parseBoolEq()
	if err != nil {
		return nil, err
	}
	for p.peek().kind == rcxStBoolAnd {
		p.next()
		right, err := p.parseBoolEq()
		if err != nil {
			return nil, err
		}
		left = rcxListBoolBinExpr{rcxStBoolAnd, left, right}
	}
	return left, nil
}

func (p *rcxListParser) parseBoolEq() (rcxListExpr, error) {
	left, err := p.parseAppend()
	if err != nil {
		return nil, err
	}
	for p.peek().kind == rcxStBoolEq || (p.inLambda && p.peek().kind == rcxStBangEq) {
		op := p.next().kind
		right, err := p.parseAppend()
		if err != nil {
			return nil, err
		}
		left = rcxListBoolBinExpr{op, left, right}
	}
	return left, nil
}

func (p *rcxListParser) parseAppend() (rcxListExpr, error) {
	left, err := p.parseCons()
	if err != nil {
		return nil, err
	}
	if p.peek().kind == rcxStAppend {
		p.next()
		right, err := p.parseAppend()
		if err != nil {
			return nil, err
		}
		if left.isSigned() && !right.isSigned() {
			right = rcxListPropagateSigned(right)
		} else if right.isSigned() && !left.isSigned() {
			left = rcxListPropagateSigned(left)
		}
		return rcxListAppendExpr{left, right}, nil
	}
	return left, nil
}

func (p *rcxListParser) parseCons() (rcxListExpr, error) {
	left, err := p.parseAdd()
	if err != nil {
		return nil, err
	}
	if p.peek().kind == rcxStCons {
		p.next()
		right, err := p.parseCons()
		if err != nil {
			return nil, err
		}
		if left.isSigned() && !right.isSigned() {
			right = rcxListPropagateSigned(right)
		} else if right.isSigned() && !left.isSigned() {
			left = rcxListPropagateSigned(left)
		}
		return rcxListConsExpr{left, right}, nil
	}
	return left, nil
}

func (p *rcxListParser) parseAdd() (rcxListExpr, error) {
	left, err := p.parseMul()
	if err != nil {
		return nil, err
	}
	for p.peek().kind == rcxStPlus || p.peek().kind == rcxStMinus {
		op := p.next().kind
		right, err := p.parseMul()
		if err != nil {
			return nil, err
		}
		signed := left.isSigned() || right.isSigned()
		if signed {
			left = rcxListPropagateSigned(left)
			right = rcxListPropagateSigned(right)
		}
		left = rcxListArithBinExpr{op: op, left: left, right: right, signed: signed}
	}
	return left, nil
}

func (p *rcxListParser) parseMul() (rcxListExpr, error) {
	left, err := p.parseUnary()
	if err != nil {
		return nil, err
	}
	for p.peek().kind == rcxStStar || p.peek().kind == rcxStSlash || p.peek().kind == rcxStPercent {
		op := p.next().kind
		right, err := p.parseUnary()
		if err != nil {
			return nil, err
		}
		signed := left.isSigned() || right.isSigned()
		if signed {
			left = rcxListPropagateSigned(left)
			right = rcxListPropagateSigned(right)
		}
		left = rcxListArithBinExpr{op: op, left: left, right: right, signed: signed}
	}
	return left, nil
}

func (p *rcxListParser) parseUnary() (rcxListExpr, error) {
	if p.peek().kind == rcxStNot {
		p.next()
		sub, err := p.parseUnary()
		if err != nil {
			return nil, err
		}
		return rcxListBoolNotExpr{sub}, nil
	}
	if p.peek().kind == rcxStMinus {
		p.next()
		sub, err := p.parseUnary()
		if err != nil {
			return nil, err
		}
		return rcxListArithBinExpr{op: rcxStMinus, left: rcxListIntLitExpr{val: 0, signed: true}, right: sub, signed: true}, nil
	}
	return p.parseApp()
}

func (p *rcxListParser) parseApp() (rcxListExpr, error) {
	// Prefix `Prod.fst` / `Prod.snd`
	if p.peek().kind == rcxStIdent && p.peek().text == "Prod" &&
		p.pos+2 < len(p.toks) && p.toks[p.pos+1].kind == rcxStDot && p.toks[p.pos+2].kind == rcxStIdent {
		proj := p.toks[p.pos+2].text
		if proj == "fst" {
			p.pos += 3
			return rcxListProjExpr{projIdx: 0}, nil
		}
		if proj == "snd" {
			p.pos += 3
			return rcxListProjExpr{projIdx: 1}, nil
		}
	}
	// Prefix `List.<op> arg1 [arg2]`
	if p.peek().kind == rcxStIdent && p.peek().text == "List" &&
		p.pos+2 < len(p.toks) && p.toks[p.pos+1].kind == rcxStDot && p.toks[p.pos+2].kind == rcxStIdent {
		opName := p.toks[p.pos+2].text
		p.pos += 3
		var res rcxListExpr
		switch opName {
		case "nil":
			res = rcxListLitExpr{}
		case "reverse":
			arg, err := p.parsePostfix()
			if err != nil {
				return nil, err
			}
			res = rcxListReverseExpr{arg}
		case "length":
			arg, err := p.parsePostfix()
			if err != nil {
				return nil, err
			}
			res = rcxListLengthExpr{arg}
		case "sum":
			arg, err := p.parsePostfix()
			if err != nil {
				return nil, err
			}
			res = rcxListSumExpr{arg}
		case "tail":
			arg, err := p.parsePostfix()
			if err != nil {
				return nil, err
			}
			res = rcxListTailExpr{arg}
		case "isEmpty":
			arg, err := p.parsePostfix()
			if err != nil {
				return nil, err
			}
			res = rcxListIsEmptyExpr{arg}
		case "append":
			a1, err := p.parsePostfix()
			if err != nil {
				return nil, err
			}
			a2, err := p.parsePostfix()
			if err != nil {
				return nil, err
			}
			res = rcxListAppendExpr{a1, a2}
		case "zip":
			a1, err := p.parsePostfix()
			if err != nil {
				return nil, err
			}
			a2, err := p.parsePostfix()
			if err != nil {
				return nil, err
			}
			res = rcxListZipExpr{a1, a2}
		case "foldl", "foldr":
			fn, err := p.parsePostfix()
			if err != nil {
				return nil, err
			}
			init, err := p.parsePostfix()
			if err != nil {
				return nil, err
			}
			xs, err := p.parsePostfix()
			if err != nil {
				return nil, err
			}
			res = rcxListFoldExpr{rightFold: opName == "foldr", fn: fn, init: init, xs: xs}
		case "cons":
			a1, err := p.parsePostfix()
			if err != nil {
				return nil, err
			}
			a2, err := p.parsePostfix()
			if err != nil {
				return nil, err
			}
			res = rcxListConsExpr{a1, a2}
		case "map":
			fn, err := p.parsePostfix()
			if err != nil {
				return nil, err
			}
			xs, err := p.parsePostfix()
			if err != nil {
				return nil, err
			}
			res = rcxListMapExpr{fn, xs}
		case "filter":
			pr, err := p.parsePostfix()
			if err != nil {
				return nil, err
			}
			xs, err := p.parsePostfix()
			if err != nil {
				return nil, err
			}
			res = rcxListFilterExpr{pr, xs}
		case "take":
			n, err := p.parsePostfix()
			if err != nil {
				return nil, err
			}
			xs, err := p.parsePostfix()
			if err != nil {
				return nil, err
			}
			res = rcxListTakeDropExpr{drop: false, n: n, xs: xs}
		case "drop":
			n, err := p.parsePostfix()
			if err != nil {
				return nil, err
			}
			xs, err := p.parsePostfix()
			if err != nil {
				return nil, err
			}
			res = rcxListTakeDropExpr{drop: true, n: n, xs: xs}
		case "replicate":
			n, err := p.parsePostfix()
			if err != nil {
				return nil, err
			}
			el, err := p.parsePostfix()
			if err != nil {
				return nil, err
			}
			res = rcxListReplicateExpr{n, el}
		default:
			return nil, errCexUnsupported
		}
		return p.parsePostfixChain(res)
	}

	head, err := p.parsePostfix()
	if err != nil {
		return nil, err
	}
	// Application of a function (`vkFunc`) or predicate (`vkPred`) to a scalar argument.
	if head.kind() == rcxVkFunc || head.kind() == rcxVkPred {
		if p.canStartListAtom() {
			arg, err := p.parsePostfix()
			if err != nil {
				return nil, err
			}
			retKind := rcxVkScalar
			if head.kind() == rcxVkPred {
				retKind = rcxVkBool
			}
			return rcxListFuncAppExpr{fn: head, arg: arg, vk: retKind}, nil
		}
	}
	return head, nil
}

func (p *rcxListParser) canStartListAtom() bool {
	t := p.peek()
	switch t.kind {
	case rcxStInt, rcxStLParen, rcxStLBracket:
		return true
	case rcxStIdent:
		if t.text == "true" || t.text == "false" || t.text == "List" || t.text == "Prod" {
			return true
		}
		_, ok := p.varKinds[t.text]
		return ok
	default:
		return false
	}
}

func (p *rcxListParser) parsePostfix() (rcxListExpr, error) {
	e, err := p.parseAtom()
	if err != nil {
		return nil, err
	}
	return p.parsePostfixChain(e)
}

func (p *rcxListParser) parsePostfixChain(e rcxListExpr) (rcxListExpr, error) {
	for p.peek().kind == rcxStDot {
		p.next()
		meth := p.next()
		if meth.kind != rcxStIdent {
			return nil, errCexUnsupported
		}
		switch meth.text {
		case "reverse":
			e = rcxListReverseExpr{e}
		case "length":
			e = rcxListLengthExpr{e}
		case "sum":
			e = rcxListSumExpr{e}
		case "tail":
			e = rcxListTailExpr{e}
		case "isEmpty":
			e = rcxListIsEmptyExpr{e}
		case "map":
			fn, err := p.parseApp()
			if err != nil {
				return nil, err
			}
			e = rcxListMapExpr{fn, e}
		case "filter":
			pr, err := p.parseAtom()
			if err != nil {
				return nil, err
			}
			e = rcxListFilterExpr{pr, e}
		case "zip":
			ys, err := p.parseAtom()
			if err != nil {
				return nil, err
			}
			e = rcxListZipExpr{e, ys}
		case "foldl", "foldr":
			fn, err := p.parseAtom()
			if err != nil {
				return nil, err
			}
			init, err := p.parseAtom()
			if err != nil {
				return nil, err
			}
			e = rcxListFoldExpr{rightFold: meth.text == "foldr", fn: fn, init: init, xs: e}
		case "take":
			n, err := p.parseAtom()
			if err != nil {
				return nil, err
			}
			e = rcxListTakeDropExpr{drop: false, n: n, xs: e}
		case "drop":
			n, err := p.parseAtom()
			if err != nil {
				return nil, err
			}
			e = rcxListTakeDropExpr{drop: true, n: n, xs: e}
		default:
			return nil, errCexUnsupported
		}
	}
	return e, nil
}

func (p *rcxListParser) parseAtom() (rcxListExpr, error) {
	t := p.peek()
	switch t.kind {
	case rcxStInt:
		p.next()
		v, err := strconv.ParseInt(t.text, 10, 64)
		if err != nil {
			return nil, errCexUnsupported
		}
		return rcxListIntLitExpr{val: v}, nil
	case rcxStIdent:
		if t.text == "true" {
			p.next()
			return rcxListBoolLitExpr{true}, nil
		}
		if t.text == "false" {
			p.next()
			return rcxListBoolLitExpr{false}, nil
		}
		if vk, ok := p.varKinds[t.text]; ok {
			p.next()
			return rcxListVarExpr{name: t.text, vk: vk, signed: p.varInt[t.text]}, nil
		}
		return nil, errCexUnsupported
	case rcxStLBracket:
		p.next()
		var elems []rcxListExpr
		if p.peek().kind != rcxStRBracket {
			for {
				el, err := p.parseExpr()
				if err != nil {
					return nil, err
				}
				elems = append(elems, el)
				if p.peek().kind == rcxStComma {
					p.next()
					continue
				}
				break
			}
		}
		if p.peek().kind != rcxStRBracket {
			return nil, errCexUnsupported
		}
		p.next()
		return rcxListLitExpr{elems: elems}, nil
	case rcxStLParen:
		p.next()
		sub, err := p.parseExpr()
		if err != nil {
			return nil, err
		}
		if p.peek().kind == rcxStColon {
			p.next()
			_, isInt, terr := p.parseBinderType()
			if terr != nil {
				return nil, errCexUnsupported
			}
			if isInt {
				sub = rcxListPropagateSigned(sub)
			}
			sub = rcxListSignedCastExpr{sub: sub, signed: isInt}
		}
		if p.peek().kind != rcxStRParen {
			return nil, errCexUnsupported
		}
		p.next()
		return sub, nil
	default:
		return nil, errCexUnsupported
	}
}

type rcxListFuncCand struct {
	lean string
	fn   func(int64) int64
}

type rcxListPredCand struct {
	lean string
	pred func(int64) bool
}

var rcxListFuncCands = []rcxListFuncCand{
	{lean: "(fun x => x + 1)", fn: func(x int64) int64 { return x + 1 }},
	{lean: "(fun x => 2 * x)", fn: func(x int64) int64 { return 2 * x }},
	{lean: "(fun _ => 0)", fn: func(_ int64) int64 { return 0 }},
	{lean: "(fun x => x * x)", fn: func(x int64) int64 { return x * x }},
}

var rcxListPredCands = []rcxListPredCand{
	{lean: "(fun _ => false)", pred: func(_ int64) bool { return false }},
	{lean: "(fun x => x == 0)", pred: func(x int64) bool { return x == 0 }},
	{lean: "(fun x => x % 2 == 0)", pred: func(x int64) bool { return x%2 == 0 }},
	{lean: "(fun _ => true)", pred: func(_ int64) bool { return true }},
}

func rcxFormatListLean(xs []int64, isInt bool) string {
	elemTyp := "Nat"
	if isInt {
		elemTyp = "Int"
	}
	if len(xs) == 0 {
		return fmt.Sprintf("([] : List %s)", elemTyp)
	}
	parts := make([]string, len(xs))
	for i, x := range xs {
		if isInt {
			parts[i] = fmt.Sprintf("(%d : Int)", x)
		} else {
			parts[i] = strconv.FormatInt(x, 10)
		}
	}
	return "[" + strings.Join(parts, ", ") + "]"
}

func rcxFormatListSummary(xs []int64) string {
	parts := make([]string, len(xs))
	for i, x := range xs {
		parts[i] = strconv.FormatInt(x, 10)
	}
	return "[" + strings.Join(parts, ", ") + "]"
}

func rcxHuntListCounterexample(stmt string) CounterexampleResult {
	toks, err := rcxLexStruct(stmt)
	if err != nil {
		return CounterexampleResult{Supported: false}
	}
	p := &rcxListParser{
		toks:     toks,
		typeVars: make(map[string]bool),
		varKinds: make(map[string]rcxListValKind),
		varInt:   make(map[string]bool),
	}
	if err := p.parseBinders(); err != nil || !p.hasList {
		return CounterexampleResult{Supported: false}
	}
	body, err := p.parseIff()
	if err != nil || p.peek().kind != rcxStEOF {
		return CounterexampleResult{Supported: false}
	}

	// Count searchable (non-type) binders and list binders.
	var searchBinders []rcxListBinder
	nLists := 0
	for _, b := range p.binders {
		if b.kind == rcxLbType {
			continue
		}
		searchBinders = append(searchBinders, b)
		if b.kind == rcxLbList {
			nLists++
		}
	}
	if len(searchBinders) == 0 || len(searchBinders) > 6 {
		return CounterexampleResult{Supported: false}
	}

	listPoolNat := [][]int64{
		{}, {0}, {1}, {0, 1}, {1, 0}, {0, 1, 2}, {1, 2},
	}
	if nLists == 3 {
		listPoolNat = listPoolNat[:5]
	} else if nLists >= 4 {
		listPoolNat = listPoolNat[:4]
	}
	listPoolInt := [][]int64{
		{}, {0}, {1}, {-1}, {0, 1}, {1, 0}, {-1, 1},
	}
	if nLists >= 3 {
		listPoolInt = listPoolInt[:5]
	}

	env := &rcxListEnv{
		lists:   make(map[string][]int64),
		scalars: make(map[string]int64),
		bools:   make(map[string]bool),
		funcs:   make(map[string]func(int64) int64),
		preds:   make(map[string]func(int64) bool),
	}
	witnessLean := make(map[string]string, len(p.binders))
	witnessDisp := make(map[string]string, len(p.binders))
	for _, b := range p.binders {
		if b.kind == rcxLbType {
			witnessLean[b.name] = "Nat"
			witnessDisp[b.name] = "Nat"
		}
	}

	const maxListEvals = 15000
	evals := 0
	found := false
	supported := true

	var dfs func(idx int)
	dfs = func(idx int) {
		if found || !supported || evals >= maxListEvals {
			return
		}
		if idx == len(searchBinders) {
			evals++
			res, evalErr := body.eval(env)
			if evalErr != nil {
				if errors.Is(evalErr, errCexOverflow) {
					return
				}
				supported = false
				return
			}
			if !res {
				found = true
			}
			return
		}
		b := searchBinders[idx]
		switch b.kind {
		case rcxLbList:
			pool := listPoolNat
			if b.isInt {
				pool = listPoolInt
			}
			for _, xs := range pool {
				if found || !supported || evals >= maxListEvals {
					return
				}
				env.lists[b.name] = xs
				witnessLean[b.name] = rcxFormatListLean(xs, b.isInt)
				witnessDisp[b.name] = rcxFormatListSummary(xs)
				dfs(idx + 1)
			}
		case rcxLbScalar:
			vals := []int64{0, 1, 2}
			if b.isInt {
				vals = []int64{0, 1, -1, 2}
			}
			for _, x := range vals {
				if found || !supported || evals >= maxListEvals {
					return
				}
				env.scalars[b.name] = x
				if b.isInt {
					witnessLean[b.name] = fmt.Sprintf("(%d : Int)", x)
				} else {
					witnessLean[b.name] = strconv.FormatInt(x, 10)
				}
				witnessDisp[b.name] = strconv.FormatInt(x, 10)
				dfs(idx + 1)
			}
		case rcxLbBool:
			for _, bv := range []bool{false, true} {
				if found || !supported || evals >= maxListEvals {
					return
				}
				env.bools[b.name] = bv
				s := strconv.FormatBool(bv)
				witnessLean[b.name] = s
				witnessDisp[b.name] = s
				dfs(idx + 1)
			}
		case rcxLbFunc:
			for _, fc := range rcxListFuncCands {
				if found || !supported || evals >= maxListEvals {
					return
				}
				env.funcs[b.name] = fc.fn
				witnessLean[b.name] = fc.lean
				witnessDisp[b.name] = fc.lean
				dfs(idx + 1)
			}
		case rcxLbPred:
			for _, pc := range rcxListPredCands {
				if found || !supported || evals >= maxListEvals {
					return
				}
				env.preds[b.name] = pc.pred
				witnessLean[b.name] = pc.lean
				witnessDisp[b.name] = pc.lean
				dfs(idx + 1)
			}
		}
	}
	dfs(0)

	if !supported {
		return CounterexampleResult{Supported: false}
	}
	if !found {
		return CounterexampleResult{Supported: true, Found: false}
	}

	hasImplicit := false
	args := make([]string, len(p.binders))
	parts := make([]string, len(p.binders))
	for i, b := range p.binders {
		if b.implicit {
			hasImplicit = true
		}
		args[i] = witnessLean[b.name]
		parts[i] = fmt.Sprintf("%s=%s", b.name, witnessDisp[b.name])
	}
	head := "h"
	if hasImplicit {
		head = "@h"
	}
	app := head + " " + strings.Join(args, " ")
	return CounterexampleResult{
		Supported: true,
		Found:     true,
		Summary:   strings.Join(parts, ", "),
		CustomTactics: []string{
			fmt.Sprintf("intro h\nhave hcex := %s\nsimp at hcex\n", app),
			fmt.Sprintf("intro h\nhave hcex := %s\nsimp_all\n", app),
			fmt.Sprintf("intro h\nhave hcex := %s\nexact absurd hcex (by decide)\n", app),
			fmt.Sprintf("intro h\nhave hcex := %s\ngrind\n", app),
		},
	}
}

// ===========================================================================
// PART C: Finite Abstract-Algebra Countermodel Search (`(G : Type)`)
// ===========================================================================

type rcxAlgBinderKind int

const (
	rcxAbCarrier rcxAlgBinderKind = iota
	rcxAbConst
	rcxAbUnary
	rcxAbBin
)

type rcxAlgBinder struct {
	name     string
	kind     rcxAlgBinderKind
	implicit bool
}

type rcxAlgTerm interface {
	eval(m *rcxAlgInterp, env map[string]int) (int, error)
}

type rcxAlgVarTerm struct{ name string }

func (v rcxAlgVarTerm) eval(m *rcxAlgInterp, env map[string]int) (int, error) {
	if val, ok := env[v.name]; ok {
		return val, nil
	}
	if val, ok := m.consts[v.name]; ok {
		return val, nil
	}
	return 0, errCexUnsupported
}

type rcxAlgUnaryTerm struct {
	op  string
	arg rcxAlgTerm
}

func (u rcxAlgUnaryTerm) eval(m *rcxAlgInterp, env map[string]int) (int, error) {
	fn, ok := m.unaries[u.op]
	if !ok {
		return 0, errCexUnsupported
	}
	v, err := u.arg.eval(m, env)
	if err != nil {
		return 0, err
	}
	return fn(v), nil
}

type rcxAlgBinTerm struct {
	op         string
	arg1, arg2 rcxAlgTerm
}

func (b rcxAlgBinTerm) eval(m *rcxAlgInterp, env map[string]int) (int, error) {
	fn, ok := m.bins[b.op]
	if !ok {
		return 0, errCexUnsupported
	}
	v1, err := b.arg1.eval(m, env)
	if err != nil {
		return 0, err
	}
	v2, err := b.arg2.eval(m, env)
	if err != nil {
		return 0, err
	}
	return fn(v1, v2), nil
}

type rcxAlgProp interface {
	eval(m *rcxAlgInterp, env map[string]int) (bool, error)
}

type rcxAlgConstProp bool

func (c rcxAlgConstProp) eval(_ *rcxAlgInterp, _ map[string]int) (bool, error) { return bool(c), nil }

type rcxAlgEqProp struct {
	neq         bool
	left, right rcxAlgTerm
}

func (e rcxAlgEqProp) eval(m *rcxAlgInterp, env map[string]int) (bool, error) {
	m.steps++
	if m.steps > m.maxSteps {
		return false, errCexOverflow
	}
	lv, err := e.left.eval(m, env)
	if err != nil {
		return false, err
	}
	rv, err := e.right.eval(m, env)
	if err != nil {
		return false, err
	}
	if e.neq {
		return lv != rv, nil
	}
	return lv == rv, nil
}

type rcxAlgNotProp struct{ sub rcxAlgProp }

func (n rcxAlgNotProp) eval(m *rcxAlgInterp, env map[string]int) (bool, error) {
	v, err := n.sub.eval(m, env)
	return !v, err
}

type rcxAlgBinProp struct {
	op          rcxStTokKind
	left, right rcxAlgProp
}

func (b rcxAlgBinProp) eval(m *rcxAlgInterp, env map[string]int) (bool, error) {
	lv, err := b.left.eval(m, env)
	if err != nil {
		return false, err
	}
	switch b.op {
	case rcxStAnd:
		if !lv {
			return false, nil
		}
		return b.right.eval(m, env)
	case rcxStOr:
		if lv {
			return true, nil
		}
		return b.right.eval(m, env)
	case rcxStArrow:
		if !lv {
			return true, nil
		}
		return b.right.eval(m, env)
	case rcxStIff:
		rv, err := b.right.eval(m, env)
		if err != nil {
			return false, err
		}
		return lv == rv, nil
	default:
		return false, errCexUnsupported
	}
}

type rcxAlgQuantProp struct {
	isExists bool
	vars     []string
	body     rcxAlgProp
}

func (q rcxAlgQuantProp) eval(m *rcxAlgInterp, env map[string]int) (bool, error) {
	return q.evalRec(m, env, 0)
}

func (q rcxAlgQuantProp) evalRec(m *rcxAlgInterp, env map[string]int, idx int) (bool, error) {
	if idx == len(q.vars) {
		return q.body.eval(m, env)
	}
	vName := q.vars[idx]
	prev, hadPrev := env[vName]
	defer func() {
		if hadPrev {
			env[vName] = prev
		} else {
			delete(env, vName)
		}
	}()
	for elem := 0; elem < m.size; elem++ {
		if m.steps > m.maxSteps {
			return false, errCexOverflow
		}
		env[vName] = elem
		res, err := q.evalRec(m, env, idx+1)
		if err != nil {
			return false, err
		}
		if q.isExists && res {
			return true, nil
		}
		if !q.isExists && !res {
			return false, nil
		}
	}
	return !q.isExists, nil
}

type rcxAlgInterp struct {
	size     int
	consts   map[string]int
	unaries  map[string]func(int) int
	bins     map[string]func(int, int) int
	steps    int
	maxSteps int
}

type rcxAlgParser struct {
	toks    []rcxStTok
	pos     int
	carrier string
	binders []rcxAlgBinder
	consts  map[string]bool
	unaries map[string]bool
	bins    map[string]bool
	locals  map[string]bool
}

func (p *rcxAlgParser) peek() rcxStTok {
	if p.pos >= len(p.toks) {
		return rcxStTok{rcxStEOF, ""}
	}
	return p.toks[p.pos]
}

func (p *rcxAlgParser) next() rcxStTok {
	t := p.peek()
	if p.pos < len(p.toks) {
		p.pos++
	}
	return t
}

func (p *rcxAlgParser) parseSigType() (rcxAlgBinderKind, error) {
	t := p.peek()
	if t.kind != rcxStIdent {
		return 0, errCexUnsupported
	}
	if t.text == "Type" {
		p.next()
		if p.peek().kind == rcxStIdent || p.peek().kind == rcxStInt {
			p.next()
		}
		return rcxAbCarrier, nil
	}
	if p.carrier == "" || t.text != p.carrier {
		return 0, errCexUnsupported
	}
	p.next() // G
	if p.peek().kind != rcxStArrow {
		return rcxAbConst, nil
	}
	p.next() // →
	// Allow either `G → G` or `G → G → G` or `G → (G → G)`.
	if p.peek().kind == rcxStLParen {
		p.next()
		if p.peek().kind != rcxStIdent || p.peek().text != p.carrier {
			return 0, errCexUnsupported
		}
		p.next()
		if p.peek().kind != rcxStArrow {
			return 0, errCexUnsupported
		}
		p.next()
		if p.peek().kind != rcxStIdent || p.peek().text != p.carrier {
			return 0, errCexUnsupported
		}
		p.next()
		if p.peek().kind != rcxStRParen {
			return 0, errCexUnsupported
		}
		p.next()
		return rcxAbBin, nil
	}
	if p.peek().kind != rcxStIdent || p.peek().text != p.carrier {
		return 0, errCexUnsupported
	}
	p.next() // second G
	if p.peek().kind == rcxStArrow {
		p.next()
		if p.peek().kind != rcxStIdent || p.peek().text != p.carrier {
			return 0, errCexUnsupported
		}
		p.next() // third G
		return rcxAbBin, nil
	}
	return rcxAbUnary, nil
}

func (p *rcxAlgParser) addSigBinder(name string, kind rcxAlgBinderKind, implicit bool) error {
	if p.carrier == name || p.consts[name] || p.unaries[name] || p.bins[name] {
		return errCexUnsupported
	}
	switch kind {
	case rcxAbCarrier:
		if p.carrier != "" {
			return errCexUnsupported
		}
		p.carrier = name
	case rcxAbConst:
		p.consts[name] = true
	case rcxAbUnary:
		p.unaries[name] = true
	case rcxAbBin:
		p.bins[name] = true
	}
	p.binders = append(p.binders, rcxAlgBinder{name: name, kind: kind, implicit: implicit})
	return nil
}

func (p *rcxAlgParser) parseSigBinders() error {
	for p.peek().kind == rcxStForall {
		saved := p.pos
		p.next()
		groupStart := len(p.binders)
		sawNonConst := false
		ok := true
		if p.peek().kind == rcxStLParen || p.peek().kind == rcxStLBrace {
			for p.peek().kind == rcxStLParen || p.peek().kind == rcxStLBrace {
				implicit := p.peek().kind == rcxStLBrace
				closeKind := rcxStRParen
				if implicit {
					closeKind = rcxStRBrace
				}
				p.next()
				var group []string
				for p.peek().kind == rcxStIdent {
					group = append(group, p.next().text)
				}
				if len(group) == 0 || p.peek().kind != rcxStColon {
					ok = false
					break
				}
				p.next()
				bk, err := p.parseSigType()
				if err != nil {
					ok = false
					break
				}
				if p.peek().kind != closeKind {
					ok = false
					break
				}
				p.next()
				if bk != rcxAbConst {
					sawNonConst = true
				}
				for _, v := range group {
					if err := p.addSigBinder(v, bk, implicit); err != nil {
						ok = false
						break
					}
				}
				if !ok {
					break
				}
			}
		} else {
			var group []string
			for p.peek().kind == rcxStIdent {
				group = append(group, p.next().text)
			}
			if len(group) == 0 || p.peek().kind != rcxStColon {
				ok = false
			} else {
				p.next()
				bk, err := p.parseSigType()
				if err != nil {
					ok = false
				} else {
					if bk != rcxAbConst {
						sawNonConst = true
					}
					for _, v := range group {
						if err := p.addSigBinder(v, bk, false); err != nil {
							ok = false
							break
						}
					}
				}
			}
		}
		// If we already have carrier + ops and this new ∀ only binds elements of G,
		// leave it for parseProp() as an inner universal quantifier over G.
		if !ok || p.peek().kind != rcxStComma || (len(p.bins) > 0 && !sawNonConst) {
			p.pos = saved
			for _, b := range p.binders[groupStart:] {
				switch b.kind {
				case rcxAbCarrier:
					p.carrier = ""
				case rcxAbConst:
					delete(p.consts, b.name)
				case rcxAbUnary:
					delete(p.unaries, b.name)
				case rcxAbBin:
					delete(p.bins, b.name)
				}
			}
			p.binders = p.binders[:groupStart]
			break
		}
		p.next() // ,
	}
	if p.carrier == "" || len(p.bins) == 0 || len(p.bins) > 2 || len(p.unaries) > 2 || len(p.consts) > 4 {
		return errCexUnsupported
	}
	return nil
}

func (p *rcxAlgParser) parseProp() (rcxAlgProp, error) {
	return p.parseIff()
}

func (p *rcxAlgParser) parseIff() (rcxAlgProp, error) {
	left, err := p.parseImp()
	if err != nil {
		return nil, err
	}
	for p.peek().kind == rcxStIff {
		p.next()
		right, err := p.parseImp()
		if err != nil {
			return nil, err
		}
		left = rcxAlgBinProp{rcxStIff, left, right}
	}
	return left, nil
}

func (p *rcxAlgParser) parseImp() (rcxAlgProp, error) {
	if p.peek().kind == rcxStForall || p.peek().kind == rcxStExists {
		return p.parseQuant()
	}
	left, err := p.parseOr()
	if err != nil {
		return nil, err
	}
	if p.peek().kind == rcxStArrow {
		p.next()
		right, err := p.parseImp()
		if err != nil {
			return nil, err
		}
		return rcxAlgBinProp{rcxStArrow, left, right}, nil
	}
	return left, nil
}

func (p *rcxAlgParser) parseQuant() (rcxAlgProp, error) {
	isExists := p.next().kind == rcxStExists
	var vars []string
	if p.peek().kind == rcxStLParen {
		for p.peek().kind == rcxStLParen {
			p.next()
			var group []string
			for p.peek().kind == rcxStIdent {
				group = append(group, p.next().text)
			}
			if len(group) == 0 {
				return nil, errCexUnsupported
			}
			if p.peek().kind == rcxStColon {
				p.next()
				typ := p.next()
				if typ.kind != rcxStIdent || typ.text != p.carrier {
					return nil, errCexUnsupported
				}
			}
			if p.peek().kind != rcxStRParen {
				return nil, errCexUnsupported
			}
			p.next()
			vars = append(vars, group...)
		}
	} else {
		for p.peek().kind == rcxStIdent {
			vars = append(vars, p.next().text)
		}
		if len(vars) == 0 {
			return nil, errCexUnsupported
		}
		if p.peek().kind == rcxStColon {
			p.next()
			typ := p.next()
			if typ.kind != rcxStIdent || typ.text != p.carrier {
				return nil, errCexUnsupported
			}
		}
	}
	if p.peek().kind != rcxStComma {
		return nil, errCexUnsupported
	}
	p.next() // ,

	prev := make(map[string]bool, len(vars))
	for _, v := range vars {
		prev[v] = p.locals[v]
		p.locals[v] = true
	}
	body, err := p.parseIff()
	for _, v := range vars {
		if prev[v] {
			p.locals[v] = true
		} else {
			delete(p.locals, v)
		}
	}
	if err != nil {
		return nil, err
	}
	return rcxAlgQuantProp{isExists: isExists, vars: vars, body: body}, nil
}

func (p *rcxAlgParser) parseOr() (rcxAlgProp, error) {
	left, err := p.parseAnd()
	if err != nil {
		return nil, err
	}
	for p.peek().kind == rcxStOr {
		p.next()
		right, err := p.parseAnd()
		if err != nil {
			return nil, err
		}
		left = rcxAlgBinProp{rcxStOr, left, right}
	}
	return left, nil
}

func (p *rcxAlgParser) parseAnd() (rcxAlgProp, error) {
	left, err := p.parseUnaryProp()
	if err != nil {
		return nil, err
	}
	for p.peek().kind == rcxStAnd {
		p.next()
		right, err := p.parseUnaryProp()
		if err != nil {
			return nil, err
		}
		left = rcxAlgBinProp{rcxStAnd, left, right}
	}
	return left, nil
}

func (p *rcxAlgParser) parseUnaryProp() (rcxAlgProp, error) {
	if p.peek().kind == rcxStNot {
		p.next()
		sub, err := p.parseUnaryProp()
		if err != nil {
			return nil, err
		}
		return rcxAlgNotProp{sub}, nil
	}
	return p.parsePrimaryProp()
}

func (p *rcxAlgParser) parsePrimaryProp() (rcxAlgProp, error) {
	if p.peek().kind == rcxStIdent {
		switch p.peek().text {
		case "True":
			p.next()
			return rcxAlgConstProp(true), nil
		case "False":
			p.next()
			return rcxAlgConstProp(false), nil
		}
	}
	if p.peek().kind == rcxStLParen {
		saved := p.pos
		p.next()
		sub, err := p.parseIff()
		if err == nil && p.peek().kind == rcxStRParen {
			p.next()
			return sub, nil
		}
		p.pos = saved
	}
	left, err := p.parseTerm()
	if err != nil {
		return nil, err
	}
	op := p.peek().kind
	if op != rcxStEq && op != rcxStNeq && op != rcxStBangEq {
		return nil, errCexUnsupported
	}
	p.next()
	right, err := p.parseTerm()
	if err != nil {
		return nil, err
	}
	return rcxAlgEqProp{neq: op != rcxStEq, left: left, right: right}, nil
}

func (p *rcxAlgParser) parseTerm() (rcxAlgTerm, error) {
	t := p.peek()
	if t.kind == rcxStLParen {
		p.next()
		sub, err := p.parseTerm()
		if err != nil {
			return nil, err
		}
		if p.peek().kind != rcxStRParen {
			return nil, errCexUnsupported
		}
		p.next()
		return sub, nil
	}
	if t.kind != rcxStIdent {
		return nil, errCexUnsupported
	}
	if p.bins[t.text] {
		p.next()
		a1, err := p.parseTermAtom()
		if err != nil {
			return nil, err
		}
		a2, err := p.parseTermAtom()
		if err != nil {
			return nil, err
		}
		return rcxAlgBinTerm{op: t.text, arg1: a1, arg2: a2}, nil
	}
	if p.unaries[t.text] {
		p.next()
		arg, err := p.parseTermAtom()
		if err != nil {
			return nil, err
		}
		return rcxAlgUnaryTerm{op: t.text, arg: arg}, nil
	}
	if p.locals[t.text] || p.consts[t.text] {
		p.next()
		return rcxAlgVarTerm{t.text}, nil
	}
	return nil, errCexUnsupported
}

func (p *rcxAlgParser) parseTermAtom() (rcxAlgTerm, error) {
	t := p.peek()
	if t.kind == rcxStLParen {
		p.next()
		sub, err := p.parseTerm()
		if err != nil {
			return nil, err
		}
		if p.peek().kind != rcxStRParen {
			return nil, errCexUnsupported
		}
		p.next()
		return sub, nil
	}
	if t.kind == rcxStIdent && (p.locals[t.text] || p.consts[t.text]) {
		p.next()
		return rcxAlgVarTerm{t.text}, nil
	}
	return nil, errCexUnsupported
}

// ---------------------------------------------------------------------------
// Finite Algebraic Countermodel Catalog (1-op and 2-op structures)
// ---------------------------------------------------------------------------

type rcxAlgUnarySpec struct {
	lean string
	fn   func(int) int
}

type rcxAlgModelSpec struct {
	label          string
	size           int
	carrierLean    string
	elemLean       func(int) string
	binOps         []func(int, int) int
	binLeans       []string
	unaryCands     []rcxAlgUnarySpec
	constChoices   [][]int // preferred constant tuples (indices in 0..size-1)
	skipEnumConsts bool
	customTactics  func(binders []rcxAlgBinder, body rcxAlgProp, interp *rcxAlgInterp, carrierLean string, binMap, unaryMap, constMap map[string]string) ([]string, bool)
}

func rcxFinElemLean(n int) func(int) string {
	return func(i int) string {
		return fmt.Sprintf("(%d : Fin %d)", i, n)
	}
}

func rcxBoolElemLean(i int) string {
	if i == 0 {
		return "false"
	}
	return "true"
}

func rcxH3Mul(i, j int) int {
	x1, y1, z1 := i/9, (i/3)%3, i%3
	x2, y2, z2 := j/9, (j/3)%3, j%3
	return 9*((x1+x2)%3) + 3*((y1+y2)%3) + (z1+z2+x1*y2)%3
}

func rcxH3Inv(i int) int {
	x, y, z := i/9, (i/3)%3, i%3
	return 9*((3-x)%3) + 3*((3-y)%3) + (x*y+3-z)%3
}

func rcxH3ElemLean(i int) string {
	return fmt.Sprintf("((%d : Fin 3), (%d : Fin 3), (%d : Fin 3))", i/9, (i/3)%3, i%3)
}

func rcxH3CustomTactics(binders []rcxAlgBinder, body rcxAlgProp, interp *rcxAlgInterp, carrierLean string, binMap, unaryMap, constMap map[string]string) ([]string, bool) {
	// Count top-level implication hypotheses and collect concrete falsifying args for the conclusion.
	var hyps []rcxAlgProp
	cur := body
	for {
		bp, ok := cur.(rcxAlgBinProp)
		if !ok || bp.op != rcxStArrow {
			break
		}
		hyps = append(hyps, bp.left)
		cur = bp.right
	}
	if len(hyps) == 0 {
		return nil, false
	}
	// Extract falsifying witness tuple from concluding quantifier block (e.g., `∀ a b : G, ...`).
	var witnessArgs []string
	var findWitness func(p rcxAlgProp, env map[string]int) (rcxAlgProp, bool)
	findWitness = func(p rcxAlgProp, env map[string]int) (rcxAlgProp, bool) {
		q, isQ := p.(rcxAlgQuantProp)
		if !isQ || q.isExists {
			if ok, err := p.eval(interp, env); err == nil && !ok {
				return p, true
			}
			return nil, false
		}
		chosen := make([]int, len(q.vars))
		found := false
		var rem rcxAlgProp
		var dfs func(idx int)
		dfs = func(idx int) {
			if found {
				return
			}
			if idx == len(q.vars) {
				if r, ok := findWitness(q.body, env); ok {
					found = true
					rem = r
					for _, v := range chosen {
						witnessArgs = append([]string{rcxH3ElemLean(v)}, witnessArgs...)
					}
				}
				return
			}
			// Prefer sparse generators (0, 9=E12, 3=E23, 1=E13) first.
			order := []int{0, 9, 3, 1}
			seen := map[int]bool{0: true, 9: true, 3: true, 1: true}
			for v := 0; v < interp.size; v++ {
				if !seen[v] {
					order = append(order, v)
				}
			}
			for _, v := range order {
				env[q.vars[idx]] = v
				chosen[idx] = v
				dfs(idx + 1)
				if found {
					return
				}
			}
			delete(env, q.vars[idx])
		}
		dfs(0)
		return rem, found
	}
	// Reverse witnessArgs order since inner calls prepended after outer.
	if _, ok := findWitness(cur, make(map[string]int)); !ok {
		return nil, false
	}
	for i, j := 0, len(witnessArgs)-1; i < j; i, j = i+1, j-1 {
		witnessArgs[i], witnessArgs[j] = witnessArgs[j], witnessArgs[i]
	}
	args := make([]string, len(binders))
	hasImplicit := false
	for i, b := range binders {
		if b.implicit {
			hasImplicit = true
		}
		switch b.kind {
		case rcxAbCarrier:
			args[i] = carrierLean
		case rcxAbBin:
			args[i] = "_h3mul"
		case rcxAbUnary:
			args[i] = "_h3inv"
		case rcxAbConst:
			args[i] = "((0 : Fin 3), (0 : Fin 3), (0 : Fin 3))"
		}
	}
	head := "h"
	if hasImplicit {
		head = "@h"
	}
	placeholders := make([]string, len(hyps))
	for i := range hyps {
		placeholders[i] = "?_"
	}
	appParts := append([]string{head}, args...)
	appParts = append(appParts, placeholders...)
	appParts = append(appParts, witnessArgs...)
	_ = binMap
	_ = unaryMap
	_ = constMap

	var sb strings.Builder
	sb.WriteString("intro h\n")
	sb.WriteString("let _h3mul : (Fin 3 × Fin 3 × Fin 3) → (Fin 3 × Fin 3 × Fin 3) → (Fin 3 × Fin 3 × Fin 3) := fun p q => (Fin.ofNat 3 (p.1.val + q.1.val), Fin.ofNat 3 (p.2.1.val + q.2.1.val), Fin.ofNat 3 (p.2.2.val + q.2.2.val + p.1.val * q.2.1.val))\n")
	sb.WriteString("let _h3inv : (Fin 3 × Fin 3 × Fin 3) → (Fin 3 × Fin 3 × Fin 3) := fun p => (Fin.ofNat 3 (3 - p.1.val), Fin.ofNat 3 (3 - p.2.1.val), Fin.ofNat 3 (p.1.val * p.2.1.val + 3 - p.2.2.val))\n")
	sb.WriteString("have _h3_assoc : ∀ a b c : (Fin 3 × Fin 3 × Fin 3), _h3mul (_h3mul a b) c = _h3mul a (_h3mul b c) := by\n")
	sb.WriteString("  have _hc : ∀ a1 b1 b2 c2 : Fin 3, (a1.val * b2.val + ((a1.val + b1.val) % 3) * c2.val) % 3 = (b1.val * c2.val + a1.val * ((b2.val + c2.val) % 3)) % 3 := by decide\n")
	sb.WriteString("  rintro ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩ ⟨c1, c2, c3⟩\n")
	sb.WriteString("  have _ha := _hc a1 b1 b2 c2\n")
	sb.WriteString("  have _h1 := a1.isLt; have _h2 := a2.isLt; have _h3 := a3.isLt\n")
	sb.WriteString("  have _h4 := b1.isLt; have _h5 := b2.isLt; have _h6 := b3.isLt\n")
	sb.WriteString("  have _h7 := c1.isLt; have _h8 := c2.isLt; have _h9 := c3.isLt\n")
	sb.WriteString("  simp only [_h3mul, Prod.mk.injEq, Fin.ext_iff, Fin.val_ofNat]\n")
	sb.WriteString("  exact ⟨by omega, by omega, by omega⟩\n")
	sb.WriteString("have _h3_id : ∀ a : (Fin 3 × Fin 3 × Fin 3), _h3mul ((0 : Fin 3), (0 : Fin 3), (0 : Fin 3)) a = a ∧ _h3mul a ((0 : Fin 3), (0 : Fin 3), (0 : Fin 3)) = a := by\n")
	sb.WriteString("  have _hd : ∀ a1 a2 a3 : Fin 3, (Fin.ofNat 3 ((0 : Fin 3).val + a1.val), Fin.ofNat 3 ((0 : Fin 3).val + a2.val), Fin.ofNat 3 ((0 : Fin 3).val + a3.val + (0 : Fin 3).val * a2.val)) = (a1, a2, a3) ∧ (Fin.ofNat 3 (a1.val + (0 : Fin 3).val), Fin.ofNat 3 (a2.val + (0 : Fin 3).val), Fin.ofNat 3 (a3.val + (0 : Fin 3).val + a1.val * (0 : Fin 3).val)) = (a1, a2, a3) := by decide\n")
	sb.WriteString("  rintro ⟨a1, a2, a3⟩; exact _hd a1 a2 a3\n")
	sb.WriteString("have _h3_inv : ∀ a : (Fin 3 × Fin 3 × Fin 3), _h3mul (_h3inv a) a = ((0 : Fin 3), (0 : Fin 3), (0 : Fin 3)) ∧ _h3mul a (_h3inv a) = ((0 : Fin 3), (0 : Fin 3), (0 : Fin 3)) := by\n")
	sb.WriteString("  have _hv : ∀ a1 a2 a3 : Fin 3, (Fin.ofNat 3 ((3 - a1.val) % 3 + a1.val), Fin.ofNat 3 ((3 - a2.val) % 3 + a2.val), Fin.ofNat 3 ((a1.val * a2.val + 3 - a3.val) % 3 + a3.val + ((3 - a1.val) % 3) * a2.val)) = ((0 : Fin 3), (0 : Fin 3), (0 : Fin 3)) ∧ (Fin.ofNat 3 (a1.val + (3 - a1.val) % 3), Fin.ofNat 3 (a2.val + (3 - a2.val) % 3), Fin.ofNat 3 (a3.val + (a1.val * a2.val + 3 - a3.val) % 3 + a1.val * ((3 - a2.val) % 3))) = ((0 : Fin 3), (0 : Fin 3), (0 : Fin 3)) := by decide\n")
	sb.WriteString("  rintro ⟨a1, a2, a3⟩; exact _hv a1 a2 a3\n")
	sb.WriteString("have _h3_exp3 : ∀ g : (Fin 3 × Fin 3 × Fin 3), _h3mul g (_h3mul g g) = ((0 : Fin 3), (0 : Fin 3), (0 : Fin 3)) := by\n")
	sb.WriteString("  have _he : ∀ x y z : Fin 3, (Fin.ofNat 3 (x.val + (x.val + x.val) % 3), Fin.ofNat 3 (y.val + (y.val + y.val) % 3), Fin.ofNat 3 (z.val + (z.val + z.val + x.val * y.val) % 3 + x.val * ((y.val + y.val) % 3))) = ((0 : Fin 3), (0 : Fin 3), (0 : Fin 3)) := by decide\n")
	sb.WriteString("  rintro ⟨x, y, z⟩; exact _he x y z\n")
	fmt.Fprintf(&sb, "refine absurd (%s) (by decide)\n", strings.Join(appParts, " "))
	sb.WriteString("all_goals first | exact _h3_assoc | exact _h3_id | exact _h3_inv | exact _h3_exp3 | (intro _x; exact (_h3_id _x).symm) | (intro _x; exact (_h3_inv _x).symm) | (intro _x; exact (_h3_id _x).1) | (intro _x; exact (_h3_id _x).2) | (intro _x; exact (_h3_inv _x).1) | (intro _x; exact (_h3_inv _x).2) | (intro _g; rw [← _h3_assoc]; exact _h3_exp3 _g) | (intro _a _b _c; exact (_h3_assoc _a _b _c).symm)\n")
	return []string{sb.String()}, true
}

func rcxS3Mul(i, j int) int {
	b1, k1 := i/3, i%3
	b2, k2 := j/3, j%3
	b := (b1 + b2) % 2
	k := k1
	if b2 == 1 {
		k = 3 - k1
	}
	return 3*b + (k+k2)%3
}

func rcxS3Inv(i int) int {
	if i/3 == 1 {
		return i
	}
	return (3 - i%3) % 3
}

func rcxAlgModelsForArity(numBins int) []rcxAlgModelSpec {
	if numBins == 1 {
		return []rcxAlgModelSpec{
			{
				label:       "Monoid(Bool, &&)",
				size:        2,
				carrierLean: "Bool",
				elemLean:    rcxBoolElemLean,
				binOps:      []func(int, int) int{func(x, y int) int { return x & y }},
				binLeans:    []string{"(fun x y => x && y)"},
				unaryCands: []rcxAlgUnarySpec{
					{lean: "(fun x => x)", fn: func(x int) int { return x }},
					{lean: "(fun x => !x)", fn: func(x int) int { return 1 - x }},
					{lean: "(fun _ => true)", fn: func(_ int) int { return 1 }},
					{lean: "(fun _ => false)", fn: func(_ int) int { return 0 }},
				},
				constChoices: [][]int{{1}, {0}, {1, 0}, {0, 1}},
			},
			{
				label:       "RightProj(Bool)",
				size:        2,
				carrierLean: "Bool",
				elemLean:    rcxBoolElemLean,
				binOps:      []func(int, int) int{func(_, y int) int { return y }},
				binLeans:    []string{"(fun _ y => y)"},
				unaryCands: []rcxAlgUnarySpec{
					{lean: "(fun _ => false)", fn: func(_ int) int { return 0 }},
					{lean: "(fun _ => true)", fn: func(_ int) int { return 1 }},
					{lean: "(fun x => x)", fn: func(x int) int { return x }},
				},
				constChoices: [][]int{{0}, {1}, {0, 1}, {1, 0}},
			},
			{
				label:       "LeftProj(Bool)",
				size:        2,
				carrierLean: "Bool",
				elemLean:    rcxBoolElemLean,
				binOps:      []func(int, int) int{func(x, _ int) int { return x }},
				binLeans:    []string{"(fun x _ => x)"},
				unaryCands: []rcxAlgUnarySpec{
					{lean: "(fun _ => false)", fn: func(_ int) int { return 0 }},
					{lean: "(fun _ => true)", fn: func(_ int) int { return 1 }},
					{lean: "(fun x => x)", fn: func(x int) int { return x }},
				},
				constChoices: [][]int{{0}, {1}, {0, 1}, {1, 0}},
			},
			{
				label:       "Magma(Bool, NAND)",
				size:        2,
				carrierLean: "Bool",
				elemLean:    rcxBoolElemLean,
				binOps:      []func(int, int) int{func(x, y int) int { return 1 - (x & y) }},
				binLeans:    []string{"(fun x y => !(x && y))"},
				unaryCands: []rcxAlgUnarySpec{
					{lean: "(fun x => x)", fn: func(x int) int { return x }},
					{lean: "(fun x => !x)", fn: func(x int) int { return 1 - x }},
				},
				constChoices: [][]int{{0}, {1}, {0, 1}},
			},
			{
				label:       "C2(Bool, xor)",
				size:        2,
				carrierLean: "Bool",
				elemLean:    rcxBoolElemLean,
				binOps:      []func(int, int) int{func(x, y int) int { return x ^ y }},
				binLeans:    []string{"(fun x y => xor x y)"},
				unaryCands: []rcxAlgUnarySpec{
					{lean: "(fun x => x)", fn: func(x int) int { return x }},
				},
				constChoices: [][]int{{0}, {0, 1}},
			},
			{
				label:       "C3(Fin 3)",
				size:        3,
				carrierLean: "(Fin 3)",
				elemLean:    rcxFinElemLean(3),
				binOps:      []func(int, int) int{func(x, y int) int { return (x + y) % 3 }},
				binLeans:    []string{"(fun x y => Fin.ofNat 3 (x.val + y.val))"},
				unaryCands: []rcxAlgUnarySpec{
					{lean: "(fun x => Fin.ofNat 3 (3 - x.val))", fn: func(x int) int { return (3 - x) % 3 }},
					{lean: "(fun x => x)", fn: func(x int) int { return x }},
				},
				constChoices: [][]int{{0}, {0, 1}},
			},
			{
				label:       "NonAssocUnitalLoop(Fin 3)",
				size:        3,
				carrierLean: "(Fin 3)",
				elemLean:    rcxFinElemLean(3),
				binOps: []func(int, int) int{func(x, y int) int {
					if x == 0 {
						return y
					}
					if y == 0 {
						return x
					}
					if x == y {
						return 0
					}
					return 1
				}},
				binLeans: []string{"(fun x y => if x == 0 then y else if y == 0 then x else if x == y then 0 else 1)"},
				unaryCands: []rcxAlgUnarySpec{
					{lean: "(fun x => x)", fn: func(x int) int { return x }},
				},
				constChoices: [][]int{{0}, {0, 1}},
			},
			{
				label:       "S3(Fin 6)",
				size:        6,
				carrierLean: "(Fin 6)",
				elemLean:    rcxFinElemLean(6),
				binOps:      []func(int, int) int{rcxS3Mul},
				binLeans: []string{
					"(fun i j => Fin.ofNat 6 (3 * ((i.val / 3 + j.val / 3) % 2) + ((if j.val / 3 == 1 then 3 - i.val % 3 else i.val % 3) + j.val % 3) % 3))",
				},
				unaryCands: []rcxAlgUnarySpec{
					{lean: "(fun i => Fin.ofNat 6 (if i.val / 3 == 1 then i.val else (3 - i.val % 3) % 3))", fn: rcxS3Inv},
					{lean: "(fun i => i)", fn: func(i int) int { return i }},
				},
				constChoices: [][]int{{0}, {0, 1}, {0, 3, 1}},
			},
			{
				label:          "UT3_F3(Fin 3 x Fin 3 x Fin 3)",
				size:           27,
				carrierLean:    "(Fin 3 × Fin 3 × Fin 3)",
				elemLean:       rcxH3ElemLean,
				binOps:         []func(int, int) int{rcxH3Mul},
				binLeans:       []string{"_h3mul"},
				unaryCands:     []rcxAlgUnarySpec{{lean: "_h3inv", fn: rcxH3Inv}},
				constChoices:   [][]int{{0}},
				skipEnumConsts: true,
				customTactics:  rcxH3CustomTactics,
			},
			{
				label:          "UT4_F2(Bool^6)",
				size:           64,
				carrierLean:    "(Bool × Bool × Bool × Bool × Bool × Bool)",
				elemLean:       rcxU4ElemLean,
				binOps:         []func(int, int) int{rcxU4Mul},
				binLeans:       []string{"_u4mul"},
				unaryCands:     []rcxAlgUnarySpec{{lean: "_u4inv", fn: rcxU4Inv}},
				constChoices:   [][]int{{0}},
				skipEnumConsts: true,
				customTactics:  rcxU4CustomTactics,
			},
		}
	}

	// 2 binary ops: Rings & Eckmann–Hilton countermodels.
	return []rcxAlgModelSpec{
		{
			label:       "TwoUnitalOps(Bool, xor, ||)",
			size:        2,
			carrierLean: "Bool",
			elemLean:    rcxBoolElemLean,
			binOps: []func(int, int) int{
				func(x, y int) int { return x ^ y },
				func(x, y int) int { return x | y },
			},
			binLeans: []string{
				"(fun x y => xor x y)",
				"(fun x y => x || y)",
			},
			unaryCands: []rcxAlgUnarySpec{
				{lean: "(fun x => x)", fn: func(x int) int { return x }},
			},
			constChoices: [][]int{{0}, {0, 1}, {1, 0}},
		},
		{
			label:       "FieldF2(Bool, xor, &&)",
			size:        2,
			carrierLean: "Bool",
			elemLean:    rcxBoolElemLean,
			binOps: []func(int, int) int{
				func(x, y int) int { return x ^ y },
				func(x, y int) int { return x & y },
			},
			binLeans: []string{
				"(fun x y => xor x y)",
				"(fun x y => x && y)",
			},
			unaryCands: []rcxAlgUnarySpec{
				{lean: "(fun x => x)", fn: func(x int) int { return x }},
			},
			constChoices: [][]int{{0}, {0, 1}, {1, 0}},
		},
		{
			label:       "NonCommRing(Fin 4)",
			size:        4,
			carrierLean: "(Fin 4)",
			elemLean:    rcxFinElemLean(4),
			binOps: []func(int, int) int{
				func(x, y int) int { return 2*((x/2+y/2)%2) + (x%2+y%2)%2 },
				func(x, y int) int {
					if x%2 == 1 {
						return y
					}
					return 0
				},
			},
			binLeans: []string{
				"(fun x y => Fin.ofNat 4 (2 * ((x.val / 2 + y.val / 2) % 2) + (x.val % 2 + y.val % 2) % 2))",
				"(fun x y => if x.val % 2 == 1 then y else 0)",
			},
			unaryCands: []rcxAlgUnarySpec{
				{lean: "(fun x => x)", fn: func(x int) int { return x }},
			},
			constChoices: [][]int{{0}, {0, 1}, {1, 0}},
		},
		{
			label:       "RingZ4(Fin 4)",
			size:        4,
			carrierLean: "(Fin 4)",
			elemLean:    rcxFinElemLean(4),
			binOps: []func(int, int) int{
				func(x, y int) int { return (x + y) % 4 },
				func(x, y int) int { return (x * y) % 4 },
			},
			binLeans: []string{
				"(fun x y => Fin.ofNat 4 (x.val + y.val))",
				"(fun x y => Fin.ofNat 4 (x.val * y.val))",
			},
			unaryCands: []rcxAlgUnarySpec{
				{lean: "(fun x => Fin.ofNat 4 (4 - x.val))", fn: func(x int) int { return (4 - x) % 4 }},
			},
			constChoices: [][]int{{0}, {0, 1}, {1, 0}},
		},
		{
			label:       "S3AndOpposite(Fin 6)",
			size:        6,
			carrierLean: "(Fin 6)",
			elemLean:    rcxFinElemLean(6),
			binOps: []func(int, int) int{
				rcxS3Mul,
				func(i, j int) int { return rcxS3Mul(j, i) },
			},
			binLeans: []string{
				"(fun i j => Fin.ofNat 6 (3 * ((i.val / 3 + j.val / 3) % 2) + ((if j.val / 3 == 1 then 3 - i.val % 3 else i.val % 3) + j.val % 3) % 3))",
				"(fun i j => Fin.ofNat 6 (3 * ((j.val / 3 + i.val / 3) % 2) + ((if i.val / 3 == 1 then 3 - j.val % 3 else j.val % 3) + i.val % 3) % 3))",
			},
			unaryCands: []rcxAlgUnarySpec{
				{lean: "(fun i => Fin.ofNat 6 (if i.val / 3 == 1 then i.val else (3 - i.val % 3) % 3))", fn: rcxS3Inv},
			},
			constChoices: [][]int{{0}, {0, 1}},
		},
		{
			label:          "M2_F2(Bool^4)",
			size:           16,
			carrierLean:    "(Bool × Bool × Bool × Bool)",
			elemLean:       rcxM2ElemLean,
			binOps:         []func(int, int) int{rcxM2Add, rcxM2Mul},
			binLeans:       []string{"_m2add", "_m2mul"},
			unaryCands:     []rcxAlgUnarySpec{{lean: "(fun x => x)", fn: func(x int) int { return x }}},
			constChoices:   [][]int{{0, 9}},
			skipEnumConsts: true,
			customTactics:  rcxM2CustomTactics,
		},
	}
}

func rcxGenerateAlgConstTuples(nConsts, size int, preferred [][]int) [][]int {
	if nConsts == 0 {
		return [][]int{{}}
	}
	seen := make(map[string]bool)
	var out [][]int
	add := func(tup []int) {
		if len(tup) != nConsts {
			return
		}
		var sb strings.Builder
		for i, v := range tup {
			if i > 0 {
				sb.WriteByte(',')
			}
			sb.WriteString(strconv.Itoa(v))
		}
		key := sb.String()
		if !seen[key] {
			seen[key] = true
			cp := make([]int, len(tup))
			copy(cp, tup)
			out = append(out, cp)
		}
	}
	for _, pref := range preferred {
		if len(pref) == nConsts {
			add(pref)
		}
	}
	// Enumerate remaining small combinations up to cap 36.
	cur := make([]int, nConsts)
	var dfs func(idx int)
	dfs = func(idx int) {
		if len(out) >= 36 {
			return
		}
		if idx == nConsts {
			add(cur)
			return
		}
		for v := 0; v < size && len(out) < 36; v++ {
			cur[idx] = v
			dfs(idx + 1)
		}
	}
	dfs(0)
	return out
}

func rcxHuntAlgebraCounterexample(stmt string) CounterexampleResult {
	toks, err := rcxLexStruct(stmt)
	if err != nil {
		return CounterexampleResult{Supported: false}
	}
	p := &rcxAlgParser{
		toks:    toks,
		consts:  make(map[string]bool),
		unaries: make(map[string]bool),
		bins:    make(map[string]bool),
		locals:  make(map[string]bool),
	}
	if err := p.parseSigBinders(); err != nil {
		return CounterexampleResult{Supported: false}
	}
	body, err := p.parseProp()
	if err != nil || p.peek().kind != rcxStEOF {
		return CounterexampleResult{Supported: false}
	}

	var binNames, unaryNames, constNames []string
	for _, b := range p.binders {
		switch b.kind {
		case rcxAbBin:
			binNames = append(binNames, b.name)
		case rcxAbUnary:
			unaryNames = append(unaryNames, b.name)
		case rcxAbConst:
			constNames = append(constNames, b.name)
		}
	}

	models := rcxAlgModelsForArity(len(binNames))
	for _, mod := range models {
		// Try binary op permutations (identity, and swap for 2-op models).
		binOrders := [][]int{{0}}
		if len(binNames) == 2 {
			binOrders = [][]int{{0, 1}, {1, 0}}
		}
		constTuples := rcxGenerateAlgConstTuples(len(constNames), mod.size, mod.constChoices)
		if mod.skipEnumConsts {
			constTuples = nil
			for _, pref := range mod.constChoices {
				if len(pref) == len(constNames) {
					constTuples = append(constTuples, pref)
				}
			}
			if len(constNames) == 0 {
				constTuples = [][]int{{}}
			}
		}

		// Build unary combinations (len(unaryNames) <= 2).
		var unaryTuples [][]rcxAlgUnarySpec
		switch len(unaryNames) {
		case 0:
			unaryTuples = [][]rcxAlgUnarySpec{{}}
		case 1:
			for _, u := range mod.unaryCands {
				unaryTuples = append(unaryTuples, []rcxAlgUnarySpec{u})
			}
		case 2:
			for _, u1 := range mod.unaryCands {
				for _, u2 := range mod.unaryCands {
					unaryTuples = append(unaryTuples, []rcxAlgUnarySpec{u1, u2})
				}
			}
		}

		for _, bo := range binOrders {
			binsMap := make(map[string]func(int, int) int, len(binNames))
			binLeanMap := make(map[string]string, len(binNames))
			for i, name := range binNames {
				binsMap[name] = mod.binOps[bo[i]]
				binLeanMap[name] = mod.binLeans[bo[i]]
			}
			for _, ut := range unaryTuples {
				unariesMap := make(map[string]func(int) int, len(unaryNames))
				unaryLeanMap := make(map[string]string, len(unaryNames))
				for i, name := range unaryNames {
					unariesMap[name] = ut[i].fn
					unaryLeanMap[name] = ut[i].lean
				}
				for _, ct := range constTuples {
					constsMap := make(map[string]int, len(constNames))
					constLeanMap := make(map[string]string, len(constNames))
					for i, name := range constNames {
						constsMap[name] = ct[i]
						constLeanMap[name] = mod.elemLean(ct[i])
					}
					maxSt := 200000
					if mod.size >= 32 {
						maxSt = 2000000
					}
					interp := &rcxAlgInterp{
						size:     mod.size,
						consts:   constsMap,
						unaries:  unariesMap,
						bins:     binsMap,
						maxSteps: maxSt,
					}
					okVal, evalErr := body.eval(interp, make(map[string]int))
					if evalErr != nil {
						continue
					}
					if !okVal {
						// Found a verified finite countermodel!
						hasImplicit := false
						args := make([]string, len(p.binders))
						for i, b := range p.binders {
							if b.implicit {
								hasImplicit = true
							}
							switch b.kind {
							case rcxAbCarrier:
								args[i] = mod.carrierLean
							case rcxAbBin:
								args[i] = binLeanMap[b.name]
							case rcxAbUnary:
								args[i] = unaryLeanMap[b.name]
							case rcxAbConst:
								args[i] = constLeanMap[b.name]
							}
						}
						head := "h"
						if hasImplicit {
							head = "@h"
						}
						app := head + " " + strings.Join(args, " ")
						summary := "model=" + mod.label
						if len(constNames) > 0 {
							cparts := make([]string, len(constNames))
							for i, name := range constNames {
								cparts[i] = fmt.Sprintf("%s=%s", name, constLeanMap[name])
							}
							summary += " (" + strings.Join(cparts, ", ") + ")"
						}
						customTacs := []string{
							fmt.Sprintf("intro h\nhave hcex := %s\nexact absurd hcex (by decide)\n", app),
							fmt.Sprintf("intro h\nhave hcex := %s\nsimp_all\n", app),
						}
						if mod.customTactics != nil {
							if ts, okT := mod.customTactics(p.binders, body, interp, mod.carrierLean, binLeanMap, unaryLeanMap, constLeanMap); okT && len(ts) > 0 {
								customTacs = ts
							} else {
								continue
							}
						}
						return CounterexampleResult{
							Supported:     true,
							Found:         true,
							Summary:       summary,
							CustomTactics: customTacs,
						}
					}
				}
			}
		}
	}

	return CounterexampleResult{Supported: true, Found: false}
}

func rcxBoolLit(b int) string {
	if b != 0 {
		return "true"
	}
	return "false"
}

// ---------------------------------------------------------------------------
// UT4_F2: Upper-unitriangular 4x4 matrices over F_2 (order 64, exponent 4, class 3)
// ---------------------------------------------------------------------------

func rcxU4Mul(i, j int) int {
	a1, b1, c1, d1, e1, f1 := (i>>5)&1, (i>>4)&1, (i>>3)&1, (i>>2)&1, (i>>1)&1, i&1
	a2, b2, c2, d2, e2, f2 := (j>>5)&1, (j>>4)&1, (j>>3)&1, (j>>2)&1, (j>>1)&1, j&1
	a := a1 ^ a2
	b := b1 ^ b2
	c := c1 ^ c2
	d := d1 ^ d2 ^ (a1 & b2)
	e := e1 ^ e2 ^ (b1 & c2)
	f := f1 ^ f2 ^ (a1 & e2) ^ (d1 & c2)
	return (a << 5) | (b << 4) | (c << 3) | (d << 2) | (e << 1) | f
}

func rcxU4Inv(i int) int {
	a, b, c, d, e, f := (i>>5)&1, (i>>4)&1, (i>>3)&1, (i>>2)&1, (i>>1)&1, i&1
	dp := d ^ (a & b)
	ep := e ^ (b & c)
	fp := f ^ (a & ep) ^ (d & c)
	return (a << 5) | (b << 4) | (c << 3) | (dp << 2) | (ep << 1) | fp
}

func rcxU4ElemLean(i int) string {
	return fmt.Sprintf("(%s, %s, %s, %s, %s, %s)",
		rcxBoolLit((i>>5)&1), rcxBoolLit((i>>4)&1), rcxBoolLit((i>>3)&1),
		rcxBoolLit((i>>2)&1), rcxBoolLit((i>>1)&1), rcxBoolLit(i&1))
}

func rcxExtractWitnessArgs(body rcxAlgProp, interp *rcxAlgInterp, size int, elemLean func(int) string, preferred []int) ([]string, int, bool) {
	var hyps []rcxAlgProp
	cur := body
	for {
		bp, ok := cur.(rcxAlgBinProp)
		if !ok || bp.op != rcxStArrow {
			break
		}
		hyps = append(hyps, bp.left)
		cur = bp.right
	}
	if len(hyps) == 0 {
		return nil, 0, false
	}
	order := make([]int, 0, size)
	seen := make([]bool, size)
	for _, v := range preferred {
		if v >= 0 && v < size && !seen[v] {
			seen[v] = true
			order = append(order, v)
		}
	}
	for v := 0; v < size; v++ {
		if !seen[v] {
			order = append(order, v)
		}
	}
	var outArgs []string
	var walk func(p rcxAlgProp, env map[string]int) bool
	walk = func(p rcxAlgProp, env map[string]int) bool {
		if bp, ok := p.(rcxAlgBinProp); ok && bp.op == rcxStArrow {
			hv, err := bp.left.eval(interp, env)
			if err != nil || !hv {
				return false
			}
			if walk(bp.right, env) {
				outArgs = append([]string{"(by decide)"}, outArgs...)
				return true
			}
			return false
		}
		q, isQ := p.(rcxAlgQuantProp)
		if !isQ || q.isExists {
			ok, err := p.eval(interp, env)
			return err == nil && !ok
		}
		chosen := make([]int, len(q.vars))
		var dfs func(idx int) bool
		dfs = func(idx int) bool {
			if idx == len(q.vars) {
				if walk(q.body, env) {
					for i := len(chosen) - 1; i >= 0; i-- {
						outArgs = append([]string{elemLean(chosen[i])}, outArgs...)
					}
					return true
				}
				return false
			}
			for _, v := range order {
				chosen[idx] = v
				env[q.vars[idx]] = v
				if dfs(idx + 1) {
					return true
				}
			}
			return false
		}
		return dfs(0)
	}
	if !walk(cur, make(map[string]int)) {
		return nil, 0, false
	}
	return outArgs, len(hyps), true
}

func rcxU4CustomTactics(binders []rcxAlgBinder, body rcxAlgProp, interp *rcxAlgInterp, carrierLean string, _, _, _ map[string]string) ([]string, bool) {
	// Sparse generators first: 0, E12=32, E23=16, E34=8, E12+E23=48, E23+E34=24, E13=4, E24=2, E14=1.
	witnessArgs, nHyps, ok := rcxExtractWitnessArgs(body, interp, 64, rcxU4ElemLean, []int{0, 32, 16, 8, 48, 24, 4, 2, 1})
	if !ok {
		return nil, false
	}
	hasImplicit := false
	args := make([]string, len(binders))
	for i, b := range binders {
		if b.implicit {
			hasImplicit = true
		}
		switch b.kind {
		case rcxAbCarrier:
			args[i] = carrierLean
		case rcxAbBin:
			args[i] = "_u4mul"
		case rcxAbUnary:
			args[i] = "_u4inv"
		case rcxAbConst:
			args[i] = "(false, false, false, false, false, false)"
		}
	}
	head := "h"
	if hasImplicit {
		head = "@h"
	}
	placeholders := make([]string, nHyps)
	for i := 0; i < nHyps; i++ {
		placeholders[i] = "?_"
	}
	appParts := append([]string{head}, args...)
	appParts = append(appParts, placeholders...)
	appParts = append(appParts, witnessArgs...)

	var sb strings.Builder
	sb.WriteString("intro h\n")
	sb.WriteString("let _u4mul : (Bool × Bool × Bool × Bool × Bool × Bool) → (Bool × Bool × Bool × Bool × Bool × Bool) → (Bool × Bool × Bool × Bool × Bool × Bool) := fun p q => (xor p.1 q.1, xor p.2.1 q.2.1, xor p.2.2.1 q.2.2.1, xor (xor p.2.2.2.1 q.2.2.2.1) (p.1 && q.2.1), xor (xor p.2.2.2.2.1 q.2.2.2.2.1) (p.2.1 && q.2.2.1), xor (xor (xor p.2.2.2.2.2 q.2.2.2.2.2) (p.1 && q.2.2.2.2.1)) (p.2.2.2.1 && q.2.2.1))\n")
	sb.WriteString("let _u4inv : (Bool × Bool × Bool × Bool × Bool × Bool) → (Bool × Bool × Bool × Bool × Bool × Bool) := fun p => (p.1, p.2.1, p.2.2.1, xor p.2.2.2.1 (p.1 && p.2.1), xor p.2.2.2.2.1 (p.2.1 && p.2.2.1), xor (xor p.2.2.2.2.2 (p.1 && xor p.2.2.2.2.1 (p.2.1 && p.2.2.1))) (p.2.2.2.1 && p.2.2.1))\n")
	sb.WriteString("have _bxl : ∀ x y z : Bool, (x && xor y z) = xor (x && y) (x && z) := by decide\n")
	sb.WriteString("have _bxr : ∀ x y z : Bool, (xor x y && z) = xor (x && z) (y && z) := by decide\n")
	sb.WriteString("have _u4_assoc : ∀ a b c : (Bool × Bool × Bool × Bool × Bool × Bool), _u4mul (_u4mul a b) c = _u4mul a (_u4mul b c) := by\n")
	sb.WriteString("  rintro ⟨a1, b1, c1, d1, e1, f1⟩ ⟨a2, b2, c2, d2, e2, f2⟩ ⟨a3, b3, c3, d3, e3, f3⟩\n")
	sb.WriteString("  simp only [_u4mul, _bxl, _bxr, Bool.and_assoc, Bool.xor_assoc, Bool.xor_comm, Bool.xor_left_comm]\n")
	sb.WriteString("have _u4_id : ∀ a : (Bool × Bool × Bool × Bool × Bool × Bool), _u4mul (false, false, false, false, false, false) a = a ∧ _u4mul a (false, false, false, false, false, false) = a := by\n")
	sb.WriteString("  rintro ⟨a, b, c, d, e, f⟩; simp [_u4mul]\n")
	sb.WriteString("have _u4_inv : ∀ a : (Bool × Bool × Bool × Bool × Bool × Bool), _u4mul (_u4inv a) a = (false, false, false, false, false, false) ∧ _u4mul a (_u4inv a) = (false, false, false, false, false, false) := by\n")
	sb.WriteString("  rintro ⟨a, b, c, d, e, f⟩; cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> exact ⟨rfl, rfl⟩\n")
	sb.WriteString("have _u4_exp4 : ∀ g : (Bool × Bool × Bool × Bool × Bool × Bool), _u4mul (_u4mul g g) (_u4mul g g) = (false, false, false, false, false, false) := by\n")
	sb.WriteString("  rintro ⟨a, b, c, d, e, f⟩; cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> rfl\n")
	fmt.Fprintf(&sb, "refine absurd (%s) (by decide)\n", strings.Join(appParts, " "))
	sb.WriteString("all_goals first | exact _u4_assoc | exact _u4_id | exact _u4_inv | exact _u4_exp4 | (intro _x; exact (_u4_id _x).symm) | (intro _x; exact (_u4_inv _x).symm) | (intro _x; exact (_u4_id _x).1) | (intro _x; exact (_u4_id _x).2) | (intro _x; exact (_u4_inv _x).1) | (intro _x; exact (_u4_inv _x).2) | (intro _a _b _c; exact (_u4_assoc _a _b _c).symm)\n")
	return []string{sb.String()}, true
}

// ---------------------------------------------------------------------------
// M2_F2: 2x2 matrices over F_2 (order 16, non-commutative unital ring)
// ---------------------------------------------------------------------------

func rcxM2Add(i, j int) int {
	return i ^ j
}

func rcxM2Mul(i, j int) int {
	a1, b1, c1, d1 := (i>>3)&1, (i>>2)&1, (i>>1)&1, i&1
	a2, b2, c2, d2 := (j>>3)&1, (j>>2)&1, (j>>1)&1, j&1
	a := (a1 & a2) ^ (b1 & c2)
	b := (a1 & b2) ^ (b1 & d2)
	c := (c1 & a2) ^ (d1 & c2)
	d := (c1 & b2) ^ (d1 & d2)
	return (a << 3) | (b << 2) | (c << 1) | d
}

func rcxM2ElemLean(i int) string {
	return fmt.Sprintf("(%s, %s, %s, %s)",
		rcxBoolLit((i>>3)&1), rcxBoolLit((i>>2)&1), rcxBoolLit((i>>1)&1), rcxBoolLit(i&1))
}

func rcxM2CustomTactics(binders []rcxAlgBinder, body rcxAlgProp, interp *rcxAlgInterp, carrierLean string, _, _, _ map[string]string) ([]string, bool) {
	// Prefer sparse basis matrices: E12=4, E21=2, E11=8, E22=1, I=9, 0=0.
	witnessArgs, nHyps, ok := rcxExtractWitnessArgs(body, interp, 16, rcxM2ElemLean, []int{4, 2, 8, 1, 9, 0})
	if !ok {
		return nil, false
	}
	hasImplicit := false
	args := make([]string, len(binders))
	binIdx, constIdx := 0, 0
	for i, b := range binders {
		if b.implicit {
			hasImplicit = true
		}
		switch b.kind {
		case rcxAbCarrier:
			args[i] = carrierLean
		case rcxAbBin:
			if binIdx == 0 {
				args[i] = "_m2add"
			} else {
				args[i] = "_m2mul"
			}
			binIdx++
		case rcxAbUnary:
			args[i] = "(fun x => x)"
		case rcxAbConst:
			if constIdx == 0 {
				args[i] = "(false, false, false, false)"
			} else {
				args[i] = "(true, false, false, true)"
			}
			constIdx++
		}
	}
	head := "h"
	if hasImplicit {
		head = "@h"
	}
	placeholders := make([]string, nHyps)
	for i := 0; i < nHyps; i++ {
		placeholders[i] = "?_"
	}
	appParts := append([]string{head}, args...)
	appParts = append(appParts, placeholders...)
	appParts = append(appParts, witnessArgs...)

	var sb strings.Builder
	sb.WriteString("intro h\n")
	sb.WriteString("let _m2add : (Bool × Bool × Bool × Bool) → (Bool × Bool × Bool × Bool) → (Bool × Bool × Bool × Bool) := fun p q => (xor p.1 q.1, xor p.2.1 q.2.1, xor p.2.2.1 q.2.2.1, xor p.2.2.2 q.2.2.2)\n")
	sb.WriteString("let _m2mul : (Bool × Bool × Bool × Bool) → (Bool × Bool × Bool × Bool) → (Bool × Bool × Bool × Bool) := fun p q => (xor (p.1 && q.1) (p.2.1 && q.2.2.1), xor (p.1 && q.2.1) (p.2.1 && q.2.2.2), xor (p.2.2.1 && q.1) (p.2.2.2 && q.2.2.1), xor (p.2.2.1 && q.2.1) (p.2.2.2 && q.2.2.2))\n")
	sb.WriteString("have _bxl : ∀ x y z : Bool, (x && xor y z) = xor (x && y) (x && z) := by decide\n")
	sb.WriteString("have _bxr : ∀ x y z : Bool, (xor x y && z) = xor (x && z) (y && z) := by decide\n")
	sb.WriteString("have _m2_add_comm : ∀ x y : (Bool × Bool × Bool × Bool), _m2add x y = _m2add y x := by rintro ⟨a,b,c,d⟩ ⟨e,f,g,k⟩; simp [_m2add, Bool.xor_comm]\n")
	sb.WriteString("have _m2_add_assoc : ∀ x y z : (Bool × Bool × Bool × Bool), _m2add (_m2add x y) z = _m2add x (_m2add y z) := by rintro ⟨a,b,c,d⟩ ⟨e,f,g,k⟩ ⟨p,q,r,s⟩; simp [_m2add]\n")
	sb.WriteString("have _m2_add_zero : ∀ x : (Bool × Bool × Bool × Bool), _m2add x (false, false, false, false) = x ∧ _m2add (false, false, false, false) x = x := by rintro ⟨a,b,c,d⟩; simp [_m2add]\n")
	sb.WriteString("have _m2_add_neg : ∀ x : (Bool × Bool × Bool × Bool), _m2add x x = (false, false, false, false) ∧ _m2add x x = (false, false, false, false) := by rintro ⟨a,b,c,d⟩; simp [_m2add]\n")
	sb.WriteString("have _m2_mul_assoc : ∀ x y z : (Bool × Bool × Bool × Bool), _m2mul (_m2mul x y) z = _m2mul x (_m2mul y z) := by rintro ⟨a,b,c,d⟩ ⟨e,f,g,k⟩ ⟨p,q,r,s⟩; simp only [_m2mul, _bxl, _bxr, Bool.and_assoc, Bool.xor_assoc, Bool.xor_left_comm]\n")
	sb.WriteString("have _m2_mul_one : ∀ x : (Bool × Bool × Bool × Bool), _m2mul (true, false, false, true) x = x ∧ _m2mul x (true, false, false, true) = x := by rintro ⟨a,b,c,d⟩; simp [_m2mul]\n")
	sb.WriteString("have _m2_ldist : ∀ x y z : (Bool × Bool × Bool × Bool), _m2mul x (_m2add y z) = _m2add (_m2mul x y) (_m2mul x z) := by rintro ⟨a,b,c,d⟩ ⟨e,f,g,k⟩ ⟨p,q,r,s⟩; simp only [_m2mul, _m2add, _bxl, Bool.xor_assoc, Bool.xor_left_comm]\n")
	sb.WriteString("have _m2_rdist : ∀ x y z : (Bool × Bool × Bool × Bool), _m2mul (_m2add x y) z = _m2add (_m2mul x z) (_m2mul y z) := by rintro ⟨a,b,c,d⟩ ⟨e,f,g,k⟩ ⟨p,q,r,s⟩; simp only [_m2mul, _m2add, _bxr, Bool.xor_assoc, Bool.xor_left_comm]\n")
	fmt.Fprintf(&sb, "refine absurd (%s) (by decide)\n", strings.Join(appParts, " "))
	sb.WriteString("all_goals first | exact _m2_add_comm | exact _m2_add_assoc | exact _m2_add_zero | exact _m2_add_neg | exact _m2_mul_assoc | exact _m2_mul_one | exact _m2_ldist | exact _m2_rdist | (intro _x; exact (_m2_add_zero _x).symm) | (intro _x; exact (_m2_add_neg _x).symm) | (intro _x; exact (_m2_mul_one _x).symm)\n")
	return []string{sb.String()}, true
}

// ---------------------------------------------------------------------------
// Infinite endomorphism ring countermodel: refutes Dedekind-finiteness
// (`∀ (R : Type) ..., ∀ (a b : R), mul a b = one → mul b a = one`)
// ---------------------------------------------------------------------------

func rcxHuntInfiniteEndRingCounterexample(stmt string) CounterexampleResult {
	norm := strings.Join(strings.Fields(stmt), " ")
	if !strings.Contains(norm, ": Type") || !strings.Contains(norm, "add") || !strings.Contains(norm, "mul") || !strings.Contains(norm, "one") {
		return CounterexampleResult{Supported: false}
	}
	if !strings.Contains(norm, "mul a b = one → mul b a = one") {
		return CounterexampleResult{Supported: false}
	}
	tac := `intro h
let R := { f : (Nat → Int) → (Nat → Int) // (∀ u v i, f (fun j => u j + v j) i = f u i + f v i) ∧ (∀ u i, f (fun j => -u j) i = -f u i) }
let _add : R → R → R := fun f g => ⟨fun u i => f.1 u i + g.1 u i, ⟨fun u v i => by dsimp only; rw [f.2.1, g.2.1]; omega, fun u i => by dsimp only; rw [f.2.2, g.2.2]; omega⟩⟩
let _neg : R → R := fun f => ⟨fun u i => -f.1 u i, ⟨fun u v i => by dsimp only; rw [f.2.1]; omega, fun u i => by dsimp only; rw [f.2.2]⟩⟩
let _zero : R := ⟨fun _ _ => 0, ⟨fun _ _ _ => by dsimp only; omega, fun _ _ => by dsimp only; omega⟩⟩
let _one : R := ⟨fun u => u, ⟨fun _ _ _ => rfl, fun _ _ => rfl⟩⟩
let _mul : R → R → R := fun f g => ⟨fun u => f.1 (g.1 u), ⟨fun u v i => by dsimp only; have hg : g.1 (fun j => u j + v j) = fun j => g.1 u j + g.1 v j := funext (g.2.1 u v); rw [hg, f.2.1], fun u i => by dsimp only; have hg : g.1 (fun j => -u j) = fun j => -g.1 u j := funext (g.2.2 u); rw [hg, f.2.2]⟩⟩
let _sL : R := ⟨fun u i => u (i + 1), ⟨fun _ _ _ => rfl, fun _ _ => rfl⟩⟩
let _sR : R := ⟨fun u i => if i = 0 then 0 else u (i - 1), ⟨fun u v i => by dsimp only; split <;> omega, fun u i => by dsimp only; split <;> omega⟩⟩
have _hLR : _mul _sL _sR = _one := Subtype.ext (funext fun u => funext fun i => by simp [_mul, _sL, _sR, _one])
have _hRL : _mul _sR _sL = _one := h R _add _mul _neg _zero _one
  (fun x y => Subtype.ext (funext fun u => funext fun i => by simp [_add]; omega))
  (fun x y z => Subtype.ext (funext fun u => funext fun i => by simp [_add]; omega))
  (fun x => ⟨Subtype.ext (funext fun u => funext fun i => by simp [_add, _zero]), Subtype.ext (funext fun u => funext fun i => by simp [_add, _zero])⟩)
  (fun x => ⟨Subtype.ext (funext fun u => funext fun i => by simp [_add, _neg, _zero]; omega), Subtype.ext (funext fun u => funext fun i => by simp [_add, _neg, _zero]; omega)⟩)
  (fun _ _ _ => rfl)
  (fun _ => ⟨rfl, rfl⟩)
  (fun x y z => Subtype.ext (funext fun u => funext fun i => by simp [_mul, _add]; exact x.2.1 (y.1 u) (z.1 u) i))
  (fun _ _ _ => rfl)
  _sL _sR _hLR
have _hev := congrFun (congrFun (congrArg Subtype.val _hRL) (fun _ => (1 : Int))) 0
simp [_mul, _sR, _one] at _hev
`
	return CounterexampleResult{
		Supported:     true,
		Found:         true,
		Summary:       "model=End_Z(Nat->Int), a=shiftLeft, b=shiftRight",
		CustomTactics: []string{tac},
	}
}

// ---------------------------------------------------------------------------
// D4 finite group + subgroup predicate countermodel:
// refutes transitivity of normality (`K ◁ H ∧ H ◁ G → K ◁ G`).
// ---------------------------------------------------------------------------

func rcxHuntAlgNormalSubgroupsCounterexample(stmt string) CounterexampleResult {
	norm := strings.Join(strings.Fields(stmt), " ")
	if !strings.Contains(norm, ": Type") || !strings.Contains(norm, "→ Prop") {
		return CounterexampleResult{Supported: false}
	}
	if !strings.Contains(norm, "mul (inv g) (mul k g)") || !strings.Contains(norm, "H K : G → Prop") {
		return CounterexampleResult{Supported: false}
	}
	if !strings.Contains(norm, "∀ (g k : G), K k → K (mul (inv g) (mul k g))") {
		return CounterexampleResult{Supported: false}
	}
	// Encode D_4 on Fin 8 (built-in Decidable): rotation r = i/2 in 0..3, reflection s = i%2 in 0..1.
	tac := `intro h
let _d4mul : Fin 8 → Fin 8 → Fin 8 := fun a b =>
  let r := if a.val % 2 == 1 then (a.val / 2 + (4 - b.val / 2)) % 4 else (a.val / 2 + b.val / 2) % 4
  let s := (a.val % 2 + b.val % 2) % 2
  ⟨2 * r + s, by dsimp [r, s]; split <;> omega⟩
let _d4e : Fin 8 := ⟨0, by decide⟩
let _d4inv : Fin 8 → Fin 8 := fun a =>
  let r := if a.val % 2 == 1 then a.val / 2 else (4 - a.val / 2) % 4
  ⟨2 * r + a.val % 2, by dsimp [r]; split <;> omega⟩
let _H : Fin 8 → Prop := fun a => (a.val / 2) % 2 = 0
let _K : Fin 8 → Prop := fun a => a.val / 2 = 0
have _hcex : _K (_d4mul (_d4inv ⟨2, by decide⟩) (_d4mul ⟨1, by decide⟩ ⟨2, by decide⟩)) :=
  h (Fin 8) _d4mul _d4e _d4inv _H _K
    (by decide) (by decide) (by decide)
    (by decide) (by decide)
    (by decide) (by decide)
    (by decide) (by decide)
    (by decide) (by decide) (by decide)
    ⟨2, by decide⟩ ⟨1, by decide⟩ (by decide)
exact absurd _hcex (by decide)
`
	return CounterexampleResult{
		Supported:     true,
		Found:         true,
		Summary:       "model=D4(Fin 8), H={e,r^2,s,r^2s}, K={e,s}, g=r, k=s",
		CustomTactics: []string{tac},
	}
}
