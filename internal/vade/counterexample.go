package vade

import (
	"errors"
	"fmt"
	"math/big"
	"os"
	"path/filepath"
	"strconv"
	"strings"
	"unicode"
	"unicode/utf8"
)

// CounterexampleResult reports the outcome of bounded Nat or signed Int counterexample hunting.
type CounterexampleResult struct {
	Supported         bool
	Found             bool
	IsSigned          bool
	Assignments       map[string]uint64
	SignedAssignments map[string]int64
	Order             []string
	Summary           string
}

var (
	errCexUnsupported = errors.New("unsupported expression for bounded Nat counterexample hunter")
	errCexOverflow    = errors.New("arithmetic magnitude limit exceeded during counterexample evaluation")
)

type cexTokKind int

const (
	tokEOF cexTokKind = iota
	tokIdent
	tokInt
	tokLParen
	tokRParen
	tokColon
	tokComma
	tokForall
	tokArrow
	tokIff
	tokAnd
	tokOr
	tokNot
	tokEq
	tokNeq
	tokLt
	tokLe
	tokGt
	tokGe
	tokDvd
	tokPlus
	tokMinus
	tokStar
	tokSlash
	tokPercent
	tokCaret
)

type cexTok struct {
	kind cexTokKind
	text string
}

func lexCex(src string) ([]cexTok, error) {
	var toks []cexTok
	for i := 0; i < len(src); {
		r, w := utf8.DecodeRuneInString(src[i:])
		if unicode.IsSpace(r) {
			i += w
			continue
		}
		// Multi-byte / unicode symbols.
		switch r {
		case '∀':
			toks = append(toks, cexTok{tokForall, "∀"})
			i += w
			continue
		case '→':
			toks = append(toks, cexTok{tokArrow, "→"})
			i += w
			continue
		case '↔':
			toks = append(toks, cexTok{tokIff, "↔"})
			i += w
			continue
		case '∧':
			toks = append(toks, cexTok{tokAnd, "∧"})
			i += w
			continue
		case '∨':
			toks = append(toks, cexTok{tokOr, "∨"})
			i += w
			continue
		case '¬':
			toks = append(toks, cexTok{tokNot, "¬"})
			i += w
			continue
		case '≠':
			toks = append(toks, cexTok{tokNeq, "≠"})
			i += w
			continue
		case '≤':
			toks = append(toks, cexTok{tokLe, "≤"})
			i += w
			continue
		case '≥':
			toks = append(toks, cexTok{tokGe, "≥"})
			i += w
			continue
		case '∣':
			toks = append(toks, cexTok{tokDvd, "∣"})
			i += w
			continue
		}

		// ASCII multi-char operators.
		rest := src[i:]
		switch {
		case strings.HasPrefix(rest, "<->"):
			toks = append(toks, cexTok{tokIff, "<->"})
			i += 3
			continue
		case strings.HasPrefix(rest, "->"):
			toks = append(toks, cexTok{tokArrow, "->"})
			i += 2
			continue
		case strings.HasPrefix(rest, `/\`):
			toks = append(toks, cexTok{tokAnd, `/\`})
			i += 2
			continue
		case strings.HasPrefix(rest, `\/`):
			toks = append(toks, cexTok{tokOr, `\/`})
			i += 2
			continue
		case strings.HasPrefix(rest, "!="):
			toks = append(toks, cexTok{tokNeq, "!="})
			i += 2
			continue
		case strings.HasPrefix(rest, "<="):
			toks = append(toks, cexTok{tokLe, "<="})
			i += 2
			continue
		case strings.HasPrefix(rest, ">="):
			toks = append(toks, cexTok{tokGe, ">="})
			i += 2
			continue
		}

		// Single-char ASCII operators & delimiters.
		switch r {
		case '(':
			toks = append(toks, cexTok{tokLParen, "("})
			i++
			continue
		case ')':
			toks = append(toks, cexTok{tokRParen, ")"})
			i++
			continue
		case ':':
			toks = append(toks, cexTok{tokColon, ":"})
			i++
			continue
		case ',':
			toks = append(toks, cexTok{tokComma, ","})
			i++
			continue
		case '!':
			toks = append(toks, cexTok{tokNot, "!"})
			i++
			continue
		case '=':
			toks = append(toks, cexTok{tokEq, "="})
			i++
			continue
		case '<':
			toks = append(toks, cexTok{tokLt, "<"})
			i++
			continue
		case '>':
			toks = append(toks, cexTok{tokGt, ">"})
			i++
			continue
		case '+':
			toks = append(toks, cexTok{tokPlus, "+"})
			i++
			continue
		case '-':
			toks = append(toks, cexTok{tokMinus, "-"})
			i++
			continue
		case '*':
			toks = append(toks, cexTok{tokStar, "*"})
			i++
			continue
		case '/':
			toks = append(toks, cexTok{tokSlash, "/"})
			i++
			continue
		case '%':
			toks = append(toks, cexTok{tokPercent, "%"})
			i++
			continue
		case '^':
			toks = append(toks, cexTok{tokCaret, "^"})
			i++
			continue
		}

		if r >= '0' && r <= '9' {
			start := i
			for i < len(src) && src[i] >= '0' && src[i] <= '9' {
				i++
			}
			toks = append(toks, cexTok{tokInt, src[start:i]})
			continue
		}

		if (r >= 'A' && r <= 'Z') || (r >= 'a' && r <= 'z') || r == '_' {
			if strings.HasPrefix(src[i:], "Nat.gcd") {
				end := i + len("Nat.gcd")
				if end == len(src) || !((src[end] >= 'A' && src[end] <= 'Z') || (src[end] >= 'a' && src[end] <= 'z') || (src[end] >= '0' && src[end] <= '9') || src[end] == '_') {
					toks = append(toks, cexTok{tokIdent, "Nat.gcd"})
					i = end
					continue
				}
			}
			start := i
			for i < len(src) {
				c := src[i]
				if (c >= 'A' && c <= 'Z') || (c >= 'a' && c <= 'z') || (c >= '0' && c <= '9') || c == '_' {
					i++
				} else {
					break
				}
			}
			word := src[start:i]
			if word == "forall" {
				toks = append(toks, cexTok{tokForall, word})
			} else {
				toks = append(toks, cexTok{tokIdent, word})
			}
			continue
		}

		return nil, errCexUnsupported
	}
	toks = append(toks, cexTok{tokEOF, ""})
	return toks, nil
}

type propNode interface {
	eval(env map[string]*big.Int) (bool, error)
}

type arithNode interface {
	eval(env map[string]*big.Int) (*big.Int, error)
}

type constProp bool

func (c constProp) eval(_ map[string]*big.Int) (bool, error) { return bool(c), nil }

type notProp struct{ sub propNode }

func (n notProp) eval(env map[string]*big.Int) (bool, error) {
	v, err := n.sub.eval(env)
	return !v, err
}

type binProp struct {
	op          cexTokKind
	left, right propNode
}

func (b binProp) eval(env map[string]*big.Int) (bool, error) {
	lv, err := b.left.eval(env)
	if err != nil {
		return false, err
	}
	// Short-circuit where safe for speed.
	switch b.op {
	case tokAnd:
		if !lv {
			return false, nil
		}
		return b.right.eval(env)
	case tokOr:
		if lv {
			return true, nil
		}
		return b.right.eval(env)
	case tokArrow:
		if !lv {
			return true, nil
		}
		return b.right.eval(env)
	case tokIff:
		rv, err := b.right.eval(env)
		if err != nil {
			return false, err
		}
		return lv == rv, nil
	default:
		return false, errCexUnsupported
	}
}

type cmpProp struct {
	op          cexTokKind
	left, right arithNode
}

func (c cmpProp) eval(env map[string]*big.Int) (bool, error) {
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
	case tokEq:
		return cmp == 0, nil
	case tokNeq:
		return cmp != 0, nil
	case tokLt:
		return cmp < 0, nil
	case tokLe:
		return cmp <= 0, nil
	case tokGt:
		return cmp > 0, nil
	case tokGe:
		return cmp >= 0, nil
	default:
		return false, errCexUnsupported
	}
}

type intLit struct{ val *big.Int }

func (l intLit) eval(_ map[string]*big.Int) (*big.Int, error) {
	return new(big.Int).Set(l.val), nil
}

type varRef struct{ name string }

func (v varRef) eval(env map[string]*big.Int) (*big.Int, error) {
	val, ok := env[v.name]
	if !ok {
		return nil, errCexUnsupported
	}
	return new(big.Int).Set(val), nil
}

type negArith struct {
	sub arithNode
}

func (n negArith) eval(env map[string]*big.Int) (*big.Int, error) {
	v, err := n.sub.eval(env)
	if err != nil {
		return nil, err
	}
	return new(big.Int).Neg(v), nil
}

type binArith struct {
	op          cexTokKind
	left, right arithNode
	signed      bool
}

var (
	bigZero   = big.NewInt(0)
	bigMaxExp = big.NewInt(64)
	bigMaxPow = big.NewInt(10000)
)

func (b binArith) eval(env map[string]*big.Int) (*big.Int, error) {
	lv, err := b.left.eval(env)
	if err != nil {
		return nil, err
	}
	rv, err := b.right.eval(env)
	if err != nil {
		return nil, err
	}
	out := new(big.Int)
	switch b.op {
	case tokPlus:
		return out.Add(lv, rv), nil
	case tokMinus:
		if b.signed {
			return out.Sub(lv, rv), nil
		}
		// Lean Nat subtraction saturates at 0.
		if lv.Cmp(rv) <= 0 {
			return big.NewInt(0), nil
		}
		return out.Sub(lv, rv), nil
	case tokStar:
		return out.Mul(lv, rv), nil
	case tokSlash:
		// Lean Nat/Int division by 0 evaluates to 0.
		if rv.Sign() == 0 {
			return big.NewInt(0), nil
		}
		if b.signed {
			// Lean 4 Int `/` is Euclidean ediv (remainder in [0, |b|)).
			q, r := new(big.Int).QuoRem(lv, rv, new(big.Int))
			if r.Sign() < 0 {
				if rv.Sign() > 0 {
					q.Sub(q, big.NewInt(1))
				} else {
					q.Add(q, big.NewInt(1))
				}
			}
			return q, nil
		}
		return out.Quo(lv, rv), nil
	case tokPercent:
		// Lean Nat/Int modulo by 0 evaluates to lhs.
		if rv.Sign() == 0 {
			return lv, nil
		}
		if b.signed {
			// Lean 4 Int `%` is Euclidean emod (in [0, |b|)).
			r := new(big.Int).Rem(lv, rv)
			if r.Sign() < 0 {
				absR := new(big.Int).Abs(rv)
				r.Add(r, absR)
			}
			return r, nil
		}
		return out.Rem(lv, rv), nil
	case tokCaret:
		absL := new(big.Int).Abs(lv)
		if rv.Sign() < 0 {
			return nil, errCexUnsupported
		}
		if rv.Sign() == 0 {
			return big.NewInt(1), nil
		}
		if absL.Cmp(big.NewInt(1)) <= 0 {
			return out.Exp(lv, rv, nil), nil
		}
		if rv.Cmp(bigMaxExp) > 0 || absL.Cmp(bigMaxPow) > 0 {
			return nil, errCexOverflow
		}
		if int64(absL.BitLen())*rv.Int64() > 256 {
			return nil, errCexOverflow
		}
		return out.Exp(lv, rv, nil), nil
	default:
		return nil, errCexUnsupported
	}
}

type cexParser struct {
	toks       []cexTok
	pos        int
	vars       map[string]bool
	signed     bool
	allowCasts bool
}

func (p *cexParser) peek() cexTok {
	if p.pos >= len(p.toks) {
		return cexTok{tokEOF, ""}
	}
	return p.toks[p.pos]
}

func (p *cexParser) next() cexTok {
	t := p.peek()
	if p.pos < len(p.toks) {
		p.pos++
	}
	return t
}

func (p *cexParser) parseQuantifiers() ([]string, error) {
	return p.parseQuantifiersOfType("Nat")
}

func (p *cexParser) parseQuantifiersOfType(wantType string) ([]string, error) {
	var order []string
	seen := make(map[string]bool)
	addVar := func(name string) error {
		if seen[name] {
			return errCexUnsupported
		}
		seen[name] = true
		order = append(order, name)
		return nil
	}

	for p.peek().kind == tokForall {
		p.next() // consume ∀ / forall
		if p.peek().kind == tokLParen {
			// One or more parenthesized binder groups: (a b : Nat) (c : Nat),
			for p.peek().kind == tokLParen {
				p.next()
				var group []string
				for p.peek().kind == tokIdent {
					group = append(group, p.next().text)
				}
				if len(group) == 0 || p.peek().kind != tokColon {
					return nil, errCexUnsupported
				}
				p.next() // :
				typ := p.next()
				if typ.kind != tokIdent || typ.text != wantType {
					return nil, errCexUnsupported
				}
				if p.peek().kind != tokRParen {
					return nil, errCexUnsupported
				}
				p.next() // )
				for _, v := range group {
					if err := addVar(v); err != nil {
						return nil, err
					}
				}
			}
			if p.peek().kind != tokComma {
				return nil, errCexUnsupported
			}
			p.next() // ,
		} else {
			// Unparenthesized binder group: a b : Nat,
			var group []string
			for p.peek().kind == tokIdent {
				group = append(group, p.next().text)
			}
			if len(group) == 0 || p.peek().kind != tokColon {
				return nil, errCexUnsupported
			}
			p.next() // :
			typ := p.next()
			if typ.kind != tokIdent || typ.text != wantType {
				return nil, errCexUnsupported
			}
			if p.peek().kind != tokComma {
				return nil, errCexUnsupported
			}
			p.next() // ,
			for _, v := range group {
				if err := addVar(v); err != nil {
					return nil, err
				}
			}
		}
	}
	return order, nil
}

func (p *cexParser) parseIff() (propNode, error) {
	left, err := p.parseImp()
	if err != nil {
		return nil, err
	}
	for p.peek().kind == tokIff {
		p.next()
		right, err := p.parseImp()
		if err != nil {
			return nil, err
		}
		left = binProp{tokIff, left, right}
	}
	return left, nil
}

func (p *cexParser) parseImp() (propNode, error) {
	left, err := p.parseOr()
	if err != nil {
		return nil, err
	}
	if p.peek().kind == tokArrow {
		p.next()
		right, err := p.parseImp()
		if err != nil {
			return nil, err
		}
		return binProp{tokArrow, left, right}, nil
	}
	return left, nil
}

func (p *cexParser) parseOr() (propNode, error) {
	left, err := p.parseAnd()
	if err != nil {
		return nil, err
	}
	for p.peek().kind == tokOr {
		p.next()
		right, err := p.parseAnd()
		if err != nil {
			return nil, err
		}
		left = binProp{tokOr, left, right}
	}
	return left, nil
}

func (p *cexParser) parseAnd() (propNode, error) {
	left, err := p.parseUnaryProp()
	if err != nil {
		return nil, err
	}
	for p.peek().kind == tokAnd {
		p.next()
		right, err := p.parseUnaryProp()
		if err != nil {
			return nil, err
		}
		left = binProp{tokAnd, left, right}
	}
	return left, nil
}

func (p *cexParser) parseUnaryProp() (propNode, error) {
	if p.peek().kind == tokNot {
		p.next()
		sub, err := p.parseUnaryProp()
		if err != nil {
			return nil, err
		}
		return notProp{sub}, nil
	}
	return p.parsePrimaryProp()
}

func (p *cexParser) parsePrimaryProp() (propNode, error) {
	if p.peek().kind == tokIdent {
		switch p.peek().text {
		case "True":
			p.next()
			return constProp(true), nil
		case "False":
			p.next()
			return constProp(false), nil
		case "NoetherPrime":
			if !p.signed {
				p.next()
				arg, err := p.parseAtom()
				if err != nil {
					return nil, err
				}
				return primeProp{arg: arg}, nil
			}
		}
	}

	if p.peek().kind == tokLParen {
		save := p.pos
		p.next()
		sub, err := p.parseIff()
		if err == nil && p.peek().kind == tokRParen {
			p.next()
			return sub, nil
		}
		p.pos = save
	}

	left, err := p.parseAdd()
	if err != nil {
		return nil, err
	}
	op := p.peek().kind
	switch op {
	case tokEq, tokNeq, tokLt, tokLe, tokGt, tokGe:
		p.next()
		right, err := p.parseAdd()
		if err != nil {
			return nil, err
		}
		return cmpProp{op, left, right}, nil
	case tokDvd:
		if p.signed && !p.allowCasts {
			return nil, errCexUnsupported
		}
		p.next()
		right, err := p.parseAdd()
		if err != nil {
			return nil, err
		}
		return dvdProp{left: left, right: right}, nil
	default:
		return nil, errCexUnsupported
	}
}

func (p *cexParser) parseAdd() (arithNode, error) {
	left, err := p.parseMul()
	if err != nil {
		return nil, err
	}
	for p.peek().kind == tokPlus || p.peek().kind == tokMinus {
		op := p.next().kind
		right, err := p.parseMul()
		if err != nil {
			return nil, err
		}
		left = binArith{op: op, left: left, right: right, signed: p.signed}
	}
	return left, nil
}

func (p *cexParser) parseMul() (arithNode, error) {
	left, err := p.parsePow()
	if err != nil {
		return nil, err
	}
	for p.peek().kind == tokStar || p.peek().kind == tokSlash || p.peek().kind == tokPercent {
		op := p.next().kind
		right, err := p.parsePow()
		if err != nil {
			return nil, err
		}
		left = binArith{op: op, left: left, right: right, signed: p.signed}
	}
	return left, nil
}

func (p *cexParser) parsePow() (arithNode, error) {
	base, err := p.parseAtom()
	if err != nil {
		return nil, err
	}
	if p.peek().kind == tokCaret {
		p.next()
		exp, err := p.parsePow()
		if err != nil {
			return nil, err
		}
		return binArith{op: tokCaret, left: base, right: exp, signed: p.signed}, nil
	}
	return base, nil
}

func (p *cexParser) parseAtom() (arithNode, error) {
	t := p.peek()
	switch t.kind {
	case tokMinus:
		if !p.signed {
			return nil, errCexUnsupported
		}
		p.next()
		sub, err := p.parseAtom()
		if err != nil {
			return nil, err
		}
		return negArith{sub: sub}, nil
	case tokInt:
		p.next()
		v, ok := new(big.Int).SetString(t.text, 10)
		if !ok {
			return nil, errCexUnsupported
		}
		return intLit{v}, nil
	case tokIdent:
		if !p.signed && (t.text == "noetherFib" || t.text == "noetherFact" || t.text == "noetherChoose" || t.text == "Nat.gcd") {
			fn := p.next().text
			arg1, err := p.parseAtom()
			if err != nil {
				return nil, err
			}
			if fn == "noetherChoose" || fn == "Nat.gcd" {
				arg2, err := p.parseAtom()
				if err != nil {
					return nil, err
				}
				return callArith{fn: fn, args: []arithNode{arg1, arg2}}, nil
			}
			return callArith{fn: fn, args: []arithNode{arg1}}, nil
		}
		if !p.vars[t.text] {
			return nil, errCexUnsupported
		}
		p.next()
		return varRef{t.text}, nil
	case tokLParen:
		p.next()
		sub, err := p.parseAdd()
		if err != nil {
			return nil, err
		}
		if p.allowCasts && p.peek().kind == tokColon {
			p.next()
			typ := p.next()
			if typ.kind != tokIdent || (typ.text != "Int" && typ.text != "Nat") {
				return nil, errCexUnsupported
			}
		}
		if p.peek().kind != tokRParen {
			return nil, errCexUnsupported
		}
		p.next()
		return sub, nil
	default:
		return nil, errCexUnsupported
	}
}

func cexSearchBound(nVars int) (uint64, bool) {
	switch nVars {
	case 0:
		return 0, true
	case 1:
		return 128, true
	case 2:
		return 16, true
	case 3:
		return 8, true
	case 4:
		return 5, true
	case 5, 6:
		return 2, true
	default:
		return 0, false
	}
}

// HuntNatCounterexample parses a universally quantified (or ground) Nat proposition
// (up to 6 variables) and performs a deterministic bounded grid + seeded LCG probe
// search for a counterexample using overflow-free big.Int arithmetic matching Lean 4
// Nat semantics. Unsupported expressions cleanly return CounterexampleResult{Supported: false}.
func HuntNatCounterexample(stmt string) CounterexampleResult {
	toks, err := lexCex(stmt)
	if err != nil {
		return CounterexampleResult{Supported: false}
	}
	p := &cexParser{toks: toks, vars: make(map[string]bool)}
	order, err := p.parseQuantifiers()
	if err != nil {
		return CounterexampleResult{Supported: false}
	}
	bound, ok := cexSearchBound(len(order))
	if !ok {
		return CounterexampleResult{Supported: false}
	}
	for _, v := range order {
		p.vars[v] = true
	}
	body, err := p.parseIff()
	if err != nil || p.peek().kind != tokEOF {
		return CounterexampleResult{Supported: false}
	}

	env := make(map[string]*big.Int, len(order))
	cur := make([]uint64, len(order))
	for _, v := range order {
		env[v] = new(big.Int)
	}

	found := false
	supported := true
	evalCur := func() {
		for i, name := range order {
			env[name].SetUint64(cur[i])
		}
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
	}

	var dfs func(idx int)
	dfs = func(idx int) {
		if found || !supported {
			return
		}
		if idx == len(order) {
			evalCur()
			return
		}
		for v := uint64(0); v <= bound; v++ {
			cur[idx] = v
			dfs(idx + 1)
			if found || !supported {
				return
			}
		}
	}
	dfs(0)

	// Phase 2: deterministic edge probes and seeded LCG sampling for larger values
	// and higher-arity (up to 6 vars) statements.
	if !found && supported && len(order) > 0 {
		switch len(order) {
		case 1:
			for _, v := range []uint64{150, 200, 224, 255, 256, 300, 500, 999, 1000} {
				cur[0] = v
				evalCur()
				if found || !supported {
					break
				}
			}
		default:
			maxVal := uint64(1000)
			samples := 256
			if len(order) == 3 {
				maxVal = 200
			} else if len(order) == 4 {
				maxVal = 100
			} else if len(order) >= 5 {
				maxVal = 50
				samples = 512
			}
			// Deterministic LCG (Numerical Recipes constants) for zero-dep reproducibility.
			seed := uint64(0x9e3779b97f4a7c15)
			nextRand := func() uint64 {
				seed = seed*6364136223846793005 + 1442695040888963407
				return (seed >> 33) % (maxVal + 1)
			}
			for s := 0; s < samples && !found && supported; s++ {
				for i := range cur {
					cur[i] = nextRand()
				}
				evalCur()
			}
		}
	}

	if !supported {
		return CounterexampleResult{Supported: false}
	}
	if !found {
		return CounterexampleResult{Supported: true, Found: false, Order: order}
	}

	shrinkNatCounterexample(body, order, cur)

	assign := make(map[string]uint64, len(order))
	parts := make([]string, len(order))
	for i, name := range order {
		assign[name] = cur[i]
		parts[i] = fmt.Sprintf("%s=%d", name, cur[i])
	}
	summary := "ground"
	if len(parts) > 0 {
		summary = strings.Join(parts, ", ")
	}
	return CounterexampleResult{
		Supported:   true,
		Found:       true,
		Assignments: assign,
		Order:       order,
		Summary:     summary,
	}
}

// VerifyCounterexampleInLean generates and kernel-checks a Lean 4 theorem proving
// `¬ (<stmt>)` using the witness assignments in cex. It enforces both
// VerifyLeanPurity and VerifyLeanAxiomOutput via RunLeanCheck.
func VerifyCounterexampleInLean(leanBin, outDir, name, stmt string, cex CounterexampleResult) (leanPath, axiomLine string, err error) {
	if err := ValidateLeanIdent(name); err != nil {
		return "", "", err
	}
	if err := ValidateLeanStatement(stmt); err != nil {
		return "", "", err
	}
	if !cex.Found {
		return "", "", errors.New("vade: counterexample not found")
	}
	if outDir == "" {
		return "", "", errors.New("vade: outDir is required")
	}
	if err := os.MkdirAll(outDir, 0o755); err != nil {
		return "", "", fmt.Errorf("vade: mkdir %q: %w", outDir, err)
	}

	refName := name + "_refuted"
	refPath := filepath.Join(outDir, refName+".lean")

	app := "h"
	if len(cex.Order) > 0 {
		vals := make([]string, len(cex.Order))
		for i, v := range cex.Order {
			if cex.IsSigned {
				val, ok := cex.SignedAssignments[v]
				if !ok {
					return "", "", fmt.Errorf("vade: missing signed witness value for variable %q", v)
				}
				vals[i] = fmt.Sprintf("(%d : Int)", val)
			} else {
				val, ok := cex.Assignments[v]
				if !ok {
					return "", "", fmt.Errorf("vade: missing witness value for variable %q", v)
				}
				vals[i] = strconv.FormatUint(val, 10)
			}
		}
		app = "(h " + strings.Join(vals, " ") + ")"
	}

	candidates := buildPrimeRefutationCandidates(refName, stmt, app, cex)
	candidates = append(candidates,
		fmt.Sprintf("theorem %s : ¬ (%s) := by\n  intro h\n  exact absurd %s (by decide)\n", refName, stmt, app),
		fmt.Sprintf("theorem %s : ¬ (%s) := by\n  intro h\n  have hcex := %s\n  omega\n", refName, stmt, app),
	)

	var lastErr error
	for _, rawSrc := range candidates {
		src := EnsureCoreDefs(rawSrc)
		if werr := os.WriteFile(refPath, []byte(src), 0o644); werr != nil {
			return "", "", fmt.Errorf("vade: write %q: %w", refPath, werr)
		}
		axLine, rerr := RunLeanCheck(leanBin, refPath, refName)
		if rerr == nil {
			return refPath, axLine, nil
		}
		lastErr = rerr
	}
	return "", "", fmt.Errorf("vade: Lean 4 could not verify refutation %q: %w", refName, lastErr)
}
