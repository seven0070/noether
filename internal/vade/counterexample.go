package vade

import (
	"errors"
	"fmt"
	"math/big"
	"os"
	"path/filepath"
	"sort"
	"strconv"
	"strings"
	"unicode"
	"unicode/utf8"
)

// CounterexampleResult reports the outcome of bounded Nat, signed Int,
// quantifier-alternation, or higher-order counterexample hunting.
type CounterexampleResult struct {
	Supported         bool
	Found             bool
	IsSigned          bool
	Assignments       map[string]uint64
	SignedAssignments map[string]int64
	Order             []string
	Summary           string
	CustomTactics     []string
	HelperPreamble    string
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
	tokExists
	tokArrow
	tokFatArrow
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
	tokUpArrow
	tokDot
	tokPipe
	tokSemi
	tokAssign
)

type cexTok struct {
	kind cexTokKind
	text string
}

func isIdentChar(c byte) bool {
	return (c >= 'A' && c <= 'Z') || (c >= 'a' && c <= 'z') || (c >= '0' && c <= '9') || c == '_' || c == '\''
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
		case '∃':
			toks = append(toks, cexTok{tokExists, "∃"})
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
		case '↑':
			toks = append(toks, cexTok{tokUpArrow, "↑"})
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
		case strings.HasPrefix(rest, "=>"):
			toks = append(toks, cexTok{tokFatArrow, "=>"})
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
		case strings.HasPrefix(rest, ":="):
			toks = append(toks, cexTok{tokAssign, ":="})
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
		case '.':
			toks = append(toks, cexTok{tokDot, "."})
			i++
			continue
		case '|':
			toks = append(toks, cexTok{tokPipe, "|"})
			i++
			continue
		case ';':
			toks = append(toks, cexTok{tokSemi, ";"})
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
			matchedQual := false
			for _, qual := range []string{"Nat.gcd", "Int.ofNat", "Int.toNat", "Nat.cast"} {
				if strings.HasPrefix(src[i:], qual) {
					end := i + len(qual)
					if end == len(src) || !isIdentChar(src[end]) {
						toks = append(toks, cexTok{tokIdent, qual})
						i = end
						matchedQual = true
						break
					}
				}
			}
			if matchedQual {
				continue
			}
			start := i
			for i < len(src) && isIdentChar(src[i]) {
				i++
			}
			word := src[start:i]
			switch word {
			case "forall":
				toks = append(toks, cexTok{tokForall, word})
			case "exists":
				toks = append(toks, cexTok{tokExists, word})
			default:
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

type varRef struct {
	name  string
	isInt bool
}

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

// castToIntArith represents `↑e`, `Int.ofNat e`, `Nat.cast e`, or `(e : Int)`:
// evaluates `sub` under its own (e.g. saturating Nat) semantics and yields an Int-typed value.
type castToIntArith struct {
	sub arithNode
}

func (c castToIntArith) eval(env map[string]*big.Int) (*big.Int, error) {
	return c.sub.eval(env)
}

// castToNatArith represents `(e : Nat)` type ascription.
type castToNatArith struct {
	sub arithNode
}

func (c castToNatArith) eval(env map[string]*big.Int) (*big.Int, error) {
	return c.sub.eval(env)
}

// toNatArith represents `e.toNat` / `Int.toNat e`: clamps negative Int values to 0 (Nat).
type toNatArith struct {
	sub arithNode
}

func (t toNatArith) eval(env map[string]*big.Int) (*big.Int, error) {
	v, err := t.sub.eval(env)
	if err != nil {
		return nil, err
	}
	if v.Sign() < 0 {
		return big.NewInt(0), nil
	}
	return v, nil
}

// arithIsInt reports whether an arithmetic AST node has a known Lean Int vs Nat type.
// Numeric literals return (fallback, false) because they adapt to sibling operands.
func arithIsInt(n arithNode, fallback bool) (isInt bool, known bool) {
	switch x := n.(type) {
	case varRef:
		return x.isInt, true
	case negArith, castToIntArith:
		return true, true
	case castToNatArith, toNatArith, callArith:
		return false, true
	case recCallArith:
		return x.fn.retIsInt, true
	case binArith:
		return x.signed, true
	default:
		return fallback, false
	}
}

func resolveBinSigned(left, right arithNode, fallback bool) bool {
	li, lk := arithIsInt(left, fallback)
	ri, rk := arithIsInt(right, fallback)
	if (lk && li) || (rk && ri) {
		return true
	}
	if lk || rk {
		return false
	}
	return fallback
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
	// Fast-path modular exponentiation `(base ^ exp) % mod` and nested `((b ^ e1) ^ e2) % mod`.
	if b.op == tokPercent {
		if mv, errM := b.right.eval(env); errM == nil && mv.Sign() != 0 {
			if rem, ok := evalArithModFast(b.left, env, new(big.Int).Abs(mv)); ok {
				return rem, nil
			}
		}
	}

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
	varTypes   map[string]bool // true = Int, false = Nat
	recDefs    map[string]*recFuncDef
	signed     bool
	allowCasts bool
}

type cexLetBinding struct {
	name string
	expr arithNode
}

type letProp struct {
	lets []cexLetBinding
	body propNode
}

func (l letProp) eval(env map[string]*big.Int) (bool, error) {
	saved := make(map[string]*big.Int, len(l.lets))
	had := make(map[string]bool, len(l.lets))
	for _, b := range l.lets {
		if prev, ok := env[b.name]; ok {
			saved[b.name] = prev
			had[b.name] = true
		}
		v, err := b.expr.eval(env)
		if err != nil {
			for k := range had {
				if had[k] {
					env[k] = saved[k]
				}
			}
			for _, b2 := range l.lets {
				if !had[b2.name] {
					delete(env, b2.name)
				}
			}
			return false, err
		}
		env[b.name] = v
	}
	res, err := l.body.eval(env)
	for _, b := range l.lets {
		if had[b.name] {
			env[b.name] = saved[b.name]
		} else {
			delete(env, b.name)
		}
	}
	return res, err
}

// parseLocalLets parses zero or more scalar `let x [: Nat|Int] := expr [;]` bindings
// appearing after leading quantifiers. Function-valued `let f := fun ...` bindings
// cleanly return errCexUnsupported so callers decline without misparsing.
func (p *cexParser) parseLocalLets() ([]cexLetBinding, error) {
	var out []cexLetBinding
	for p.peek().kind == tokIdent && p.peek().text == "let" {
		if p.pos+1 < len(p.toks) && p.toks[p.pos+1].kind == tokIdent && p.toks[p.pos+1].text == "rec" {
			return nil, errCexUnsupported
		}
		p.next() // let
		nameTok := p.next()
		if nameTok.kind != tokIdent {
			return nil, errCexUnsupported
		}
		bindSigned := p.signed
		if p.peek().kind == tokColon {
			p.next()
			typTok := p.next()
			if typTok.kind != tokIdent || (typTok.text != "Int" && typTok.text != "Nat") {
				return nil, errCexUnsupported
			}
			bindSigned = typTok.text == "Int"
		}
		if p.peek().kind != tokAssign {
			return nil, errCexUnsupported
		}
		p.next() // :=
		if p.peek().kind == tokIdent && p.peek().text == "fun" {
			return nil, errCexUnsupported
		}
		savedSigned := p.signed
		p.signed = bindSigned
		expr, err := p.parseAdd()
		p.signed = savedSigned
		if err != nil {
			return nil, err
		}
		out = append(out, cexLetBinding{name: nameTok.text, expr: expr})
		p.vars[nameTok.text] = true
		if p.varTypes != nil {
			p.varTypes[nameTok.text] = bindSigned
		}
		if p.peek().kind == tokSemi {
			p.next()
		}
	}
	return out, nil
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
		left = binArith{op: op, left: left, right: right, signed: resolveBinSigned(left, right, p.signed)}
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
		left = binArith{op: op, left: left, right: right, signed: resolveBinSigned(left, right, p.signed)}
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
		baseInt, known := arithIsInt(base, p.signed)
		if !known {
			baseInt = p.signed
		}
		return binArith{op: tokCaret, left: base, right: exp, signed: baseInt}, nil
	}
	return base, nil
}

func (p *cexParser) parseAtom() (arithNode, error) {
	atom, err := p.parseAtomCore()
	if err != nil {
		return nil, err
	}
	for p.peek().kind == tokDot && p.pos+1 < len(p.toks) && p.toks[p.pos+1].kind == tokIdent && p.toks[p.pos+1].text == "toNat" {
		p.next() // .
		p.next() // toNat
		atom = toNatArith{sub: atom}
	}
	return atom, nil
}

func (p *cexParser) parseAtomCore() (arithNode, error) {
	t := p.peek()
	switch t.kind {
	case tokMinus:
		p.next()
		sub, err := p.parseAtom()
		if err != nil {
			return nil, err
		}
		return negArith{sub: sub}, nil
	case tokUpArrow:
		p.next()
		sub, err := p.parseAtom()
		if err != nil {
			return nil, err
		}
		return castToIntArith{sub: sub}, nil
	case tokInt:
		p.next()
		v, ok := new(big.Int).SetString(t.text, 10)
		if !ok {
			return nil, errCexUnsupported
		}
		return intLit{v}, nil
	case tokIdent:
		if t.text == "Int.ofNat" || t.text == "Nat.cast" {
			p.next()
			arg, err := p.parseAtom()
			if err != nil {
				return nil, err
			}
			return castToIntArith{sub: arg}, nil
		}
		if t.text == "Int.toNat" {
			p.next()
			arg, err := p.parseAtom()
			if err != nil {
				return nil, err
			}
			return toNatArith{sub: arg}, nil
		}
		if p.recDefs != nil {
			if def, ok := p.recDefs[t.text]; ok {
				p.next()
				arg, err := p.parseAtom()
				if err != nil {
					return nil, err
				}
				return recCallArith{fn: def, arg: arg}, nil
			}
		}
		if t.text == "noetherFib" || t.text == "noetherFact" || t.text == "noetherChoose" || t.text == "Nat.gcd" {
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
		isInt := p.signed
		if p.varTypes != nil {
			if vt, ok := p.varTypes[t.text]; ok {
				isInt = vt
			}
		}
		return varRef{name: t.text, isInt: isInt}, nil
	case tokLParen:
		p.next()
		sub, err := p.parseAdd()
		if err != nil {
			return nil, err
		}
		if p.peek().kind == tokColon {
			p.next()
			typ := p.next()
			if typ.kind != tokIdent || (typ.text != "Int" && typ.text != "Nat") {
				return nil, errCexUnsupported
			}
			if !p.allowCasts {
				if typ.text == "Int" {
					if _, already := sub.(castToIntArith); !already {
						sub = castToIntArith{sub: sub}
					}
				} else {
					if _, already := sub.(castToNatArith); !already {
						sub = castToNatArith{sub: sub}
					}
				}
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

// extractHypotheses peels leading implications `H1 → H2 → ... → C` and flattens
// conjunctions inside hypotheses into a slice of atomic hypothesis predicates.
func extractHypotheses(node propNode) (hyps []propNode, concl propNode) {
	cur := node
	for {
		bp, ok := cur.(binProp)
		if !ok || bp.op != tokArrow {
			break
		}
		var flattenAnd func(p propNode)
		flattenAnd = func(p propNode) {
			if a, ok := p.(binProp); ok && a.op == tokAnd {
				flattenAnd(a.left)
				flattenAnd(a.right)
				return
			}
			hyps = append(hyps, p)
		}
		flattenAnd(bp.left)
		cur = bp.right
	}
	return hyps, cur
}

func cexCollectArithVars(node arithNode, out map[string]bool) {
	switch n := node.(type) {
	case varRef:
		out[n.name] = true
	case negArith:
		cexCollectArithVars(n.sub, out)
	case castToIntArith:
		cexCollectArithVars(n.sub, out)
	case castToNatArith:
		cexCollectArithVars(n.sub, out)
	case toNatArith:
		cexCollectArithVars(n.sub, out)
	case binArith:
		cexCollectArithVars(n.left, out)
		cexCollectArithVars(n.right, out)
	case callArith:
		for _, a := range n.args {
			cexCollectArithVars(a, out)
		}
	case recCallArith:
		cexCollectArithVars(n.arg, out)
	}
}

func cexCollectPropVars(node propNode, out map[string]bool) {
	switch n := node.(type) {
	case notProp:
		cexCollectPropVars(n.sub, out)
	case binProp:
		cexCollectPropVars(n.left, out)
		cexCollectPropVars(n.right, out)
	case cmpProp:
		cexCollectArithVars(n.left, out)
		cexCollectArithVars(n.right, out)
	case dvdProp:
		cexCollectArithVars(n.left, out)
		cexCollectArithVars(n.right, out)
	case primeProp:
		cexCollectArithVars(n.arg, out)
	}
}

// matchLinearVarTerm recognizes `v`, `c * v`, or `v * c` with integer constant c >= 1.
func matchLinearVarTerm(n arithNode) (varName string, coeff *big.Int, ok bool) {
	switch x := n.(type) {
	case varRef:
		return x.name, big.NewInt(1), true
	case binArith:
		if x.op != tokStar {
			return "", nil, false
		}
		if lit, ok1 := x.left.(intLit); ok1 && lit.val.Sign() > 0 {
			if vr, ok2 := x.right.(varRef); ok2 {
				return vr.name, new(big.Int).Set(lit.val), true
			}
		}
		if lit, ok1 := x.right.(intLit); ok1 && lit.val.Sign() > 0 {
			if vr, ok2 := x.left.(varRef); ok2 {
				return vr.name, new(big.Int).Set(lit.val), true
			}
		}
	}
	return "", nil, false
}

type eqElim struct {
	varName string
	coeff   *big.Int
	expr    arithNode
	deps    map[string]bool
}

// findEliminableEqs detects equality hypotheses of the form `c * v = expr(other vars)`
// (e.g., `d1 + d2 + d3 + d4 + d5 = 2 * e` or `n = a + b`) so dependent variables can
// be computed directly from free variables instead of searched blindly. Chained
// equalities are topologically ordered so dependencies are always computed first.
func findEliminableEqs(hyps []propNode) []eqElim {
	var raw []eqElim
	elimSet := make(map[string]bool)
	for _, h := range hyps {
		cmp, ok := h.(cmpProp)
		if !ok || cmp.op != tokEq {
			continue
		}
		trySide := func(lhs, rhs arithNode) bool {
			vName, coeff, ok := matchLinearVarTerm(lhs)
			if !ok || elimSet[vName] {
				return false
			}
			rhsVars := make(map[string]bool)
			cexCollectArithVars(rhs, rhsVars)
			if rhsVars[vName] || len(rhsVars) == 0 {
				return false
			}
			elimSet[vName] = true
			raw = append(raw, eqElim{
				varName: vName,
				coeff:   coeff,
				expr:    rhs,
				deps:    rhsVars,
			})
			return true
		}
		if !trySide(cmp.left, cmp.right) {
			trySide(cmp.right, cmp.left)
		}
	}
	if len(raw) <= 1 {
		return raw
	}
	// Topological sort over elimSet so dependent chains evaluate in order and cycles are dropped.
	resolved := make(map[string]bool, len(raw))
	ordered := make([]eqElim, 0, len(raw))
	remaining := raw
	for len(remaining) > 0 {
		var next []eqElim
		progressed := false
		for _, el := range remaining {
			ready := true
			for d := range el.deps {
				if elimSet[d] && !resolved[d] {
					ready = false
					break
				}
			}
			if ready {
				resolved[el.varName] = true
				ordered = append(ordered, el)
				progressed = true
			} else {
				next = append(next, el)
			}
		}
		if !progressed {
			break
		}
		remaining = next
	}
	return ordered
}

func flattenNatSum(n arithNode, out *[]arithNode) {
	if ba, ok := n.(binArith); ok && ba.op == tokPlus && !ba.signed {
		flattenNatSum(ba.left, out)
		flattenNatSum(ba.right, out)
		return
	}
	*out = append(*out, n)
}

// isMonotoneNonDecreasingNat reports whether a single-variable unsigned Nat expression
// is provably monotonically non-decreasing in v on Nat (built from v, constants, +, *,
// positive constant powers, division by positive constant, and subtraction of a constant).
func isMonotoneNonDecreasingNat(n arithNode, v string) bool {
	switch x := n.(type) {
	case intLit:
		return x.val.Sign() >= 0
	case varRef:
		return x.name == v && !x.isInt
	case binArith:
		if x.signed {
			return false
		}
		switch x.op {
		case tokPlus, tokStar:
			return isMonotoneNonDecreasingNat(x.left, v) && isMonotoneNonDecreasingNat(x.right, v)
		case tokMinus:
			// f(v) - const is always non-decreasing in Nat.
			if _, ok := x.right.(intLit); ok {
				return isMonotoneNonDecreasingNat(x.left, v)
			}
			return false
		case tokSlash:
			if lit, ok := x.right.(intLit); ok && lit.val.Sign() > 0 {
				return isMonotoneNonDecreasingNat(x.left, v)
			}
			return false
		case tokCaret:
			if lit, ok := x.right.(intLit); ok && lit.val.Sign() > 0 {
				return isMonotoneNonDecreasingNat(x.left, v)
			}
			return false
		}
	}
	return false
}

// inferNatUpperBounds extracts sound finite per-variable upper bounds from hypotheses
// such as `v ≤ K`, `v < K`, and monotone non-negative sums `∑ T_i(v_i) ≤ K` (for example
// `d1*(d1-1) + ... + d5*(d5-1) ≤ 20` yields `d_i ≤ 5` for every i).
func inferNatUpperBounds(hyps []propNode, freeSet map[string]bool) map[string]uint64 {
	bounds := make(map[string]uint64)
	setBound := func(v string, b uint64) {
		if prev, ok := bounds[v]; !ok || b < prev {
			bounds[v] = b
		}
	}
	for _, h := range hyps {
		cmp, ok := h.(cmpProp)
		if !ok {
			continue
		}
		var lhs arithNode
		var capVal *big.Int
		switch cmp.op {
		case tokLe:
			if lit, ok := cmp.right.(intLit); ok && lit.val.Sign() >= 0 {
				lhs, capVal = cmp.left, new(big.Int).Set(lit.val)
			}
		case tokLt:
			if lit, ok := cmp.right.(intLit); ok && lit.val.Sign() > 0 {
				lhs, capVal = cmp.left, new(big.Int).Sub(lit.val, big.NewInt(1))
			}
		case tokGe:
			if lit, ok := cmp.left.(intLit); ok && lit.val.Sign() >= 0 {
				lhs, capVal = cmp.right, new(big.Int).Set(lit.val)
			}
		case tokGt:
			if lit, ok := cmp.left.(intLit); ok && lit.val.Sign() > 0 {
				lhs, capVal = cmp.right, new(big.Int).Sub(lit.val, big.NewInt(1))
			}
		}
		if lhs == nil || capVal == nil || capVal.BitLen() > 30 {
			continue
		}
		var terms []arithNode
		flattenNatSum(lhs, &terms)
		for _, term := range terms {
			tvars := make(map[string]bool)
			cexCollectArithVars(term, tvars)
			if len(tvars) != 1 {
				continue
			}
			var vName string
			for k := range tvars {
				vName = k
			}
			if !freeSet[vName] || !isMonotoneNonDecreasingNat(term, vName) {
				continue
			}
			probeEnv := map[string]*big.Int{vName: new(big.Int)}
			var maxOK uint64
			exceeded := false
			for x := uint64(0); x <= 256; x++ {
				probeEnv[vName].SetUint64(x)
				val, err := term.eval(probeEnv)
				if err != nil {
					break
				}
				if val.Cmp(capVal) <= 0 {
					maxOK = x
				} else {
					exceeded = true
					break
				}
			}
			if exceeded {
				setBound(vName, maxOK)
			}
		}
	}
	return bounds
}

func canonArith(n arithNode, rename map[string]string) string {
	switch x := n.(type) {
	case intLit:
		return "#" + x.val.String()
	case varRef:
		name := x.name
		if r, ok := rename[name]; ok {
			name = r
		}
		return "$" + name
	case negArith:
		return "(-" + canonArith(x.sub, rename) + ")"
	case castToIntArith:
		return "(Int:" + canonArith(x.sub, rename) + ")"
	case castToNatArith:
		return "(Nat:" + canonArith(x.sub, rename) + ")"
	case toNatArith:
		return "(toNat:" + canonArith(x.sub, rename) + ")"
	case binArith:
		if x.op == tokPlus || x.op == tokStar {
			var parts []string
			var collect func(a arithNode)
			collect = func(a arithNode) {
				if ba, ok := a.(binArith); ok && ba.op == x.op && ba.signed == x.signed {
					collect(ba.left)
					collect(ba.right)
					return
				}
				parts = append(parts, canonArith(a, rename))
			}
			collect(x)
			sort.Strings(parts)
			return fmt.Sprintf("(%d:%v:%s)", x.op, x.signed, strings.Join(parts, ","))
		}
		return fmt.Sprintf("(%d:%v:%s,%s)", x.op, x.signed, canonArith(x.left, rename), canonArith(x.right, rename))
	case callArith:
		parts := make([]string, len(x.args))
		for i, a := range x.args {
			parts[i] = canonArith(a, rename)
		}
		return x.fn + "(" + strings.Join(parts, ",") + ")"
	case recCallArith:
		return x.fn.name + "(" + canonArith(x.arg, rename) + ")"
	default:
		return "?"
	}
}

func canonProp(n propNode, rename map[string]string) string {
	switch x := n.(type) {
	case constProp:
		if x {
			return "T"
		}
		return "F"
	case notProp:
		return "!(" + canonProp(x.sub, rename) + ")"
	case cmpProp:
		l := canonArith(x.left, rename)
		r := canonArith(x.right, rename)
		if x.op == tokEq || x.op == tokNeq {
			if l > r {
				l, r = r, l
			}
		}
		return fmt.Sprintf("cmp(%d:%s,%s)", x.op, l, r)
	case dvdProp:
		return fmt.Sprintf("dvd(%s,%s)", canonArith(x.left, rename), canonArith(x.right, rename))
	case primeProp:
		return "prime(" + canonArith(x.arg, rename) + ")"
	case binProp:
		if x.op == tokAnd || x.op == tokOr || x.op == tokIff {
			l := canonProp(x.left, rename)
			r := canonProp(x.right, rename)
			if l > r {
				l, r = r, l
			}
			return fmt.Sprintf("bp(%d:%s,%s)", x.op, l, r)
		}
		if x.op == tokArrow {
			// Flatten premise chains so hypothesis order doesn't hide variable symmetry.
			hyps, concl := extractHypotheses(x)
			hStrs := make([]string, len(hyps))
			for i, h := range hyps {
				hStrs[i] = canonProp(h, rename)
			}
			sort.Strings(hStrs)
			return fmt.Sprintf("imp([%s]=>%s)", strings.Join(hStrs, ";"), canonProp(concl, rename))
		}
		return fmt.Sprintf("bp(%d:%s,%s)", x.op, canonProp(x.left, rename), canonProp(x.right, rename))
	default:
		return "?"
	}
}

// huntConstrainedNatCounterexample runs equality elimination + monotone upper-bound
// inference + symmetry breaking + incremental hypothesis pruning for multi-variable
// constrained Nat claims (2..12 variables). Returns (found, allFreeBounded, supported).
func huntConstrainedNatCounterexample(body propNode, order []string, cur []uint64) (found bool, allBounded bool, supported bool) {
	hyps, _ := extractHypotheses(body)
	if len(hyps) == 0 {
		return false, false, true
	}
	elims := findEliminableEqs(hyps)
	elimMap := make(map[string]eqElim, len(elims))
	for _, e := range elims {
		elimMap[e.varName] = e
	}
	var freeVars []string
	freeSet := make(map[string]bool)
	for _, v := range order {
		if _, isElim := elimMap[v]; !isElim {
			freeVars = append(freeVars, v)
			freeSet[v] = true
		}
	}
	bounds := inferNatUpperBounds(hyps, freeSet)
	if len(elims) == 0 && len(bounds) == 0 {
		return false, false, true
	}

	allBounded = len(freeVars) > 0
	for _, v := range freeVars {
		if _, ok := bounds[v]; !ok {
			allBounded = false
			break
		}
	}
	// If > 6 total variables and not every free variable has a finite bound, bail out
	// so unconstrained high-arity claims stay cleanly unsupported.
	if len(order) > 6 && !allBounded {
		return false, false, true
	}

	// Default search bound for any remaining free variable without an inferred bound.
	defaultBound := uint64(4)
	if len(freeVars) <= 2 {
		defaultBound = 16
	} else if len(freeVars) <= 4 {
		defaultBound = 6
	} else if len(freeVars) >= 6 {
		defaultBound = 2
	}
	varUpper := make([]uint64, len(freeVars))
	for i, v := range freeVars {
		if b, ok := bounds[v]; ok {
			varUpper[i] = b
		} else {
			varUpper[i] = defaultBound
		}
	}

	// Group symmetric free variables so we enforce non-increasing order within each orbit.
	baseCanon := canonProp(body, nil)
	orbitID := make([]int, len(freeVars))
	for i := range orbitID {
		orbitID[i] = -1
	}
	nextOrbit := 0
	for i := 0; i < len(freeVars); i++ {
		if orbitID[i] != -1 {
			continue
		}
		orbitID[i] = nextOrbit
		for j := i + 1; j < len(freeVars); j++ {
			if orbitID[j] != -1 || varUpper[i] != varUpper[j] {
				continue
			}
			swap := map[string]string{freeVars[i]: freeVars[j], freeVars[j]: freeVars[i]}
			if canonProp(body, swap) == baseCanon {
				orbitID[j] = nextOrbit
			}
		}
		nextOrbit++
	}

	// Reorder freeVars so symmetric variables are contiguous (smallest upper bound first
	// for tighter incremental pruning).
	type freeEntry struct {
		name  string
		upper uint64
		orbit int
	}
	entries := make([]freeEntry, len(freeVars))
	for i, v := range freeVars {
		entries[i] = freeEntry{name: v, upper: varUpper[i], orbit: orbitID[i]}
	}
	sort.SliceStable(entries, func(i, j int) bool {
		if entries[i].orbit != entries[j].orbit {
			if entries[i].upper != entries[j].upper {
				return entries[i].upper < entries[j].upper
			}
			return entries[i].orbit < entries[j].orbit
		}
		return false
	})
	orderedFree := make([]string, len(entries))
	orderedUpper := make([]uint64, len(entries))
	sameOrbitAsPrev := make([]bool, len(entries))
	freePos := make(map[string]int, len(entries))
	for i, e := range entries {
		orderedFree[i] = e.name
		orderedUpper[i] = e.upper
		freePos[e.name] = i
		if i > 0 && entries[i].orbit == entries[i-1].orbit {
			sameOrbitAsPrev[i] = true
		}
	}

	// Attach each hypothesis that depends ONLY on freeVars to the last freeVar index
	// it mentions, enabling early incremental pruning during DFS.
	hypsAtDepth := make([][]propNode, len(orderedFree))
	for _, h := range hyps {
		hvars := make(map[string]bool)
		cexCollectPropVars(h, hvars)
		if len(hvars) == 0 {
			continue
		}
		maxIdx := -1
		allInFree := true
		for v := range hvars {
			idx, ok := freePos[v]
			if !ok {
				allInFree = false
				break
			}
			if idx > maxIdx {
				maxIdx = idx
			}
		}
		if allInFree && maxIdx >= 0 {
			hypsAtDepth[maxIdx] = append(hypsAtDepth[maxIdx], h)
		}
	}

	orderIdx := make(map[string]int, len(order))
	for i, name := range order {
		orderIdx[name] = i
	}
	env := make(map[string]*big.Int, len(order))
	for _, name := range order {
		env[name] = new(big.Int)
	}
	freeVals := make([]uint64, len(orderedFree))

	const maxNodes = 250000
	nodesVisited := 0
	supported = true

	var dfs func(depth int)
	dfs = func(depth int) {
		if found || !supported || nodesVisited >= maxNodes {
			return
		}
		if depth == len(orderedFree) {
			nodesVisited++
			// Resolve eliminated dependent variables in dependency order.
			for _, el := range elims {
				rhsVal, err := el.expr.eval(env)
				if err != nil {
					if errors.Is(err, errCexOverflow) {
						return
					}
					supported = false
					return
				}
				if rhsVal.Sign() < 0 {
					return
				}
				q, r := new(big.Int).QuoRem(rhsVal, el.coeff, new(big.Int))
				if r.Sign() != 0 || !q.IsUint64() {
					return
				}
				env[el.varName].Set(q)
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
				for i, name := range order {
					cur[i] = env[name].Uint64()
				}
			}
			return
		}

		vName := orderedFree[depth]
		upper := orderedUpper[depth]
		if sameOrbitAsPrev[depth] && freeVals[depth-1] < upper {
			upper = freeVals[depth-1]
		}
		for v := uint64(0); v <= upper; v++ {
			if found || !supported || nodesVisited >= maxNodes {
				return
			}
			freeVals[depth] = v
			env[vName].SetUint64(v)
			pruned := false
			for _, h := range hypsAtDepth[depth] {
				okH, herr := h.eval(env)
				if herr != nil {
					if errors.Is(herr, errCexOverflow) {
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
	return found, allBounded, supported
}

// HuntNatCounterexample parses a universally quantified (or ground) Nat proposition
// (including optional leading inline `let rec` definitions and up to 12 constrained
// variables or 6 unconstrained variables) and performs constraint-guided hyperplane
// search + deterministic bounded grid + seeded LCG probing using overflow-free big.Int
// arithmetic matching Lean 4 Nat/Int semantics.
func HuntNatCounterexample(stmt string) CounterexampleResult {
	toks, err := lexCex(stmt)
	if err != nil {
		return CounterexampleResult{Supported: false}
	}
	p := &cexParser{toks: toks, vars: make(map[string]bool), varTypes: make(map[string]bool)}
	if err := p.parseLeadingLetRecs(); err != nil {
		return CounterexampleResult{Supported: false}
	}
	order, err := p.parseQuantifiers()
	if err != nil {
		return CounterexampleResult{Supported: false}
	}
	if len(order) > 64 {
		return CounterexampleResult{Supported: false}
	}
	for _, v := range order {
		p.vars[v] = true
		p.varTypes[v] = false
	}
	body, err := p.parseIff()
	if err != nil || p.peek().kind != tokEOF {
		return CounterexampleResult{Supported: false}
	}
	if len(order) >= 7 {
		if binRes := huntBinaryLinearCapCounterexample(body, order); binRes.Found {
			return binRes
		}
	}
	if len(order) > 12 {
		return CounterexampleResult{Supported: false}
	}

	cur := make([]uint64, len(order))
	found := false
	supported := true

	// Phase 0: Constraint-guided hyperplane search (equality elimination, upper-bound
	// inference, symmetry breaking, incremental pruning).
	allBounded := false
	if len(order) >= 2 {
		found, allBounded, supported = huntConstrainedNatCounterexample(body, order, cur)
		if !supported {
			return CounterexampleResult{Supported: false}
		}
	}

	bound, gridOK := cexSearchBound(len(order))
	if !gridOK && !allBounded {
		return CounterexampleResult{Supported: false}
	}

	if !found && gridOK {
		env := make(map[string]*big.Int, len(order))
		for _, v := range order {
			env[v] = new(big.Int)
		}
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
// `¬ (<stmt>)` using the witness assignments or constructive falsification tactics in cex.
// It enforces both VerifyLeanPurity and VerifyLeanAxiomOutput via RunLeanCheck.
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

	var candidates []string
	preamblePrefix := ""
	if strings.TrimSpace(cex.HelperPreamble) != "" {
		preamblePrefix = strings.TrimRight(cex.HelperPreamble, "\n") + "\n\n"
	}
	for _, tac := range cex.CustomTactics {
		if strings.TrimSpace(tac) == "" {
			continue
		}
		tacExpanded := strings.ReplaceAll(tac, "__STMT__", refName+"__stmt")
		candidates = append(candidates, preamblePrefix+renderLeanNegatedTheorem(refName, stmt, tacExpanded))
	}

	if len(cex.CustomTactics) == 0 || len(cex.Order) > 0 {
		app := "h"
		canBuildApp := true
		if len(cex.Order) > 0 {
			vals := make([]string, len(cex.Order))
			for i, v := range cex.Order {
				if val, ok := cex.SignedAssignments[v]; ok && (cex.IsSigned || cex.Assignments == nil) {
					vals[i] = fmt.Sprintf("(%d : Int)", val)
				} else if val, ok := cex.Assignments[v]; ok && !cex.IsSigned {
					vals[i] = strconv.FormatUint(val, 10)
				} else if val, ok := cex.SignedAssignments[v]; ok {
					vals[i] = fmt.Sprintf("(%d : Int)", val)
				} else if val, ok := cex.Assignments[v]; ok {
					vals[i] = strconv.FormatUint(val, 10)
				} else {
					if len(candidates) == 0 {
						return "", "", fmt.Errorf("vade: missing witness value for variable %q", v)
					}
					canBuildApp = false
					break
				}
			}
			if canBuildApp {
				app = "(h " + strings.Join(vals, " ") + ")"
			}
		}
		if canBuildApp {
			candidates = append(candidates, buildPrimeRefutationCandidates(refName, stmt, app, cex)...)
			candidates = append(candidates, buildModPowRefutationCandidates(refName, stmt, app, cex)...)
			candidates = append(candidates,
				renderLeanNegatedTheorem(refName, stmt, fmt.Sprintf("intro h\nexact absurd %s (by decide)\n", app)),
				renderLeanNegatedTheorem(refName, stmt, fmt.Sprintf("intro h\nhave hcex := %s\nomega\n", app)),
				renderLeanNegatedTheorem(refName, stmt, fmt.Sprintf("intro h\nhave hcex := %s\ngrind\n", app)),
				renderLeanNegatedTheorem(refName, stmt, fmt.Sprintf("intro h\nhave hcex := %s\nsimp only [Int.dvd_iff_emod_eq_zero] at hcex\nomega\n", app)),
			)
		}
	}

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
