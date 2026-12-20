package kernel

import (
	"fmt"
	"math"
	"math/big"
	"sort"
	"strconv"
	"strings"
	"unicode"
)

// ============================================================================
// Exact integer & rational parsing
// ============================================================================

func parseBigInt(s string) (*big.Int, error) {
	s = strings.TrimSpace(s)
	if s == "" {
		return nil, fmt.Errorf("empty integer literal")
	}
	clean := strings.ReplaceAll(s, "_", "")
	digits := clean
	if strings.HasPrefix(digits, "+") || strings.HasPrefix(digits, "-") {
		digits = digits[1:]
	}
	if digits == "" {
		return nil, fmt.Errorf("invalid integer %q", s)
	}
	if len(digits) > 1 && digits[0] == '0' {
		return nil, fmt.Errorf("invalid integer %q (leading zero / non-decimal prefix not allowed)", s)
	}
	v, ok := new(big.Int).SetString(clean, 10)
	if !ok {
		return nil, fmt.Errorf("invalid integer %q", s)
	}
	return v, nil
}

func parseRat(s string) (*big.Rat, error) {
	s = strings.TrimSpace(s)
	if s == "" {
		return nil, fmt.Errorf("empty rational literal")
	}
	clean := strings.ReplaceAll(s, "_", "")
	low := strings.ToLower(clean)
	if low == "nan" || low == "inf" || low == "+inf" || low == "-inf" || low == "infinity" {
		return nil, fmt.Errorf("non-finite rational %q", s)
	}
	// Handle hex/binary integer strings like 0xFF or 0b101.
	if strings.HasPrefix(low, "0x") || strings.HasPrefix(low, "-0x") || strings.HasPrefix(low, "+0x") ||
		strings.HasPrefix(low, "0b") || strings.HasPrefix(low, "-0b") || strings.HasPrefix(low, "+0b") {
		bi, ok := new(big.Int).SetString(clean, 0)
		if !ok {
			return nil, fmt.Errorf("invalid rational %q", s)
		}
		return new(big.Rat).SetInt(bi), nil
	}
	// Cap decimal scientific-notation exponents before big.Rat.SetString to prevent OOM DoS.
	if eIdx := strings.IndexAny(low, "eE"); eIdx >= 0 {
		expStr := clean[eIdx+1:]
		if strings.IndexAny(expStr, "eE") >= 0 {
			return nil, fmt.Errorf("invalid rational exponent in %q", s)
		}
		expVal, err := strconv.ParseInt(expStr, 10, 64)
		if err != nil {
			return nil, fmt.Errorf("rational exponent out of range in %q", s)
		}
		if expVal > 100_000 || expVal < -100_000 {
			return nil, fmt.Errorf("rational exponent %d exceeds limit ±100000 in %q", expVal, s)
		}
	}
	r, ok := new(big.Rat).SetString(clean)
	if !ok {
		return nil, fmt.Errorf("invalid rational %q", s)
	}
	return r, nil
}

// ============================================================================
// Compact expression AST & Pratt parser (stdlib only)
// ============================================================================

type kExprKind uint8

const (
	keNum kExprKind = iota
	keBool
	keVar
	keNeg
	keNot
	keBin
	keCall
)

type kExpr struct {
	kind kExprKind
	num  *big.Rat
	bval bool
	name string
	op   string
	lhs  *kExpr
	rhs  *kExpr
	args []*kExpr
}

type kTokKind uint8

const (
	ktEOF kTokKind = iota
	ktNum
	ktIdent
	ktOp
	ktLParen
	ktRParen
	ktComma
)

type kTok struct {
	kind kTokKind
	text string
}

func tokenizeExpr(src string) ([]kTok, error) {
	var toks []kTok
	n := len(src)
	i := 0
	for i < n {
		c := src[i]
		if unicode.IsSpace(rune(c)) {
			i++
			continue
		}
		if c == '(' {
			toks = append(toks, kTok{ktLParen, "("})
			i++
			continue
		}
		if c == ')' {
			toks = append(toks, kTok{ktRParen, ")"})
			i++
			continue
		}
		if c == ',' {
			toks = append(toks, kTok{ktComma, ","})
			i++
			continue
		}
		// Numbers: digits or leading '.' followed by digit.
		if (c >= '0' && c <= '9') || (c == '.' && i+1 < n && src[i+1] >= '0' && src[i+1] <= '9') {
			start := i
			if c == '0' && i+1 < n && (src[i+1] == 'x' || src[i+1] == 'X' || src[i+1] == 'b' || src[i+1] == 'B') {
				i += 2
				for i < n && (unicode.IsLetter(rune(src[i])) || unicode.IsDigit(rune(src[i])) || src[i] == '_') {
					i++
				}
			} else {
				for i < n && ((src[i] >= '0' && src[i] <= '9') || src[i] == '_') {
					i++
				}
				if i < n && src[i] == '.' && i+1 < n && src[i+1] >= '0' && src[i+1] <= '9' {
					i++
					for i < n && ((src[i] >= '0' && src[i] <= '9') || src[i] == '_') {
						i++
					}
				}
				if i < n && (src[i] == 'e' || src[i] == 'E') {
					save := i
					i++
					if i < n && (src[i] == '+' || src[i] == '-') {
						i++
					}
					expStart := i
					for i < n && src[i] >= '0' && src[i] <= '9' {
						i++
					}
					if i == expStart {
						i = save
					}
				}
			}
			toks = append(toks, kTok{ktNum, src[start:i]})
			continue
		}
		// Identifiers.
		if (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || c == '_' {
			start := i
			for i < n && ((src[i] >= 'a' && src[i] <= 'z') || (src[i] >= 'A' && src[i] <= 'Z') || (src[i] >= '0' && src[i] <= '9') || src[i] == '_') {
				i++
			}
			toks = append(toks, kTok{ktIdent, src[start:i]})
			continue
		}
		// Multi-char operators.
		if i+3 <= n && src[i:i+3] == "<=>" {
			toks = append(toks, kTok{ktOp, "<=>"})
			i += 3
			continue
		}
		if i+2 <= n {
			two := src[i : i+2]
			switch two {
			case "=>", "||", "&&", "==", "!=", "<=", ">=":
				toks = append(toks, kTok{ktOp, two})
				i += 2
				continue
			}
		}
		// Single-char operators.
		switch c {
		case '+', '-', '*', '/', '%', '^', '!', '<', '>':
			toks = append(toks, kTok{ktOp, string(c)})
			i++
		default:
			return nil, fmt.Errorf("unexpected character %q in expression %q", c, src)
		}
	}
	toks = append(toks, kTok{ktEOF, ""})
	return toks, nil
}

const maxKExprDepth = 128

type kParser struct {
	toks  []kTok
	pos   int
	depth int
}

func (p *kParser) peek() kTok { return p.toks[p.pos] }
func (p *kParser) next() kTok {
	t := p.toks[p.pos]
	if p.pos < len(p.toks)-1 {
		p.pos++
	}
	return t
}

func parseKExpr(src string) (*kExpr, error) {
	if strings.TrimSpace(src) == "" {
		return nil, fmt.Errorf("empty expression")
	}
	toks, err := tokenizeExpr(src)
	if err != nil {
		return nil, err
	}
	p := &kParser{toks: toks}
	e, err := p.parseBP(0)
	if err != nil {
		return nil, err
	}
	if p.peek().kind != ktEOF {
		return nil, fmt.Errorf("unexpected token %q in expression %q", p.peek().text, src)
	}
	return e, nil
}

func infixBP(op string) (int, int, bool) {
	switch op {
	case "=>", "<=>":
		return 2, 1, true
	case "||":
		return 4, 5, true
	case "&&":
		return 6, 7, true
	case "==", "!=", "<", "<=", ">", ">=":
		return 8, 9, true
	case "+", "-":
		return 14, 15, true
	case "*", "/", "%":
		return 16, 17, true
	case "^":
		return 20, 18, true
	default:
		return 0, 0, false
	}
}

func (p *kParser) parseBP(minBP int) (*kExpr, error) {
	p.depth++
	if p.depth > maxKExprDepth {
		return nil, fmt.Errorf("expression nesting depth exceeds limit %d", maxKExprDepth)
	}
	defer func() { p.depth-- }()
	lhs, err := p.parsePrefix()
	if err != nil {
		return nil, err
	}
	for {
		t := p.peek()
		if t.kind != ktOp {
			break
		}
		lbp, rbp, ok := infixBP(t.text)
		if !ok || lbp < minBP {
			break
		}
		p.next()
		rhs, err := p.parseBP(rbp)
		if err != nil {
			return nil, err
		}
		lhs = &kExpr{kind: keBin, op: t.text, lhs: lhs, rhs: rhs}
	}
	return lhs, nil
}

func (p *kParser) parsePrefix() (*kExpr, error) {
	t := p.next()
	switch t.kind {
	case ktNum:
		r, err := parseRat(t.text)
		if err != nil {
			return nil, err
		}
		return &kExpr{kind: keNum, num: r}, nil
	case ktIdent:
		if t.text == "true" {
			return &kExpr{kind: keBool, bval: true}, nil
		}
		if t.text == "false" {
			return &kExpr{kind: keBool, bval: false}, nil
		}
		if p.peek().kind == ktLParen {
			p.next()
			var args []*kExpr
			if p.peek().kind != ktRParen {
				for {
					a, err := p.parseBP(0)
					if err != nil {
						return nil, err
					}
					args = append(args, a)
					if p.peek().kind == ktComma {
						p.next()
						continue
					}
					break
				}
			}
			if p.peek().kind != ktRParen {
				return nil, fmt.Errorf("expected ')' after arguments to %s", t.text)
			}
			p.next()
			return &kExpr{kind: keCall, name: t.text, args: args}, nil
		}
		return &kExpr{kind: keVar, name: t.text}, nil
	case ktOp:
		if t.text == "-" {
			sub, err := p.parseBP(18)
			if err != nil {
				return nil, err
			}
			return &kExpr{kind: keNeg, lhs: sub}, nil
		}
		if t.text == "+" {
			return p.parseBP(18)
		}
		if t.text == "!" {
			sub, err := p.parseBP(18)
			if err != nil {
				return nil, err
			}
			return &kExpr{kind: keNot, lhs: sub}, nil
		}
		return nil, fmt.Errorf("unexpected prefix operator %q", t.text)
	case ktLParen:
		inner, err := p.parseBP(0)
		if err != nil {
			return nil, err
		}
		if p.peek().kind != ktRParen {
			return nil, fmt.Errorf("expected ')'")
		}
		p.next()
		return inner, nil
	default:
		return nil, fmt.Errorf("unexpected token %q", t.text)
	}
}

func collectVars(e *kExpr, out map[string]bool) {
	if e == nil {
		return
	}
	switch e.kind {
	case keVar:
		out[e.name] = true
	case keNeg, keNot:
		collectVars(e.lhs, out)
	case keBin:
		collectVars(e.lhs, out)
		collectVars(e.rhs, out)
	case keCall:
		for _, a := range e.args {
			collectVars(a, out)
		}
	}
}

// ============================================================================
// Exact sparse multivariate polynomial & rational function over Q
// ============================================================================

type kPoly struct {
	// Key is canonical sorted monomial string "a^2*b^1"; constant term is "".
	terms map[string]*big.Rat
}

func newKPolyZero() *kPoly {
	return &kPoly{terms: map[string]*big.Rat{}}
}

func newKPolyConst(r *big.Rat) *kPoly {
	p := newKPolyZero()
	if r != nil && r.Sign() != 0 {
		p.terms[""] = new(big.Rat).Set(r)
	}
	return p
}

func newKPolyVar(name string) *kPoly {
	p := newKPolyZero()
	p.terms[encodeMono(map[string]int{name: 1})] = big.NewRat(1, 1)
	return p
}

func decodeMono(key string) map[string]int {
	out := map[string]int{}
	if key == "" {
		return out
	}
	for _, part := range strings.Split(key, "*") {
		idx := strings.IndexByte(part, '^')
		if idx < 0 {
			out[part] = 1
			continue
		}
		e, _ := strconv.Atoi(part[idx+1:])
		if e != 0 {
			out[part[:idx]] = e
		}
	}
	return out
}

func encodeMono(m map[string]int) string {
	var keys []string
	for k, e := range m {
		if e != 0 {
			keys = append(keys, k)
		}
	}
	if len(keys) == 0 {
		return ""
	}
	sort.Strings(keys)
	var b strings.Builder
	for i, k := range keys {
		if i > 0 {
			b.WriteByte('*')
		}
		b.WriteString(k)
		b.WriteByte('^')
		b.WriteString(strconv.Itoa(m[k]))
	}
	return b.String()
}

func (p *kPoly) isZero() bool { return len(p.terms) == 0 }

func (p *kPoly) isConst() (*big.Rat, bool) {
	if len(p.terms) == 0 {
		return new(big.Rat), true
	}
	if len(p.terms) == 1 {
		if c, ok := p.terms[""]; ok {
			return new(big.Rat).Set(c), true
		}
	}
	return nil, false
}

func (p *kPoly) addTerm(key string, c *big.Rat) {
	if c == nil || c.Sign() == 0 {
		return
	}
	if cur, ok := p.terms[key]; ok {
		sum := new(big.Rat).Add(cur, c)
		if sum.Sign() == 0 {
			delete(p.terms, key)
		} else {
			p.terms[key] = sum
		}
		return
	}
	p.terms[key] = new(big.Rat).Set(c)
}

func (p *kPoly) add(q *kPoly) *kPoly {
	res := newKPolyZero()
	for k, c := range p.terms {
		res.addTerm(k, c)
	}
	for k, c := range q.terms {
		res.addTerm(k, c)
	}
	return res
}

func (p *kPoly) neg() *kPoly {
	res := newKPolyZero()
	for k, c := range p.terms {
		res.terms[k] = new(big.Rat).Neg(c)
	}
	return res
}

func (p *kPoly) sub(q *kPoly) *kPoly { return p.add(q.neg()) }

const (
	maxPolyTerms  = 10_000
	maxPolyDegree = 10_000
)

func (p *kPoly) mul(q *kPoly) (*kPoly, error) {
	if p.isZero() || q.isZero() {
		return newKPolyZero(), nil
	}
	res := newKPolyZero()
	for k1, c1 := range p.terms {
		m1 := decodeMono(k1)
		for k2, c2 := range q.terms {
			m2 := decodeMono(k2)
			merged := make(map[string]int, len(m1)+len(m2))
			deg := 0
			for v, e := range m1 {
				merged[v] += e
				deg += e
			}
			for v, e := range m2 {
				merged[v] += e
				deg += e
			}
			if deg > maxPolyDegree {
				return nil, fmt.Errorf("polynomial degree %d exceeds kernel limit %d", deg, maxPolyDegree)
			}
			res.addTerm(encodeMono(merged), new(big.Rat).Mul(c1, c2))
			if len(res.terms) > maxPolyTerms {
				return nil, fmt.Errorf("polynomial term count exceeds kernel limit %d", maxPolyTerms)
			}
		}
	}
	return res, nil
}

func (p *kPoly) pow(exp int64) (*kPoly, error) {
	if exp < 0 {
		return nil, fmt.Errorf("negative polynomial exponent %d", exp)
	}
	if exp > maxPolyDegree {
		return nil, fmt.Errorf("polynomial exponent %d exceeds kernel limit %d", exp, maxPolyDegree)
	}
	res := newKPolyConst(big.NewRat(1, 1))
	base := p
	for exp > 0 {
		if exp&1 == 1 {
			var err error
			res, err = res.mul(base)
			if err != nil {
				return nil, err
			}
		}
		exp >>= 1
		if exp > 0 {
			var err error
			base, err = base.mul(base)
			if err != nil {
				return nil, err
			}
		}
	}
	return res, nil
}

type kRatFunc struct {
	num *kPoly
	den *kPoly
}

func exprToPoly(e *kExpr) (*kPoly, error) {
	rf, err := exprToRatFunc(e)
	if err != nil {
		return nil, err
	}
	c, ok := rf.den.isConst()
	if !ok || c.Sign() == 0 {
		return nil, fmt.Errorf("expression is not a polynomial (non-constant denominator)")
	}
	if c.Cmp(big.NewRat(1, 1)) == 0 {
		return rf.num, nil
	}
	inv := new(big.Rat).Inv(c)
	return rf.num.mul(newKPolyConst(inv))
}

func exprToRatFunc(e *kExpr) (*kRatFunc, error) {
	one := newKPolyConst(big.NewRat(1, 1))
	switch e.kind {
	case keNum:
		return &kRatFunc{newKPolyConst(e.num), one}, nil
	case keVar:
		return &kRatFunc{newKPolyVar(e.name), one}, nil
	case keNeg:
		a, err := exprToRatFunc(e.lhs)
		if err != nil {
			return nil, err
		}
		return &kRatFunc{a.num.neg(), a.den}, nil
	case keBin:
		a, err := exprToRatFunc(e.lhs)
		if err != nil {
			return nil, err
		}
		b, err := exprToRatFunc(e.rhs)
		if err != nil {
			return nil, err
		}
		switch e.op {
		case "+":
			t1, err := a.num.mul(b.den)
			if err != nil {
				return nil, err
			}
			t2, err := b.num.mul(a.den)
			if err != nil {
				return nil, err
			}
			den, err := a.den.mul(b.den)
			if err != nil {
				return nil, err
			}
			return &kRatFunc{t1.add(t2), den}, nil
		case "-":
			t1, err := a.num.mul(b.den)
			if err != nil {
				return nil, err
			}
			t2, err := b.num.mul(a.den)
			if err != nil {
				return nil, err
			}
			den, err := a.den.mul(b.den)
			if err != nil {
				return nil, err
			}
			return &kRatFunc{t1.sub(t2), den}, nil
		case "*":
			num, err := a.num.mul(b.num)
			if err != nil {
				return nil, err
			}
			den, err := a.den.mul(b.den)
			if err != nil {
				return nil, err
			}
			return &kRatFunc{num, den}, nil
		case "/":
			if b.num.isZero() {
				return nil, fmt.Errorf("division by zero polynomial")
			}
			num, err := a.num.mul(b.den)
			if err != nil {
				return nil, err
			}
			den, err := a.den.mul(b.num)
			if err != nil {
				return nil, err
			}
			return &kRatFunc{num, den}, nil
		case "^":
			ec, ok := b.num.isConst()
			if !ok {
				return nil, fmt.Errorf("non-constant exponent in polynomial/rational expression")
			}
			dc, ok := b.den.isConst()
			if !ok || dc.Sign() == 0 {
				return nil, fmt.Errorf("non-constant exponent denominator")
			}
			expRat := new(big.Rat).Quo(ec, dc)
			if !expRat.IsInt() || !expRat.Num().IsInt64() {
				return nil, fmt.Errorf("exponent %s is not a machine integer", expRat.RatString())
			}
			ev := expRat.Num().Int64()
			if ev == 0 {
				return &kRatFunc{one, one}, nil
			}
			if ev == math.MinInt64 {
				return nil, fmt.Errorf("polynomial exponent %d exceeds kernel limit %d", ev, maxPolyDegree)
			}
			if ev > 0 {
				np, err := a.num.pow(ev)
				if err != nil {
					return nil, err
				}
				dp, err := a.den.pow(ev)
				if err != nil {
					return nil, err
				}
				return &kRatFunc{np, dp}, nil
			}
			if a.num.isZero() {
				return nil, fmt.Errorf("zero raised to negative exponent %d", ev)
			}
			np, err := a.den.pow(-ev)
			if err != nil {
				return nil, err
			}
			dp, err := a.num.pow(-ev)
			if err != nil {
				return nil, err
			}
			return &kRatFunc{np, dp}, nil
		default:
			return nil, fmt.Errorf("unsupported operator %q in polynomial expression", e.op)
		}
	case keCall:
		if e.name == "pow" && len(e.args) == 2 {
			return exprToRatFunc(&kExpr{kind: keBin, op: "^", lhs: e.args[0], rhs: e.args[1]})
		}
		return nil, fmt.Errorf("unsupported call %q in polynomial expression", e.name)
	default:
		return nil, fmt.Errorf("unsupported node in polynomial expression")
	}
}

// ============================================================================
// Exact rational / integer evaluator (for BoundedForall & PolyEq witness)
// ============================================================================

func evalRatExpr(e *kExpr, env map[string]*big.Rat) (*big.Rat, error) {
	switch e.kind {
	case keNum:
		return new(big.Rat).Set(e.num), nil
	case keVar:
		v, ok := env[e.name]
		if !ok {
			return nil, fmt.Errorf("unbound variable %q", e.name)
		}
		return new(big.Rat).Set(v), nil
	case keNeg:
		v, err := evalRatExpr(e.lhs, env)
		if err != nil {
			return nil, err
		}
		return v.Neg(v), nil
	case keBin:
		a, err := evalRatExpr(e.lhs, env)
		if err != nil {
			return nil, err
		}
		b, err := evalRatExpr(e.rhs, env)
		if err != nil {
			return nil, err
		}
		switch e.op {
		case "+":
			return new(big.Rat).Add(a, b), nil
		case "-":
			return new(big.Rat).Sub(a, b), nil
		case "*":
			return new(big.Rat).Mul(a, b), nil
		case "/":
			if b.Sign() == 0 {
				return nil, fmt.Errorf("division by zero")
			}
			return new(big.Rat).Quo(a, b), nil
		case "%":
			if !a.IsInt() || !b.IsInt() || b.Sign() == 0 {
				return nil, fmt.Errorf("%% requires nonzero integer operands")
			}
			rem := new(big.Int).Rem(a.Num(), b.Num())
			return new(big.Rat).SetInt(rem), nil
		case "^":
			if !b.IsInt() || !b.Num().IsInt64() {
				return nil, fmt.Errorf("exponent %s is not an int64", b.RatString())
			}
			return ratPowInt(a, b.Num().Int64())
		default:
			return nil, fmt.Errorf("expected numeric operator, got %q", e.op)
		}
	case keCall:
		switch e.name {
		case "abs":
			if len(e.args) != 1 {
				return nil, fmt.Errorf("abs expects 1 argument")
			}
			a, err := evalRatExpr(e.args[0], env)
			if err != nil {
				return nil, err
			}
			return a.Abs(a), nil
		case "min", "max":
			if len(e.args) != 2 {
				return nil, fmt.Errorf("%s expects 2 arguments", e.name)
			}
			a, err := evalRatExpr(e.args[0], env)
			if err != nil {
				return nil, err
			}
			b, err := evalRatExpr(e.args[1], env)
			if err != nil {
				return nil, err
			}
			if (e.name == "min" && a.Cmp(b) <= 0) || (e.name == "max" && a.Cmp(b) >= 0) {
				return a, nil
			}
			return b, nil
		case "idiv", "floor_div":
			if len(e.args) != 2 {
				return nil, fmt.Errorf("%s expects 2 arguments", e.name)
			}
			a, err := evalRatExpr(e.args[0], env)
			if err != nil {
				return nil, err
			}
			b, err := evalRatExpr(e.args[1], env)
			if err != nil {
				return nil, err
			}
			if !a.IsInt() || !b.IsInt() || b.Sign() == 0 {
				return nil, fmt.Errorf("%s requires nonzero integers", e.name)
			}
			var q *big.Int
			if e.name == "idiv" {
				q = new(big.Int).Quo(a.Num(), b.Num())
			} else {
				q = new(big.Int).Div(a.Num(), b.Num())
			}
			return new(big.Rat).SetInt(q), nil
		case "pow":
			if len(e.args) != 2 {
				return nil, fmt.Errorf("pow expects 2 arguments")
			}
			a, err := evalRatExpr(e.args[0], env)
			if err != nil {
				return nil, err
			}
			b, err := evalRatExpr(e.args[1], env)
			if err != nil {
				return nil, err
			}
			if !b.IsInt() || !b.Num().IsInt64() {
				return nil, fmt.Errorf("pow exponent must be int64")
			}
			return ratPowInt(a, b.Num().Int64())
		default:
			return nil, fmt.Errorf("unsupported exact function %q", e.name)
		}
	default:
		return nil, fmt.Errorf("expected numeric expression")
	}
}

func ratPowInt(base *big.Rat, exp int64) (*big.Rat, error) {
	if exp == 0 {
		return big.NewRat(1, 1), nil
	}
	if exp < -1_000_000 || exp > 1_000_000 {
		return nil, fmt.Errorf("exponent %d exceeds kernel limit", exp)
	}
	neg := exp < 0
	if neg {
		if base.Sign() == 0 {
			return nil, fmt.Errorf("zero raised to negative power %d", exp)
		}
		exp = -exp
	}
	num := new(big.Int).Exp(base.Num(), big.NewInt(exp), nil)
	den := new(big.Int).Exp(base.Denom(), big.NewInt(exp), nil)
	if neg {
		return new(big.Rat).SetFrac(den, num), nil
	}
	return new(big.Rat).SetFrac(num, den), nil
}

func evalBoolExpr(e *kExpr, env map[string]*big.Rat) (bool, error) {
	switch e.kind {
	case keBool:
		return e.bval, nil
	case keNot:
		b, err := evalBoolExpr(e.lhs, env)
		return !b, err
	case keBin:
		switch e.op {
		case "&&":
			a, err := evalBoolExpr(e.lhs, env)
			if err != nil || !a {
				return false, err
			}
			return evalBoolExpr(e.rhs, env)
		case "||":
			a, err := evalBoolExpr(e.lhs, env)
			if err != nil || a {
				return a, err
			}
			return evalBoolExpr(e.rhs, env)
		case "=>":
			a, err := evalBoolExpr(e.lhs, env)
			if err != nil {
				return false, err
			}
			if !a {
				return true, nil
			}
			return evalBoolExpr(e.rhs, env)
		case "<=>":
			a, err := evalBoolExpr(e.lhs, env)
			if err != nil {
				return false, err
			}
			b, err := evalBoolExpr(e.rhs, env)
			return a == b, err
		case "==", "!=", "<", "<=", ">", ">=":
			a, err := evalRatExpr(e.lhs, env)
			if err != nil {
				return false, err
			}
			b, err := evalRatExpr(e.rhs, env)
			if err != nil {
				return false, err
			}
			cmp := a.Cmp(b)
			switch e.op {
			case "==":
				return cmp == 0, nil
			case "!=":
				return cmp != 0, nil
			case "<":
				return cmp < 0, nil
			case "<=":
				return cmp <= 0, nil
			case ">":
				return cmp > 0, nil
			case ">=":
				return cmp >= 0, nil
			}
		}
	}
	return false, fmt.Errorf("expected boolean expression")
}

// ============================================================================
// Outward-rounded interval arithmetic (explicit prec >= 53, default 128)
// ============================================================================

type kIv struct {
	lo   *big.Float
	hi   *big.Float
	prec uint
}

func kIvRound(x *big.Float, prec uint, mode big.RoundingMode) *big.Float {
	return new(big.Float).SetPrec(prec).SetMode(mode).Set(x)
}

func kIvFromRat(r *big.Rat, prec uint) kIv {
	lo := new(big.Float).SetPrec(prec).SetMode(big.ToNegativeInf).SetRat(r)
	hi := new(big.Float).SetPrec(prec).SetMode(big.ToPositiveInf).SetRat(r)
	return kIv{lo: lo, hi: hi, prec: prec}
}

func kIvFromInt(n int64, prec uint) kIv {
	lo := new(big.Float).SetPrec(prec).SetMode(big.ToNegativeInf).SetInt64(n)
	hi := new(big.Float).SetPrec(prec).SetMode(big.ToPositiveInf).SetInt64(n)
	return kIv{lo: lo, hi: hi, prec: prec}
}

func kIvHull(loR, hiR *big.Rat, prec uint) kIv {
	lo := new(big.Float).SetPrec(prec).SetMode(big.ToNegativeInf).SetRat(loR)
	hi := new(big.Float).SetPrec(prec).SetMode(big.ToPositiveInf).SetRat(hiR)
	return kIv{lo: lo, hi: hi, prec: prec}
}

func (a kIv) isFinite() bool {
	return a.lo != nil && a.hi != nil && !a.lo.IsInf() && !a.hi.IsInf()
}

func kIvAdd(a, b kIv) (kIv, error) {
	if !a.isFinite() || !b.isFinite() {
		return kIv{}, fmt.Errorf("interval addition on non-finite operand")
	}
	p := a.prec
	lo := new(big.Float).SetPrec(p).SetMode(big.ToNegativeInf).Add(a.lo, b.lo)
	hi := new(big.Float).SetPrec(p).SetMode(big.ToPositiveInf).Add(a.hi, b.hi)
	res := kIv{lo: lo, hi: hi, prec: p}
	if !res.isFinite() {
		return kIv{}, fmt.Errorf("interval addition overflow")
	}
	return res, nil
}

func kIvSub(a, b kIv) (kIv, error) {
	if !a.isFinite() || !b.isFinite() {
		return kIv{}, fmt.Errorf("interval subtraction on non-finite operand")
	}
	p := a.prec
	lo := new(big.Float).SetPrec(p).SetMode(big.ToNegativeInf).Sub(a.lo, b.hi)
	hi := new(big.Float).SetPrec(p).SetMode(big.ToPositiveInf).Sub(a.hi, b.lo)
	res := kIv{lo: lo, hi: hi, prec: p}
	if !res.isFinite() {
		return kIv{}, fmt.Errorf("interval subtraction overflow")
	}
	return res, nil
}

func kIvNeg(a kIv) (kIv, error) {
	if !a.isFinite() {
		return kIv{}, fmt.Errorf("interval negation on non-finite operand")
	}
	p := a.prec
	lo := new(big.Float).SetPrec(p).SetMode(big.ToNegativeInf).Neg(a.hi)
	hi := new(big.Float).SetPrec(p).SetMode(big.ToPositiveInf).Neg(a.lo)
	res := kIv{lo: lo, hi: hi, prec: p}
	if !res.isFinite() {
		return kIv{}, fmt.Errorf("interval negation overflow")
	}
	return res, nil
}

func kIvAbs(a kIv) (kIv, error) {
	if !a.isFinite() {
		return kIv{}, fmt.Errorf("interval abs on non-finite operand")
	}
	p := a.prec
	if a.lo.Sign() >= 0 {
		return a, nil
	}
	if a.hi.Sign() <= 0 {
		return kIvNeg(a)
	}
	na := new(big.Float).SetPrec(p).SetMode(big.ToPositiveInf).Neg(a.lo)
	hi := kIvRound(a.hi, p, big.ToPositiveInf)
	if na.Cmp(hi) > 0 {
		hi = na
	}
	res := kIv{lo: new(big.Float).SetPrec(p).SetInt64(0), hi: hi, prec: p}
	if !res.isFinite() {
		return kIv{}, fmt.Errorf("interval abs overflow")
	}
	return res, nil
}

func kIvMul(a, b kIv) (kIv, error) {
	if !a.isFinite() || !b.isFinite() {
		return kIv{}, fmt.Errorf("interval multiplication on non-finite operand")
	}
	p := a.prec
	xs := [2]*big.Float{a.lo, a.hi}
	ys := [2]*big.Float{b.lo, b.hi}
	var lo, hi *big.Float
	for _, x := range xs {
		for _, y := range ys {
			d := new(big.Float).SetPrec(p).SetMode(big.ToNegativeInf).Mul(x, y)
			u := new(big.Float).SetPrec(p).SetMode(big.ToPositiveInf).Mul(x, y)
			if d.IsInf() || u.IsInf() {
				return kIv{}, fmt.Errorf("interval multiplication overflow")
			}
			if lo == nil || d.Cmp(lo) < 0 {
				lo = d
			}
			if hi == nil || u.Cmp(hi) > 0 {
				hi = u
			}
		}
	}
	return kIv{lo: lo, hi: hi, prec: p}, nil
}

func kIvDiv(a, b kIv) (kIv, error) {
	if !a.isFinite() || !b.isFinite() {
		return kIv{}, fmt.Errorf("interval division on non-finite operand")
	}
	if b.lo.Sign() <= 0 && b.hi.Sign() >= 0 {
		return kIv{}, fmt.Errorf("interval division by interval containing zero")
	}
	p := a.prec
	xs := [2]*big.Float{a.lo, a.hi}
	ys := [2]*big.Float{b.lo, b.hi}
	var lo, hi *big.Float
	for _, x := range xs {
		for _, y := range ys {
			d := new(big.Float).SetPrec(p).SetMode(big.ToNegativeInf).Quo(x, y)
			u := new(big.Float).SetPrec(p).SetMode(big.ToPositiveInf).Quo(x, y)
			if d.IsInf() || u.IsInf() {
				return kIv{}, fmt.Errorf("interval division overflow")
			}
			if lo == nil || d.Cmp(lo) < 0 {
				lo = d
			}
			if hi == nil || u.Cmp(hi) > 0 {
				hi = u
			}
		}
	}
	return kIv{lo: lo, hi: hi, prec: p}, nil
}

func kIvPowInt(a kIv, exp int64) (kIv, error) {
	if !a.isFinite() {
		return kIv{}, fmt.Errorf("interval power on non-finite operand")
	}
	p := a.prec
	if exp == 0 {
		return kIvFromInt(1, p), nil
	}
	if exp < 0 {
		if exp == math.MinInt64 {
			return kIv{}, fmt.Errorf("interval exponent %d exceeds kernel limit", exp)
		}
		pos, err := kIvPowInt(a, -exp)
		if err != nil {
			return kIv{}, err
		}
		return kIvDiv(kIvFromInt(1, p), pos)
	}
	var res kIv
	if exp%2 == 1 {
		lo := kIvPowFloat(a.lo, exp, p, big.ToNegativeInf)
		hi := kIvPowFloat(a.hi, exp, p, big.ToPositiveInf)
		res = kIv{lo: lo, hi: hi, prec: p}
	} else if a.lo.Sign() >= 0 {
		res = kIv{
			lo:   kIvPowFloat(a.lo, exp, p, big.ToNegativeInf),
			hi:   kIvPowFloat(a.hi, exp, p, big.ToPositiveInf),
			prec: p,
		}
	} else if a.hi.Sign() <= 0 {
		res = kIv{
			lo:   kIvPowFloat(a.hi, exp, p, big.ToNegativeInf),
			hi:   kIvPowFloat(a.lo, exp, p, big.ToPositiveInf),
			prec: p,
		}
	} else {
		hi1 := kIvPowFloat(a.lo, exp, p, big.ToPositiveInf)
		hi2 := kIvPowFloat(a.hi, exp, p, big.ToPositiveInf)
		if hi2.Cmp(hi1) > 0 {
			hi1 = hi2
		}
		res = kIv{lo: new(big.Float).SetPrec(p).SetInt64(0), hi: hi1, prec: p}
	}
	if !res.isFinite() {
		return kIv{}, fmt.Errorf("interval power overflow")
	}
	return res, nil
}

func kIvPowFloat(x *big.Float, exp int64, prec uint, mode big.RoundingMode) *big.Float {
	if exp == 1 {
		return kIvRound(x, prec, mode)
	}
	// For positive bases or positive-result even powers, directed binary exponentiation preserves monotonicity.
	negResult := x.Sign() < 0 && exp%2 == 1
	effMode := mode
	if negResult {
		if mode == big.ToNegativeInf {
			effMode = big.ToPositiveInf
		} else {
			effMode = big.ToNegativeInf
		}
	}
	absX := new(big.Float).SetPrec(prec).SetMode(effMode).Abs(x)
	res := new(big.Float).SetPrec(prec).SetMode(effMode).SetInt64(1)
	base := kIvRound(absX, prec, effMode)
	e := exp
	for e > 0 {
		if e&1 == 1 {
			res = new(big.Float).SetPrec(prec).SetMode(effMode).Mul(res, base)
			if res.IsInf() {
				break
			}
		}
		e >>= 1
		if e > 0 {
			base = new(big.Float).SetPrec(prec).SetMode(effMode).Mul(base, base)
			if base.IsInf() {
				res = new(big.Float).SetPrec(prec).SetInf(false)
				break
			}
		}
	}
	if negResult {
		res.Neg(res)
	}
	return res
}

func kIvSqrt(a kIv) (kIv, error) {
	if !a.isFinite() {
		return kIv{}, fmt.Errorf("interval sqrt on non-finite operand")
	}
	if a.lo.Sign() < 0 {
		return kIv{}, fmt.Errorf("interval sqrt of negative value")
	}
	p := a.prec
	lo := new(big.Float).SetPrec(p).SetMode(big.ToNegativeInf).Sqrt(a.lo)
	hi := new(big.Float).SetPrec(p).SetMode(big.ToPositiveInf).Sqrt(a.hi)
	res := kIv{lo: lo, hi: hi, prec: p}
	if !res.isFinite() {
		return kIv{}, fmt.Errorf("interval sqrt overflow")
	}
	return res, nil
}

func kIvWiden(a kIv, eps *big.Float) (kIv, error) {
	if !a.isFinite() || eps == nil || eps.IsInf() {
		return kIv{}, fmt.Errorf("interval widen on non-finite operand")
	}
	p := a.prec
	lo := new(big.Float).SetPrec(p).SetMode(big.ToNegativeInf).Sub(a.lo, eps)
	hi := new(big.Float).SetPrec(p).SetMode(big.ToPositiveInf).Add(a.hi, eps)
	res := kIv{lo: lo, hi: hi, prec: p}
	if !res.isFinite() {
		return kIv{}, fmt.Errorf("interval widen overflow")
	}
	return res, nil
}

func kIvAtanRatInv(q int64, prec uint) (kIv, error) {
	// Alternating series: atan(1/q) = sum_{k=0}^N (-1)^k / ((2k+1) q^(2k+1)).
	if q < 2 {
		return kIv{}, fmt.Errorf("kIvAtanRatInv requires q >= 2, got %d", q)
	}
	wp := prec + 32
	sum := kIvFromInt(0, wp)
	qIv := kIvFromInt(q, wp)
	q2, err := kIvMul(qIv, qIv)
	if err != nil {
		return kIv{}, err
	}
	pow := qIv // q^(2k+1)
	target := new(big.Float).SetPrec(wp).SetMantExp(big.NewFloat(1), -int(prec+16))
	maxTerms := int64(wp) + 256
	converged := false
	for k := int64(0); k < maxTerms; k++ {
		denom, err := kIvMul(kIvFromInt(2*k+1, wp), pow)
		if err != nil {
			return kIv{}, err
		}
		term, err := kIvDiv(kIvFromInt(1, wp), denom)
		if err != nil {
			return kIv{}, err
		}
		if k%2 == 1 {
			sum, err = kIvSub(sum, term)
		} else {
			sum, err = kIvAdd(sum, term)
		}
		if err != nil {
			return kIv{}, err
		}
		if term.hi.Cmp(target) < 0 {
			// Alternating remainder is strictly between 0 and next term magnitude.
			powNext, err := kIvMul(pow, q2)
			if err != nil {
				return kIv{}, err
			}
			nextDen, err := kIvMul(kIvFromInt(2*k+3, wp), powNext)
			if err != nil {
				return kIv{}, err
			}
			rem, err := kIvDiv(kIvFromInt(1, wp), nextDen)
			if err != nil {
				return kIv{}, err
			}
			if k%2 == 0 {
				sum.lo = new(big.Float).SetPrec(wp).SetMode(big.ToNegativeInf).Sub(sum.lo, rem.hi)
			} else {
				sum.hi = new(big.Float).SetPrec(wp).SetMode(big.ToPositiveInf).Add(sum.hi, rem.hi)
			}
			if !sum.isFinite() {
				return kIv{}, fmt.Errorf("kIvAtanRatInv overflow")
			}
			converged = true
			break
		}
		pow, err = kIvMul(pow, q2)
		if err != nil {
			return kIv{}, err
		}
	}
	if !converged {
		return kIv{}, fmt.Errorf("kIvAtanRatInv(1/%d) failed to converge at prec=%d", q, prec)
	}
	res := kIv{lo: kIvRound(sum.lo, prec, big.ToNegativeInf), hi: kIvRound(sum.hi, prec, big.ToPositiveInf), prec: prec}
	if !res.isFinite() {
		return kIv{}, fmt.Errorf("kIvAtanRatInv rounding overflow")
	}
	return res, nil
}

func kIvPi(prec uint) (kIv, error) {
	wp := prec + 32
	at5, err := kIvAtanRatInv(5, wp)
	if err != nil {
		return kIv{}, err
	}
	at239, err := kIvAtanRatInv(239, wp)
	if err != nil {
		return kIv{}, err
	}
	a, err := kIvMul(kIvFromInt(16, wp), at5)
	if err != nil {
		return kIv{}, err
	}
	b, err := kIvMul(kIvFromInt(4, wp), at239)
	if err != nil {
		return kIv{}, err
	}
	pi, err := kIvSub(a, b)
	if err != nil {
		return kIv{}, err
	}
	res := kIv{lo: kIvRound(pi.lo, prec, big.ToNegativeInf), hi: kIvRound(pi.hi, prec, big.ToPositiveInf), prec: prec}
	if !res.isFinite() {
		return kIv{}, fmt.Errorf("kIvPi overflow")
	}
	return res, nil
}

func kIvExp(a kIv) (kIv, error) {
	if !a.isFinite() {
		return kIv{}, fmt.Errorf("interval exp on non-finite operand")
	}
	wp := a.prec + 32
	lo, err := kIvExpPoint(a.lo, wp)
	if err != nil {
		return kIv{}, err
	}
	hi, err := kIvExpPoint(a.hi, wp)
	if err != nil {
		return kIv{}, err
	}
	res := kIv{lo: kIvRound(lo.lo, a.prec, big.ToNegativeInf), hi: kIvRound(hi.hi, a.prec, big.ToPositiveInf), prec: a.prec}
	if !res.isFinite() {
		return kIv{}, fmt.Errorf("interval exp overflow")
	}
	return res, nil
}

func kIvExpPoint(x *big.Float, wp uint) (kIv, error) {
	if x == nil || x.IsInf() {
		return kIv{}, fmt.Errorf("exp on non-finite value")
	}
	if x.Sign() == 0 {
		return kIvFromInt(1, wp), nil
	}
	half := big.NewFloat(0.5)
	k := 0
	r := kIv{lo: kIvRound(x, wp, big.ToNegativeInf), hi: kIvRound(x, wp, big.ToPositiveInf), prec: wp}
	if !r.isFinite() {
		return kIv{}, fmt.Errorf("exp argument overflow")
	}
	for {
		absR, err := kIvAbs(r)
		if err != nil {
			return kIv{}, err
		}
		if absR.hi.Cmp(half) <= 0 {
			break
		}
		r.lo = new(big.Float).SetPrec(wp).SetMode(big.ToNegativeInf).Quo(r.lo, big.NewFloat(2))
		r.hi = new(big.Float).SetPrec(wp).SetMode(big.ToPositiveInf).Quo(r.hi, big.NewFloat(2))
		k++
		if k > 2048 {
			return kIv{}, fmt.Errorf("exp argument magnitude exceeds kernel limit")
		}
	}
	// Taylor series on |r| <= 1/2 with remainder <= 2*|r|^(N+1)/(N+1)!.
	sum := kIvFromInt(1, wp)
	term := kIvFromInt(1, wp)
	target := new(big.Float).SetPrec(wp).SetMantExp(big.NewFloat(1), -int(wp))
	maxN := int64(wp) + 256
	converged := false
	for n := int64(1); n < maxN; n++ {
		var err error
		term, err = kIvMul(term, r)
		if err != nil {
			return kIv{}, err
		}
		term, err = kIvDiv(term, kIvFromInt(n, wp))
		if err != nil {
			return kIv{}, err
		}
		sum, err = kIvAdd(sum, term)
		if err != nil {
			return kIv{}, err
		}
		absTerm, err := kIvAbs(term)
		if err != nil {
			return kIv{}, err
		}
		if absTerm.hi.Cmp(target) < 0 {
			absR, err := kIvAbs(r)
			if err != nil {
				return kIv{}, err
			}
			nextMag := new(big.Float).SetPrec(wp).SetMode(big.ToPositiveInf).Mul(absTerm.hi, absR.hi)
			nextMag = new(big.Float).SetPrec(wp).SetMode(big.ToPositiveInf).Quo(nextMag, big.NewFloat(float64(n+1)))
			rem := new(big.Float).SetPrec(wp).SetMode(big.ToPositiveInf).Mul(big.NewFloat(2), nextMag)
			if rem.IsInf() {
				return kIv{}, fmt.Errorf("exp remainder overflow")
			}
			sum, err = kIvWiden(sum, rem)
			if err != nil {
				return kIv{}, err
			}
			converged = true
			break
		}
	}
	if !converged {
		return kIv{}, fmt.Errorf("kIvExpPoint failed to converge at wp=%d", wp)
	}
	for i := 0; i < k; i++ {
		prevHiPos := sum.hi.Sign() > 0
		var err error
		sum, err = kIvMul(sum, sum)
		if err != nil {
			return kIv{}, err
		}
		if sum.lo.Sign() < 0 {
			sum.lo = new(big.Float).SetPrec(wp).SetInt64(0)
		}
		if prevHiPos && sum.hi.Sign() == 0 {
			// Guard against underflow of strictly positive exp(-huge) to exact 0.
			// Use -10000 (not big.MinExp) so formatting stays O(1) while strictly enclosing the true value.
			sum.hi = new(big.Float).SetPrec(wp).SetMantExp(big.NewFloat(1), -10000)
		}
	}
	return sum, nil
}

func kIvLn(a kIv) (kIv, error) {
	if !a.isFinite() {
		return kIv{}, fmt.Errorf("interval ln on non-finite operand")
	}
	if a.lo.Sign() <= 0 {
		return kIv{}, fmt.Errorf("interval ln of non-positive value")
	}
	wp := a.prec + 32
	lo, err := kIvLnPoint(a.lo, wp)
	if err != nil {
		return kIv{}, err
	}
	hi, err := kIvLnPoint(a.hi, wp)
	if err != nil {
		return kIv{}, err
	}
	res := kIv{lo: kIvRound(lo.lo, a.prec, big.ToNegativeInf), hi: kIvRound(hi.hi, a.prec, big.ToPositiveInf), prec: a.prec}
	if !res.isFinite() {
		return kIv{}, fmt.Errorf("interval ln overflow")
	}
	return res, nil
}

func kIvAtanh(u kIv, wp uint) (kIv, error) {
	if !u.isFinite() {
		return kIv{}, fmt.Errorf("kIvAtanh on non-finite operand")
	}
	// 2 * sum_{j=0}^N u^(2j+1)/(2j+1), with remainder <= 2*|u|^(2N+3)/(2N+3) * 1/(1 - u^2).
	u2, err := kIvMul(u, u)
	if err != nil {
		return kIv{}, err
	}
	den := new(big.Float).SetPrec(wp).SetMode(big.ToNegativeInf).Sub(big.NewFloat(1), u2.hi)
	if den.Sign() <= 0 || den.IsInf() {
		return kIv{}, fmt.Errorf("kIvAtanh argument outside convergence radius")
	}
	pow := u
	sum := kIvFromInt(0, wp)
	target := new(big.Float).SetPrec(wp).SetMantExp(big.NewFloat(1), -int(wp))
	maxJ := int64(wp) + 256
	for j := int64(0); j < maxJ; j++ {
		term, err := kIvDiv(pow, kIvFromInt(2*j+1, wp))
		if err != nil {
			return kIv{}, err
		}
		sum, err = kIvAdd(sum, term)
		if err != nil {
			return kIv{}, err
		}
		absTerm, err := kIvAbs(term)
		if err != nil {
			return kIv{}, err
		}
		if absTerm.hi.Cmp(target) < 0 {
			nextPow, err := kIvMul(pow, u2)
			if err != nil {
				return kIv{}, err
			}
			absNext, err := kIvAbs(nextPow)
			if err != nil {
				return kIv{}, err
			}
			rem := new(big.Float).SetPrec(wp).SetMode(big.ToPositiveInf).Quo(absNext.hi, big.NewFloat(float64(2*j+3)))
			rem = new(big.Float).SetPrec(wp).SetMode(big.ToPositiveInf).Quo(rem, den)
			rem = new(big.Float).SetPrec(wp).SetMode(big.ToPositiveInf).Mul(rem, big.NewFloat(2))
			if rem.IsInf() {
				return kIv{}, fmt.Errorf("kIvAtanh remainder overflow")
			}
			doubled, err := kIvMul(sum, kIvFromInt(2, wp))
			if err != nil {
				return kIv{}, err
			}
			return kIvWiden(doubled, rem)
		}
		pow, err = kIvMul(pow, u2)
		if err != nil {
			return kIv{}, err
		}
	}
	return kIv{}, fmt.Errorf("kIvAtanh failed to converge at wp=%d", wp)
}

func kIvLnPoint(x *big.Float, wp uint) (kIv, error) {
	if x == nil || x.IsInf() || x.Sign() <= 0 {
		return kIv{}, fmt.Errorf("ln on invalid value")
	}
	// Express x = m * 2^exp with m in [0.75, 1.5].
	m := new(big.Float).SetPrec(wp)
	exp := x.MantExp(m) // m in [0.5, 1.0)
	if m.Cmp(big.NewFloat(0.75)) < 0 {
		m.SetMantExp(m, 1) // m in [1.0, 1.5)
		exp--
	}
	mIv := kIv{lo: kIvRound(m, wp, big.ToNegativeInf), hi: kIvRound(m, wp, big.ToPositiveInf), prec: wp}
	num, err := kIvSub(mIv, kIvFromInt(1, wp))
	if err != nil {
		return kIv{}, err
	}
	den, err := kIvAdd(mIv, kIvFromInt(1, wp))
	if err != nil {
		return kIv{}, err
	}
	u, err := kIvDiv(num, den)
	if err != nil {
		return kIv{}, err
	}
	lnM, err := kIvAtanh(u, wp)
	if err != nil {
		return kIv{}, err
	}
	if exp == 0 {
		return lnM, nil
	}
	ln2, err := kIvAtanh(kIvFromRat(big.NewRat(1, 3), wp), wp)
	if err != nil {
		return kIv{}, err
	}
	scaled, err := kIvMul(kIvFromInt(int64(exp), wp), ln2)
	if err != nil {
		return kIv{}, err
	}
	return kIvAdd(lnM, scaled)
}

func kIvSin(a kIv) (kIv, error) {
	if !a.isFinite() {
		return kIv{}, fmt.Errorf("interval sin on non-finite operand")
	}
	wp := a.prec + 32
	pi, err := kIvPi(wp)
	if err != nil {
		return kIv{}, err
	}
	twoPi, err := kIvMul(kIvFromInt(2, wp), pi)
	if err != nil {
		return kIv{}, err
	}
	w := new(big.Float).SetPrec(wp).SetMode(big.ToPositiveInf).Sub(a.hi, a.lo)
	if w.IsInf() || w.Cmp(twoPi.lo) >= 0 {
		return kIvFromInt(-1, a.prec).withHi(1), nil
	}
	// Soundly sample via reduced interval Taylor enclosure if narrow; fallback [-1, 1].
	// Shift interval by k * 2*pi so midpoint is in [-pi, pi].
	mid := new(big.Float).SetPrec(wp).Add(a.lo, a.hi)
	if mid.IsInf() {
		return kIvFromInt(-1, a.prec).withHi(1), nil
	}
	mid.Quo(mid, big.NewFloat(2))
	kF := new(big.Float).SetPrec(wp).Quo(mid, twoPi.lo)
	if kF.IsInf() {
		return kIvFromInt(-1, a.prec).withHi(1), nil
	}
	kRat, _ := kF.Rat(nil)
	var kInt int64
	if kRat != nil {
		q := new(big.Int).Quo(kRat.Num(), kRat.Denom())
		if q.IsInt64() {
			kInt = q.Int64()
		}
	}
	shift, err := kIvMul(kIvFromInt(kInt, wp), twoPi)
	if err != nil {
		return kIvFromInt(-1, a.prec).withHi(1), nil
	}
	shifted, err := kIvSub(a, shift)
	if err != nil {
		return kIvFromInt(-1, a.prec).withHi(1), nil
	}
	return clampUnit(kIvSinDirect(shifted, wp), a.prec), nil
}

func (a kIv) withHi(hi int64) kIv {
	a.hi = new(big.Float).SetPrec(a.prec).SetInt64(hi)
	return a
}

func clampUnit(a kIv, prec uint) kIv {
	if !a.isFinite() {
		return kIvFromInt(-1, prec).withHi(1)
	}
	lo := kIvRound(a.lo, prec, big.ToNegativeInf)
	hi := kIvRound(a.hi, prec, big.ToPositiveInf)
	neg1 := new(big.Float).SetPrec(prec).SetInt64(-1)
	pos1 := new(big.Float).SetPrec(prec).SetInt64(1)
	if lo.Cmp(neg1) < 0 {
		lo = neg1
	}
	if hi.Cmp(pos1) > 0 {
		hi = pos1
	}
	return kIv{lo: lo, hi: hi, prec: prec}
}

func kIvSinDirect(x kIv, wp uint) kIv {
	// Evaluate sin(x) using alternating Taylor series around 0 on interval x
	// plus Lagrange remainder |x|^(2N+3)/(2N+3)!. Sound for any bounded x!
	absX, err := kIvAbs(x)
	if err != nil || absX.hi.Cmp(big.NewFloat(20)) > 0 {
		return kIvFromInt(-1, wp).withHi(1)
	}
	sum := kIvFromInt(0, wp)
	x2, err := kIvMul(x, x)
	if err != nil {
		return kIvFromInt(-1, wp).withHi(1)
	}
	term := x
	target := new(big.Float).SetPrec(wp).SetMantExp(big.NewFloat(1), -int(wp))
	maxN := int64(wp) + 256
	for n := int64(0); n < maxN; n++ {
		if n%2 == 1 {
			sum, err = kIvSub(sum, term)
		} else {
			sum, err = kIvAdd(sum, term)
		}
		if err != nil {
			return kIvFromInt(-1, wp).withHi(1)
		}
		absTerm, err := kIvAbs(term)
		if err != nil {
			return kIvFromInt(-1, wp).withHi(1)
		}
		nextDenVal := float64((2*n + 2) * (2*n + 3))
		if absTerm.hi.Cmp(target) < 0 && x2.hi.Cmp(big.NewFloat(nextDenVal)) < 0 {
			// Alternating series tail is bounded by the next term magnitude once terms strictly decrease.
			rem := new(big.Float).SetPrec(wp).SetMode(big.ToPositiveInf).Mul(absTerm.hi, x2.hi)
			rem = new(big.Float).SetPrec(wp).SetMode(big.ToPositiveInf).Quo(rem, big.NewFloat(nextDenVal))
			if res, err := kIvWiden(sum, rem); err == nil {
				return res
			}
			return kIvFromInt(-1, wp).withHi(1)
		}
		den := kIvFromInt((2*n+2)*(2*n+3), wp)
		prod, err := kIvMul(term, x2)
		if err != nil {
			return kIvFromInt(-1, wp).withHi(1)
		}
		term, err = kIvDiv(prod, den)
		if err != nil {
			return kIvFromInt(-1, wp).withHi(1)
		}
	}
	return kIvFromInt(-1, wp).withHi(1)
}

func kIvCos(a kIv) (kIv, error) {
	if !a.isFinite() {
		return kIv{}, fmt.Errorf("interval cos on non-finite operand")
	}
	wp := a.prec + 32
	pi, err := kIvPi(wp)
	if err != nil {
		return kIv{}, err
	}
	halfPi, err := kIvMul(pi, kIvFromRat(big.NewRat(1, 2), wp))
	if err != nil {
		return kIv{}, err
	}
	shifted, err := kIvAdd(a, halfPi)
	if err != nil {
		return kIv{}, err
	}
	s, err := kIvSin(shifted)
	if err != nil {
		return kIv{}, err
	}
	return clampUnit(s, a.prec), nil
}

func evalIvExpr(e *kExpr, env map[string]kIv, prec uint) (kIv, error) {
	switch e.kind {
	case keNum:
		res := kIvFromRat(e.num, prec)
		if !res.isFinite() {
			return kIv{}, fmt.Errorf("numeric literal overflows interval float")
		}
		return res, nil
	case keVar:
		v, ok := env[e.name]
		if !ok {
			return kIv{}, fmt.Errorf("unbound variable %q", e.name)
		}
		if !v.isFinite() {
			return kIv{}, fmt.Errorf("variable %q has non-finite interval", e.name)
		}
		return v, nil
	case keNeg:
		a, err := evalIvExpr(e.lhs, env, prec)
		if err != nil {
			return kIv{}, err
		}
		return kIvNeg(a)
	case keBin:
		a, err := evalIvExpr(e.lhs, env, prec)
		if err != nil {
			return kIv{}, err
		}
		b, err := evalIvExpr(e.rhs, env, prec)
		if err != nil {
			return kIv{}, err
		}
		switch e.op {
		case "+":
			return kIvAdd(a, b)
		case "-":
			return kIvSub(a, b)
		case "*":
			return kIvMul(a, b)
		case "/":
			return kIvDiv(a, b)
		case "^":
			if e.rhs.kind == keNum && e.rhs.num.IsInt() && e.rhs.num.Num().IsInt64() {
				return kIvPowInt(a, e.rhs.num.Num().Int64())
			}
			// General positive-base real power via exp(b * ln(a)).
			lnA, err := kIvLn(a)
			if err != nil {
				return kIv{}, err
			}
			prod, err := kIvMul(b, lnA)
			if err != nil {
				return kIv{}, err
			}
			return kIvExp(prod)
		default:
			return kIv{}, fmt.Errorf("unsupported interval operator %q", e.op)
		}
	case keCall:
		switch e.name {
		case "abs":
			if len(e.args) != 1 {
				return kIv{}, fmt.Errorf("abs expects 1 arg")
			}
			a, err := evalIvExpr(e.args[0], env, prec)
			if err != nil {
				return kIv{}, err
			}
			return kIvAbs(a)
		case "sqrt":
			if len(e.args) != 1 {
				return kIv{}, fmt.Errorf("sqrt expects 1 arg")
			}
			a, err := evalIvExpr(e.args[0], env, prec)
			if err != nil {
				return kIv{}, err
			}
			return kIvSqrt(a)
		case "sin":
			if len(e.args) != 1 {
				return kIv{}, fmt.Errorf("sin expects 1 arg")
			}
			a, err := evalIvExpr(e.args[0], env, prec)
			if err != nil {
				return kIv{}, err
			}
			return kIvSin(a)
		case "cos":
			if len(e.args) != 1 {
				return kIv{}, fmt.Errorf("cos expects 1 arg")
			}
			a, err := evalIvExpr(e.args[0], env, prec)
			if err != nil {
				return kIv{}, err
			}
			return kIvCos(a)
		case "tan":
			if len(e.args) != 1 {
				return kIv{}, fmt.Errorf("tan expects 1 arg")
			}
			a, err := evalIvExpr(e.args[0], env, prec)
			if err != nil {
				return kIv{}, err
			}
			sa, err := kIvSin(a)
			if err != nil {
				return kIv{}, err
			}
			ca, err := kIvCos(a)
			if err != nil {
				return kIv{}, err
			}
			return kIvDiv(sa, ca)
		case "exp":
			if len(e.args) != 1 {
				return kIv{}, fmt.Errorf("exp expects 1 arg")
			}
			a, err := evalIvExpr(e.args[0], env, prec)
			if err != nil {
				return kIv{}, err
			}
			return kIvExp(a)
		case "ln":
			if len(e.args) != 1 {
				return kIv{}, fmt.Errorf("ln expects 1 arg")
			}
			a, err := evalIvExpr(e.args[0], env, prec)
			if err != nil {
				return kIv{}, err
			}
			return kIvLn(a)
		case "pow":
			if len(e.args) != 2 {
				return kIv{}, fmt.Errorf("pow expects 2 args")
			}
			return evalIvExpr(&kExpr{kind: keBin, op: "^", lhs: e.args[0], rhs: e.args[1]}, env, prec)
		default:
			return kIv{}, fmt.Errorf("unsupported interval function %q", e.name)
		}
	default:
		return kIv{}, fmt.Errorf("unsupported interval expression")
	}
}

// ============================================================================
// Exact k-D gap-free box cover check (box subtraction)
// ============================================================================

type ratBox struct {
	lo []*big.Rat
	hi []*big.Rat
}

func (b ratBox) overlaps(o ratBox) bool {
	for i := range b.lo {
		// Disjoint if strictly separated.
		if b.hi[i].Cmp(o.lo[i]) < 0 || o.hi[i].Cmp(b.lo[i]) < 0 {
			return false
		}
		// Touching at a face along a non-degenerate axis does not remove interior volume.
		if b.lo[i].Cmp(b.hi[i]) < 0 && o.lo[i].Cmp(o.hi[i]) < 0 {
			if b.hi[i].Cmp(o.lo[i]) == 0 || o.hi[i].Cmp(b.lo[i]) == 0 {
				return false
			}
		}
	}
	return true
}

func subtractBox(r, b ratBox) []ratBox {
	if !r.overlaps(b) {
		return []ratBox{r}
	}
	var pieces []ratBox
	cur := ratBox{
		lo: append([]*big.Rat(nil), r.lo...),
		hi: append([]*big.Rat(nil), r.hi...),
	}
	for i := range r.lo {
		if cur.lo[i].Cmp(b.lo[i]) < 0 {
			left := ratBox{
				lo: append([]*big.Rat(nil), cur.lo...),
				hi: append([]*big.Rat(nil), cur.hi...),
			}
			left.hi[i] = new(big.Rat).Set(b.lo[i])
			pieces = append(pieces, left)
			cur.lo[i] = new(big.Rat).Set(b.lo[i])
		}
		if cur.hi[i].Cmp(b.hi[i]) > 0 {
			right := ratBox{
				lo: append([]*big.Rat(nil), cur.lo...),
				hi: append([]*big.Rat(nil), cur.hi...),
			}
			right.lo[i] = new(big.Rat).Set(b.hi[i])
			pieces = append(pieces, right)
			cur.hi[i] = new(big.Rat).Set(b.hi[i])
		}
	}
	return pieces
}

func verifyGapFreeCover(boxes []ratBox) error {
	if len(boxes) == 0 {
		return fmt.Errorf("no interval boxes provided")
	}
	d := len(boxes[0].lo)
	if d == 0 {
		return fmt.Errorf("interval cover dimension must be > 0")
	}
	for i, b := range boxes {
		if len(b.lo) != d || len(b.hi) != d {
			return fmt.Errorf("interval box %d dimension mismatch (lo=%d hi=%d expected=%d)", i, len(b.lo), len(b.hi), d)
		}
	}
	// Compute bounding hull.
	hull := ratBox{lo: make([]*big.Rat, d), hi: make([]*big.Rat, d)}
	for j := 0; j < d; j++ {
		hull.lo[j] = new(big.Rat).Set(boxes[0].lo[j])
		hull.hi[j] = new(big.Rat).Set(boxes[0].hi[j])
	}
	for _, b := range boxes[1:] {
		for j := 0; j < d; j++ {
			if b.lo[j].Cmp(hull.lo[j]) < 0 {
				hull.lo[j] = new(big.Rat).Set(b.lo[j])
			}
			if b.hi[j].Cmp(hull.hi[j]) > 0 {
				hull.hi[j] = new(big.Rat).Set(b.hi[j])
			}
		}
	}
	// Subtract each box from the hull; no uncovered region may remain.
	remaining := []ratBox{hull}
	for _, b := range boxes {
		var next []ratBox
		for _, r := range remaining {
			next = append(next, subtractBox(r, b)...)
			if len(next) > 100_000 {
				return fmt.Errorf("interval cover check exceeded piece limit")
			}
		}
		remaining = next
		if len(remaining) == 0 {
			return nil
		}
	}
	return fmt.Errorf("interval boxes do not form a gap-free cover (%d uncovered region(s))", len(remaining))
}

// ============================================================================
// Deterministic Miller-Rabin, Pratt & Pocklington primality verifiers
// ============================================================================

// Sorenson-Webster (2015): first 12 primes are deterministic for n < 3,317,044,064,679,887,385,961,981.
var detMRBound = mustBigInt("3317044064679887385961981")
var detMRBases = []int64{2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37}

func mustBigInt(s string) *big.Int {
	v, ok := new(big.Int).SetString(s, 10)
	if !ok {
		panic("bad bigint constant: " + s)
	}
	return v
}

func isPrimeDetMR(n *big.Int) bool {
	if n == nil || n.Cmp(big.NewInt(2)) < 0 {
		return false
	}
	if n.Cmp(detMRBound) >= 0 {
		return false
	}
	for _, a := range detMRBases {
		ba := big.NewInt(a)
		if n.Cmp(ba) == 0 {
			return true
		}
		if new(big.Int).Rem(n, ba).Sign() == 0 {
			return false
		}
	}
	nMinus1 := new(big.Int).Sub(n, big.NewInt(1))
	d := new(big.Int).Set(nMinus1)
	s := 0
	for d.Bit(0) == 0 {
		d.Rsh(d, 1)
		s++
	}
	one := big.NewInt(1)
	for _, a := range detMRBases {
		x := new(big.Int).Exp(big.NewInt(a), d, n)
		if x.Cmp(one) == 0 || x.Cmp(nMinus1) == 0 {
			continue
		}
		witness := true
		for r := 1; r < s; r++ {
			x.Mul(x, x)
			x.Rem(x, n)
			if x.Cmp(nMinus1) == 0 {
				witness = false
				break
			}
		}
		if witness {
			return false
		}
	}
	return true
}

func verifyPratt(pc *PrattCert, depth int) error {
	if depth > 128 {
		return fmt.Errorf("Pratt certificate depth limit exceeded")
	}
	if pc == nil {
		return fmt.Errorf("nil Pratt certificate")
	}
	n, err := parseBigInt(pc.N)
	if err != nil {
		return fmt.Errorf("Pratt n: %w", err)
	}
	if n.Cmp(big.NewInt(2)) < 0 {
		return fmt.Errorf("Pratt n=%s < 2", n.String())
	}
	if n.Cmp(big.NewInt(2)) == 0 {
		return nil
	}
	if n.Bit(0) == 0 {
		return fmt.Errorf("Pratt n=%s is even", n.String())
	}
	g, err := parseBigInt(pc.G)
	if err != nil {
		return fmt.Errorf("Pratt g: %w", err)
	}
	one := big.NewInt(1)
	if g.Cmp(one) <= 0 || g.Cmp(n) >= 0 {
		return fmt.Errorf("Pratt witness g=%s out of range (1, %s)", g.String(), n.String())
	}
	nMinus1 := new(big.Int).Sub(n, one)
	if new(big.Int).Exp(g, nMinus1, n).Cmp(one) != 0 {
		return fmt.Errorf("Pratt Fermat check failed: %s^(%s) != 1 (mod %s)", g.String(), nMinus1.String(), n.String())
	}
	if len(pc.Factors) == 0 {
		return fmt.Errorf("Pratt cert for n=%s has no factors of n-1", n.String())
	}
	rem := new(big.Int).Set(nMinus1)
	seen := map[string]bool{}
	for _, f := range pc.Factors {
		p, err := parseBigInt(f.P)
		if err != nil {
			return fmt.Errorf("Pratt factor p: %w", err)
		}
		if p.Cmp(big.NewInt(2)) < 0 {
			return fmt.Errorf("Pratt factor %s < 2", p.String())
		}
		pk := p.String()
		if seen[pk] {
			return fmt.Errorf("Pratt duplicate factor %s", pk)
		}
		seen[pk] = true
		if new(big.Int).Rem(rem, p).Sign() != 0 {
			return fmt.Errorf("Pratt factor %s does not divide n-1=%s", pk, nMinus1.String())
		}
		// Verify p is kernel-proved prime.
		if f.Cert != nil {
			cn, err := parseBigInt(f.Cert.N)
			if err != nil || cn.Cmp(p) != 0 {
				return fmt.Errorf("Pratt sub-cert n mismatch for factor %s", pk)
			}
			if err := verifyPratt(f.Cert, depth+1); err != nil {
				return err
			}
		} else if !isPrimeDetMR(p) {
			return fmt.Errorf("Pratt factor %s lacks primality certificate and is not det-MR provable", pk)
		}
		// g^((n-1)/p) != 1 (mod n).
		exp := new(big.Int).Quo(nMinus1, p)
		if new(big.Int).Exp(g, exp, n).Cmp(one) == 0 {
			return fmt.Errorf("Pratt order check failed for n=%s, g=%s, factor p=%s", n.String(), g.String(), pk)
		}
		for new(big.Int).Rem(rem, p).Sign() == 0 {
			rem.Quo(rem, p)
		}
	}
	if rem.Cmp(one) != 0 {
		return fmt.Errorf("Pratt factors incomplete for n-1=%s (remaining cofactor %s)", nMinus1.String(), rem.String())
	}
	return nil
}

func verifyPocklington(pc *PocklingtonCert, depth int) error {
	if depth > 128 {
		return fmt.Errorf("Pocklington certificate depth limit exceeded")
	}
	if pc == nil {
		return fmt.Errorf("nil Pocklington certificate")
	}
	n, err := parseBigInt(pc.N)
	if err != nil {
		return fmt.Errorf("Pocklington n: %w", err)
	}
	if n.Cmp(big.NewInt(2)) < 0 {
		return fmt.Errorf("Pocklington n=%s < 2", n.String())
	}
	if n.Cmp(big.NewInt(2)) == 0 {
		return nil
	}
	if n.Bit(0) == 0 {
		return fmt.Errorf("Pocklington n=%s is even", n.String())
	}
	one := big.NewInt(1)
	nMinus1 := new(big.Int).Sub(n, one)
	F := big.NewInt(1)
	seen := map[string]bool{}
	for _, f := range pc.Factors {
		p, err := parseBigInt(f.P)
		if err != nil {
			return fmt.Errorf("Pocklington factor p: %w", err)
		}
		if p.Cmp(big.NewInt(2)) < 0 || f.Exp < 1 {
			return fmt.Errorf("invalid Pocklington factor %s^%d", p.String(), f.Exp)
		}
		if f.Exp > int64(nMinus1.BitLen()) {
			return fmt.Errorf("Pocklington factor %s^%d exceeds n-1=%s", p.String(), f.Exp, nMinus1.String())
		}
		pk := p.String()
		if seen[pk] {
			return fmt.Errorf("Pocklington duplicate factor %s", pk)
		}
		seen[pk] = true
		if f.Cert != nil {
			cn, err := parseBigInt(f.Cert.N)
			if err != nil || cn.Cmp(p) != 0 {
				return fmt.Errorf("Pocklington sub-cert n mismatch for factor %s", pk)
			}
			if err := verifyPratt(f.Cert, depth+1); err != nil {
				return err
			}
		} else if !isPrimeDetMR(p) {
			return fmt.Errorf("Pocklington factor %s lacks primality certificate", pk)
		}
		aStr := f.A
		if aStr == "" {
			aStr = pc.A
		}
		a, err := parseBigInt(aStr)
		if err != nil {
			return fmt.Errorf("Pocklington base a: %w", err)
		}
		if a.Cmp(one) <= 0 || a.Cmp(n) >= 0 {
			return fmt.Errorf("Pocklington base a=%s out of range (1, %s)", a.String(), n.String())
		}
		if new(big.Int).Exp(a, nMinus1, n).Cmp(one) != 0 {
			return fmt.Errorf("Pocklington Fermat check failed for a=%s, n=%s", a.String(), n.String())
		}
		exp := new(big.Int).Quo(nMinus1, p)
		t := new(big.Int).Exp(a, exp, n)
		t.Sub(t, one)
		if new(big.Int).GCD(nil, nil, t, n).Cmp(one) != 0 {
			return fmt.Errorf("Pocklington gcd check failed for factor p=%s, n=%s", pk, n.String())
		}
		pe := new(big.Int).Exp(p, big.NewInt(f.Exp), nil)
		F.Mul(F, pe)
	}
	if new(big.Int).Rem(nMinus1, F).Sign() != 0 {
		return fmt.Errorf("Pocklington F=%s does not divide n-1=%s", F.String(), nMinus1.String())
	}
	if new(big.Int).Mul(F, F).Cmp(n) <= 0 {
		return fmt.Errorf("Pocklington bound failed: F^2 <= n (F=%s, n=%s)", F.String(), n.String())
	}
	return nil
}

// ============================================================================
// Exact dimension expression parser for RuleBuckinghamPi
// ============================================================================

// parseDimVec parses either a DimExpr (e.g. "L*T^-2", "M*L^2/T^2", "1")
// or a comma-separated exponent tuple (e.g. "1,0,-2" or "[1, 0, -2]")
// into a sparse base-dimension exponent map over Q.
// It also returns whether the input used tuple notation and the tuple length.
func parseDimVec(s string) (map[string]*big.Rat, bool, int, error) {
	s = strings.TrimSpace(s)
	if s == "" {
		return nil, false, 0, fmt.Errorf("empty dimension string")
	}
	hasOpen := strings.HasPrefix(s, "[")
	hasClose := strings.HasSuffix(s, "]")
	if hasOpen != hasClose {
		return nil, false, 0, fmt.Errorf("unmatched bracket in dimension string %q", s)
	}
	if hasOpen || strings.Contains(s, ",") {
		trim := s
		if hasOpen {
			trim = strings.TrimSpace(s[1 : len(s)-1])
		}
		if strings.ContainsAny(trim, "[]") {
			return nil, false, 0, fmt.Errorf("unexpected bracket in dimension tuple %q", s)
		}
		if trim == "" {
			return nil, false, 0, fmt.Errorf("empty dimension tuple %q", s)
		}
		parts := strings.Split(trim, ",")
		out := map[string]*big.Rat{}
		for i, p := range parts {
			r, err := parseRat(p)
			if err != nil {
				return nil, false, 0, fmt.Errorf("dimension component %d: %w", i, err)
			}
			if r.Sign() != 0 {
				out[fmt.Sprintf("#%d", i)] = r
			}
		}
		return out, true, len(parts), nil
	}
	if strings.ContainsAny(s, "[]") {
		return nil, false, 0, fmt.Errorf("unexpected bracket in dimension expression %q", s)
	}
	e, err := parseKExpr(s)
	if err != nil {
		return nil, false, 0, fmt.Errorf("invalid dimension expression %q: %w", s, err)
	}
	out := map[string]*big.Rat{}
	if err := evalDimExpr(e, big.NewRat(1, 1), out); err != nil {
		return nil, false, 0, err
	}
	return out, false, 0, nil
}

func evalDimExpr(e *kExpr, scale *big.Rat, out map[string]*big.Rat) error {
	switch e.kind {
	case keNum:
		if e.num.Cmp(big.NewRat(1, 1)) != 0 {
			return fmt.Errorf("dimension base constant must be 1, got %s", e.num.RatString())
		}
		return nil
	case keVar:
		if cur, ok := out[e.name]; ok {
			sum := new(big.Rat).Add(cur, scale)
			if sum.Sign() == 0 {
				delete(out, e.name)
			} else {
				out[e.name] = sum
			}
		} else if scale.Sign() != 0 {
			out[e.name] = new(big.Rat).Set(scale)
		}
		return nil
	case keBin:
		switch e.op {
		case "*":
			if err := evalDimExpr(e.lhs, scale, out); err != nil {
				return err
			}
			return evalDimExpr(e.rhs, scale, out)
		case "/":
			if err := evalDimExpr(e.lhs, scale, out); err != nil {
				return err
			}
			return evalDimExpr(e.rhs, new(big.Rat).Neg(scale), out)
		case "^":
			exp, err := evalRatExpr(e.rhs, map[string]*big.Rat{})
			if err != nil {
				return fmt.Errorf("dimension exponent must be rational constant: %w", err)
			}
			return evalDimExpr(e.lhs, new(big.Rat).Mul(scale, exp), out)
		default:
			return fmt.Errorf("unsupported dimension operator %q", e.op)
		}
	default:
		return fmt.Errorf("unsupported dimension expression node")
	}
}
