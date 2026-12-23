package selfhost

import (
	"fmt"
	"strconv"
	"strings"
)

// ReferenceRun is an independent Go reference interpreter for the mini-noe core language that
// bootstrap/selfhost_compiler.noe compiles. It is the oracle for the Stage-2 output: it shares
// no code with the .noe compiler or with internal/codegen.
//
// Semantics match the Go the .noe compiler emits: 64-bit wrapping int arithmetic, truncating
// / and %, short-circuit && and ||, string + and comparisons, fmt.Println-style println.
func ReferenceRun(program string) (string, error) {
	toks, err := refLex(program)
	if err != nil {
		return "", err
	}
	p := &refParser{toks: toks}
	stmts, err := p.block(true)
	if err != nil {
		return "", err
	}
	var out strings.Builder
	in := &refInterp{out: &out, scopes: []map[string]any{{}}}
	if err := in.run(stmts); err != nil {
		return out.String(), err
	}
	return out.String(), nil
}

type refTok struct {
	kind string // num id str op eof
	text string
}

func refLex(s string) ([]refTok, error) {
	var toks []refTok
	i := 0
	for i < len(s) {
		c := s[i]
		switch {
		case c == ' ' || c == '\n' || c == '\t' || c == '\r':
			i++
		case c == '/' && i+1 < len(s) && s[i+1] == '/':
			for i < len(s) && s[i] != '\n' {
				i++
			}
		case c >= '0' && c <= '9':
			j := i
			for j < len(s) && s[j] >= '0' && s[j] <= '9' {
				j++
			}
			if j-i >= 18 {
				return nil, fmt.Errorf("number too long at %d", i)
			}
			toks = append(toks, refTok{"num", s[i:j]})
			i = j
		case c == '_' || (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z'):
			j := i
			for j < len(s) && (s[j] == '_' || (s[j] >= 'a' && s[j] <= 'z') || (s[j] >= 'A' && s[j] <= 'Z') || (s[j] >= '0' && s[j] <= '9')) {
				j++
			}
			toks = append(toks, refTok{"id", s[i:j]})
			i = j
		case c == '"':
			j := i + 1
			for j < len(s) && s[j] != '"' {
				if s[j] < 32 || s[j] > 126 || s[j] == '\\' {
					return nil, fmt.Errorf("bad string character at %d", j)
				}
				j++
			}
			if j >= len(s) {
				return nil, fmt.Errorf("unterminated string at %d", i+1)
			}
			toks = append(toks, refTok{"str", s[i+1 : j]})
			i = j + 1
		default:
			if i+1 < len(s) {
				switch s[i : i+2] {
				case "==", "!=", "<=", ">=", "&&", "||":
					toks = append(toks, refTok{"op", s[i : i+2]})
					i += 2
					continue
				}
			}
			if strings.ContainsRune("+-*/%<>=(){}!", rune(c)) {
				toks = append(toks, refTok{"op", string(c)})
				i++
				continue
			}
			return nil, fmt.Errorf("bad character %q at %d", c, i)
		}
	}
	return append(toks, refTok{kind: "eof"}), nil
}

type refExpr struct {
	op   string // num str bool var bin un
	val  any
	name string
	l, r *refExpr
}

type refStmt struct {
	kind      string // let assign print while if
	name      string
	e         *refExpr
	body, els []*refStmt
	hasElse   bool
}

type refParser struct {
	toks []refTok
	pos  int
}

func (p *refParser) cur() refTok { return p.toks[p.pos] }
func (p *refParser) isOp(s string) bool {
	return p.cur().kind == "op" && p.cur().text == s
}
func (p *refParser) isKw(s string) bool { return p.cur().kind == "id" && p.cur().text == s }
func (p *refParser) wantOp(s string) error {
	if !p.isOp(s) {
		return fmt.Errorf("expected %q, got %q", s, p.cur().text)
	}
	p.pos++
	return nil
}

func (p *refParser) block(top bool) ([]*refStmt, error) {
	var out []*refStmt
	for p.cur().kind != "eof" && !p.isOp("}") {
		s, err := p.stmt()
		if err != nil {
			return nil, err
		}
		out = append(out, s)
	}
	if top && p.cur().kind != "eof" {
		return nil, fmt.Errorf("trailing tokens")
	}
	return out, nil
}

func (p *refParser) braced() ([]*refStmt, error) {
	if err := p.wantOp("{"); err != nil {
		return nil, err
	}
	b, err := p.block(false)
	if err != nil {
		return nil, err
	}
	return b, p.wantOp("}")
}

func (p *refParser) stmt() (*refStmt, error) {
	t := p.cur()
	switch {
	case p.isKw("let"):
		p.pos++
		if p.cur().kind != "id" {
			return nil, fmt.Errorf("expected identifier")
		}
		name := p.cur().text
		p.pos++
		if err := p.wantOp("="); err != nil {
			return nil, err
		}
		e, err := p.expr(1)
		return &refStmt{kind: "let", name: name, e: e}, err
	case p.isKw("println"):
		p.pos++
		if err := p.wantOp("("); err != nil {
			return nil, err
		}
		e, err := p.expr(1)
		if err != nil {
			return nil, err
		}
		return &refStmt{kind: "print", e: e}, p.wantOp(")")
	case p.isKw("while"):
		p.pos++
		c, err := p.expr(1)
		if err != nil {
			return nil, err
		}
		b, err := p.braced()
		return &refStmt{kind: "while", e: c, body: b}, err
	case p.isKw("if"):
		p.pos++
		c, err := p.expr(1)
		if err != nil {
			return nil, err
		}
		b, err := p.braced()
		if err != nil {
			return nil, err
		}
		s := &refStmt{kind: "if", e: c, body: b}
		if p.isKw("else") {
			p.pos++
			s.hasElse = true
			if p.isKw("if") {
				n, err := p.stmt()
				if err != nil {
					return nil, err
				}
				s.els = []*refStmt{n}
			} else if s.els, err = p.braced(); err != nil {
				return nil, err
			}
		}
		return s, nil
	case t.kind == "id" && !refKeyword(t.text):
		p.pos++
		if err := p.wantOp("="); err != nil {
			return nil, err
		}
		e, err := p.expr(1)
		return &refStmt{kind: "assign", name: t.text, e: e}, err
	}
	return nil, fmt.Errorf("unexpected token %q", t.text)
}

func refKeyword(s string) bool {
	switch s {
	case "let", "while", "if", "else", "println", "true", "false":
		return true
	}
	return false
}

func refPrec(op string) int {
	switch op {
	case "||":
		return 1
	case "&&":
		return 2
	case "==", "!=":
		return 3
	case "<", "<=", ">", ">=":
		return 4
	case "+", "-":
		return 5
	case "*", "/", "%":
		return 6
	}
	return 0
}

func (p *refParser) expr(min int) (*refExpr, error) {
	l, err := p.unary()
	if err != nil {
		return nil, err
	}
	for {
		t := p.cur()
		pr := 0
		if t.kind == "op" {
			pr = refPrec(t.text)
		}
		if pr == 0 || pr < min {
			return l, nil
		}
		p.pos++
		r, err := p.expr(pr + 1)
		if err != nil {
			return nil, err
		}
		l = &refExpr{op: "bin", name: t.text, l: l, r: r}
	}
}

func (p *refParser) unary() (*refExpr, error) {
	if p.isOp("-") || p.isOp("!") {
		o := p.cur().text
		p.pos++
		x, err := p.unary()
		return &refExpr{op: "un", name: o, l: x}, err
	}
	t := p.cur()
	switch {
	case t.kind == "num":
		p.pos++
		n, err := strconv.ParseInt(t.text, 10, 64)
		return &refExpr{op: "num", val: n}, err
	case t.kind == "str":
		p.pos++
		return &refExpr{op: "str", val: t.text}, nil
	case p.isKw("true"), p.isKw("false"):
		p.pos++
		return &refExpr{op: "bool", val: t.text == "true"}, nil
	case t.kind == "id" && !refKeyword(t.text):
		p.pos++
		return &refExpr{op: "var", name: t.text}, nil
	case p.isOp("("):
		p.pos++
		e, err := p.expr(1)
		if err != nil {
			return nil, err
		}
		return e, p.wantOp(")")
	}
	return nil, fmt.Errorf("unexpected token %q in expression", t.text)
}

type refInterp struct {
	out    *strings.Builder
	scopes []map[string]any
	steps  int
}

const refMaxSteps = 50_000_000

func (in *refInterp) lookup(n string) (map[string]any, bool) {
	for i := len(in.scopes) - 1; i >= 0; i-- {
		if _, ok := in.scopes[i][n]; ok {
			return in.scopes[i], true
		}
	}
	return nil, false
}

func (in *refInterp) run(stmts []*refStmt) error {
	for _, s := range stmts {
		in.steps++
		if in.steps > refMaxSteps {
			return fmt.Errorf("step limit exceeded")
		}
		switch s.kind {
		case "let":
			if _, dup := in.scopes[len(in.scopes)-1][s.name]; dup {
				return fmt.Errorf("redeclared %q", s.name)
			}
			v, err := in.eval(s.e)
			if err != nil {
				return err
			}
			in.scopes[len(in.scopes)-1][s.name] = v
		case "assign":
			sc, ok := in.lookup(s.name)
			if !ok {
				return fmt.Errorf("undeclared %q", s.name)
			}
			v, err := in.eval(s.e)
			if err != nil {
				return err
			}
			if fmt.Sprintf("%T", v) != fmt.Sprintf("%T", sc[s.name]) {
				return fmt.Errorf("type mismatch assigning to %q", s.name)
			}
			sc[s.name] = v
		case "print":
			v, err := in.eval(s.e)
			if err != nil {
				return err
			}
			fmt.Fprintln(in.out, v)
		case "while", "if":
			for {
				c, err := in.eval(s.e)
				if err != nil {
					return err
				}
				b, ok := c.(bool)
				if !ok {
					return fmt.Errorf("condition is not bool")
				}
				branch := s.body
				if !b {
					if s.kind == "while" || !s.hasElse {
						break
					}
					branch = s.els
				}
				in.scopes = append(in.scopes, map[string]any{})
				err = in.run(branch)
				in.scopes = in.scopes[:len(in.scopes)-1]
				if err != nil {
					return err
				}
				if s.kind == "if" {
					break
				}
			}
		}
	}
	return nil
}

func (in *refInterp) eval(e *refExpr) (any, error) {
	switch e.op {
	case "num", "str", "bool":
		return e.val, nil
	case "var":
		sc, ok := in.lookup(e.name)
		if !ok {
			return nil, fmt.Errorf("undeclared %q", e.name)
		}
		return sc[e.name], nil
	case "un":
		x, err := in.eval(e.l)
		if err != nil {
			return nil, err
		}
		switch v := x.(type) {
		case int64:
			if e.name == "-" {
				return -v, nil
			}
		case bool:
			if e.name == "!" {
				return !v, nil
			}
		}
		return nil, fmt.Errorf("bad operand for unary %s", e.name)
	}
	l, err := in.eval(e.l)
	if err != nil {
		return nil, err
	}
	if e.name == "&&" || e.name == "||" {
		lb, ok := l.(bool)
		if !ok {
			return nil, fmt.Errorf("operand of %s is not bool", e.name)
		}
		if (e.name == "&&" && !lb) || (e.name == "||" && lb) {
			return lb, nil
		}
		r, err := in.eval(e.r)
		if err != nil {
			return nil, err
		}
		if _, ok := r.(bool); !ok {
			return nil, fmt.Errorf("operand of %s is not bool", e.name)
		}
		return r, nil
	}
	r, err := in.eval(e.r)
	if err != nil {
		return nil, err
	}
	switch a := l.(type) {
	case int64:
		b, ok := r.(int64)
		if !ok {
			break
		}
		switch e.name {
		case "+":
			return a + b, nil
		case "-":
			return a - b, nil
		case "*":
			return a * b, nil
		case "/", "%":
			if b == 0 {
				return nil, fmt.Errorf("division by zero")
			}
			if e.name == "/" {
				return a / b, nil
			}
			return a % b, nil
		case "==":
			return a == b, nil
		case "!=":
			return a != b, nil
		case "<":
			return a < b, nil
		case "<=":
			return a <= b, nil
		case ">":
			return a > b, nil
		case ">=":
			return a >= b, nil
		}
	case string:
		b, ok := r.(string)
		if !ok {
			break
		}
		switch e.name {
		case "+":
			return a + b, nil
		case "==":
			return a == b, nil
		case "!=":
			return a != b, nil
		case "<":
			return a < b, nil
		case "<=":
			return a <= b, nil
		case ">":
			return a > b, nil
		case ">=":
			return a >= b, nil
		}
	case bool:
		b, ok := r.(bool)
		if !ok {
			break
		}
		switch e.name {
		case "==":
			return a == b, nil
		case "!=":
			return a != b, nil
		}
	}
	return nil, fmt.Errorf("type error in operator %s", e.name)
}
