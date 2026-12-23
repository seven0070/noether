package repair

import (
	"fmt"
	"regexp"
	"sort"
	"strconv"
	"strings"
	"unicode"

	"noether/internal/ast"
	"noether/internal/parser"
)

// cand is one synthesized, not-yet-verified patch of the current source.
type cand struct {
	class    string // bug class
	strategy string
	line     int // 1-based first changed line
	oldLine  string
	newLine  string
	src      string
	score    int // higher = more plausible (class specific)
	dist     int // edit distance for identifier repairs
}

// ---------------------------------------------------------------------------
// Rational dimension vectors (base dimension -> exponent)
// ---------------------------------------------------------------------------

type rat struct{ n, d int64 }

func gcd(a, b int64) int64 {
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

func mkRat(n, d int64) rat {
	if d == 0 {
		d = 1
	}
	if d < 0 {
		n, d = -n, -d
	}
	g := gcd(n, d)
	if g > 1 {
		n, d = n/g, d/g
	}
	return rat{n, d}
}

func (a rat) add(b rat) rat { return mkRat(a.n*b.d+b.n*a.d, a.d*b.d) }
func (a rat) neg() rat      { return rat{-a.n, a.d} }
func (a rat) mul(b rat) rat { return mkRat(a.n*b.n, a.d*b.d) }

type dimVec map[string]rat

func (v dimVec) clean() dimVec {
	out := dimVec{}
	for k, e := range v {
		if e.n != 0 {
			out[k] = e
		}
	}
	return out
}
func (v dimVec) plus(o dimVec) dimVec {
	out := dimVec{}
	for k, e := range v {
		out[k] = e
	}
	for k, e := range o {
		if cur, ok := out[k]; ok {
			out[k] = cur.add(e)
		} else {
			out[k] = e
		}
	}
	return out.clean()
}
func (v dimVec) negate() dimVec {
	out := dimVec{}
	for k, e := range v {
		out[k] = e.neg()
	}
	return out
}
func (v dimVec) scale(r rat) dimVec {
	out := dimVec{}
	for k, e := range v {
		out[k] = e.mul(r)
	}
	return out.clean()
}
func (v dimVec) equal(o dimVec) bool {
	a, b := v.clean(), o.clean()
	if len(a) != len(b) {
		return false
	}
	for k, e := range a {
		if f, ok := b[k]; !ok || f != e {
			return false
		}
	}
	return true
}

// parseDimDiff converts a diagnostic dim_diff ("L": "+1", "T": "-1/2") into a vector.
func parseDimDiff(m map[string]string) dimVec {
	out := dimVec{}
	for k, s := range m {
		s = strings.TrimSpace(s)
		neg := strings.HasPrefix(s, "-")
		s = strings.TrimLeft(s, "+-")
		num, den := s, "1"
		if i := strings.Index(s, "/"); i >= 0 {
			num, den = s[:i], s[i+1:]
		}
		n, err1 := strconv.ParseInt(num, 10, 64)
		d, err2 := strconv.ParseInt(den, 10, 64)
		if err1 != nil || err2 != nil || d == 0 {
			return nil
		}
		if neg {
			n = -n
		}
		out[k] = mkRat(n, d)
	}
	return out.clean()
}

func ratFromSigned(s *ast.SignedRat) rat {
	if s == nil {
		return rat{1, 1}
	}
	n, err1 := strconv.ParseInt(s.Num, 10, 64)
	d := int64(1)
	if s.Den != "" {
		d2, err := strconv.ParseInt(s.Den, 10, 64)
		if err == nil && d2 != 0 {
			d = d2
		}
	}
	if err1 != nil {
		n = 1
	}
	if s.Neg {
		n = -n
	}
	return mkRat(n, d)
}

var unitDims = map[string]dimVec{
	"kg": {"M": {1, 1}}, "g": {"M": {1, 1}},
	"m": {"L": {1, 1}}, "km": {"L": {1, 1}}, "cm": {"L": {1, 1}}, "mm": {"L": {1, 1}},
	"s": {"T": {1, 1}}, "ms": {"T": {1, 1}}, "min": {"T": {1, 1}}, "h": {"T": {1, 1}},
	"Hz": {"T": {-1, 1}},
	"N":  {"M": {1, 1}, "L": {1, 1}, "T": {-2, 1}},
	"J":  {"M": {1, 1}, "L": {2, 1}, "T": {-2, 1}},
	"W":  {"M": {1, 1}, "L": {2, 1}, "T": {-3, 1}},
	"Pa": {"M": {1, 1}, "L": {-1, 1}, "T": {-2, 1}},
	"A":  {"I": {1, 1}},
}

// ---------------------------------------------------------------------------
// Scope: declarations visible at a source line
// ---------------------------------------------------------------------------

type decl struct {
	Name   string
	Kind   string // let, const, fn, param, ctor, sym, for
	Line   int
	Dim    dimVec
	HasDim bool
	lo, hi int // scope lines for locals; 0 = file scope
	global bool
}

type fileCtx struct {
	file     *ast.File
	dimDecls map[string]ast.DimExpr
	decls    []decl
}

func (c *fileCtx) dimOfDimExpr(d ast.DimExpr, seen map[string]bool) (dimVec, bool) {
	switch x := d.(type) {
	case *ast.DimAtom:
		e := ratFromSigned(x.Exp)
		if x.Name == "1" {
			return dimVec{}, true
		}
		if def, ok := c.dimDecls[x.Name]; ok && !seen[x.Name] {
			seen[x.Name] = true
			v, ok := c.dimOfDimExpr(def, seen)
			delete(seen, x.Name)
			if !ok {
				return nil, false
			}
			return v.scale(e), true
		}
		return dimVec{x.Name: e}.clean(), true
	case *ast.DimBinary:
		l, ok1 := c.dimOfDimExpr(x.Left, seen)
		r, ok2 := c.dimOfDimExpr(x.Right, seen)
		if !ok1 || !ok2 {
			return nil, false
		}
		if x.Op == "/" {
			return l.plus(r.negate()), true
		}
		return l.plus(r), true
	}
	return nil, false
}

func (c *fileCtx) dimOfUnit(u ast.UnitExpr) (dimVec, bool) {
	switch x := u.(type) {
	case *ast.UnitAtom:
		if x.IsNum || x.Name == "1" {
			return dimVec{}, true
		}
		base, ok := unitDims[x.Name]
		if !ok {
			return nil, false
		}
		return base.scale(ratFromSigned(x.Exp)), true
	case *ast.UnitBinary:
		l, ok1 := c.dimOfUnit(x.Left)
		r, ok2 := c.dimOfUnit(x.Right)
		if !ok1 || !ok2 {
			return nil, false
		}
		if x.Op == "/" {
			return l.plus(r.negate()), true
		}
		return l.plus(r), true
	}
	return nil, false
}

func (c *fileCtx) dimOfType(t ast.TypeExpr) (dimVec, bool) {
	nt, ok := t.(*ast.NamedType)
	if !ok || nt == nil || nt.Name != "Qty" || len(nt.Args) != 1 {
		return nil, false
	}
	switch a := nt.Args[0].(type) {
	case ast.DimExpr:
		return c.dimOfDimExpr(a, map[string]bool{})
	case *ast.NamedType:
		if len(a.Args) == 0 {
			return c.dimOfDimExpr(&ast.DimAtom{Name: a.Name}, map[string]bool{})
		}
	}
	return nil, false
}

func (c *fileCtx) dimOfValue(t ast.TypeExpr, v ast.Expr) (dimVec, bool) {
	if t != nil {
		if d, ok := c.dimOfType(t); ok {
			return d, true
		}
	}
	if q, ok := v.(*ast.QtyLit); ok {
		return c.dimOfUnit(q.Unit)
	}
	return nil, false
}

func buildCtx(file, src string) *fileCtx {
	f, bag := parser.Parse(file, src)
	if f == nil || (bag != nil && bag.HasErrors()) {
		return &fileCtx{}
	}
	c := &fileCtx{file: f, dimDecls: map[string]ast.DimExpr{}}
	for _, it := range f.Items {
		if d, ok := it.(*ast.DimDecl); ok {
			c.dimDecls[d.Name] = d.Dim
		}
	}
	nLines := strings.Count(src, "\n") + 1
	for idx, it := range f.Items {
		sp := it.GetSpan()
		hi := nLines
		if idx+1 < len(f.Items) {
			hi = f.Items[idx+1].GetSpan().Line - 1
		}
		switch x := it.(type) {
		case *ast.LetDecl:
			d, has := c.dimOfValue(x.Type, x.Value)
			c.decls = append(c.decls, decl{Name: x.Name, Kind: "let", Line: sp.Line, Dim: d, HasDim: has})
		case *ast.ConstDecl:
			d, has := c.dimOfValue(x.Type, x.Value)
			c.decls = append(c.decls, decl{Name: x.Name, Kind: "const", Line: sp.Line, Dim: d, HasDim: has})
		case *ast.SymDecl:
			for _, n := range x.Names {
				d, has := c.dimOfValue(x.Type, nil)
				c.decls = append(c.decls, decl{Name: n, Kind: "sym", Line: sp.Line, Dim: d, HasDim: has})
			}
		case *ast.TypeDecl:
			for _, v := range x.Variants {
				c.decls = append(c.decls, decl{Name: v.Name, Kind: "ctor", global: true})
			}
		case *ast.FnDecl:
			c.decls = append(c.decls, decl{Name: x.Name, Kind: "fn", Line: sp.Line, global: true})
			for _, p := range x.Params {
				d, has := c.dimOfType(p.Type)
				c.decls = append(c.decls, decl{Name: p.Name, Kind: "param", Line: sp.Line, Dim: d, HasDim: has, lo: sp.Line, hi: hi})
			}
			c.collectBlock(x.Body, sp.Line, hi)
		}
	}
	return c
}

func (c *fileCtx) collectBlock(b *ast.Block, lo, hi int) {
	if b == nil {
		return
	}
	for _, st := range b.Stmts {
		switch s := st.(type) {
		case *ast.LetDecl:
			d, has := c.dimOfValue(s.Type, s.Value)
			c.decls = append(c.decls, decl{Name: s.Name, Kind: "let", Line: s.Span.Line, Dim: d, HasDim: has, lo: lo, hi: hi})
		case *ast.ConstDecl:
			d, has := c.dimOfValue(s.Type, s.Value)
			c.decls = append(c.decls, decl{Name: s.Name, Kind: "const", Line: s.Span.Line, Dim: d, HasDim: has, lo: lo, hi: hi})
		case *ast.WhileStmt:
			c.collectBlock(s.Body, lo, hi)
		case *ast.ForStmt:
			c.decls = append(c.decls, decl{Name: s.Var, Kind: "for", Line: s.Span.Line, lo: lo, hi: hi})
			c.collectBlock(s.Body, lo, hi)
		}
	}
}

// visible returns the declarations in scope at the given line, nearest first.
func (c *fileCtx) visible(line int) []decl {
	var out []decl
	for _, d := range c.decls {
		ok := false
		switch {
		case d.global:
			ok = true
		case d.lo == 0:
			ok = d.Line < line
		default:
			ok = d.lo <= line && line <= d.hi && (d.Kind == "param" || d.Line < line)
		}
		if ok {
			out = append(out, d)
		}
	}
	sort.SliceStable(out, func(i, j int) bool { return out[i].Line > out[j].Line })
	return out
}

// ---------------------------------------------------------------------------
// Text helpers
// ---------------------------------------------------------------------------

func isIdentRune(r rune) bool { return r == '_' || unicode.IsLetter(r) || unicode.IsDigit(r) }

// wordsOf returns the set of identifier-like words in s.
func wordsOf(s string) map[string]bool {
	out := map[string]bool{}
	var cur []rune
	flush := func() {
		if len(cur) > 0 {
			out[string(cur)] = true
			cur = cur[:0]
		}
	}
	for _, r := range s {
		if isIdentRune(r) {
			cur = append(cur, r)
		} else {
			flush()
		}
	}
	flush()
	return out
}

func leadTrail(s string) (lead, core, trail string) {
	core = strings.TrimSpace(s)
	if core == "" {
		return s, "", ""
	}
	i := strings.Index(s, core)
	return s[:i], core, s[i+len(core):]
}

// hasTopLevelAdditive reports whether s has a depth-0 binary + or - (or starts with a sign).
func hasTopLevelAdditive(s string) bool {
	t := strings.TrimSpace(s)
	if strings.HasPrefix(t, "-") || strings.HasPrefix(t, "+") {
		return true
	}
	rs := []rune(t)
	depth := 0
	for i, r := range rs {
		switch r {
		case '(', '[', '{':
			depth++
		case ')', ']', '}':
			depth--
		case '+', '-':
			if depth == 0 && i > 0 && isBinaryPos(rs, i) {
				return true
			}
		}
	}
	// control-flow or comparison inside would also need parens
	return strings.Contains(t, "if ") || strings.ContainsAny(t, "<>=!")
}

func isBinaryPos(rs []rune, i int) bool {
	j := i - 1
	for j >= 0 && (rs[j] == ' ' || rs[j] == '\t') {
		j--
	}
	if j < 0 {
		return false
	}
	if strings.ContainsRune("+-*/^(,<>=!&|:[", rs[j]) {
		return false
	}
	// exponent sign in a numeric literal: 1e-3, 6.674e-11
	if (rs[j] == 'e' || rs[j] == 'E') && j > 0 && (unicode.IsDigit(rs[j-1]) || rs[j-1] == '.') && i == j+1 {
		return false
	}
	return true
}

func paren(s string) string {
	if hasTopLevelAdditive(s) {
		return "(" + s + ")"
	}
	return s
}

// splitTopLevel locates the depth-0 binary operator of a binary expression text.
func splitTopLevel(sub, op string) (idx int, opText string, ok bool) {
	rs := []rune(sub)
	depth := 0
	inStr := false
	var adds []int
	var cmp []int
	cmpOps := []string{"<=", ">=", "==", "!=", "<", ">"}
	for i := 0; i < len(rs); i++ {
		r := rs[i]
		if inStr {
			if r == '"' {
				inStr = false
			}
			continue
		}
		switch r {
		case '"':
			inStr = true
			continue
		case '(', '[', '{':
			depth++
			continue
		case ')', ']', '}':
			depth--
			continue
		}
		if depth != 0 {
			continue
		}
		if (r == '&' || r == '|') && i+1 < len(rs) && rs[i+1] == r {
			return 0, "", false // logical connective: not a single binary node we can reason about
		}
		if r == '+' || r == '-' {
			if isBinaryPos(rs, i) && !(r == '-' && i+1 < len(rs) && rs[i+1] == '>') {
				adds = append(adds, i)
			}
			continue
		}
		for _, o := range cmpOps {
			if strings.HasPrefix(string(rs[i:]), o) {
				if (o == "<" || o == ">") && i+1 < len(rs) && rs[i+1] == '=' {
					continue
				}
				cmp = append(cmp, i)
				i += len([]rune(o)) - 1
				break
			}
		}
	}
	switch {
	case op == "+" || op == "-":
		if len(adds) == 0 {
			return 0, "", false
		}
		last := adds[len(adds)-1]
		if string(rs[last]) != op {
			return 0, "", false
		}
		return last, op, true
	case op == "" || strings.ContainsAny(op, "<>=!"):
		if len(cmp) != 1 {
			return 0, "", false
		}
		for _, o := range cmpOps {
			if strings.HasPrefix(string(rs[cmp[0]:]), o) && (op == "" || op == o) {
				if (o == "<" || o == ">") && cmp[0]+1 < len(rs) && rs[cmp[0]+1] == '=' {
					continue
				}
				return cmp[0], o, true
			}
		}
	}
	return 0, "", false
}

// ---------------------------------------------------------------------------
// Class 1: dimensional mismatch (E_DIM_MISMATCH) with factor inference
// ---------------------------------------------------------------------------

var applyOpRe = regexp.MustCompile(`cannot apply "([^"]+)"`)

type factor struct {
	text  string
	names []string
	pair  bool
}

func factorsFor(vars []decl, target dimVec) []factor {
	var out []factor
	for _, v := range vars {
		if v.Dim.equal(target) {
			out = append(out, factor{text: v.Name, names: []string{v.Name}})
		}
	}
	pairs := 0
	for i := 0; i < len(vars) && pairs < 8; i++ {
		for j := i; j < len(vars) && pairs < 8; j++ {
			if vars[i].Dim.plus(vars[j].Dim).equal(target) {
				out = append(out, factor{text: vars[i].Name + " * " + vars[j].Name, names: []string{vars[i].Name, vars[j].Name}, pair: true})
				pairs++
			}
		}
	}
	return out
}

func genDim(lines []string, d Diag, ctx *fileCtx) []cand {
	if ctx.file == nil || d.Line < 1 || d.Line > len(lines) || d.EndCol <= d.Col {
		return nil
	}
	rs := []rune(strings.TrimSuffix(lines[d.Line-1], "\r"))
	lo, hi := d.Col-1, d.EndCol-1
	if lo < 0 || hi > len(rs) || lo >= hi {
		return nil
	}
	sub := rs[lo:hi]
	op := ""
	if m := applyOpRe.FindStringSubmatch(d.Message); m != nil {
		op = m[1]
	}
	idx, opText, ok := splitTopLevel(string(sub), op)
	if !ok {
		return nil
	}
	diff := parseDimDiff(d.DimDiff) // expected(left) - actual(right)
	if len(diff) == 0 {
		return nil
	}
	leftLead, leftCore, leftTrail := leadTrail(string(sub[:idx]))
	rightLead, rightCore, rightTrail := leadTrail(string(sub[idx+len([]rune(opText)):]))
	if leftCore == "" || rightCore == "" {
		return nil
	}
	var vars []decl
	for _, v := range ctx.visible(d.Line) {
		if v.HasDim && len(v.Dim.clean()) > 0 {
			vars = append(vars, v)
		}
	}
	leftWords, rightWords := wordsOf(leftCore), wordsOf(rightCore)

	score := func(f factor, other, modified map[string]bool) int {
		s := 0
		if f.pair {
			s--
		}
		for _, n := range f.names {
			if other[n] {
				s += 2
			}
			if modified[n] {
				s -= 2
			}
		}
		return s
	}
	var out []cand
	seen := map[string]bool{}
	emit := func(strategy, newLeft, newRight string, sc int) {
		newSub := leftLead + newLeft + leftTrail + opText + rightLead + newRight + rightTrail
		line := string(rs[:lo]) + newSub + string(rs[hi:])
		if line == string(rs) || seen[line] {
			return
		}
		seen[line] = true
		out = append(out, cand{class: "dim-mismatch", strategy: strategy, line: d.Line, oldLine: string(rs), newLine: line, score: sc})
	}
	for _, f := range factorsFor(vars, diff) {
		emit(fmt.Sprintf("dim-balance(multiply right operand by %s [dim %s])", f.text, fmtDim(diff)), leftCore, f.text+" * "+paren(rightCore), score(f, leftWords, rightWords))
	}
	for _, f := range factorsFor(vars, diff.negate()) {
		emit(fmt.Sprintf("dim-balance(divide right operand by %s)", f.text), leftCore, paren(rightCore)+" / "+paren(f.text), score(f, leftWords, rightWords)-1)
		emit(fmt.Sprintf("dim-balance(multiply left operand by %s)", f.text), f.text+" * "+paren(leftCore), rightCore, score(f, rightWords, leftWords)-1)
	}
	for _, f := range factorsFor(vars, diff) {
		emit(fmt.Sprintf("dim-balance(divide left operand by %s)", f.text), paren(leftCore)+" / "+paren(f.text), rightCore, score(f, rightWords, leftWords)-1)
	}
	if len(out) > 24 {
		out = out[:24]
	}
	return out
}

func fmtDim(v dimVec) string {
	var ks []string
	for k := range v {
		ks = append(ks, k)
	}
	sort.Strings(ks)
	var parts []string
	for _, k := range ks {
		e := v[k]
		if e.d == 1 {
			parts = append(parts, fmt.Sprintf("%s^%d", k, e.n))
		} else {
			parts = append(parts, fmt.Sprintf("%s^%d/%d", k, e.n, e.d))
		}
	}
	return strings.Join(parts, "*")
}

// ---------------------------------------------------------------------------
// Class 2: undefined / misspelled identifier (Levenshtein <= 2 against in-scope declarations)
// ---------------------------------------------------------------------------

var undefinedRe = regexp.MustCompile(`(?:undefined|unknown) (?:identifier|variable|function) "([^"]+)"`)

var builtinNames = []string{"println", "print", "sqrt", "abs", "sin", "cos", "tan", "exp", "ln", "log", "min", "max", "len", "floor", "ceil", "int", "pow", "sum", "range"}

// levenshtein is the rune-wise edit distance.
func levenshtein(a, b string) int {
	ra, rb := []rune(a), []rune(b)
	if len(ra) == 0 {
		return len(rb)
	}
	if len(rb) == 0 {
		return len(ra)
	}
	prev := make([]int, len(rb)+1)
	cur := make([]int, len(rb)+1)
	for j := range prev {
		prev[j] = j
	}
	for i := 1; i <= len(ra); i++ {
		cur[0] = i
		for j := 1; j <= len(rb); j++ {
			cost := 1
			if ra[i-1] == rb[j-1] {
				cost = 0
			}
			cur[j] = min(prev[j]+1, cur[j-1]+1, prev[j-1]+cost)
		}
		prev, cur = cur, prev
	}
	return prev[len(rb)]
}

// maxEditDistance: very short names match too many things, so be stricter there.
func maxEditDistance(name string) int {
	if len([]rune(name)) <= 4 {
		return 1
	}
	return 2
}

func genIdent(lines []string, d Diag, ctx *fileCtx) []cand {
	m := undefinedRe.FindStringSubmatch(d.Message)
	if m == nil || strings.Contains(d.Message, "record shorthand") || d.Line < 1 || d.Line > len(lines) {
		return nil
	}
	name := m[1]
	rs := []rune(strings.TrimSuffix(lines[d.Line-1], "\r"))
	at := -1
	nr := []rune(name)
	if p := d.Col - 1; p >= 0 && p+len(nr) <= len(rs) && string(rs[p:p+len(nr)]) == name {
		at = p
	} else { // fall back to the unique whole-word occurrence on the line
		cnt := 0
		for i := 0; i+len(nr) <= len(rs); i++ {
			if string(rs[i:i+len(nr)]) == name && (i == 0 || !isIdentRune(rs[i-1])) && (i+len(nr) == len(rs) || !isIdentRune(rs[i+len(nr)])) {
				at = i
				cnt++
			}
		}
		if cnt != 1 {
			return nil
		}
	}
	pool := map[string]bool{}
	var names []string
	if ctx.file != nil {
		for _, v := range ctx.visible(d.Line) {
			if !pool[v.Name] {
				pool[v.Name] = true
				names = append(names, v.Name)
			}
		}
	}
	for _, b := range builtinNames {
		if !pool[b] {
			pool[b] = true
			names = append(names, b)
		}
	}
	var out []cand
	for _, n := range names {
		if n == name {
			continue
		}
		dist := levenshtein(name, n)
		if dist < 1 || dist > maxEditDistance(name) {
			continue
		}
		line := string(rs[:at]) + n + string(rs[at+len(nr):])
		out = append(out, cand{class: "undefined-identifier", strategy: fmt.Sprintf("rename identifier %q -> %q (Levenshtein %d)", name, n, dist),
			line: d.Line, oldLine: string(rs), newLine: line, dist: dist})
	}
	sort.SliceStable(out, func(i, j int) bool { return out[i].dist < out[j].dist })
	return out
}

// ---------------------------------------------------------------------------
// Class 3: syntax — missing closing delimiter, doubled operator
// ---------------------------------------------------------------------------

var (
	expectedDelimRe = regexp.MustCompile(`expected '([\)\]\}])'`)
	unexpectedTokRe = regexp.MustCompile(`unexpected token "([^"]+)" in expression`)
)

// commentStart returns the rune index of a // comment outside strings, or -1.
func commentStart(rs []rune) int {
	inStr := false
	for i := 0; i < len(rs); i++ {
		if inStr {
			if rs[i] == '\\' {
				i++
			} else if rs[i] == '"' {
				inStr = false
			}
			continue
		}
		if rs[i] == '"' {
			inStr = true
		} else if rs[i] == '/' && i+1 < len(rs) && rs[i+1] == '/' {
			return i
		}
	}
	return -1
}

func insertBeforeComment(line, s string) string {
	rs := []rune(strings.TrimSuffix(line, "\r"))
	cs := commentStart(rs)
	if cs < 0 {
		return strings.TrimRight(string(rs), " \t") + s
	}
	return strings.TrimRight(string(rs[:cs]), " \t") + s + " " + string(rs[cs:])
}

func lastCodeLine(lines []string, before int) int {
	for j := before; j >= 0; j-- {
		if j >= len(lines) {
			continue
		}
		t := strings.TrimSpace(lines[j])
		if t == "" || strings.HasPrefix(t, "//") {
			continue
		}
		return j
	}
	return -1
}

func genParse(lines []string, d Diag) []cand {
	var out []cand
	if m := expectedDelimRe.FindStringSubmatch(d.Message); m != nil {
		delim := m[1]
		gotEOF := strings.Contains(d.Message, "got EOF")
		if delim == "}" {
			if !gotEOF {
				return nil // where a block closes is a semantic choice: never guess
			}
			j := lastCodeLine(lines, len(lines)-1)
			if j < 0 {
				return nil
			}
			nl := make([]string, 0, len(lines)+1)
			nl = append(nl, lines[:j+1]...)
			nl = append(nl, "}")
			nl = append(nl, lines[j+1:]...)
			out = append(out, cand{class: "missing-delimiter", strategy: "insert missing '}' at end of file", line: j + 2, oldLine: "", newLine: "}", src: strings.Join(nl, "\n")})
			return out
		}
		tl := d.Line - 1
		var tokLine string
		if tl >= 0 && tl < len(lines) {
			tokLine = lines[tl]
		}
		rs := []rune(strings.TrimSuffix(tokLine, "\r"))
		firstNon := -1
		for i, r := range rs {
			if r != ' ' && r != '\t' {
				firstNon = i
				break
			}
		}
		// A: token is on the same line as other code -> close right before it.
		if firstNon >= 0 && d.Col-1 > firstNon && d.Col-1 <= len(rs) {
			before := strings.TrimRight(string(rs[:d.Col-1]), " \t")
			nlv := before + delim + " " + string(rs[d.Col-1:])
			out = append(out, cand{class: "missing-delimiter", strategy: fmt.Sprintf("insert missing '%s' before token on line %d", delim, d.Line), line: d.Line, oldLine: tokLine, newLine: nlv, src: replaceLine(lines, tl, nlv)})
		}
		// B: token starts its line (or EOF) -> the delimiter belongs at the end of the previous code line.
		if firstNon < 0 || firstNon == d.Col-1 {
			if j := lastCodeLine(lines, min(tl-1, len(lines)-1)); j >= 0 {
				nlv := insertBeforeComment(lines[j], delim)
				out = append(out, cand{class: "missing-delimiter", strategy: fmt.Sprintf("insert missing '%s' at end of line %d", delim, j+1), line: j + 1, oldLine: lines[j], newLine: nlv, src: replaceLine(lines, j, nlv)})
			}
		}
		return out
	}
	if m := unexpectedTokRe.FindStringSubmatch(d.Message); m != nil {
		tok := m[1]
		if len(tok) != 1 || !strings.Contains("+*/^,", tok) || d.Line < 1 || d.Line > len(lines) {
			return nil
		}
		rs := []rune(strings.TrimSuffix(lines[d.Line-1], "\r"))
		p := d.Col - 1
		if p <= 0 || p >= len(rs) || string(rs[p]) != tok {
			return nil
		}
		q := p - 1
		for q >= 0 && (rs[q] == ' ' || rs[q] == '\t') {
			q--
		}
		// Only an exact doubled operator ("+ +", "**") is unambiguous; mixed ones like "+*" are not.
		if q < 0 || string(rs[q]) != tok {
			return nil
		}
		nlv := strings.TrimRight(string(rs[:p]), " \t") + string(rs[p+1:])
		out = append(out, cand{class: "doubled-operator", strategy: fmt.Sprintf("remove duplicated operator %q", tok), line: d.Line, oldLine: string(rs), newLine: nlv, src: replaceLine(lines, d.Line-1, nlv)})
	}
	return out
}

func replaceLine(lines []string, i int, nl string) string {
	cp := append([]string(nil), lines...)
	if i >= 0 && i < len(cp) {
		cp[i] = nl
	}
	return strings.Join(cp, "\n")
}

// ---------------------------------------------------------------------------
// Class 4: lossless numeric widening of a declared type (Int -> Rat)
// ---------------------------------------------------------------------------

var narrowDeclRe = regexp.MustCompile(`\b(let|const)(\s+mut)?(\s+\w+\s*:\s*)Int\b`)

func genNarrow(lines []string, d Diag) []cand {
	if d.Expected != "Int" || d.Actual != "Rat" || d.Line < 1 || d.Line > len(lines) {
		return nil
	}
	old := lines[d.Line-1]
	loc := narrowDeclRe.FindStringIndex(old)
	if loc == nil {
		return nil
	}
	nlv := old[:loc[0]] + narrowDeclRe.ReplaceAllString(old[loc[0]:loc[1]], "$1$2$3") + "Rat" + old[loc[1]:]
	return []cand{{class: "type-widen", strategy: "widen declared type Int -> Rat (lossless numeric widening of the annotation)", line: d.Line, oldLine: old, newLine: nlv, src: replaceLine(lines, d.Line-1, nlv)}}
}

// ---------------------------------------------------------------------------
// Dispatcher
// ---------------------------------------------------------------------------

// genCandidates synthesizes patches for one diagnostic. When no class applies it
// returns the reason the diagnostic is refused.
func genCandidates(lines []string, d Diag, ctx *fileCtx) ([]cand, string) {
	var cs []cand
	switch {
	case d.Code == "E_DIM_MISMATCH":
		cs = genDim(lines, d, ctx)
	case d.Code == "E_UNDEFINED" && undefinedRe.MatchString(d.Message):
		cs = genIdent(lines, d, ctx)
	case strings.HasPrefix(d.Code, "E_PARSE"):
		cs = genParse(lines, d)
	case d.Code == "E_TYPE_MISMATCH" && d.Expected == "Rat" && d.Actual == "Float":
		cs = genFloatToRat(lines, d)
	case d.Code == "E_TYPE_MISMATCH":
		cs = genNarrow(lines, d)
	case d.Code == "E_PROMO_UNCERTIFIED":
		cs = genPromoInterval(lines, d)
	case d.Code == "E_CFL_VIOLATION":
		cs = genCFL(lines, d)
	case d.Code == "E_VC_REFUTED" && strings.Contains(d.Message, "division by zero"):
		return nil, "division by zero has no semantics-preserving automatic repair (the divisor is a program decision)"
	default:
		return nil, "no repair class handles " + d.Code
	}
	if len(cs) == 0 {
		return nil, fmt.Sprintf("no unambiguous %s repair candidate", d.Code)
	}
	for i := range cs {
		if cs[i].src == "" {
			cs[i].src = replaceLine(lines, cs[i].line-1, cs[i].newLine)
		}
	}
	return cs, ""
}
