package parser

import (
	"math/rand"
	"os"
	"path/filepath"
	"strings"
	"testing"
	"time"

	"noether/internal/ast"
	"noether/internal/diag"
)

func mustParseFile(t *testing.T, src string) *ast.File {
	t.Helper()
	f, bag := Parse("test.noe", src)
	if bag.HasErrors() {
		t.Fatalf("unexpected parse errors:\n%s\nsource:\n%s", bag.Render(map[string]string{"test.noe": src}), src)
	}
	return f
}

func mustParseExpr(t *testing.T, src string) ast.Expr {
	t.Helper()
	e, bag := ParseExpr("test.noe", src)
	if bag.HasErrors() {
		t.Fatalf("unexpected parse errors:\n%s\nsource:\n%s", bag.Render(map[string]string{"test.noe": src}), src)
	}
	return e
}

func TestPrattPrecedence(t *testing.T) {
	cases := []struct {
		src  string
		want string
	}{
		{"-x^2", "(-(x ^ 2))"},
		{"2^3^2", "(2 ^ (3 ^ 2))"},
		{"2^-3", "(2 ^ (-3))"},
		{"a + b * c", "(a + (b * c))"},
		{"a => b => c", "(a => (b => c))"},
		{"a && b || c", "((a && b) || c)"},
		{"1.0 [m] + 2.0 [m] to [cm]", "((1.0 [m] + 2.0 [m]) to [cm])"},
		{"f::[Int, L*T^-1](x, y).bar[0]", "f::[Int, (L*T^-1)](x, y).bar[0]"},
		{"prove x^2 >= 0 by poly", "prove ((x ^ 2) >= 0) by poly"},
		{"check x > 0 for x in 1..10", "check (x > 0) for x in (1 .. 10)"},
		{"forall x in 0..10 => x >= 0", "forall x in (0 .. 10) => (x >= 0)"},
		{"exists x in S : x == 0", "exists x in S : (x == 0)"},
		{"|| 42", "|| 42"},
		{"|x, y: Int| -> Int { x + y }", "|x, y: Int| -> Int {\n  (x + y)\n}"},
		{"0.1 + 0.2 == 0.3", "((0.1 + 0.2) == 0.3)"},
		{"3.14f + 1.0f", "(3.14f + 1.0f)"},
	}

	for _, tc := range cases {
		e := mustParseExpr(t, tc.src)
		got := ast.PrintNode(e)
		if got != tc.want {
			t.Errorf("ParseExpr(%q)\n got: %s\nwant: %s", tc.src, got, tc.want)
		}
	}
}

func TestSameLineUnitVsNextLineList(t *testing.T) {
	src := `
let a = 3.14 [m/s^2]
let b = 42
[1, 2, 3]
`
	f := mustParseFile(t, src)
	if len(f.Items) != 3 {
		t.Fatalf("expected 3 items, got %d: %s", len(f.Items), ast.Print(*f))
	}
	la, ok := f.Items[0].(*ast.LetDecl)
	if !ok {
		t.Fatalf("item 0: expected LetDecl, got %T", f.Items[0])
	}
	if _, ok := la.Value.(*ast.QtyLit); !ok {
		t.Fatalf("a.Value: expected QtyLit, got %T", la.Value)
	}
	lb, ok := f.Items[1].(*ast.LetDecl)
	if !ok {
		t.Fatalf("item 1: expected LetDecl, got %T", f.Items[1])
	}
	if _, ok := lb.Value.(*ast.IntLit); !ok {
		t.Fatalf("b.Value: expected IntLit, got %T", lb.Value)
	}
	es, ok := f.Items[2].(*ast.ExprStmt)
	if !ok {
		t.Fatalf("item 2: expected ExprStmt, got %T", f.Items[2])
	}
	if _, ok := es.Expr.(*ast.ListExpr); !ok {
		t.Fatalf("item 2 expr: expected ListExpr, got %T", es.Expr)
	}
}

func TestNoStructLitInHeaders(t *testing.T) {
	src := `
fn test_headers(flag: Bool, n: Int, items: [Int]) -> Int {
	if flag {
		let p = Point { x: 1, y: 2 }
	}
	if (Point { x: 1 }.x == 1) {
		n
	}
	let mut i = 0
	while i < n
	invariant i >= 0
	decreases n - i {
		i = i + 1
	}
	for item in items {
		i = i + item
	}
	match n {
		0 => 1,
		_ => n,
	}
}
`
	f := mustParseFile(t, src)
	if len(f.Items) != 1 {
		t.Fatalf("expected 1 fn item, got %d", len(f.Items))
	}
	fn := f.Items[0].(*ast.FnDecl)
	if fn.Body.Tail == nil {
		t.Fatalf("expected match expr as tail of function body")
	}
	if _, ok := fn.Body.Tail.(*ast.MatchExpr); !ok {
		t.Fatalf("expected *ast.MatchExpr tail, got %T", fn.Body.Tail)
	}
}

func TestMapBareKeys(t *testing.T) {
	src := `#{ q: 1.0 [m], p: 0.0 [kg*m/s], "str": 2, (key): 3 }`
	e := mustParseExpr(t, src)
	m, ok := e.(*ast.MapExpr)
	if !ok {
		t.Fatalf("expected MapExpr, got %T", e)
	}
	if len(m.Entries) != 4 {
		t.Fatalf("expected 4 entries, got %d", len(m.Entries))
	}
	if !m.Entries[0].BareKey || m.Entries[0].Key.(*ast.StringLit).Value != "q" {
		t.Errorf("entry 0 expected bare key 'q', got %+v", m.Entries[0])
	}
	if !m.Entries[1].BareKey || m.Entries[1].Key.(*ast.StringLit).Value != "p" {
		t.Errorf("entry 1 expected bare key 'p', got %+v", m.Entries[1])
	}
	if m.Entries[2].BareKey {
		t.Errorf("entry 2 should not be bare key")
	}
	if m.Entries[3].BareKey {
		t.Errorf("entry 3 should not be bare key")
	}
}

func TestMatchFatArrowVsLogicalImplies(t *testing.T) {
	src := `
match status {
	PROVED if a => b => 1,
	REFUTED | UNKNOWN => { 0 },
	Some(x) => if x > 0 { 1 } else { 2 },
	Point { x, y: 0 } => x,
	[h, ..rest] => h,
	_ => 9,
}
`
	e := mustParseExpr(t, src)
	m, ok := e.(*ast.MatchExpr)
	if !ok {
		t.Fatalf("expected MatchExpr, got %T", e)
	}
	if len(m.Arms) != 6 {
		t.Fatalf("expected 6 arms, got %d", len(m.Arms))
	}
	// First arm: guard is `a`, body is `b => 1` (since noFatArrow stops guard at first `=>`!)
	if _, ok := m.Arms[0].Guard.(*ast.IdentExpr); !ok {
		t.Errorf("arm 0 guard expected IdentExpr, got %T", m.Arms[0].Guard)
	}
	if bin, ok := m.Arms[0].Body.(*ast.BinaryExpr); !ok || bin.Op != "=>" {
		t.Errorf("arm 0 body expected BinaryExpr(=>), got %T", m.Arms[0].Body)
	}
	if _, ok := m.Arms[1].Pattern.(*ast.OrPat); !ok {
		t.Errorf("arm 1 expected OrPat, got %T", m.Arms[1].Pattern)
	}
	if _, ok := m.Arms[3].Pattern.(*ast.RecordPat); !ok {
		t.Errorf("arm 3 expected RecordPat, got %T", m.Arms[3].Pattern)
	}
	lp, ok := m.Arms[4].Pattern.(*ast.ListPat)
	if !ok || !lp.HasRest || lp.Rest != "rest" {
		t.Errorf("arm 4 expected ListPat with rest='rest', got %+v", m.Arms[4].Pattern)
	}
}

func TestMathPhysicsCSSnippets(t *testing.T) {
	src := `
module sci.all
import math.sos
import "physics/kepler" as kep
import util { helper }

dimension Velocity = L / T
dimension Energy = M * L^2 / T^2
unit km = 1000 * m
unit N = kg * m / s^2

const G: Rat = 6.674e-11
sym q, p, m, k: Sym

type Expr =
	| Lit(Int)
	| Add(Expr, Expr)
	| Neg { inner: Expr }

type Pos = { x: Int | x > 0 }
type Point = { x: Float, y: Float }
type Scalar = Rat

theorem sos_quintic(x: Rat) requires x >= 0 {
	x^4 - x^3 + x^2 - x + 1 >= 2/3
} by poly

fn mechanics_demo() {
	let L = lagrangian(q, qd) { 0.5 * m * qd^2 - 0.5 * k * q^2 }
	let H = hamiltonian(L)
	let sim = simulate H {
		method: yoshida4,
		state: #{ q: 1.0 [m], p: 0.0 [kg*m/s] },
		params: #{ m: 1.0 [kg], k: 1.0 [N/m] },
		dt: 0.01 [s],
		steps: 1000,
	}
	let sat_res = solve sat {
		vars a, b, c;
		(a || b) && (!a || c) && (!b || !c)
	}
	let csp_res = solve csp {
		var x in 1..10;
		var y in 1..10;
		x + y == 10 && x < y
	}
	let pf = prove (x^2 >= 0) by poly
	let cf = certify (x^5 - x - 1 == 0) by interval
	let ck = check (n > 0) for n in 1..100
	let q1: Qty[Rat, L*T^-1] = 1000 [m] / 10 [s]
	let q2 = q1 to [km/s]
	println(sim.status, sat_res.status, csp_res.status, pf.status, cf.status, ck.status, q2)
}

fn bsearch(arr: [Int], target: Int) -> Int
requires sorted(arr)
ensures result == -1 || arr[result] == target {
	let mut lo = 0
	let mut hi = len(arr)
	while lo < hi
	invariant 0 <= lo && lo <= hi && hi <= len(arr)
	decreases hi - lo {
		let mid = lo + idiv(hi - lo, 2)
		if arr[mid] < target {
			lo = mid + 1
		} else if arr[mid] > target {
			hi = mid
		} else {
			return mid
		}
	}
	return -1
}

test "exact arithmetic" {
	assert(0.1 + 0.2 == 0.3)
}

bench "kepler" {
	mechanics_demo()
}
`
	f := mustParseFile(t, src)
	if f.Module != "sci.all" {
		t.Errorf("module: got %q, want %q", f.Module, "sci.all")
	}
	if len(f.Imports) != 3 {
		t.Errorf("imports: got %d, want 3", len(f.Imports))
	}
	if len(f.Items) < 12 {
		t.Errorf("expected at least 12 top-level items, got %d", len(f.Items))
	}
	// Ensure Printer handles the entire real-world AST without panicking
	printed := ast.Print(*f)
	if !strings.Contains(printed, "theorem sos_quintic") || !strings.Contains(printed, "fn bsearch") {
		t.Errorf("printer output unexpected:\n%s", printed)
	}
}

func TestUnicodeAliases(t *testing.T) {
	src := `∀ x in 0..10 ⇒ (x ≥ 0 ∧ x ≠ -1) ∨ ¬(x ≤ 5)`
	e := mustParseExpr(t, src)
	q, ok := e.(*ast.QuantExpr)
	if !ok {
		t.Fatalf("expected QuantExpr, got %T", e)
	}
	if q.Kind != "forall" || q.Sep != "=>" {
		t.Errorf("unexpected quantifier: %+v", q)
	}
}

func TestErrorRecovery(t *testing.T) {
	src := `
fn broken( {
	let = 123
}

fn ok(x: Int) -> Int {
	x + 1
}
`
	f, bag := Parse("bad.noe", src)
	if !bag.HasErrors() {
		t.Fatalf("expected parse errors for broken input")
	}
	foundSyntax := false
	for _, d := range bag.Items {
		if d.Code == "E_PARSE_SYNTAX" {
			foundSyntax = true
		}
	}
	if !foundSyntax {
		t.Fatalf("expected E_PARSE_SYNTAX diagnostic, got: %+v", bag.Items)
	}
	foundOk := false
	for _, item := range f.Items {
		if fn, ok := item.(*ast.FnDecl); ok && fn.Name == "ok" {
			foundOk = true
		}
	}
	if !foundOk {
		t.Fatalf("expected parser to recover and parse fn ok, got items: %s", ast.Print(*f))
	}
}

func TestNonAssocAndBadLValue(t *testing.T) {
	_, bag := ParseExpr("t.noe", "a < b < c")
	if !bag.HasErrors() {
		t.Errorf("expected error for chained non-assoc comparison a < b < c")
	}
	_, bag2 := Parse("t.noe", "1 + 2 = 3;")
	if !bag2.HasErrors() {
		t.Errorf("expected error for invalid assignment target 1 + 2 = 3")
	}
}

func TestExplicitSemiNoTail(t *testing.T) {
	src := `fn f() { println("hi"); }`
	f := mustParseFile(t, src)
	fn := f.Items[0].(*ast.FnDecl)
	if fn.Body.Tail != nil {
		t.Errorf("expected nil Tail with explicit semicolon, got %T", fn.Body.Tail)
	}
	if len(fn.Body.Stmts) != 1 {
		t.Errorf("expected 1 stmt, got %d", len(fn.Body.Stmts))
	}
}

func TestParseRepoNoeFiles(t *testing.T) {
	globs := []string{
		"../../examples/*.noe",
		"../../testdata/pass/*.noe",
		"../../testdata/fail/*.noe",
	}
	checked := 0
	for _, g := range globs {
		matches, err := filepath.Glob(g)
		if err != nil {
			t.Fatalf("glob %s: %v", g, err)
		}
		for _, path := range matches {
			data, err := os.ReadFile(path)
			if err != nil {
				t.Fatalf("read %s: %v", path, err)
			}
			checked++
			f, bag := Parse(path, string(data))
			if bag.HasErrors() {
				t.Errorf("parse failed for %s:\n%s", path, bag.Render(map[string]string{path: string(data)}))
			} else {
				_ = ast.Print(*f)
			}
		}
	}
	if checked == 0 {
		t.Skip("no repo .noe files found")
	}
	t.Logf("parsed %d repo .noe files cleanly", checked)
}

func TestStrayRBraceAndMalformedHeaders(t *testing.T) {
	cases := []struct {
		name string
		src  string
	}{
		{"single_rbrace", "}"},
		{"multi_rbrace", "}}}"},
		{"fn_extra_rbrace", "fn f() { } }"},
		{"pub_rbrace", "pub }"},
		{"module_rbrace", "module a }"},
		{"let_eq_rbrace", "let x = }"},
		{"parens_rbrace", "(})"},
		{"brackets_rbrace", "[}]"},
		{"let_fn_expr", "let f = fn(x: Int) { x }"},
		{"paren_typed_block", "(x: Int) { x }"},
		{"let_dangling_rparen_block", "let f = Int) { x }"},
		{"block_stray_close_parens", "{ ) }"},
		{"match_malformed_arm", "match x { => => }"},
		{"match_stray_rparen", "match x { _ => ) }"},
		{"let_rbrace_recovery", "let x = }\nfn ok() { 1 }"},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			done := make(chan struct{})
			var f *ast.File
			var hasSyntaxErr bool
			var hasAnyErr bool
			go func() {
				defer close(done)
				var bag *diag.Bag
				f, bag = Parse(tc.name+".noe", tc.src)
				hasAnyErr = bag.HasErrors()
				for _, d := range bag.Items {
					if d.Code == "E_PARSE_SYNTAX" {
						hasSyntaxErr = true
					}
				}
			}()
			select {
			case <-done:
			case <-time.After(500 * time.Millisecond):
				t.Fatalf("Parse(%q) hung (possible infinite loop)", tc.src)
			}
			if !hasAnyErr || !hasSyntaxErr {
				t.Fatalf("Parse(%q): expected E_PARSE_SYNTAX, got hasAnyErr=%v hasSyntaxErr=%v", tc.src, hasAnyErr, hasSyntaxErr)
			}
			if tc.name == "let_rbrace_recovery" {
				foundOk := false
				for _, item := range f.Items {
					if fn, ok := item.(*ast.FnDecl); ok && fn.Name == "ok" {
						foundOk = true
					}
				}
				if !foundOk {
					t.Fatalf("expected parser to recover and parse fn ok after stray '}', got: %s", ast.Print(*f))
				}
			}
		})
	}

	// Ensure ParseExpr also terminates cleanly with E_PARSE_SYNTAX on stray '}'.
	if _, bag := ParseExpr("expr.noe", "}"); !bag.HasErrors() || bag.Items[0].Code != "E_PARSE_SYNTAX" {
		t.Fatalf("ParseExpr(\"}\"): expected E_PARSE_SYNTAX, got %+v", bag.Items)
	}
}

func TestTokenSoupWithRBraceTerminates(t *testing.T) {
	vocab := []string{
		"fn", "let", "mut", "const", "type", "pub", "module", "import",
		"if", "else", "match", "for", "while", "in", "return", "break", "continue",
		"x", "Int", "0", "1", "true", "_",
		"(", ")", "{", "}", "[", "]", "#{",
		"+", "-", "*", "=", "==", "=>", "->", ":", ";", ",", ".", "|",
	}
	rng := rand.New(rand.NewSource(99))
	for i := 0; i < 150; i++ {
		n := 1 + rng.Intn(20)
		parts := make([]string, n)
		for j := range parts {
			parts[j] = vocab[rng.Intn(len(vocab))]
		}
		src := strings.Join(parts, " ")
		done := make(chan struct{})
		go func() {
			defer close(done)
			Parse("soup.noe", src)
		}()
		select {
		case <-done:
		case <-time.After(500 * time.Millisecond):
			t.Fatalf("token soup %d hung on %q", i, src)
		}
	}
}
