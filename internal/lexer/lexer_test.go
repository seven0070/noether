package lexer

import (
	"testing"

	"noether/internal/token"
)

func kindsOf(toks []token.Token) []token.Kind {
	out := make([]token.Kind, len(toks))
	for i, tok := range toks {
		out[i] = tok.Kind
	}
	return out
}

func assertKinds(t *testing.T, got []token.Token, want []token.Kind) {
	t.Helper()
	if len(got) != len(want) {
		t.Fatalf("token count mismatch: got %d (%v), want %d (%v)", len(got), kindsOf(got), len(want), want)
	}
	for i := range want {
		if got[i].Kind != want[i] {
			t.Fatalf("token[%d]: got %v (%q), want %v", i, got[i].Kind, got[i].Literal, want[i])
		}
	}
}

func TestNumericLiteralsAndRanges(t *testing.T) {
	src := "0 42 1_000 0xFF 0b1010_01 3.14 3.14f 1e-5 1e-6f 0.0f 1..10 1..=10"
	toks, bag := New("num.noe", src).TokenizeAll()
	if bag.HasErrors() {
		t.Fatalf("unexpected errors: %s", bag.Render(map[string]string{"num.noe": src}))
	}

	want := []token.Kind{
		token.INT, token.INT, token.INT, token.INT, token.INT,
		token.DEC, token.FLOAT, token.DEC, token.FLOAT, token.FLOAT,
		token.INT, token.DOTDOT, token.INT,
		token.INT, token.DOTDOTEQ, token.INT,
		token.EOF,
	}
	assertKinds(t, toks, want)

	if toks[5].Literal != "3.14" || toks[6].Literal != "3.14f" {
		t.Fatalf("unexpected literals: %q, %q", toks[5].Literal, toks[6].Literal)
	}
}

func TestSameLineUnitBracketSpan(t *testing.T) {
	src := "1.0[m]\n2.0\n[m]"
	toks, bag := New("u.noe", src).TokenizeAll()
	if bag.HasErrors() {
		t.Fatalf("unexpected errors: %s", bag.Render(nil))
	}

	// Same line: 1.0 [ m ] ;
	if toks[0].Kind != token.DEC || toks[1].Kind != token.LBRACKET {
		t.Fatalf("expected DEC then LBRACKET, got %v, %v", toks[0].Kind, toks[1].Kind)
	}
	if toks[0].Span.Line != toks[1].Span.Line {
		t.Fatalf("expected same line for 1.0[m], got line %d vs %d", toks[0].Span.Line, toks[1].Span.Line)
	}
	if toks[0].Span.Col != 1 || toks[0].Span.EndCol != 4 || toks[1].Span.Col != 4 || toks[1].Span.EndCol != 5 {
		t.Fatalf("unexpected spans: %+v, %+v", toks[0].Span, toks[1].Span)
	}

	// Cross-line: 2.0 ; [ m ]
	// Find token after "2.0"
	var idx int
	for i, tok := range toks {
		if tok.Literal == "2.0" {
			idx = i
			break
		}
	}
	if toks[idx+1].Kind != token.SEMI {
		t.Fatalf("expected ASI SEMI after 2.0 before newline [, got %v", toks[idx+1].Kind)
	}
	if toks[idx+2].Kind != token.LBRACKET || toks[idx+2].Span.Line == toks[idx].Span.Line {
		t.Fatalf("expected LBRACKET on next line, got %+v", toks[idx+2])
	}
}

func TestUnicodeAliases(t *testing.T) {
	src := "→ ∀ ∃ ≠ ≤ ≥ ∧ ∨ ¬ ⇒ ∂"
	toks, bag := New("uni.noe", src).TokenizeAll()
	if bag.HasErrors() {
		t.Fatalf("unexpected errors: %s", bag.Render(nil))
	}
	want := []token.Kind{
		token.ARROW, token.FORALL, token.EXISTS, token.NEQ,
		token.LE, token.GE, token.AND, token.OR, token.BANG,
		token.FAT_ARROW, token.IDENT, token.EOF,
	}
	assertKinds(t, toks, want)
	if toks[10].Literal != "diff" {
		t.Fatalf("expected ∂ to alias to literal \"diff\", got %q", toks[10].Literal)
	}
	if toks[0].Span.Col != 1 || toks[0].Span.EndCol != 2 {
		t.Fatalf("expected 1-rune span for →, got %+v", toks[0].Span)
	}
}

func TestNestedBlockAndLineComments(t *testing.T) {
	src := "let x = 1 // line comment\n/* outer /* inner */ still outer */ let y = 2\n"
	toks, bag := New("c.noe", src).TokenizeAll()
	if bag.HasErrors() {
		t.Fatalf("unexpected errors: %s", bag.Render(nil))
	}
	want := []token.Kind{
		token.LET, token.IDENT, token.ASSIGN, token.INT, token.SEMI,
		token.LET, token.IDENT, token.ASSIGN, token.INT, token.SEMI,
		token.EOF,
	}
	assertKinds(t, toks, want)

	// Unterminated nested comment produces E_LEX_INVALID without panic.
	bad := "/* outer /* inner */"
	_, badBag := New("bad.noe", bad).TokenizeAll()
	if !badBag.HasErrors() || badBag.Items[0].Code != "E_LEX_INVALID" {
		t.Fatalf("expected E_LEX_INVALID for unterminated block comment, got %+v", badBag.Items)
	}
}

func TestASIEdgeCases(t *testing.T) {
	// 1. Insert SEMI after literal/ident/return/break/continue/)/]/}
	src := "let x = 1\nreturn x\nbreak\ncontinue\n"
	toks, _ := New("asi1.noe", src).TokenizeAll()
	want := []token.Kind{
		token.LET, token.IDENT, token.ASSIGN, token.INT, token.SEMI,
		token.RETURN, token.IDENT, token.SEMI,
		token.BREAK, token.SEMI,
		token.CONTINUE, token.SEMI,
		token.EOF,
	}
	assertKinds(t, toks, want)

	// 2. Suppress SEMI before else, where, requires, ensures, invariant, decreases, by
	src2 := "if ok { 1 }\nelse { 2 }\nfn f(x) -> Int\nwhere x > 0\nrequires x > 1\nensures x > 0\n{ x }\nprove p\nby auto\n"
	toks2, bag2 := New("asi2.noe", src2).TokenizeAll()
	if bag2.HasErrors() {
		t.Fatalf("unexpected errors: %s", bag2.Render(nil))
	}
	for i := 0; i < len(toks2)-1; i++ {
		if toks2[i].Kind == token.SEMI {
			next := toks2[i+1].Kind
			switch next {
			case token.ELSE, token.WHERE, token.REQUIRES, token.ENSURES, token.INVARIANT, token.DECREASES, token.BY:
				t.Fatalf("unexpected SEMI before %v at index %d", next, i)
			}
		}
	}

	// 3. Suppress SEMI before `for` after `check`, but NOT after a normal statement.
	src3 := "check x > 0\nfor x in 1..5\nlet y = 1\nfor i in 0..3 { i }\n"
	toks3, bag3 := New("asi3.noe", src3).TokenizeAll()
	if bag3.HasErrors() {
		t.Fatalf("unexpected errors: %s", bag3.Render(nil))
	}
	// First `for` must NOT be preceded by SEMI.
	firstFor := -1
	secondFor := -1
	for i, tok := range toks3 {
		if tok.Kind == token.FOR {
			if firstFor == -1 {
				firstFor = i
			} else {
				secondFor = i
				break
			}
		}
	}
	if firstFor <= 0 || secondFor <= 0 {
		t.Fatalf("did not find both FOR tokens in %v", kindsOf(toks3))
	}
	if toks3[firstFor-1].Kind == token.SEMI {
		t.Fatalf("expected NO SEMI before `for` after `check`, got %v", kindsOf(toks3))
	}
	if toks3[secondFor-1].Kind != token.SEMI {
		t.Fatalf("expected SEMI before normal `for` loop, got %v", toks3[secondFor-1].Kind)
	}

	// 4. Do not duplicate explicit SEMI.
	src4 := "let a = 1;\nlet b = 2;\n"
	toks4, _ := New("asi4.noe", src4).TokenizeAll()
	want4 := []token.Kind{
		token.LET, token.IDENT, token.ASSIGN, token.INT, token.SEMI,
		token.LET, token.IDENT, token.ASSIGN, token.INT, token.SEMI,
		token.EOF,
	}
	assertKinds(t, toks4, want4)
}

func TestStringEscapesAndOperators(t *testing.T) {
	src := `"hi\n\t\"\\\x41\u03c0" #{ a: 1 } :: <=> <= >= == != && || |`
	toks, bag := New("str.noe", src).TokenizeAll()
	if bag.HasErrors() {
		t.Fatalf("unexpected errors: %s", bag.Render(nil))
	}
	if toks[0].Kind != token.STRING || toks[0].Literal != "hi\n\t\"\\Aπ" {
		t.Fatalf("unexpected string literal: %q", toks[0].Literal)
	}
	want := []token.Kind{
		token.STRING, token.HASH_LBRACE, token.IDENT, token.COLON, token.INT, token.RBRACE,
		token.COLONCOLON, token.IFF, token.LE, token.GE, token.EQ, token.NEQ,
		token.AND, token.OR, token.PIPE, token.EOF,
	}
	assertKinds(t, toks, want)
}

func TestInvalidLexemesEmitErrorNoPanic(t *testing.T) {
	cases := []struct {
		name string
		src  string
	}{
		{"dollar", "$x"},
		{"single_amp", "a & b"},
		{"single_hash", "#a"},
		{"bad_hex", "0x"},
		{"bad_bin", "0b2"},
		{"bad_exp", "1e+"},
		{"unterm_str", `"hello`},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			toks, bag := New(tc.name+".noe", tc.src).TokenizeAll()
			if !bag.HasErrors() {
				t.Fatalf("expected E_LEX_INVALID for %q, got no errors (toks: %v)", tc.src, kindsOf(toks))
			}
			if bag.Items[0].Code != "E_LEX_INVALID" {
				t.Fatalf("expected code E_LEX_INVALID, got %q", bag.Items[0].Code)
			}
		})
	}
}

func TestInvalidUTF8InStringLiteral(t *testing.T) {
	badCases := []struct {
		name string
		src  string
	}{
		{"ff_fe", "let s = \"\xff\xfe\""},
		{"lone_cont", "let s = \"a\x80b\""},
		{"overlong", "let s = \"\xc0\xaf\""},
		{"truncated_2byte", "let s = \"hi\xc3\""},
		{"escaped_invalid_utf8", "let s = \"\\\xff\""},
	}
	for _, tc := range badCases {
		t.Run(tc.name, func(t *testing.T) {
			_, bag := New(tc.name+".noe", tc.src).TokenizeAll()
			if !bag.HasErrors() {
				t.Fatalf("expected E_LEX_INVALID for %q, got no errors", tc.src)
			}
			found := false
			for _, d := range bag.Items {
				if d.Code == "E_LEX_INVALID" {
					found = true
				}
			}
			if !found {
				t.Fatalf("expected code E_LEX_INVALID for %q, got %+v", tc.src, bag.Items)
			}
		})
	}

	// Valid UTF-8 replacement character U+FFFD (3 bytes) must remain allowed.
	validSrc := "let s = \"\xef\xbf\xbd\""
	toks, bag := New("valid_fffd.noe", validSrc).TokenizeAll()
	if bag.HasErrors() {
		t.Fatalf("unexpected error for valid U+FFFD in string literal: %+v", bag.Items)
	}
	foundStr := false
	for _, tok := range toks {
		if tok.Kind == token.STRING && tok.Literal == "\uFFFD" {
			foundStr = true
		}
	}
	if !foundStr {
		t.Fatalf("expected STRING token with U+FFFD, got %+v", toks)
	}
}
