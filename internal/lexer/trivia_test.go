package lexer

import (
	"reflect"
	"testing"

	"noether/internal/token"
)

func TestTokenizeWithTriviaMatchesTokenizeAll(t *testing.T) {
	sources := []struct {
		name string
		src  string
	}{
		{
			name: "mixed_comments_and_asi",
			src: `// file header

/// Adds two ints.
fn add(a: Int, b: Int) -> Int {
	let s = "http://example.com /* not a comment */" // trailing
	/* outer /* nested */ still outer */
	return a + b
}
let x = 1 /* mid */ + 2
// eof comment`,
		},
		{
			name: "crlf_and_bare_cr",
			src:  "// line1\r\n/// doc\r\nfn f() {\r\t1\r}\r\n",
		},
		{
			name: "unterminated_block",
			src:  "let a = 1\n/* outer /* inner */",
		},
	}

	for _, tc := range sources {
		t.Run(tc.name, func(t *testing.T) {
			toksPlain, bagPlain := New(tc.name+".noe", tc.src).TokenizeAll()
			toksTrivia, trivia, bagTrivia := New(tc.name+".noe", tc.src).TokenizeWithTrivia()

			if !reflect.DeepEqual(toksPlain, toksTrivia) {
				t.Fatalf("token stream mismatch:\nplain:  %+v\ntrivia: %+v", toksPlain, toksTrivia)
			}
			if !reflect.DeepEqual(bagPlain.Items, bagTrivia.Items) {
				t.Fatalf("diagnostics mismatch:\nplain:  %+v\ntrivia: %+v", bagPlain.Items, bagTrivia.Items)
			}
			if len(trivia) == 0 {
				t.Fatalf("expected non-empty trivia for %q", tc.name)
			}
		})
	}
}

func TestTriviaClassificationAndFlags(t *testing.T) {
	src := `// header
//// divider

/// Doc line 1
///   indented line 2
fn foo() {
	let x = "/// not a comment" // inline trailing
	/* single block */
	/* multi
	 * line
	 */
}
let y = 1 /* inline block */
`
	_, trivia, bag := New("cls.noe", src).TokenizeWithTrivia()
	if bag.HasErrors() {
		t.Fatalf("unexpected errors: %+v", bag.Items)
	}

	want := []struct {
		kind        TriviaKind
		line        int
		endLine     int
		inline      bool
		blankBefore bool
		content     string
	}{
		{TriviaLineComment, 1, 1, false, false, "header"},
		{TriviaLineComment, 2, 2, false, false, "// divider"},
		{TriviaDocComment, 4, 4, false, true, "Doc line 1"},
		{TriviaDocComment, 5, 5, false, false, "  indented line 2"},
		{TriviaLineComment, 7, 7, true, false, "inline trailing"},
		{TriviaBlockComment, 8, 8, false, false, "single block"},
		{TriviaBlockComment, 9, 11, false, false, "multi\nline"},
		{TriviaBlockComment, 13, 13, true, false, "inline block"},
	}

	if len(trivia) != len(want) {
		t.Fatalf("trivia count: got %d, want %d\ngot: %+v", len(trivia), len(want), trivia)
	}
	for i, w := range want {
		got := trivia[i]
		if got.Kind != w.kind || got.Span.Line != w.line || got.EndLine != w.endLine ||
			got.Inline != w.inline || got.BlankBefore != w.blankBefore || got.Content != w.content {
			t.Errorf("trivia[%d]: got {Kind:%v Line:%d EndLine:%d Inline:%v BlankBefore:%v Content:%q}, want %+v",
				i, got.Kind, got.Span.Line, got.EndLine, got.Inline, got.BlankBefore, got.Content, w)
		}
	}

	// Ensure TriviaToken alias is interchangeable with Trivia.
	var alias TriviaToken = trivia[0]
	if alias.Text != "// header" {
		t.Errorf("unexpected TriviaToken.Text: %q", alias.Text)
	}
}

func TestDocCommentExtraction(t *testing.T) {
	src := `// File header line 1
// File header line 2

// Regular note above doc
/// Doc A
/// Doc B
fn a() {}

// Fallback line 1
// Fallback line 2
fn b() {}

// Detached comment

fn c() {}

let prev = 1 // trailing comment on line above
fn d() {}

/* Block doc
 * second line
 */
fn e() {}
`
	toks, trivia, bag := New("doc.noe", src).TokenizeWithTrivia()
	if bag.HasErrors() {
		t.Fatalf("unexpected errors: %+v", bag.Items)
	}

	// Map function name -> declaration line from token stream.
	fnLines := map[string]int{}
	for i := 0; i+1 < len(toks); i++ {
		if toks[i].Kind == token.FN && toks[i+1].Kind == token.IDENT {
			fnLines[toks[i+1].Literal] = toks[i].Span.Line
		}
	}

	cases := []struct {
		name string
		want string
	}{
		{"a", "Doc A\nDoc B"},
		{"b", "Fallback line 1\nFallback line 2"},
		{"c", ""},
		{"d", ""},
		{"e", "Block doc\nsecond line"},
	}

	for _, tc := range cases {
		line, ok := fnLines[tc.name]
		if !ok {
			t.Fatalf("fn %q not found in tokens", tc.name)
		}
		if got := DocComment(trivia, line); got != tc.want {
			t.Errorf("DocComment(%s at line %d): got %q, want %q", tc.name, line, got, tc.want)
		}
	}
}

func TestTriviaKindString(t *testing.T) {
	if TriviaLineComment.String() != "LINE_COMMENT" ||
		TriviaDocComment.String() != "DOC_COMMENT" ||
		TriviaBlockComment.String() != "BLOCK_COMMENT" ||
		TriviaKind(99).String() != "UNKNOWN_TRIVIA" {
		t.Fatalf("unexpected TriviaKind.String() values")
	}
}
