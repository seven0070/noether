package lexer

import (
	"strings"

	"noether/internal/diag"
	"noether/internal/token"
)

// TriviaKind classifies a non-semantic comment token stored in the trivia side-table.
type TriviaKind int

const (
	// TriviaLineComment is a standard `// ...` comment.
	TriviaLineComment TriviaKind = iota
	// TriviaDocComment is a `/// ...` documentation comment.
	TriviaDocComment
	// TriviaBlockComment is a `/* ... */` (possibly nested) block comment.
	TriviaBlockComment
)

func (k TriviaKind) String() string {
	switch k {
	case TriviaLineComment:
		return "LINE_COMMENT"
	case TriviaDocComment:
		return "DOC_COMMENT"
	case TriviaBlockComment:
		return "BLOCK_COMMENT"
	default:
		return "UNKNOWN_TRIVIA"
	}
}

// Trivia represents a comment captured alongside the token stream without
// altering NextToken() or TokenizeAll() behavior.
type Trivia struct {
	Kind        TriviaKind
	Text        string    // raw comment text including delimiters
	Content     string    // comment body stripped of delimiters
	Span        diag.Span // start position (and EndCol on start line)
	EndLine     int       // 1-indexed end line (equals Span.Line for single-line comments)
	Inline      bool      // true if code preceded this comment on the same line
	BlankBefore bool      // true if preceded by a blank line (when !Inline)
}

// TriviaToken is an alias for Trivia.
type TriviaToken = Trivia

// TokenizeWithTrivia lexes the entire source including the trailing EOF token,
// returning all captured comment trivia in source order.
//
// NextToken() and TokenizeAll() remain completely unaffected when this method
// is not called.
func (l *Lexer) TokenizeWithTrivia() ([]token.Token, []Trivia, *diag.Bag) {
	prevCollect := l.collectTrivia
	l.collectTrivia = true
	l.trivia = nil
	defer func() {
		l.collectTrivia = prevCollect
	}()

	toks, bag := l.TokenizeAll()
	return toks, l.trivia, bag
}

func (l *Lexer) recordLineComment(startPos, startLine, startCol int, inline, blankBefore bool) {
	raw := strings.TrimRight(l.src[startPos:l.pos], " \t")
	kind := TriviaLineComment
	if strings.HasPrefix(raw, "///") && !strings.HasPrefix(raw, "////") {
		kind = TriviaDocComment
	}
	l.trivia = append(l.trivia, Trivia{
		Kind:        kind,
		Text:        raw,
		Content:     stripCommentDelimiters(kind, raw),
		Span:        l.spanFrom(startLine, startCol),
		EndLine:     startLine,
		Inline:      inline,
		BlankBefore: blankBefore,
	})
}

func (l *Lexer) recordBlockComment(startPos, startLine, startCol int, inline, blankBefore bool) {
	raw := l.src[startPos:l.pos]
	endCol := l.col
	if l.line != startLine {
		endCol = startCol + 2
	}
	l.trivia = append(l.trivia, Trivia{
		Kind:        TriviaBlockComment,
		Text:        raw,
		Content:     stripCommentDelimiters(TriviaBlockComment, raw),
		Span: diag.Span{
			File:   l.file,
			Line:   startLine,
			Col:    startCol,
			EndCol: endCol,
		},
		EndLine:     l.line,
		Inline:      inline,
		BlankBefore: blankBefore,
	})
}

func stripCommentDelimiters(kind TriviaKind, raw string) string {
	switch kind {
	case TriviaDocComment:
		body := strings.TrimPrefix(raw, "///")
		body = strings.TrimPrefix(body, " ")
		return strings.TrimRight(body, " \t")
	case TriviaLineComment:
		body := strings.TrimPrefix(raw, "//")
		body = strings.TrimPrefix(body, " ")
		return strings.TrimRight(body, " \t")
	case TriviaBlockComment:
		body := strings.TrimPrefix(raw, "/*")
		body = strings.TrimSuffix(body, "*/")
		if !strings.Contains(body, "\n") && !strings.Contains(body, "\r") {
			return strings.TrimSpace(body)
		}
		lines := strings.Split(body, "\n")
		for i, ln := range lines {
			ln = strings.TrimRight(ln, "\r")
			trimmed := strings.TrimSpace(ln)
			if i > 0 && strings.HasPrefix(trimmed, "*") {
				trimmed = strings.TrimPrefix(trimmed, "*")
				trimmed = strings.TrimPrefix(trimmed, " ")
			}
			lines[i] = trimmed
		}
		return strings.TrimSpace(strings.Join(lines, "\n"))
	default:
		return raw
	}
}

// DocComment returns the documentation comment immediately preceding the
// 1-indexed declaration line, or "" if none is attached.
//
// Attachment rules:
//   - Only non-inline comments contiguous with `line` (no blank line gap) attach.
//   - If the immediately preceding comment is a `///` doc comment, only the
//     contiguous run of `///` lines is returned (ignoring any `//` comment above it).
//   - Otherwise, a contiguous run of non-inline `//` comments (or an immediately
//     preceding block comment) is returned.
func DocComment(trivia []Trivia, line int) string {
	if len(trivia) == 0 || line <= 1 {
		return ""
	}

	// Find the last non-inline comment ending strictly before `line`.
	endIdx := -1
	for i := len(trivia) - 1; i >= 0; i-- {
		t := trivia[i]
		if t.EndLine >= line {
			continue
		}
		if t.Inline {
			// An inline comment on a previous line belongs to code on that line.
			continue
		}
		endIdx = i
		break
	}
	if endIdx < 0 {
		return ""
	}

	// Must sit immediately above the declaration with no blank line gap.
	if trivia[endIdx].EndLine != line-1 {
		return ""
	}

	// If it's a block comment, return it directly.
	if trivia[endIdx].Kind == TriviaBlockComment {
		return trivia[endIdx].Content
	}

	wantKind := trivia[endIdx].Kind
	anchor := trivia[endIdx].Span.Line
	var parts []string
	parts = append(parts, trivia[endIdx].Content)

	for i := endIdx - 1; i >= 0; i-- {
		t := trivia[i]
		if t.Inline || t.EndLine != anchor-1 {
			break
		}
		if wantKind == TriviaDocComment && t.Kind != TriviaDocComment {
			break
		}
		if wantKind == TriviaLineComment && t.Kind != TriviaLineComment {
			break
		}
		parts = append(parts, t.Content)
		anchor = t.Span.Line
	}

	// Reverse into source order.
	for i, j := 0, len(parts)-1; i < j; i, j = i+1, j-1 {
		parts[i], parts[j] = parts[j], parts[i]
	}
	return strings.Join(parts, "\n")
}

// DocCommentSpan returns the documentation comment attached to the declaration
// starting at sp.
func DocCommentSpan(trivia []Trivia, sp diag.Span) string {
	return DocComment(trivia, sp.Line)
}
