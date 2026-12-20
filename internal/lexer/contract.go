package lexer

import (
	"fmt"
	"strconv"
	"strings"
	"unicode"
	"unicode/utf8"

	"noether/internal/diag"
	"noether/internal/token"
)

// Lexer tokenizes Noether source code with Go-style ASI and Unicode aliases.
type Lexer struct {
	file string
	src  string
	bag  *diag.Bag

	pos  int // byte offset into src
	line int // 1-indexed current line
	col  int // 1-indexed current rune column

	prevKind    token.Kind
	prevEndLine int
	prevEndCol  int
	sawCheck    bool

	hasBuffered bool
	buffered    token.Token
	bufSawCheck bool
	bufHasCheck bool

	collectTrivia   bool
	trivia          []Trivia
	currLineHasCode bool
	prevLineBlank   bool
	currLineBlank   bool
}

// New constructs a Lexer for the given file name and UTF-8 source text.
func New(file, src string) *Lexer {
	return &Lexer{
		file:          file,
		src:           src,
		bag:           &diag.Bag{},
		line:          1,
		col:           1,
		currLineBlank: true,
	}
}

// Diagnostics returns the diagnostic bag populated during lexing.
func (l *Lexer) Diagnostics() *diag.Bag { return l.bag }

// TokenizeAll lexes the entire source including the trailing EOF token.
func (l *Lexer) TokenizeAll() ([]token.Token, *diag.Bag) {
	var toks []token.Token
	for {
		tok := l.NextToken()
		toks = append(toks, tok)
		if tok.Kind == token.EOF {
			break
		}
	}
	return toks, l.bag
}

// NextToken returns the next token, applying Go-style ASI across newlines.
func (l *Lexer) NextToken() token.Token {
	if l.hasBuffered {
		l.hasBuffered = false
		tok := l.buffered
		l.recordToken(tok)
		if l.bufHasCheck {
			l.sawCheck = l.bufSawCheck
			l.bufHasCheck = false
		}
		return tok
	}

	sawNewline := l.skipTrivia()
	tok := l.scanToken()
	if l.collectTrivia && tok.Kind != token.EOF {
		l.currLineHasCode = true
		l.currLineBlank = false
	}

	if sawNewline && shouldInsertSemiAfter(l.prevKind) {
		if tok.Kind != token.SEMI && !isASISuppressedBefore(tok.Kind, l.sawCheck) {
			semi := token.Token{
				Kind:    token.SEMI,
				Literal: ";",
				Span: diag.Span{
					File:   l.file,
					Line:   l.prevEndLine,
					Col:    l.prevEndCol,
					EndCol: l.prevEndCol,
				},
			}
			l.hasBuffered = true
			l.buffered = tok
			l.bufHasCheck = false
			l.prevKind = token.SEMI
			l.sawCheck = false
			return semi
		}
	}

	l.recordToken(tok)
	return tok
}

func (l *Lexer) recordToken(tok token.Token) {
	l.prevKind = tok.Kind
	l.prevEndLine = tok.Span.Line
	l.prevEndCol = tok.Span.EndCol
	switch tok.Kind {
	case token.CHECK:
		l.sawCheck = true
	case token.SEMI, token.LBRACE, token.RBRACE, token.FOR:
		l.sawCheck = false
	}
}

func shouldInsertSemiAfter(k token.Kind) bool {
	switch k {
	case token.IDENT,
		token.INT,
		token.DEC,
		token.FLOAT,
		token.STRING,
		token.BOOL,
		token.PROOF_STATUS,
		token.RPAREN,
		token.RBRACKET,
		token.RBRACE,
		token.RETURN,
		token.BREAK,
		token.CONTINUE:
		return true
	default:
		return false
	}
}

func isASISuppressedBefore(next token.Kind, sawCheck bool) bool {
	switch next {
	case token.ELSE,
		token.WHERE,
		token.REQUIRES,
		token.ENSURES,
		token.INVARIANT,
		token.DECREASES,
		token.BY:
		return true
	case token.FOR:
		return sawCheck
	default:
		return false
	}
}

func (l *Lexer) eof() bool {
	return l.pos >= len(l.src)
}

func (l *Lexer) peekRune() (rune, int) {
	if l.eof() {
		return 0, 0
	}
	return utf8.DecodeRuneInString(l.src[l.pos:])
}

func (l *Lexer) peekRuneAt(offset int) (rune, int) {
	idx := l.pos + offset
	if idx >= len(l.src) {
		return 0, 0
	}
	return utf8.DecodeRuneInString(l.src[idx:])
}

func (l *Lexer) nextRune() rune {
	if l.eof() {
		return 0
	}
	r, size := utf8.DecodeRuneInString(l.src[l.pos:])
	l.pos += size
	if r == '\n' {
		l.line++
		l.col = 1
	} else {
		l.col++
	}
	return r
}

func (l *Lexer) spanFrom(startLine, startCol int) diag.Span {
	return diag.Span{
		File:   l.file,
		Line:   startLine,
		Col:    startCol,
		EndCol: l.col,
	}
}

func (l *Lexer) skipTrivia() (sawNewline bool) {
	for !l.eof() {
		r, _ := l.peekRune()
		switch {
		case r == '\n':
			l.nextRune()
			sawNewline = true
			if l.collectTrivia {
				l.prevLineBlank = l.currLineBlank
				l.currLineBlank = true
				l.currLineHasCode = false
			}
		case r == '\r':
			l.nextRune()
			if next, _ := l.peekRune(); next == '\n' {
				l.nextRune()
			} else {
				// Normalize bare CR as newline.
				l.line++
				l.col = 1
			}
			sawNewline = true
			if l.collectTrivia {
				l.prevLineBlank = l.currLineBlank
				l.currLineBlank = true
				l.currLineHasCode = false
			}
		case r == ' ' || r == '\t' || r == '\f' || r == '\v':
			l.nextRune()
		case r == '/' && l.pos+1 < len(l.src) && l.src[l.pos+1] == '/':
			// Line comment: consume until newline (leave newline for ASI).
			startPos, startLine, startCol := l.pos, l.line, l.col
			inline := l.collectTrivia && l.currLineHasCode
			blankBefore := l.collectTrivia && !inline && startLine > 1 && l.prevLineBlank
			l.nextRune()
			l.nextRune()
			for !l.eof() {
				c, _ := l.peekRune()
				if c == '\n' || c == '\r' {
					break
				}
				l.nextRune()
			}
			if l.collectTrivia {
				l.currLineBlank = false
				l.recordLineComment(startPos, startLine, startCol, inline, blankBefore)
			}
		case r == '/' && l.pos+1 < len(l.src) && l.src[l.pos+1] == '*':
			startPos, startLine, startCol := l.pos, l.line, l.col
			inline := l.collectTrivia && l.currLineHasCode
			blankBefore := l.collectTrivia && !inline && startLine > 1 && l.prevLineBlank
			l.nextRune()
			l.nextRune()
			depth := 1
			for !l.eof() && depth > 0 {
				c, _ := l.peekRune()
				if c == '/' && l.pos+1 < len(l.src) && l.src[l.pos+1] == '*' {
					l.nextRune()
					l.nextRune()
					depth++
					continue
				}
				if c == '*' && l.pos+1 < len(l.src) && l.src[l.pos+1] == '/' {
					l.nextRune()
					l.nextRune()
					depth--
					continue
				}
				if c == '\n' {
					l.nextRune()
					sawNewline = true
					if l.collectTrivia {
						l.prevLineBlank = false
						l.currLineBlank = false
						l.currLineHasCode = false
					}
					continue
				}
				if c == '\r' {
					l.nextRune()
					if next, _ := l.peekRune(); next == '\n' {
						l.nextRune()
					} else {
						l.line++
						l.col = 1
					}
					sawNewline = true
					if l.collectTrivia {
						l.prevLineBlank = false
						l.currLineBlank = false
						l.currLineHasCode = false
					}
					continue
				}
				l.nextRune()
			}
			if depth > 0 {
				l.bag.Error("E_LEX_INVALID", diag.Span{
					File:   l.file,
					Line:   startLine,
					Col:    startCol,
					EndCol: startCol + 2,
				}, "unterminated block comment")
			}
			if l.collectTrivia {
				l.currLineBlank = false
				l.recordBlockComment(startPos, startLine, startCol, inline, blankBefore)
			}
		default:
			if unicode.IsSpace(r) {
				l.nextRune()
				continue
			}
			return sawNewline
		}
	}
	return sawNewline
}

func (l *Lexer) scanToken() token.Token {
	if l.eof() {
		return token.Token{
			Kind: token.EOF,
			Span: diag.Span{File: l.file, Line: l.line, Col: l.col, EndCol: l.col},
		}
	}

	startLine, startCol := l.line, l.col
	r, _ := l.peekRune()

	// Invalid UTF-8 encoding
	if r == utf8.RuneError && l.src[l.pos] >= utf8.RuneSelf {
		l.nextRune()
		sp := l.spanFrom(startLine, startCol)
		l.bag.Error("E_LEX_INVALID", sp, "invalid UTF-8 byte sequence")
		return token.Token{Kind: token.ILLEGAL, Literal: string(r), Span: sp}
	}

	// Identifiers and keywords
	if isIdentStart(r) {
		return l.scanIdent(startLine, startCol)
	}

	// Numeric literals
	if r >= '0' && r <= '9' {
		return l.scanNumber(startLine, startCol)
	}

	// String literal
	if r == '"' {
		return l.scanString(startLine, startCol)
	}

	// Unicode aliases
	switch r {
	case '→':
		l.nextRune()
		return token.Token{Kind: token.ARROW, Literal: "->", Span: l.spanFrom(startLine, startCol)}
	case '∀':
		l.nextRune()
		return token.Token{Kind: token.FORALL, Literal: "forall", Span: l.spanFrom(startLine, startCol)}
	case '∃':
		l.nextRune()
		return token.Token{Kind: token.EXISTS, Literal: "exists", Span: l.spanFrom(startLine, startCol)}
	case '≠':
		l.nextRune()
		return token.Token{Kind: token.NEQ, Literal: "!=", Span: l.spanFrom(startLine, startCol)}
	case '≤':
		l.nextRune()
		return token.Token{Kind: token.LE, Literal: "<=", Span: l.spanFrom(startLine, startCol)}
	case '≥':
		l.nextRune()
		return token.Token{Kind: token.GE, Literal: ">=", Span: l.spanFrom(startLine, startCol)}
	case '∧':
		l.nextRune()
		return token.Token{Kind: token.AND, Literal: "&&", Span: l.spanFrom(startLine, startCol)}
	case '∨':
		l.nextRune()
		return token.Token{Kind: token.OR, Literal: "||", Span: l.spanFrom(startLine, startCol)}
	case '¬':
		l.nextRune()
		return token.Token{Kind: token.BANG, Literal: "!", Span: l.spanFrom(startLine, startCol)}
	case '⇒':
		l.nextRune()
		return token.Token{Kind: token.FAT_ARROW, Literal: "=>", Span: l.spanFrom(startLine, startCol)}
	case '∂':
		l.nextRune()
		return token.Token{Kind: token.IDENT, Literal: "diff", Span: l.spanFrom(startLine, startCol)}
	}

	// ASCII operators and delimiters
	l.nextRune()
	switch r {
	case '+':
		return token.Token{Kind: token.PLUS, Literal: "+", Span: l.spanFrom(startLine, startCol)}
	case '-':
		if next, _ := l.peekRune(); next == '>' {
			l.nextRune()
			return token.Token{Kind: token.ARROW, Literal: "->", Span: l.spanFrom(startLine, startCol)}
		}
		return token.Token{Kind: token.MINUS, Literal: "-", Span: l.spanFrom(startLine, startCol)}
	case '*':
		return token.Token{Kind: token.STAR, Literal: "*", Span: l.spanFrom(startLine, startCol)}
	case '/':
		return token.Token{Kind: token.SLASH, Literal: "/", Span: l.spanFrom(startLine, startCol)}
	case '%':
		return token.Token{Kind: token.PERCENT, Literal: "%", Span: l.spanFrom(startLine, startCol)}
	case '^':
		return token.Token{Kind: token.CARET, Literal: "^", Span: l.spanFrom(startLine, startCol)}
	case '!':
		if next, _ := l.peekRune(); next == '=' {
			l.nextRune()
			return token.Token{Kind: token.NEQ, Literal: "!=", Span: l.spanFrom(startLine, startCol)}
		}
		return token.Token{Kind: token.BANG, Literal: "!", Span: l.spanFrom(startLine, startCol)}
	case '=':
		if next, _ := l.peekRune(); next == '=' {
			l.nextRune()
			return token.Token{Kind: token.EQ, Literal: "==", Span: l.spanFrom(startLine, startCol)}
		}
		if next, _ := l.peekRune(); next == '>' {
			l.nextRune()
			return token.Token{Kind: token.FAT_ARROW, Literal: "=>", Span: l.spanFrom(startLine, startCol)}
		}
		return token.Token{Kind: token.ASSIGN, Literal: "=", Span: l.spanFrom(startLine, startCol)}
	case '<':
		if next, size := l.peekRune(); next == '=' {
			if after, _ := l.peekRuneAt(size); after == '>' {
				l.nextRune()
				l.nextRune()
				return token.Token{Kind: token.IFF, Literal: "<=>", Span: l.spanFrom(startLine, startCol)}
			}
			l.nextRune()
			return token.Token{Kind: token.LE, Literal: "<=", Span: l.spanFrom(startLine, startCol)}
		}
		return token.Token{Kind: token.LT, Literal: "<", Span: l.spanFrom(startLine, startCol)}
	case '>':
		if next, _ := l.peekRune(); next == '=' {
			l.nextRune()
			return token.Token{Kind: token.GE, Literal: ">=", Span: l.spanFrom(startLine, startCol)}
		}
		return token.Token{Kind: token.GT, Literal: ">", Span: l.spanFrom(startLine, startCol)}
	case '&':
		if next, _ := l.peekRune(); next == '&' {
			l.nextRune()
			return token.Token{Kind: token.AND, Literal: "&&", Span: l.spanFrom(startLine, startCol)}
		}
		sp := l.spanFrom(startLine, startCol)
		l.bag.Error("E_LEX_INVALID", sp, "unexpected character '&'; did you mean '&&'?")
		return token.Token{Kind: token.ILLEGAL, Literal: "&", Span: sp}
	case '|':
		if next, _ := l.peekRune(); next == '|' {
			l.nextRune()
			return token.Token{Kind: token.OR, Literal: "||", Span: l.spanFrom(startLine, startCol)}
		}
		return token.Token{Kind: token.PIPE, Literal: "|", Span: l.spanFrom(startLine, startCol)}
	case ':':
		if next, _ := l.peekRune(); next == ':' {
			l.nextRune()
			return token.Token{Kind: token.COLONCOLON, Literal: "::", Span: l.spanFrom(startLine, startCol)}
		}
		return token.Token{Kind: token.COLON, Literal: ":", Span: l.spanFrom(startLine, startCol)}
	case ',':
		return token.Token{Kind: token.COMMA, Literal: ",", Span: l.spanFrom(startLine, startCol)}
	case ';':
		return token.Token{Kind: token.SEMI, Literal: ";", Span: l.spanFrom(startLine, startCol)}
	case '.':
		if next, size := l.peekRune(); next == '.' {
			if after, _ := l.peekRuneAt(size); after == '=' {
				l.nextRune()
				l.nextRune()
				return token.Token{Kind: token.DOTDOTEQ, Literal: "..=", Span: l.spanFrom(startLine, startCol)}
			}
			l.nextRune()
			return token.Token{Kind: token.DOTDOT, Literal: "..", Span: l.spanFrom(startLine, startCol)}
		}
		return token.Token{Kind: token.DOT, Literal: ".", Span: l.spanFrom(startLine, startCol)}
	case '(':
		return token.Token{Kind: token.LPAREN, Literal: "(", Span: l.spanFrom(startLine, startCol)}
	case ')':
		return token.Token{Kind: token.RPAREN, Literal: ")", Span: l.spanFrom(startLine, startCol)}
	case '[':
		return token.Token{Kind: token.LBRACKET, Literal: "[", Span: l.spanFrom(startLine, startCol)}
	case ']':
		return token.Token{Kind: token.RBRACKET, Literal: "]", Span: l.spanFrom(startLine, startCol)}
	case '{':
		return token.Token{Kind: token.LBRACE, Literal: "{", Span: l.spanFrom(startLine, startCol)}
	case '}':
		return token.Token{Kind: token.RBRACE, Literal: "}", Span: l.spanFrom(startLine, startCol)}
	case '#':
		if next, _ := l.peekRune(); next == '{' {
			l.nextRune()
			return token.Token{Kind: token.HASH_LBRACE, Literal: "#{", Span: l.spanFrom(startLine, startCol)}
		}
		sp := l.spanFrom(startLine, startCol)
		l.bag.Error("E_LEX_INVALID", sp, "unexpected character '#'; did you mean '#{'?")
		return token.Token{Kind: token.ILLEGAL, Literal: "#", Span: sp}
	default:
		sp := l.spanFrom(startLine, startCol)
		l.bag.Error("E_LEX_INVALID", sp, fmt.Sprintf("unexpected character %q", r))
		return token.Token{Kind: token.ILLEGAL, Literal: string(r), Span: sp}
	}
}

func (l *Lexer) scanIdent(startLine, startCol int) token.Token {
	startPos := l.pos
	l.nextRune()
	for !l.eof() {
		r, _ := l.peekRune()
		if !isIdentPart(r) {
			break
		}
		l.nextRune()
	}
	lit := l.src[startPos:l.pos]
	kind := token.LookupIdent(lit)
	return token.Token{Kind: kind, Literal: lit, Span: l.spanFrom(startLine, startCol)}
}

func (l *Lexer) scanNumber(startLine, startCol int) token.Token {
	startPos := l.pos
	first, _ := l.peekRune()

	// Check 0x / 0b prefixes
	if first == '0' && l.pos+1 < len(l.src) {
		next := l.src[l.pos+1]
		if next == 'x' || next == 'X' {
			l.nextRune() // 0
			l.nextRune() // x
			digits := 0
			for !l.eof() {
				r, _ := l.peekRune()
				if isHexDigit(r) {
					digits++
					l.nextRune()
				} else if r == '_' {
					l.nextRune()
				} else {
					break
				}
			}
			lit := l.src[startPos:l.pos]
			sp := l.spanFrom(startLine, startCol)
			if digits == 0 {
				l.bag.Error("E_LEX_INVALID", sp, fmt.Sprintf("invalid hexadecimal literal %q", lit))
				return token.Token{Kind: token.ILLEGAL, Literal: lit, Span: sp}
			}
			return token.Token{Kind: token.INT, Literal: lit, Span: sp}
		}
		if next == 'b' || next == 'B' {
			l.nextRune() // 0
			l.nextRune() // b
			digits := 0
			for !l.eof() {
				r, _ := l.peekRune()
				if r == '0' || r == '1' {
					digits++
					l.nextRune()
				} else if r == '_' {
					l.nextRune()
				} else {
					break
				}
			}
			lit := l.src[startPos:l.pos]
			sp := l.spanFrom(startLine, startCol)
			if digits == 0 {
				l.bag.Error("E_LEX_INVALID", sp, fmt.Sprintf("invalid binary literal %q", lit))
				return token.Token{Kind: token.ILLEGAL, Literal: lit, Span: sp}
			}
			return token.Token{Kind: token.INT, Literal: lit, Span: sp}
		}
	}

	// Decimal integer digits
	for !l.eof() {
		r, _ := l.peekRune()
		if (r >= '0' && r <= '9') || r == '_' {
			l.nextRune()
		} else {
			break
		}
	}

	kind := token.INT

	// Fractional part: only consume '.' if followed by an ASCII digit
	// (so `1..10` lexes as INT, DOTDOT, INT).
	if r, size := l.peekRune(); r == '.' {
		if after, _ := l.peekRuneAt(size); after >= '0' && after <= '9' {
			kind = token.DEC
			l.nextRune() // '.'
			for !l.eof() {
				c, _ := l.peekRune()
				if (c >= '0' && c <= '9') || c == '_' {
					l.nextRune()
				} else {
					break
				}
			}
		}
	}

	// Optional exponent part
	if r, _ := l.peekRune(); r == 'e' || r == 'E' {
		kind = token.DEC
		l.nextRune()
		if sign, _ := l.peekRune(); sign == '+' || sign == '-' {
			l.nextRune()
		}
		expDigits := 0
		for !l.eof() {
			c, _ := l.peekRune()
			if c >= '0' && c <= '9' {
				expDigits++
				l.nextRune()
			} else if c == '_' {
				l.nextRune()
			} else {
				break
			}
		}
		if expDigits == 0 {
			lit := l.src[startPos:l.pos]
			sp := l.spanFrom(startLine, startCol)
			l.bag.Error("E_LEX_INVALID", sp, fmt.Sprintf("invalid numeric exponent in %q", lit))
			return token.Token{Kind: token.ILLEGAL, Literal: lit, Span: sp}
		}
	}

	// Optional explicit IEEE-754 float suffix 'f'
	if r, _ := l.peekRune(); r == 'f' {
		l.nextRune()
		kind = token.FLOAT
	}

	lit := l.src[startPos:l.pos]
	return token.Token{Kind: kind, Literal: lit, Span: l.spanFrom(startLine, startCol)}
}

func (l *Lexer) scanString(startLine, startCol int) token.Token {
	l.nextRune() // opening '"'
	var sb strings.Builder
	for !l.eof() {
		r, size := l.peekRune()
		if r == utf8.RuneError && size == 1 {
			badLine, badCol := l.line, l.col
			l.nextRune()
			l.bag.Error("E_LEX_INVALID", l.spanFrom(badLine, badCol), "invalid UTF-8 byte sequence in string literal")
			continue
		}
		if r == '"' {
			l.nextRune()
			return token.Token{
				Kind:    token.STRING,
				Literal: sb.String(),
				Span:    l.spanFrom(startLine, startCol),
			}
		}
		if r == '\n' || r == '\r' {
			sp := l.spanFrom(startLine, startCol)
			l.bag.Error("E_LEX_INVALID", sp, "unterminated string literal")
			return token.Token{Kind: token.ILLEGAL, Literal: sb.String(), Span: sp}
		}
		if r == '\\' {
			escLine, escCol := l.line, l.col
			l.nextRune() // consume '\'
			if l.eof() {
				sp := l.spanFrom(startLine, startCol)
				l.bag.Error("E_LEX_INVALID", sp, "unterminated string escape")
				return token.Token{Kind: token.ILLEGAL, Literal: sb.String(), Span: sp}
			}
			esc := l.nextRune()
			switch esc {
			case 'n':
				sb.WriteByte('\n')
			case 'r':
				sb.WriteByte('\r')
			case 't':
				sb.WriteByte('\t')
			case '\\':
				sb.WriteByte('\\')
			case '"':
				sb.WriteByte('"')
			case '0':
				sb.WriteByte(0)
			case 'x':
				val, ok := l.scanHexEscape(2)
				if !ok {
					l.bag.Error("E_LEX_INVALID", l.spanFrom(escLine, escCol), "invalid \\x escape sequence")
				} else {
					sb.WriteByte(byte(val))
				}
			case 'u':
				val, ok := l.scanHexEscape(4)
				if !ok || !utf8.ValidRune(rune(val)) {
					l.bag.Error("E_LEX_INVALID", l.spanFrom(escLine, escCol), "invalid \\u escape sequence")
				} else {
					sb.WriteRune(rune(val))
				}
			default:
				l.bag.Error("E_LEX_INVALID", l.spanFrom(escLine, escCol), fmt.Sprintf("unknown escape sequence \\%c", esc))
				sb.WriteRune(esc)
			}
			continue
		}
		sb.WriteRune(l.nextRune())
	}

	sp := l.spanFrom(startLine, startCol)
	l.bag.Error("E_LEX_INVALID", sp, "unterminated string literal")
	return token.Token{Kind: token.ILLEGAL, Literal: sb.String(), Span: sp}
}

func (l *Lexer) scanHexEscape(count int) (int64, bool) {
	if l.pos+count > len(l.src) {
		return 0, false
	}
	var hexStr strings.Builder
	for i := 0; i < count; i++ {
		r, _ := l.peekRune()
		if !isHexDigit(r) {
			return 0, false
		}
		hexStr.WriteRune(l.nextRune())
	}
	val, err := strconv.ParseInt(hexStr.String(), 16, 64)
	if err != nil {
		return 0, false
	}
	return val, true
}

func isIdentStart(r rune) bool {
	return (r >= 'a' && r <= 'z') || (r >= 'A' && r <= 'Z') || r == '_'
}

func isIdentPart(r rune) bool {
	return isIdentStart(r) || (r >= '0' && r <= '9')
}

func isHexDigit(r rune) bool {
	return (r >= '0' && r <= '9') || (r >= 'a' && r <= 'f') || (r >= 'A' && r <= 'F')
}
