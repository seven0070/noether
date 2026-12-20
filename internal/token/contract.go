package token

import "noether/internal/diag"

// Kind identifies a lexical token class.
type Kind int

const (
	EOF Kind = iota
	ILLEGAL
	SEMI

	// Literals & identifiers
	IDENT
	INT
	DEC
	FLOAT
	STRING
	BOOL
	PROOF_STATUS

	// Operators & delimiters
	ARROW       // ->
	FAT_ARROW   // =>
	IFF         // <=>
	AND         // &&
	OR          // ||
	EQ          // ==
	NEQ         // !=
	LT          // <
	LE          // <=
	GT          // >
	GE          // >=
	DOTDOT      // ..
	DOTDOTEQ    // ..=
	PLUS        // +
	MINUS       // -
	STAR        // *
	SLASH       // /
	PERCENT     // %
	CARET       // ^
	BANG        // !
	ASSIGN      // =
	COLON       // :
	COMMA       // ,
	DOT         // .
	COLONCOLON  // ::
	LPAREN      // (
	RPAREN      // )
	LBRACKET    // [
	RBRACKET    // ]
	LBRACE      // {
	RBRACE      // }
	HASH_LBRACE // #{
	PIPE        // |

	// Keywords
	keywordStart
	MODULE
	IMPORT
	AS
	PUB
	LET
	MUT
	CONST
	FN
	TYPE
	DIMENSION
	UNIT
	MATCH
	IF
	ELSE
	WHILE
	FOR
	IN
	BREAK
	CONTINUE
	RETURN
	SYM
	LAGRANGIAN
	HAMILTONIAN
	THEOREM
	PROVE
	CHECK
	CERTIFY
	SOLVE
	SIMULATE
	SAT
	CSP
	BY
	TO
	WHERE
	REQUIRES
	ENSURES
	INVARIANT
	DECREASES
	FORALL
	EXISTS
	keywordEnd
)

// Token pairs a Kind with its raw lexeme and source Span.
type Token struct {
	Kind    Kind
	Literal string
	Span    diag.Span
}

var kindNames = [...]string{
	EOF:          "EOF",
	ILLEGAL:      "ILLEGAL",
	SEMI:         ";",
	IDENT:        "IDENT",
	INT:          "INT",
	DEC:          "DEC",
	FLOAT:        "FLOAT",
	STRING:       "STRING",
	BOOL:         "BOOL",
	PROOF_STATUS: "PROOF_STATUS",

	ARROW:       "->",
	FAT_ARROW:   "=>",
	IFF:         "<=>",
	AND:         "&&",
	OR:          "||",
	EQ:          "==",
	NEQ:         "!=",
	LT:          "<",
	LE:          "<=",
	GT:          ">",
	GE:          ">=",
	DOTDOT:      "..",
	DOTDOTEQ:    "..=",
	PLUS:        "+",
	MINUS:       "-",
	STAR:        "*",
	SLASH:       "/",
	PERCENT:     "%",
	CARET:       "^",
	BANG:        "!",
	ASSIGN:      "=",
	COLON:       ":",
	COMMA:       ",",
	DOT:         ".",
	COLONCOLON:  "::",
	LPAREN:      "(",
	RPAREN:      ")",
	LBRACKET:    "[",
	RBRACKET:    "]",
	LBRACE:      "{",
	RBRACE:      "}",
	HASH_LBRACE: "#{",
	PIPE:        "|",

	MODULE:      "module",
	IMPORT:      "import",
	AS:          "as",
	PUB:         "pub",
	LET:         "let",
	MUT:         "mut",
	CONST:       "const",
	FN:          "fn",
	TYPE:        "type",
	DIMENSION:   "dimension",
	UNIT:        "unit",
	MATCH:       "match",
	IF:          "if",
	ELSE:        "else",
	WHILE:       "while",
	FOR:         "for",
	IN:          "in",
	BREAK:       "break",
	CONTINUE:    "continue",
	RETURN:      "return",
	SYM:         "sym",
	LAGRANGIAN:  "lagrangian",
	HAMILTONIAN: "hamiltonian",
	THEOREM:     "theorem",
	PROVE:       "prove",
	CHECK:       "check",
	CERTIFY:     "certify",
	SOLVE:       "solve",
	SIMULATE:    "simulate",
	SAT:         "sat",
	CSP:         "csp",
	BY:          "by",
	TO:          "to",
	WHERE:       "where",
	REQUIRES:    "requires",
	ENSURES:     "ensures",
	INVARIANT:   "invariant",
	DECREASES:   "decreases",
	FORALL:      "forall",
	EXISTS:      "exists",
}

func (k Kind) String() string {
	if k >= 0 && int(k) < len(kindNames) && kindNames[k] != "" {
		return kindNames[k]
	}
	return "UNKNOWN_TOKEN"
}

var keywords = map[string]Kind{
	"module":      MODULE,
	"import":      IMPORT,
	"as":          AS,
	"pub":         PUB,
	"let":         LET,
	"mut":         MUT,
	"const":       CONST,
	"fn":          FN,
	"type":        TYPE,
	"dimension":   DIMENSION,
	"unit":        UNIT,
	"match":       MATCH,
	"if":          IF,
	"else":        ELSE,
	"while":       WHILE,
	"for":         FOR,
	"in":          IN,
	"break":       BREAK,
	"continue":    CONTINUE,
	"return":      RETURN,
	"sym":         SYM,
	"lagrangian":  LAGRANGIAN,
	"hamiltonian": HAMILTONIAN,
	"theorem":     THEOREM,
	"prove":       PROVE,
	"check":       CHECK,
	"certify":     CERTIFY,
	"solve":       SOLVE,
	"simulate":    SIMULATE,
	"sat":         SAT,
	"csp":         CSP,
	"by":          BY,
	"to":          TO,
	"where":       WHERE,
	"requires":    REQUIRES,
	"ensures":     ENSURES,
	"invariant":   INVARIANT,
	"decreases":   DECREASES,
	"forall":      FORALL,
	"exists":      EXISTS,
	"true":        BOOL,
	"false":       BOOL,
}

var proofStatuses = map[string]bool{
	"PROVED":    true,
	"REFUTED":   true,
	"CERTIFIED": true,
	"BOUNDED":   true,
	"CHECKED":   true,
	"UNKNOWN":   true,
}

// LookupIdent returns the keyword, BOOL, or PROOF_STATUS Kind for ident, or IDENT otherwise.
func LookupIdent(ident string) Kind {
	if tok, ok := keywords[ident]; ok {
		return tok
	}
	if proofStatuses[ident] {
		return PROOF_STATUS
	}
	return IDENT
}

// IsProofStatus reports whether s is a canonical ProofStatus literal.
func IsProofStatus(s string) bool {
	return proofStatuses[s]
}

// IsKeyword reports whether k is a reserved keyword token (excluding BOOL/PROOF_STATUS literals).
func IsKeyword(k Kind) bool {
	return k > keywordStart && k < keywordEnd
}
