package token

import "testing"

func TestLookupIdentKeywords(t *testing.T) {
	cases := map[string]Kind{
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

	for ident, want := range cases {
		if got := LookupIdent(ident); got != want {
			t.Errorf("LookupIdent(%q) = %v (%d), want %v (%d)", ident, got, got, want, want)
		}
		if gotStr := want.String(); gotStr == "" || gotStr == "UNKNOWN_TOKEN" {
			t.Errorf("Kind(%d).String() = %q", want, gotStr)
		}
	}
}

func TestLookupIdentProofStatusesAndIdents(t *testing.T) {
	statuses := []string{"PROVED", "REFUTED", "CERTIFIED", "BOUNDED", "CHECKED", "UNKNOWN"}
	for _, s := range statuses {
		if got := LookupIdent(s); got != PROOF_STATUS {
			t.Errorf("LookupIdent(%q) = %v, want PROOF_STATUS", s, got)
		}
		if !IsProofStatus(s) {
			t.Errorf("IsProofStatus(%q) = false, want true", s)
		}
	}

	idents := []string{"x", "foo_bar", "proved", "test", "bench", "diff", "Qty"}
	for _, id := range idents {
		if got := LookupIdent(id); got != IDENT {
			t.Errorf("LookupIdent(%q) = %v, want IDENT", id, got)
		}
		if IsProofStatus(id) {
			t.Errorf("IsProofStatus(%q) = true, want false", id)
		}
	}
}

func TestOperatorStrings(t *testing.T) {
	ops := map[Kind]string{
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
		SEMI:        ";",
		LPAREN:      "(",
		RPAREN:      ")",
		LBRACKET:    "[",
		RBRACKET:    "]",
		LBRACE:      "{",
		RBRACE:      "}",
		HASH_LBRACE: "#{",
		PIPE:        "|",
	}

	for k, want := range ops {
		if got := k.String(); got != want {
			t.Errorf("Kind(%d).String() = %q, want %q", k, got, want)
		}
	}
}
