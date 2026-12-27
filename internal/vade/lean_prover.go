package vade

import (
	"bufio"
	"bytes"
	"context"
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"net/http"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"strings"
	"sync"
	"time"
	"unicode"
	"unicode/utf8"
)

// LeanConjecture specifies a conjecture for the Stair 5 Lean 4 theorem & lemma engine.
type LeanConjecture struct {
	Name               string `json:"name"`
	Statement          string `json:"statement"`
	Domain             string `json:"domain,omitempty"`
	MaxAttempts        int    `json:"max_attempts,omitempty"`
	SkipCounterexample bool   `json:"skip_counterexample,omitempty"`
	MaxContextLemmas   int    `json:"max_context_lemmas,omitempty"`
}

// VerifiedLemma records a Lean 4 kernel-verified lemma stored in LemmaLibrary.
type VerifiedLemma struct {
	Name       string `json:"name"`
	Statement  string `json:"statement"`
	Domain     string `json:"domain,omitempty"`
	ProofBody  string `json:"proof_body"`
	Axioms     string `json:"axioms"`
	LeanPath   string `json:"lean_path,omitempty"`
	VerifiedAt string `json:"verified_at"`
	ElapsedMs  int64  `json:"elapsed_ms"`
}

// LeanProofOutcome summarizes the result of ProveConjectureLoop.
type LeanProofOutcome struct {
	Name              string   `json:"name"`
	Statement         string   `json:"statement"`
	Domain            string   `json:"domain,omitempty"`
	EpistemicStatus   string   `json:"epistemic_status"` // "PROVED" | "REFUTED" | "UNKNOWN"
	VerifiedByLean    bool     `json:"verified_by_lean"`
	Axioms            string   `json:"axioms,omitempty"`
	Counterexample    string   `json:"counterexample,omitempty"`
	Decomposed        bool     `json:"decomposed,omitempty"`
	SubLemmas         []string `json:"sub_lemmas,omitempty"`
	RefutedSubLemmas  []string `json:"refuted_sub_lemmas,omitempty"`
	TreeBranchesTried int      `json:"tree_branches_tried,omitempty"`
	AbsorbedLemmas    []string `json:"absorbed_lemmas,omitempty"`
	BlockedRepeats    int      `json:"blocked_repeats,omitempty"`
	StoppedEarly      bool     `json:"stopped_early,omitempty"`
	StopReason        string   `json:"stop_reason,omitempty"`
	Attempts          int      `json:"attempts"`
	UsedLemmas        []string `json:"used_lemmas,omitempty"`
	LeanPath          string   `json:"lean_path,omitempty"`
	LastError         string   `json:"last_error,omitempty"`
	ElapsedMs         int64    `json:"elapsed_ms"`
}

// LemmaLibrary stores verified Lean 4 lemmas in insertion order with unique,
// non-shadowing valid names and JSONL persistence.
type LemmaLibrary struct {
	mu     sync.RWMutex
	lemmas []VerifiedLemma
	byName map[string]int
}

// NewLemmaLibrary creates an empty LemmaLibrary.
func NewLemmaLibrary() *LemmaLibrary {
	return &LemmaLibrary{
		byName: make(map[string]int),
	}
}

// Has reports whether a lemma with name already exists in the library.
func (lib *LemmaLibrary) Has(name string) bool {
	lib.mu.RLock()
	defer lib.mu.RUnlock()
	_, ok := lib.byName[name]
	return ok
}

// Add validates and appends a verified lemma, enforcing unique non-shadowing valid names.
func (lib *LemmaLibrary) Add(lemma VerifiedLemma) error {
	if err := ValidateLeanIdent(lemma.Name); err != nil {
		return fmt.Errorf("invalid lemma name %q: %w", lemma.Name, err)
	}
	if err := ValidateLeanStatement(lemma.Statement); err != nil {
		return fmt.Errorf("invalid lemma statement for %q: %w", lemma.Name, err)
	}
	if strings.TrimSpace(lemma.ProofBody) != "" {
		if err := VerifyCandidateProofBody(lemma.ProofBody); err != nil {
			return fmt.Errorf("invalid lemma proof body for %q: %w", lemma.Name, err)
		}
	}

	lib.mu.Lock()
	defer lib.mu.Unlock()
	if _, exists := lib.byName[lemma.Name]; exists {
		return fmt.Errorf("duplicate lemma name %q (shadowing forbidden)", lemma.Name)
	}
	lib.byName[lemma.Name] = len(lib.lemmas)
	lib.lemmas = append(lib.lemmas, lemma)
	return nil
}

// All returns a copy of all verified lemmas in insertion order.
func (lib *LemmaLibrary) All() []VerifiedLemma {
	lib.mu.RLock()
	defer lib.mu.RUnlock()
	out := make([]VerifiedLemma, len(lib.lemmas))
	copy(out, lib.lemmas)
	return out
}

// Names returns all lemma names in insertion order.
func (lib *LemmaLibrary) Names() []string {
	lib.mu.RLock()
	defer lib.mu.RUnlock()
	out := make([]string, len(lib.lemmas))
	for i, l := range lib.lemmas {
		out[i] = l.Name
	}
	return out
}

// Preamble emits all prior verified theorems in insertion order as Lean 4 source.
func (lib *LemmaLibrary) Preamble() string {
	lib.mu.RLock()
	defer lib.mu.RUnlock()
	var sb strings.Builder
	for _, l := range lib.lemmas {
		sb.WriteString(renderLeanTheorem(l.Name, l.Statement, l.ProofBody))
		sb.WriteByte('\n')
	}
	return EnsureCoreDefs(sb.String())
}

// SaveJSONL persists all verified lemmas to path as newline-delimited JSON.
func (lib *LemmaLibrary) SaveJSONL(path string) error {
	if err := os.MkdirAll(filepath.Dir(path), 0o755); err != nil {
		return fmt.Errorf("vade: mkdir lemma library dir: %w", err)
	}
	lemmas := lib.All()
	var buf bytes.Buffer
	for _, l := range lemmas {
		b, err := json.Marshal(l)
		if err != nil {
			return fmt.Errorf("vade: marshal lemma %q: %w", l.Name, err)
		}
		buf.Write(b)
		buf.WriteByte('\n')
	}
	if err := os.WriteFile(path, buf.Bytes(), 0o644); err != nil {
		return fmt.Errorf("vade: write lemma library %q: %w", path, err)
	}
	return nil
}

// LoadJSONL reads verified lemmas from path and replaces the library contents after validating all entries.
func (lib *LemmaLibrary) LoadJSONL(path string) error {
	f, err := os.Open(path)
	if err != nil {
		return fmt.Errorf("vade: open lemma library %q: %w", path, err)
	}
	defer f.Close()

	var loaded []VerifiedLemma
	byName := make(map[string]int)
	sc := bufio.NewScanner(f)
	sc.Buffer(make([]byte, 64*1024), 16*1024*1024)
	lineNo := 0
	for sc.Scan() {
		lineNo++
		txt := strings.TrimSpace(sc.Text())
		if txt == "" {
			continue
		}
		var l VerifiedLemma
		if err := json.Unmarshal([]byte(txt), &l); err != nil {
			return fmt.Errorf("vade: lemma library line %d invalid JSON: %w", lineNo, err)
		}
		if err := ValidateLeanIdent(l.Name); err != nil {
			return fmt.Errorf("vade: lemma library line %d invalid name %q: %w", lineNo, l.Name, err)
		}
		if err := ValidateLeanStatement(l.Statement); err != nil {
			return fmt.Errorf("vade: lemma library line %d invalid statement: %w", lineNo, err)
		}
		if strings.TrimSpace(l.ProofBody) != "" {
			if err := VerifyCandidateProofBody(l.ProofBody); err != nil {
				return fmt.Errorf("vade: lemma library line %d invalid proof body: %w", lineNo, err)
			}
		}
		if _, dup := byName[l.Name]; dup {
			return fmt.Errorf("vade: lemma library line %d duplicate name %q", lineNo, l.Name)
		}
		byName[l.Name] = len(loaded)
		loaded = append(loaded, l)
	}
	if err := sc.Err(); err != nil {
		return fmt.Errorf("vade: scan lemma library: %w", err)
	}

	lib.mu.Lock()
	defer lib.mu.Unlock()
	lib.lemmas = loaded
	lib.byName = byName
	return nil
}

var (
	reLeanIdent     = regexp.MustCompile(`\A[A-Za-z_][A-Za-z0-9_]*\z`)
	reLeanQualIdent = regexp.MustCompile(`\A[A-Za-z_][A-Za-z0-9_]*(\.[A-Za-z_][A-Za-z0-9_]*)*\z`)
	reLeanPrefix    = regexp.MustCompile(`\bLean\s*\.`)
	reHashIdent     = regexp.MustCompile(`#\s*[A-Za-z_]`)
	reWordToken     = regexp.MustCompile(`[A-Za-z0-9_]+`)
	allowedAxioms   = map[string]bool{
		"propext":          true,
		"Classical.choice": true,
		"Quot.sound":       true,
	}
	forbiddenProofTokens = map[string]bool{
		"sorry":              true,
		"sorryAx":            true,
		"admit":              true,
		"native_decide":      true,
		"axiom":              true,
		"constant":           true,
		"unsafe":             true,
		"implemented_by":     true,
		"extern":             true,
		"run_tac":            true,
		"run_cmd":            true,
		"run_meta":           true,
		"elab":               true,
		"elab_rules":         true,
		"macro":              true,
		"macro_rules":        true,
		"syntax":             true,
		"declare_syntax_cat": true,
		"notation":           true,
		"infix":              true,
		"infixl":             true,
		"infixr":             true,
		"prefix":             true,
		"postfix":            true,
		"set_option":         true,
		"attribute":          true,
		"local":              true,
		"scoped":             true,
		"open":               true,
		"export":             true,
		"import":             true,
		"namespace":          true,
		"section":            true,
		"end":                true,
		"variable":           true,
		"inductive":          true,
		"coinductive":        true,
		"structure":          true,
		"class":              true,
		"instance":           true,
		"opaque":             true,
		"partial":            true,
		"noncomputable":      true,
		"abbrev":             true,
		"theorem":            true,
		"lemma":              true,
		"def":                true,
		"example":            true,
		"deriving":           true,
		"initialize":         true,
		"builtin_initialize": true,
		"csimp":              true,
		"where":              true,
	}
)

// ValidateLeanIdent strictly validates a Lean identifier against ^[A-Za-z_][A-Za-z0-9_]*$.
func ValidateLeanIdent(name string) error {
	if !reLeanIdent.MatchString(name) {
		return fmt.Errorf("identifier %q must match ^[A-Za-z_][A-Za-z0-9_]*$", name)
	}
	return nil
}

// ValidateLeanQualifiedIdent strictly validates a dot-separated Lean symbol name
// such as `Noether.Rado.thm_exact` while rejecting whitespace, newlines, and injection.
func ValidateLeanQualifiedIdent(name string) error {
	if !reLeanQualIdent.MatchString(name) {
		return fmt.Errorf("qualified identifier %q must match ^[A-Za-z_][A-Za-z0-9_]*(\\.[A-Za-z_][A-Za-z0-9_]*)*$", name)
	}
	return nil
}

// StripLeanComments runs a single-pass Lean 4 lexer that strips nested block
// comments (/- /- -/ -/) and line comments (-- to \n), tracks string literals
// with backslash escapes (replacing string contents with ""), and rejects
// unclosed block comments, unclosed strings, and guillemets (« / »).
func StripLeanComments(src string) (string, error) {
	if strings.ContainsRune(src, '«') || strings.ContainsRune(src, '»') {
		return "", errors.New("guillemets (« / ») are forbidden in Lean source")
	}

	var out strings.Builder
	out.Grow(len(src))

	n := len(src)
	blockDepth := 0
	inLineComment := false
	inString := false

	for i := 0; i < n; {
		if inLineComment {
			if src[i] == '\n' {
				inLineComment = false
				out.WriteByte('\n')
			}
			i++
			continue
		}

		if blockDepth > 0 {
			if i+1 < n && src[i] == '/' && src[i+1] == '-' {
				blockDepth++
				i += 2
				continue
			}
			if i+1 < n && src[i] == '-' && src[i+1] == '/' {
				blockDepth--
				i += 2
				if blockDepth == 0 {
					out.WriteByte(' ')
				}
				continue
			}
			if src[i] == '\n' {
				out.WriteByte('\n')
			}
			i++
			continue
		}

		if inString {
			if src[i] == '\\' {
				if i+1 >= n {
					return "", errors.New("unclosed Lean string literal")
				}
				i += 2
				continue
			}
			if src[i] == '"' {
				inString = false
				out.WriteByte('"')
				i++
				continue
			}
			i++
			continue
		}

		// Normal code state.
		if src[i] == '"' {
			inString = true
			out.WriteByte('"')
			i++
			continue
		}
		if i+1 < n && src[i] == '-' && src[i+1] == '-' {
			inLineComment = true
			i += 2
			continue
		}
		if i+1 < n && src[i] == '/' && src[i+1] == '-' {
			blockDepth = 1
			i += 2
			continue
		}
		out.WriteByte(src[i])
		i++
	}

	if inString {
		return "", errors.New("unclosed Lean string literal")
	}
	if blockDepth > 0 {
		return "", errors.New("unclosed Lean block comment")
	}
	return out.String(), nil
}

var reLetRecKeyword = regexp.MustCompile(`\blet\s+rec\b`)

// statementContainsLetRec reports whether stmt contains an inline `let rec`
// recursive definition, which Lean 4 requires to be elaborated in an `abbrev`
// before a `theorem` header so `elabLetRecsToLift` resolves all metavariables.
func statementContainsLetRec(stmt string) bool {
	return reLetRecKeyword.MatchString(stmt)
}

var (
	allowedDerivingClasses = map[string]bool{
		"Repr":        true,
		"DecidableEq": true,
		"BEq":         true,
	}
	reDerivingLine = regexp.MustCompile(`\Aderiving\s+[A-Za-z_][A-Za-z0-9_]*(\s*,\s*[A-Za-z_][A-Za-z0-9_]*)*\z`)
)

// SplitStatementLeadingDecls extracts leading pure-data `inductive ... where`
// and `structure ... where` declarations from a Lean 4 theorem statement.
// When stmt has no leading `inductive` or `structure` declarations, it returns
// (nil, stmt) unchanged. Each extracted declaration preserves its relative
// indentation dedented to column 0.
func SplitStatementLeadingDecls(stmt string) (decls []string, body string) {
	norm := strings.ReplaceAll(stmt, "\r\n", "\n")
	norm = strings.ReplaceAll(norm, "\r", "\n")
	lines := strings.Split(norm, "\n")

	i := 0
	for i < len(lines) && strings.TrimSpace(lines[i]) == "" {
		i++
	}
	if i >= len(lines) {
		return nil, stmt
	}
	firstTrim := strings.TrimSpace(lines[i])
	if !strings.HasPrefix(firstTrim, "inductive ") && !strings.HasPrefix(firstTrim, "structure ") {
		return nil, stmt
	}

	for i < len(lines) {
		for i < len(lines) && strings.TrimSpace(lines[i]) == "" {
			i++
		}
		if i >= len(lines) {
			break
		}
		trimmed := strings.TrimSpace(lines[i])
		isInductive := strings.HasPrefix(trimmed, "inductive ")
		isStructure := strings.HasPrefix(trimmed, "structure ")
		if !isInductive && !isStructure {
			break
		}

		headerIndent := leadingIndentWidth(lines[i])
		declLines := []string{strings.TrimRight(lines[i], " \t")}
		i++
		sawDeriving := false

		for i < len(lines) {
			raw := lines[i]
			t := strings.TrimSpace(raw)
			if t == "" {
				// Peek ahead to check whether the declaration continues after blank lines.
				peek := i + 1
				for peek < len(lines) && strings.TrimSpace(lines[peek]) == "" {
					peek++
				}
				if peek >= len(lines) {
					i = peek
					break
				}
				pt := strings.TrimSpace(lines[peek])
				pIndent := leadingIndentWidth(lines[peek])
				if (!sawDeriving && (strings.HasPrefix(pt, "deriving ") || (isInductive && strings.HasPrefix(pt, "|")) || pIndent > headerIndent)) ||
					(sawDeriving && strings.HasPrefix(pt, "|")) {
					i = peek
					continue
				}
				i = peek
				break
			}
			if sawDeriving && !strings.HasPrefix(t, "|") {
				break
			}
			indent := leadingIndentWidth(raw)
			if strings.HasPrefix(t, "deriving ") {
				declLines = append(declLines, strings.TrimRight(raw, " \t"))
				sawDeriving = true
				i++
				continue
			}
			if isInductive && strings.HasPrefix(t, "|") {
				declLines = append(declLines, strings.TrimRight(raw, " \t"))
				i++
				continue
			}
			if indent > headerIndent {
				declLines = append(declLines, strings.TrimRight(raw, " \t"))
				i++
				continue
			}
			break
		}

		for j := range declLines {
			declLines[j] = stripIndentWidth(declLines[j], headerIndent)
		}
		decls = append(decls, strings.Join(declLines, "\n"))
	}

	if len(decls) == 0 {
		return nil, stmt
	}
	body = normalizeLayoutSensitiveStatement(lines[i:])
	return decls, body
}

var forbiddenDeclTokens = map[string]bool{
	"mutual":    true,
	"extends":   true,
	"private":   true,
	"protected": true,
	"universe":  true,
	"universes": true,
}

// validatePureDataDecl enforces that a hoisted leading `inductive` or `structure`
// declaration is strictly pure data: no tactic `by`, no `:=` defaults/proofs, no `;`,
// no `@` attributes, no smuggling keywords, at least one constructor/field, and
// optional `deriving` restricted to {Repr, DecidableEq, BEq}.
func validatePureDataDecl(decl string) error {
	if strings.ContainsRune(decl, '@') {
		return errors.New("forbidden `@` attribute in leading declaration")
	}
	lines := strings.Split(decl, "\n")
	if len(lines) == 0 {
		return errors.New("empty leading declaration")
	}
	header := strings.TrimSpace(lines[0])
	isInductive := strings.HasPrefix(header, "inductive ")
	isStructure := strings.HasPrefix(header, "structure ")
	if !isInductive && !isStructure {
		return fmt.Errorf("unsupported leading declaration %q", header)
	}
	kind := "inductive"
	if isStructure {
		kind = "structure"
	}

	headerToks := tokenizeLeanStatement(header)
	if len(headerToks) < 3 || headerToks[0].kind != stmtTokWord || headerToks[0].text != kind {
		return fmt.Errorf("malformed %s declaration header %q", kind, header)
	}
	if headerToks[len(headerToks)-1].kind != stmtTokWord || headerToks[len(headerToks)-1].text != "where" {
		return fmt.Errorf("%s declaration header must end with `where`: %q", kind, header)
	}
	typeName := headerToks[1].text
	if headerToks[1].kind != stmtTokWord || ValidateLeanIdent(typeName) != nil || forbiddenProofTokens[typeName] || forbiddenDeclTokens[typeName] || disallowedLetBinderNames[typeName] {
		return fmt.Errorf("invalid %s type name %q", kind, typeName)
	}
	if len(headerToks) > 2 && headerToks[2].text == "." {
		return fmt.Errorf("qualified %s type name is forbidden", kind)
	}
	for k := 2; k < len(headerToks)-1; k++ {
		tok := headerToks[k]
		if tok.kind == stmtTokAssign || tok.kind == stmtTokSemi {
			return fmt.Errorf("forbidden %q in %s header", tok.text, kind)
		}
		if tok.kind == stmtTokWord && (forbiddenProofTokens[tok.text] || forbiddenDeclTokens[tok.text] || tok.text == "by") {
			return fmt.Errorf("forbidden token %q in %s header", tok.text, kind)
		}
	}

	memberCount := 0
	sawDeriving := false
	for li := 1; li < len(lines); li++ {
		t := strings.TrimSpace(lines[li])
		if t == "" {
			continue
		}
		if sawDeriving {
			return fmt.Errorf("unexpected trailing line after `deriving` in %s %q", kind, typeName)
		}
		if strings.HasPrefix(t, "deriving ") {
			if !reDerivingLine.MatchString(t) {
				return fmt.Errorf("malformed `deriving` clause in %s %q: %q", kind, typeName, t)
			}
			rhs := strings.TrimSpace(strings.TrimPrefix(t, "deriving"))
			for _, cls := range strings.Split(rhs, ",") {
				c := strings.TrimSpace(cls)
				if !allowedDerivingClasses[c] {
					return fmt.Errorf("forbidden deriving class %q in %s %q", c, kind, typeName)
				}
			}
			sawDeriving = true
			continue
		}

		toks := tokenizeLeanStatement(t)
		if len(toks) == 0 {
			continue
		}
		for _, tok := range toks {
			if tok.kind == stmtTokAssign || tok.kind == stmtTokSemi {
				return fmt.Errorf("forbidden %q in %s %q", tok.text, kind, typeName)
			}
			if tok.kind == stmtTokWord && (forbiddenProofTokens[tok.text] || forbiddenDeclTokens[tok.text] || tok.text == "by") {
				return fmt.Errorf("forbidden token %q in %s %q", tok.text, kind, typeName)
			}
		}

		if isInductive {
			if toks[0].text == "|" {
				if len(toks) < 2 || toks[1].kind != stmtTokWord || ValidateLeanIdent(toks[1].text) != nil || forbiddenProofTokens[toks[1].text] || forbiddenDeclTokens[toks[1].text] || disallowedLetBinderNames[toks[1].text] {
					return fmt.Errorf("invalid constructor in inductive %q: %q", typeName, t)
				}
				if len(toks) > 2 && toks[2].text == "." {
					return fmt.Errorf("qualified constructor name is forbidden in inductive %q", typeName)
				}
				memberCount++
			} else if memberCount == 0 {
				return fmt.Errorf("inductive %q member must start with `|`: %q", typeName, t)
			}
		} else {
			if toks[0].text == "|" {
				return fmt.Errorf("unexpected `|` constructor in structure %q", typeName)
			}
			if len(toks) >= 3 && toks[0].kind == stmtTokWord && toks[1].kind == stmtTokColon {
				if ValidateLeanIdent(toks[0].text) != nil || forbiddenProofTokens[toks[0].text] || forbiddenDeclTokens[toks[0].text] || disallowedLetBinderNames[toks[0].text] {
					return fmt.Errorf("invalid field name in structure %q: %q", typeName, t)
				}
				memberCount++
			} else if memberCount == 0 {
				return fmt.Errorf("structure %q field must be `<name> : <type>`: %q", typeName, t)
			}
		}
	}

	if memberCount == 0 {
		return fmt.Errorf("%s %q must declare at least one %s", kind, typeName, map[bool]string{true: "constructor", false: "field"}[isInductive])
	}
	return nil
}

// ValidateLeanStatement validates a locked single- or multi-line Lean theorem proposition.
func ValidateLeanStatement(stmt string) error {
	norm := strings.ReplaceAll(stmt, "\r\n", "\n")
	if strings.TrimSpace(norm) == "" {
		return errors.New("empty Lean statement")
	}
	for i := 0; i < len(norm); i++ {
		b := norm[i]
		if b == '\r' || b == '\v' || b == '\f' || b == 0 {
			return fmt.Errorf("forbidden control character 0x%02x in statement", b)
		}
		if b < 0x20 && b != '\t' && b != '\n' {
			return fmt.Errorf("forbidden control character 0x%02x in statement", b)
		}
	}

	stripped, err := StripLeanComments(norm)
	if err != nil {
		return fmt.Errorf("statement lexical check failed: %w", err)
	}
	if hasCommentMarkerOutsideStrings(norm) {
		return errors.New("comments are forbidden in theorem statements")
	}
	if err := checkBalancedDelimiters(stripped); err != nil {
		return err
	}
	if strings.ContainsRune(stripped, '#') {
		return errors.New("forbidden `#` in theorem statement")
	}
	if reLeanPrefix.MatchString(stripped) {
		return errors.New("forbidden `Lean.` reference in theorem statement")
	}

	decls, body := SplitStatementLeadingDecls(stripped)
	for _, decl := range decls {
		if err := validatePureDataDecl(decl); err != nil {
			return err
		}
	}
	if strings.TrimSpace(body) == "" {
		return errors.New("empty Lean statement body after leading declarations")
	}
	for _, tok := range reWordToken.FindAllString(body, -1) {
		if forbiddenProofTokens[tok] || tok == "mutual" {
			return fmt.Errorf("forbidden token %q in theorem statement", tok)
		}
	}
	if err := validateLeanLetBindings(body); err != nil {
		return err
	}
	return nil
}

type stmtTokKind int

const (
	stmtTokWord stmtTokKind = iota
	stmtTokAssign
	stmtTokSemi
	stmtTokColon
	stmtTokOpen
	stmtTokClose
	stmtTokOther
)

type stmtTok struct {
	kind          stmtTokKind
	text          string
	newlineBefore bool
}

var disallowedLetBinderNames = map[string]bool{
	"rec": true, "mut": true, "in": true, "fun": true, "let": true,
	"by": true, "if": true, "then": true, "else": true, "match": true,
	"with": true, "have": true, "show": true, "from": true, "do": true,
	"return": true, "forall": true, "exists": true,
}

func tokenizeLeanStatement(s string) []stmtTok {
	var toks []stmtTok
	n := len(s)
	nl := false
	for i := 0; i < n; {
		r, sz := utf8.DecodeRuneInString(s[i:])
		if r == '\n' {
			nl = true
			i += sz
			continue
		}
		if unicode.IsSpace(r) {
			i += sz
			continue
		}
		if i+1 < n {
			two := s[i : i+2]
			switch two {
			case ":=":
				toks = append(toks, stmtTok{kind: stmtTokAssign, text: ":=", newlineBefore: nl})
				nl = false
				i += 2
				continue
			case "->", "=>":
				toks = append(toks, stmtTok{kind: stmtTokOther, text: two, newlineBefore: nl})
				nl = false
				i += 2
				continue
			}
		}
		switch s[i] {
		case ';':
			toks = append(toks, stmtTok{kind: stmtTokSemi, text: ";", newlineBefore: nl})
			nl = false
			i++
			continue
		case ':':
			toks = append(toks, stmtTok{kind: stmtTokColon, text: ":", newlineBefore: nl})
			nl = false
			i++
			continue
		case '(', '[', '{':
			toks = append(toks, stmtTok{kind: stmtTokOpen, text: s[i : i+1], newlineBefore: nl})
			nl = false
			i++
			continue
		case ')', ']', '}':
			toks = append(toks, stmtTok{kind: stmtTokClose, text: s[i : i+1], newlineBefore: nl})
			nl = false
			i++
			continue
		}
		if unicode.IsLetter(r) || r == '_' {
			start := i
			i += sz
			for i < n {
				r2, sz2 := utf8.DecodeRuneInString(s[i:])
				if unicode.IsLetter(r2) || unicode.IsDigit(r2) || r2 == '_' || r2 == '\'' {
					i += sz2
				} else {
					break
				}
			}
			toks = append(toks, stmtTok{kind: stmtTokWord, text: s[start:i], newlineBefore: nl})
			nl = false
			continue
		}
		if unicode.IsDigit(r) {
			start := i
			i += sz
			for i < n {
				r2, sz2 := utf8.DecodeRuneInString(s[i:])
				if unicode.IsDigit(r2) {
					i += sz2
				} else {
					break
				}
			}
			toks = append(toks, stmtTok{kind: stmtTokOther, text: s[start:i], newlineBefore: nl})
			nl = false
			continue
		}
		toks = append(toks, stmtTok{kind: stmtTokOther, text: s[i : i+sz], newlineBefore: nl})
		nl = false
		i += sz
	}
	return toks
}

func isValidLetStartToken(toks []stmtTok, i int) bool {
	if i == 0 || toks[i].newlineBefore {
		return true
	}
	prev := toks[i-1]
	if prev.kind == stmtTokSemi || prev.kind == stmtTokOpen {
		return true
	}
	switch prev.text {
	case ",", "→", "->", "=>", "∧", "∨", "↔", "¬", "=", "≠", "≤", "<", "≥", ">", "+", "-", "*", "/", "^", "then", "else", "in":
		return true
	}
	return false
}

func isAllowedStatementByToken(toks []stmtTok, i, angleDepth int) bool {
	if i < 1 || i+2 >= len(toks) {
		return false
	}
	if toks[i+1].kind != stmtTokWord || (toks[i+1].text != "decide" && toks[i+1].text != "omega") {
		return false
	}
	// Form 1: exact parenthesized `(by decide)` or `(by omega)` strictly in
	// function/constructor argument position (or as a field inside `⟨..., (by ...)⟩`).
	if toks[i-1].kind == stmtTokOpen && toks[i-1].text == "(" &&
		toks[i+2].kind == stmtTokClose && toks[i+2].text == ")" {
		if i < 2 {
			return false
		}
		prev := toks[i-2]
		if prev.kind == stmtTokClose {
			return true
		}
		if prev.kind == stmtTokWord && !disallowedLetBinderNames[prev.text] && !forbiddenProofTokens[prev.text] {
			return true
		}
		if angleDepth > 0 && prev.text == "," {
			return true
		}
		if prev.kind == stmtTokOther && len(prev.text) > 0 && prev.text[0] >= '0' && prev.text[0] <= '9' {
			return true
		}
		return false
	}
	// Form 2: exact final angle-bracket field `⟨..., by decide⟩` or `⟨..., by omega⟩`.
	if angleDepth > 0 && toks[i-1].text == "," && toks[i+2].text == "⟩" {
		return true
	}
	return false
}

// validateLeanLetBindings rejects standalone tactic keyword `by` (except narrow
// safe Fin/bound witnesses `(by decide|omega)` and `⟨..., by decide|omega⟩`) and
// ensures every `:=` token belongs to a well-formed local
// `let <ident> [binders] [: <type>] := <expr>` binding with both RHS and body.
func validateLeanLetBindings(stripped string) error {
	toks := tokenizeLeanStatement(stripped)
	angleDepth := 0
	for i, t := range toks {
		switch t.text {
		case "⟨":
			angleDepth++
		case "⟩":
			if angleDepth > 0 {
				angleDepth--
			}
		}
		if t.kind == stmtTokWord && t.text == "by" && !isAllowedStatementByToken(toks, i, angleDepth) {
			return errors.New("forbidden tactic keyword `by` in theorem statement")
		}
	}

	hasAssign := false
	for _, t := range toks {
		if t.kind == stmtTokAssign {
			hasAssign = true
			break
		}
	}
	if !hasAssign {
		return nil
	}

	allowedAssign := make(map[int]bool)
	for i := 0; i < len(toks); i++ {
		if toks[i].kind != stmtTokWord || toks[i].text != "let" {
			continue
		}
		if i+1 < len(toks) && toks[i+1].kind == stmtTokWord && toks[i+1].text == "rec" {
			// `let rec` pattern definitions use `| pat => body`, not `:=`.
			continue
		}
		if !isValidLetStartToken(toks, i) {
			return errors.New("forbidden `:=` or misplaced local `let` in theorem statement")
		}
		if i+1 >= len(toks) || toks[i+1].kind != stmtTokWord || disallowedLetBinderNames[toks[i+1].text] || forbiddenProofTokens[toks[i+1].text] {
			return errors.New("invalid local `let` binder name in theorem statement")
		}
		if i+2 < len(toks) && toks[i+2].text == "." {
			return errors.New("qualified local `let` binder name is forbidden in theorem statement")
		}

		// Skip optional parameter binders before optional `: <type>` and `:=`.
		j := i + 2
		for j < len(toks) && toks[j].kind != stmtTokAssign && toks[j].kind != stmtTokColon {
			switch toks[j].kind {
			case stmtTokOpen:
				depth := 1
				k := j + 1
				for k < len(toks) && depth > 0 {
					if toks[k].kind == stmtTokAssign || toks[k].kind == stmtTokSemi {
						return errors.New("forbidden token inside local `let` parameter binder")
					}
					if toks[k].kind == stmtTokOpen {
						depth++
					} else if toks[k].kind == stmtTokClose {
						depth--
					}
					k++
				}
				if depth != 0 {
					return errors.New("unclosed local `let` parameter binder")
				}
				j = k
			case stmtTokWord:
				if disallowedLetBinderNames[toks[j].text] || forbiddenProofTokens[toks[j].text] {
					return fmt.Errorf("forbidden keyword %q in local `let` header", toks[j].text)
				}
				j++
			default:
				return fmt.Errorf("unexpected token %q in local `let` header", toks[j].text)
			}
		}

		// Skip optional `: <type>` annotation up to top-level `:=`.
		if j < len(toks) && toks[j].kind == stmtTokColon {
			j++
			typeStart := j
			depth := 0
			for j < len(toks) {
				if depth == 0 && toks[j].kind == stmtTokAssign {
					break
				}
				if toks[j].kind == stmtTokOpen {
					depth++
				} else if toks[j].kind == stmtTokClose {
					if depth == 0 {
						return errors.New("unexpected closing delimiter in local `let` type annotation")
					}
					depth--
				} else if depth == 0 && toks[j].kind == stmtTokSemi {
					return errors.New("missing `:=` in typed local `let` binding")
				} else if depth > 0 && toks[j].kind == stmtTokAssign {
					return errors.New("forbidden nested `:=` inside local `let` type annotation")
				}
				j++
			}
			if j == typeStart || j >= len(toks) || toks[j].kind != stmtTokAssign {
				return errors.New("invalid or missing type annotation in local `let` binding")
			}
		}

		if j >= len(toks) || toks[j].kind != stmtTokAssign {
			return errors.New("expected `:=` in local `let` binding")
		}
		if j+1 >= len(toks) {
			return errors.New("dangling local `let` binding without value or body")
		}
		next := toks[j+1]
		if next.kind == stmtTokSemi || next.kind == stmtTokAssign || next.kind == stmtTokClose || (next.kind == stmtTokWord && next.text == "in") {
			return errors.New("empty value in local `let` binding")
		}

		// Require a body following `;`, `in`, or a newline at the same delimiter depth.
		depth := 0
		hasBody := false
		for k := j + 1; k < len(toks); k++ {
			if depth == 0 && k > j+1 && toks[k].newlineBefore {
				hasBody = true
				break
			}
			if toks[k].kind == stmtTokOpen {
				depth++
				continue
			}
			if toks[k].kind == stmtTokClose {
				if depth == 0 {
					break
				}
				depth--
				continue
			}
			if depth == 0 && (toks[k].kind == stmtTokSemi || (toks[k].kind == stmtTokWord && toks[k].text == "in")) {
				if k+1 < len(toks) && toks[k+1].kind != stmtTokClose && toks[k+1].kind != stmtTokSemi {
					hasBody = true
				}
				break
			}
		}
		if !hasBody {
			return errors.New("local `let` binding missing body")
		}
		allowedAssign[j] = true
	}

	for i, t := range toks {
		if t.kind == stmtTokAssign && !allowedAssign[i] {
			return errors.New("forbidden `:=` in theorem statement")
		}
	}
	return nil
}

func hasCommentMarkerOutsideStrings(src string) bool {
	inString := false
	for i := 0; i < len(src); i++ {
		if inString {
			if src[i] == '\\' {
				i++
				continue
			}
			if src[i] == '"' {
				inString = false
			}
			continue
		}
		if src[i] == '"' {
			inString = true
			continue
		}
		if i+1 < len(src) && ((src[i] == '-' && src[i+1] == '-') || (src[i] == '/' && src[i+1] == '-') || (src[i] == '-' && src[i+1] == '/')) {
			return true
		}
	}
	return false
}

func checkBalancedDelimiters(s string) error {
	var stack []rune
	for _, r := range s {
		switch r {
		case '(', '[', '{', '⟨':
			stack = append(stack, r)
		case ')', ']', '}', '⟩':
			if len(stack) == 0 {
				return fmt.Errorf("unmatched closing delimiter %q", r)
			}
			top := stack[len(stack)-1]
			stack = stack[:len(stack)-1]
			if (r == ')' && top != '(') || (r == ']' && top != '[') || (r == '}' && top != '{') || (r == '⟩' && top != '⟨') {
				return fmt.Errorf("mismatched delimiters %q and %q", top, r)
			}
		}
	}
	if len(stack) > 0 {
		return fmt.Errorf("unclosed delimiter %q", stack[len(stack)-1])
	}
	return nil
}

// VerifyCandidateProofBody rejects anti-cheat bypasses, control chars, comments-hiding-tactics,
// Lean.* internals, #<ident> commands, and forbidden meta/axiom/definition tokens.
func VerifyCandidateProofBody(body string) error {
	norm := strings.ReplaceAll(body, "\r\n", "\n")
	for i := 0; i < len(norm); i++ {
		b := norm[i]
		if b == '\r' || b == '\v' || b == '\f' || b == 0 {
			return fmt.Errorf("forbidden control character 0x%02x in proof body", b)
		}
	}

	stripped, err := StripLeanComments(norm)
	if err != nil {
		return err
	}
	if strings.TrimSpace(stripped) == "" {
		return errors.New("empty proof body after stripping comments")
	}
	if reLeanPrefix.MatchString(stripped) {
		return errors.New("forbidden `Lean.` reference in proof body")
	}
	if reHashIdent.MatchString(stripped) {
		return errors.New("forbidden `#<ident>` command in proof body")
	}
	for _, tok := range reWordToken.FindAllString(stripped, -1) {
		if forbiddenProofTokens[tok] {
			return fmt.Errorf("forbidden token %q in proof body", tok)
		}
	}
	return nil
}

// VerifyLeanAxiomOutput strictly audits `#print axioms <axiomSymbol>` stdout.
// It accepts only a single zero-axiom line or a single
// `'sym' depends on axioms: [...]` declaration containing exclusively standard
// Lean axioms {propext, Classical.choice, Quot.sound}. Line wrapping (newlines
// plus horizontal whitespace) is permitted only between `depends on axioms:`
// and `[` or inside `[...]`, and the returned string is normalized to a single
// canonical line.
func VerifyLeanAxiomOutput(out, axiomSymbol string) (string, error) {
	if err := ValidateLeanQualifiedIdent(axiomSymbol); err != nil {
		return "", fmt.Errorf("invalid axiom symbol %q: %w", axiomSymbol, err)
	}
	norm := strings.ReplaceAll(out, "\r\n", "\n")
	for i := 0; i < len(norm); i++ {
		b := norm[i]
		if b < 0x20 && b != '\t' && b != '\n' {
			return "", fmt.Errorf("forbidden control character 0x%02x in Lean axiom output", b)
		}
	}
	trimmed := strings.TrimSpace(norm)
	if trimmed == "" {
		return "", errors.New("empty Lean axiom output (possible #exit bypass)")
	}

	noAxioms := fmt.Sprintf("'%s' does not depend on any axioms", axiomSymbol)
	if trimmed == noAxioms {
		return trimmed, nil
	}

	prefix := fmt.Sprintf("'%s' depends on axioms:", axiomSymbol)
	if !strings.HasPrefix(trimmed, prefix) {
		return "", fmt.Errorf("unexpected Lean axiom output %q", trimmed)
	}
	rest := trimmed[len(prefix):]
	i := 0
	for i < len(rest) && (rest[i] == ' ' || rest[i] == '\t' || rest[i] == '\n') {
		i++
	}
	if i == 0 || i >= len(rest) || rest[i] != '[' || !strings.HasSuffix(rest, "]") || len(rest) <= i+1 {
		return "", fmt.Errorf("unexpected Lean axiom output %q", trimmed)
	}

	inner := rest[i+1 : len(rest)-1]
	if strings.ContainsAny(inner, "[]") {
		return "", fmt.Errorf("malformed brackets in Lean axiom output %q", trimmed)
	}
	if strings.Trim(inner, " \t\n") == "" {
		return "", fmt.Errorf("malformed empty axiom list in %q", trimmed)
	}

	parts := strings.Split(inner, ",")
	axioms := make([]string, 0, len(parts))
	for _, p := range parts {
		ax := strings.Trim(p, " \t\n")
		if ax == "" {
			return "", fmt.Errorf("malformed empty axiom entry in %q", trimmed)
		}
		if !allowedAxioms[ax] {
			return "", fmt.Errorf("forbidden Lean axiom %q in %q", ax, trimmed)
		}
		axioms = append(axioms, ax)
	}
	return fmt.Sprintf("'%s' depends on axioms: [%s]", axiomSymbol, strings.Join(axioms, ", ")), nil
}

// LeanProposer generates a candidate Lean 4 tactic proof body for conj.
type LeanProposer interface {
	Propose(ctx context.Context, conj LeanConjecture, prior []VerifiedLemma, attempt int, prevErr string) (string, error)
}

// LeanAttemptObserver is optionally implemented by proposers (such as
// MemoryGuidedProposer) that learn from every real Lean verification result.
type LeanAttemptObserver interface {
	OnAttemptResult(conj LeanConjecture, body string, proved bool, errMsg string)
}

// OfflineTacticProposer is a deterministic zero-key tactic ladder proposer.
type OfflineTacticProposer struct{}

// Propose returns a distinct deterministic tactic body per attempt.
func (OfflineTacticProposer) Propose(ctx context.Context, conj LeanConjecture, prior []VerifiedLemma, attempt int, prevErr string) (string, error) {
	if err := ctx.Err(); err != nil {
		return "", err
	}

	_, stmtBody := splitLeadingForallPrefix(conj.Statement)
	_, _, isTopConj := splitTopLevelConjunction(stmtBody)

	var ladder []string
	if isTopConj && len(prior) == 0 {
		// Keep top-level bare conjunctions decomposable within DirectAttempts=2
		// while still trying arity-agnostic core tactics on later attempts.
		ladder = []string{
			"intros; omega",
			"decide",
			"intros; first | grind | grind [Nat.div_add_mod, Nat.mul_add_div, Nat.mul_add_mod, Nat.div_eq_of_lt, Nat.mod_eq_of_lt] | simp_all | decide | rfl",
			"intros; (try simp only [Int.ofNat_eq_natCast]); omega",
			"intros; simp",
			"rfl",
			"simp",
		}
	} else {
		ladder = []string{
			"intros; omega",
			"intros; first | grind | grind [Nat.div_add_mod, Nat.mul_add_div, Nat.mul_add_mod, Nat.div_eq_of_lt, Nat.mod_eq_of_lt] | simp_all | decide | rfl",
			"intros; (try simp only [Int.ofNat_eq_natCast]); omega",
			"intros; simp_all",
			"decide",
			"rfl",
			"simp",
		}
	}

	symHit, hasSymHit := SynthesizeSymbolicProofForTheorem(conj.Name, conj.Statement)
	if statementContainsLetRec(conj.Statement) {
		if alBody, ok := SynthesizeAlgebraListProofForTheorem(conj.Name, conj.Statement); ok {
			symHit = SymbolicEngineHit{Engine: "algebra_list", Tactic: alBody}
			hasSymHit = true
		}
	}

	var exactHit string
	if len(prior) > 0 {
		targetNorm := normalizeStatementKey(conj.Statement)
		for _, l := range prior {
			if normalizeStatementKey(l.Statement) == targetNorm {
				exactHit = fmt.Sprintf("exact %s", l.Name)
				break
			}
		}
		names := make([]string, len(prior))
		for i, l := range prior {
			names[i] = l.Name
		}
		joined := strings.Join(names, ", ")
		conjTactics := []string{
			fmt.Sprintf("constructor <;> simp [%s]", joined),
		}
		if len(prior) >= 2 {
			l1 := prior[len(prior)-2].Name
			l2 := prior[len(prior)-1].Name
			wantL := conj.Name + "_left"
			wantR := conj.Name + "_right"
			var foundL, foundR bool
			for _, l := range prior {
				if l.Name == wantL {
					l1 = l.Name
					foundL = true
				}
				if l.Name == wantR {
					l2 = l.Name
					foundR = true
				}
			}
			if foundL && foundR {
				l1, l2 = wantL, wantR
			}
			conjTactics = append(conjTactics,
				fmt.Sprintf("intro n; exact ⟨%s n, %s n⟩", l1, l2),
				fmt.Sprintf("intro a b; exact ⟨%s a b, %s a b⟩", l1, l2),
				fmt.Sprintf("exact ⟨%s, %s⟩", l1, l2),
			)
		}
		if isTopConj {
			ladder = append(conjTactics, ladder...)
		} else {
			ladder = append(ladder,
				fmt.Sprintf("simp [%s]; omega", joined),
				fmt.Sprintf("intro n; simp [%s]; omega", joined),
			)
			ladder = append(ladder, conjTactics...)
		}
	}
	if hasSymHit {
		ladder = append([]string{symHit.Tactic}, ladder...)
	}
	if exactHit != "" {
		ladder = append([]string{exactHit}, ladder...)
	}

	ladder = append(ladder,
		"intros; grind",
		"intros; simp_all",
		"omega",
	)

	idx := attempt - 1
	if idx < 0 {
		idx = 0
	}
	if idx >= len(ladder) {
		idx = len(ladder) - 1
	}
	return ladder[idx], nil
}

// HTTPChatLeanProposer queries an OpenAI-compatible chat completions endpoint
// for a Lean 4 tactic proof body using stdlib net/http.
type HTTPChatLeanProposer struct {
	BaseURL string
	Model   string
	APIKey  string
	Timeout time.Duration
}

type chatCompletionRequest struct {
	Model       string        `json:"model"`
	Messages    []chatMessage `json:"messages"`
	Temperature float64       `json:"temperature"`
}

type chatMessage struct {
	Role    string `json:"role"`
	Content string `json:"content"`
}

type chatCompletionResponse struct {
	Choices []struct {
		Message chatMessage `json:"message"`
	} `json:"choices"`
	Error *struct {
		Message string `json:"message"`
	} `json:"error,omitempty"`
}

// Propose sends the locked theorem signature, prior verified lemmas, and any
// previous Lean compiler error to the chat completions API and extracts the tactic body.
func (p *HTTPChatLeanProposer) Propose(ctx context.Context, conj LeanConjecture, prior []VerifiedLemma, attempt int, prevErr string) (string, error) {
	if strings.TrimSpace(p.BaseURL) == "" {
		return "", errors.New("HTTPChatLeanProposer: BaseURL is required")
	}
	timeout := p.Timeout
	if timeout <= 0 {
		timeout = 30 * time.Second
	}

	var prompt strings.Builder
	prompt.WriteString("Provide ONLY the Lean 4 tactic body (inside `by`, without repeating the `theorem ... := by` header, without sorry/admit/native_decide/axioms).\n\n")
	if len(prior) > 0 {
		prompt.WriteString("Available verified lemmas:\n")
		for _, l := range prior {
			fmt.Fprintf(&prompt, "theorem %s : %s\n", l.Name, l.Statement)
		}
		prompt.WriteByte('\n')
	}
	fmt.Fprintf(&prompt, "Target theorem:\ntheorem %s : %s := by\n", conj.Name, conj.Statement)
	if prevErr != "" {
		fmt.Fprintf(&prompt, "\nAttempt %d failed with error:\n%s\nRepair the tactic body.\n", attempt-1, prevErr)
	}

	reqBody := chatCompletionRequest{
		Model:       p.Model,
		Temperature: 0,
		Messages: []chatMessage{
			{Role: "system", Content: "You are a formal Lean 4 proof assistant. Output only valid Lean 4 tactic steps."},
			{Role: "user", Content: prompt.String()},
		},
	}
	payload, err := json.Marshal(reqBody)
	if err != nil {
		return "", fmt.Errorf("HTTPChatLeanProposer marshal: %w", err)
	}

	endpoint := strings.TrimRight(p.BaseURL, "/")
	if !strings.HasSuffix(endpoint, "/chat/completions") {
		endpoint += "/chat/completions"
	}

	reqCtx, cancel := context.WithTimeout(ctx, timeout)
	defer cancel()

	req, err := http.NewRequestWithContext(reqCtx, http.MethodPost, endpoint, bytes.NewReader(payload))
	if err != nil {
		return "", fmt.Errorf("HTTPChatLeanProposer request: %w", err)
	}
	req.Header.Set("Content-Type", "application/json")
	if p.APIKey != "" {
		req.Header.Set("Authorization", "Bearer "+p.APIKey)
	}

	client := &http.Client{Timeout: timeout}
	resp, err := client.Do(req)
	if err != nil {
		return "", fmt.Errorf("HTTPChatLeanProposer do: %w", err)
	}
	defer resp.Body.Close()

	respBytes, err := io.ReadAll(io.LimitReader(resp.Body, 2*1024*1024))
	if err != nil {
		return "", fmt.Errorf("HTTPChatLeanProposer read: %w", err)
	}
	if resp.StatusCode < 200 || resp.StatusCode >= 300 {
		return "", fmt.Errorf("HTTPChatLeanProposer HTTP %d: %s", resp.StatusCode, strings.TrimSpace(string(respBytes)))
	}

	var parsed chatCompletionResponse
	if err := json.Unmarshal(respBytes, &parsed); err != nil {
		return "", fmt.Errorf("HTTPChatLeanProposer decode: %w", err)
	}
	if parsed.Error != nil && parsed.Error.Message != "" {
		return "", fmt.Errorf("HTTPChatLeanProposer API error: %s", parsed.Error.Message)
	}
	if len(parsed.Choices) == 0 {
		return "", errors.New("HTTPChatLeanProposer: empty choices")
	}
	return NormalizeLeanProofBody(parsed.Choices[0].Message.Content), nil
}

func stripMarkdownFences(s string) string {
	trimmed := strings.TrimSpace(s)
	if !strings.HasPrefix(trimmed, "```") {
		return trimmed
	}
	lines := strings.Split(strings.ReplaceAll(trimmed, "\r\n", "\n"), "\n")
	if len(lines) <= 1 {
		return strings.TrimSpace(strings.TrimPrefix(trimmed, "```"))
	}
	lines = lines[1:]
	for len(lines) > 0 && strings.TrimSpace(lines[len(lines)-1]) == "```" {
		lines = lines[:len(lines)-1]
	}
	return strings.TrimSpace(strings.Join(lines, "\n"))
}

func indentLeanBlock(src, indent string) string {
	norm := strings.ReplaceAll(src, "\r\n", "\n")
	rawLines := strings.Split(norm, "\n")
	// Trim leading and trailing blank lines while preserving internal relative indentation.
	start := 0
	for start < len(rawLines) && strings.TrimSpace(rawLines[start]) == "" {
		start++
	}
	end := len(rawLines)
	for end > start && strings.TrimSpace(rawLines[end-1]) == "" {
		end--
	}
	var sb strings.Builder
	for i := start; i < end; i++ {
		line := strings.TrimRight(rawLines[i], " \t")
		if strings.TrimSpace(line) == "" {
			sb.WriteByte('\n')
			continue
		}
		sb.WriteString(indent)
		sb.WriteString(line)
		sb.WriteByte('\n')
	}
	return sb.String()
}

func writeIndentedBody(sb *strings.Builder, body string) {
	normBody := strings.ReplaceAll(body, "\r\n", "\n")
	for _, line := range strings.Split(normBody, "\n") {
		if strings.TrimSpace(line) == "" {
			continue
		}
		sb.WriteString("  ")
		sb.WriteString(strings.TrimRight(line, " \t"))
		sb.WriteByte('\n')
	}
}

// RenderTheoremWithHoistedDecls renders a Lean 4 theorem (or negated refutation
// theorem when negated is true). When statement contains no leading `inductive`
// or `structure` declarations, output is identical to the standard flat layout
// (with `abbrev <name>__stmt : Prop :=` whenever `let rec` appears). When leading
// pure-data declarations are present, they are hoisted inside an isolated
// `namespace <name>__ctx ... end <name>__ctx` while exporting `_root_.<name>`
// (and `_root_.<name>__stmt` if `let rec` is used) so colliding ADT/struct names
// never clash across theorems and `#print axioms <name>` audits the exact symbol.
func RenderTheoremWithHoistedDecls(name, statement, proofBody string, negated bool) string {
	normStmt := strings.ReplaceAll(statement, "\r\n", "\n")
	decls, body := SplitStatementLeadingDecls(normStmt)
	var sb strings.Builder
	if len(decls) > 0 {
		ctxNS := name + "__ctx"
		fmt.Fprintf(&sb, "namespace %s\n", ctxNS)
		for _, d := range decls {
			sb.WriteString(strings.TrimRight(d, " \t\n"))
			sb.WriteString("\n\n")
		}
		targetName := "_root_." + name
		stmtName := name + "__stmt"
		stmtRef := "_root_." + stmtName
		switch {
		case statementContainsLetRec(body):
			fmt.Fprintf(&sb, "abbrev %s : Prop :=\n", stmtRef)
			sb.WriteString(indentLeanBlock(body, "  "))
			if negated {
				fmt.Fprintf(&sb, "\ntheorem %s : ¬ (%s) := by\n", targetName, stmtRef)
			} else {
				fmt.Fprintf(&sb, "\ntheorem %s : %s := by\n", targetName, stmtRef)
			}
		case negated && strings.ContainsRune(body, '\n'):
			fmt.Fprintf(&sb, "theorem %s :\n  ¬ (\n", targetName)
			sb.WriteString(indentLeanBlock(body, "    "))
			sb.WriteString("  )\n  := by\n")
		case negated:
			fmt.Fprintf(&sb, "theorem %s : ¬ (%s) := by\n", targetName, body)
		case strings.ContainsRune(body, '\n'):
			fmt.Fprintf(&sb, "theorem %s :\n", targetName)
			sb.WriteString(indentLeanBlock(body, "  "))
			sb.WriteString("  := by\n")
		default:
			fmt.Fprintf(&sb, "theorem %s : %s := by\n", targetName, body)
		}
		writeIndentedBody(&sb, proofBody)
		fmt.Fprintf(&sb, "end %s\n", ctxNS)
		return sb.String()
	}

	switch {
	case statementContainsLetRec(normStmt):
		stmtName := name + "__stmt"
		fmt.Fprintf(&sb, "abbrev %s : Prop :=\n", stmtName)
		sb.WriteString(indentLeanBlock(normStmt, "  "))
		if negated {
			fmt.Fprintf(&sb, "\ntheorem %s : ¬ (%s) := by\n", name, stmtName)
		} else {
			fmt.Fprintf(&sb, "\ntheorem %s : %s := by\n", name, stmtName)
		}
	case negated && strings.ContainsRune(normStmt, '\n'):
		fmt.Fprintf(&sb, "theorem %s :\n  ¬ (\n", name)
		sb.WriteString(indentLeanBlock(normStmt, "    "))
		sb.WriteString("  )\n  := by\n")
	case negated:
		fmt.Fprintf(&sb, "theorem %s : ¬ (%s) := by\n", name, normStmt)
	case strings.ContainsRune(normStmt, '\n'):
		fmt.Fprintf(&sb, "theorem %s :\n", name)
		sb.WriteString(indentLeanBlock(normStmt, "  "))
		sb.WriteString("  := by\n")
	default:
		fmt.Fprintf(&sb, "theorem %s : %s := by\n", name, normStmt)
	}
	writeIndentedBody(&sb, proofBody)
	return sb.String()
}

func renderLeanTheorem(name, statement, body string) string {
	return RenderTheoremWithHoistedDecls(name, statement, body, false)
}

func renderLeanNegatedTheorem(refName, statement, body string) string {
	return RenderTheoremWithHoistedDecls(refName, statement, body, true)
}

func extractUsedLemmas(body string, prior []VerifiedLemma) []string {
	if len(prior) == 0 {
		return nil
	}
	stripped, err := StripLeanComments(strings.ReplaceAll(body, "\r\n", "\n"))
	if err != nil {
		return nil
	}
	seen := make(map[string]bool)
	for _, tok := range reWordToken.FindAllString(stripped, -1) {
		seen[tok] = true
	}
	var used []string
	for _, l := range prior {
		if seen[l.Name] {
			used = append(used, l.Name)
		}
	}
	return used
}

// extractReferencedPrior returns the dependency-closed minimal subset of prior
// referenced by tokens in stmt or body (preserving insertion order).
// Because rendered theorems carry no `@[simp]`/`@[grind]` attributes, Lean 4
// cannot use a prior lemma unless its identifier appears explicitly.
func extractReferencedPrior(stmt, body string, prior []VerifiedLemma) []VerifiedLemma {
	if len(prior) == 0 {
		return nil
	}
	indexByName := make(map[string]int, len(prior))
	for i, l := range prior {
		indexByName[l.Name] = i
	}
	selected := make(map[int]bool)
	var queue []int
	addTokensFrom := func(src string, maxIdx int) {
		cleaned, err := StripLeanComments(strings.ReplaceAll(src, "\r\n", "\n"))
		if err != nil {
			cleaned = src
		}
		for _, tok := range reWordToken.FindAllString(cleaned, -1) {
			idx, ok := indexByName[tok]
			if !ok || selected[idx] {
				continue
			}
			if maxIdx >= 0 && idx >= maxIdx {
				continue
			}
			selected[idx] = true
			queue = append(queue, idx)
		}
	}
	addTokensFrom(stmt, -1)
	addTokensFrom(body, -1)
	if len(queue) == 0 {
		return nil
	}
	for head := 0; head < len(queue); head++ {
		cur := queue[head]
		addTokensFrom(prior[cur].Statement, cur)
		addTokensFrom(prior[cur].ProofBody, cur)
	}
	out := make([]VerifiedLemma, 0, len(selected))
	for i, l := range prior {
		if selected[i] {
			out = append(out, l)
		}
	}
	return out
}

// ProveConjectureLoop proposes, anti-cheat-validates, compiles, and axiom-audits
// a Lean 4 proof for conj across up to conj.MaxAttempts (default 4) repair iterations.
func ProveConjectureLoop(ctx context.Context, conj LeanConjecture, lib *LemmaLibrary, proposer LeanProposer, leanBin, outDir string) (*LeanProofOutcome, error) {
	start := time.Now()
	if err := ValidateLeanIdent(conj.Name); err != nil {
		return nil, err
	}
	if err := ValidateLeanStatement(conj.Statement); err != nil {
		return nil, err
	}
	if lib != nil && lib.Has(conj.Name) {
		return nil, fmt.Errorf("lemma %q already exists in library", conj.Name)
	}
	if proposer == nil {
		return nil, errors.New("vade: proposer is nil")
	}
	if leanBin == "" {
		resolved, err := exec.LookPath("lean")
		if err != nil {
			return nil, fmt.Errorf("vade: lean binary not provided and not found on PATH: %w", err)
		}
		leanBin = resolved
	}
	if outDir == "" {
		return nil, errors.New("vade: outDir is required")
	}
	if err := os.MkdirAll(outDir, 0o755); err != nil {
		return nil, fmt.Errorf("vade: mkdir %q: %w", outDir, err)
	}

	maxAttempts := conj.MaxAttempts
	if maxAttempts <= 0 {
		maxAttempts = 4
	}

	var prior []VerifiedLemma
	var preamble string
	if lib != nil {
		prior = SelectRelevantLemmas(conj, lib.All(), conj.MaxContextLemmas)
		preamble = PreambleFor(prior)
	}
	preamble = EnsureCoreDefsFor(preamble, conj.Statement)

	outcome := &LeanProofOutcome{
		Name:            conj.Name,
		Statement:       conj.Statement,
		Domain:          conj.Domain,
		EpistemicStatus: "UNKNOWN",
	}

	if !conj.SkipCounterexample {
		if cex := HuntCounterexample(conj.Statement); cex.Found {
			if refPath, axLine, rerr := VerifyCounterexampleInLean(leanBin, outDir, conj.Name, conj.Statement, cex); rerr == nil {
				outcome.EpistemicStatus = "REFUTED"
				outcome.VerifiedByLean = true
				outcome.Axioms = axLine
				outcome.Counterexample = cex.Summary
				outcome.LeanPath = refPath
				outcome.Attempts = 0
				outcome.ElapsedMs = time.Since(start).Milliseconds()
				return outcome, nil
			}
		}
	}

	leanPath := filepath.Join(outDir, conj.Name+".lean")
	obs, hasObs := proposer.(LeanAttemptObserver)
	membrane := ProofMembraneFromContext(ctx)
	if membrane == nil {
		membrane = NewProofMembrane()
	}
	var prevErr string

	for attempt := 1; attempt <= maxAttempts; attempt++ {
		if err := ctx.Err(); err != nil {
			mStats := membrane.Stats()
			outcome.BlockedRepeats = mStats.BlockedRepeats
			outcome.AbsorbedLemmas = mStats.AbsorbedLemmas
			outcome.LastError = err.Error()
			outcome.ElapsedMs = time.Since(start).Milliseconds()
			return outcome, err
		}

		outcome.Attempts = attempt
		body, err := proposer.Propose(ctx, conj, prior, attempt, prevErr)
		if err != nil {
			prevErr = fmt.Sprintf("proposer error: %v", err)
			continue
		}

		if err := VerifyCandidateProofBody(body); err != nil {
			rawErr := fmt.Sprintf("anti-cheat guard rejected proof body: %v", err)
			if hasObs {
				obs.OnAttemptResult(conj, body, false, rawErr)
			}
			stagnant, pivot := membrane.RecordOutcome(body, false, rawErr)
			if pivot != "" {
				prevErr = rawErr + "\n" + pivot
			} else {
				prevErr = rawErr
			}
			if stagnant {
				outcome.StoppedEarly = true
				outcome.StopReason = "stagnant_repeat_error"
				break
			}
			continue
		}

		// Semi-permeable anti-repetition gate: block already-rejected proof bodies in 0ms
		// without spawning Lean, and break early if the proposer refuses to pivot.
		dec := membrane.ScreenCandidate(body)
		if dec.Action == MembraneBlockRepeatBody {
			prevErr = dec.PivotGuidance
			if hasObs {
				obs.OnAttemptResult(conj, body, false, prevErr)
			}
			continue
		}
		if dec.Action == MembraneBreakStagnant {
			prevErr = dec.PivotGuidance
			if hasObs {
				obs.OnAttemptResult(conj, body, false, prevErr)
			}
			outcome.StoppedEarly = true
			outcome.StopReason = dec.Reason
			break
		}

		thmSrc := renderLeanTheorem(conj.Name, conj.Statement, body)
		neededPrior := extractReferencedPrior(conj.Statement, body, prior)
		cachedMod, cachedDir, inlinePrefix, exactFull, cerr := defaultLeanPreambleCache.ResolvePreambleContext(ctx, leanBin, neededPrior, conj.Statement)
		if cerr != nil {
			cachedMod, cachedDir, exactFull = "", "", false
		}
		checkSrc := inlinePrefix + thmSrc
		if cachedMod != "" {
			checkSrc = "import " + cachedMod + "\n\n" + inlinePrefix + thmSrc
		}
		if err := os.WriteFile(leanPath, []byte(checkSrc), 0o644); err != nil {
			return nil, fmt.Errorf("vade: write %q: %w", leanPath, err)
		}

		var out string
		if cachedMod != "" {
			out, err = RunLeanCheckWithLeanPathContext(ctx, leanBin, leanPath, conj.Name, cachedDir)
		} else {
			out, err = RunLeanCheckContext(ctx, leanBin, leanPath, conj.Name)
		}
		if err != nil {
			rawErr := err.Error()
			if hasObs {
				obs.OnAttemptResult(conj, body, false, rawErr)
			}
			// Semi-permeable absorption: salvage any valid closed `have` sub-claims from
			// the failed attempt into lib and refresh the preamble for the next attempt.
			var absorbed []string
			if lib != nil {
				fullMod, fullDir := "", ""
				if exactFull && len(neededPrior) == len(prior) {
					fullMod, fullDir = cachedMod, cachedDir
				}
				absorbed = membrane.AbsorbFailedAttemptNutrients(conj, body, lib, obs, leanBin, outDir, preamble, fullMod, fullDir)
			}
			if len(absorbed) > 0 {
				prior = SelectRelevantLemmas(conj, lib.All(), conj.MaxContextLemmas)
				preamble = EnsureCoreDefsFor(PreambleFor(prior), conj.Statement)
			}
			stagnant, pivot := membrane.RecordOutcome(body, false, rawErr)
			if len(absorbed) > 0 {
				membrane.NoteProgress()
				stagnant = false
			}
			var fb strings.Builder
			if len(absorbed) > 0 {
				fmt.Fprintf(&fb, "[MEMBRANE ABSORBED] Salvaged verified helper lemma(s) into library: %s. Call them directly instead of reproving.\n", strings.Join(absorbed, ", "))
			}
			if pivot != "" {
				fb.WriteString(pivot)
				fb.WriteString("\nRaw error:\n")
			}
			fb.WriteString(rawErr)
			prevErr = fb.String()
			if stagnant {
				outcome.StoppedEarly = true
				outcome.StopReason = "stagnant_repeat_error"
				break
			}
			continue
		}

		axiomLine, err := VerifyLeanAxiomOutput(out, conj.Name)
		if err != nil {
			rawErr := fmt.Sprintf("axiom audit failed: %v", err)
			if hasObs {
				obs.OnAttemptResult(conj, body, false, rawErr)
			}
			stagnant, pivot := membrane.RecordOutcome(body, false, rawErr)
			if pivot != "" {
				prevErr = rawErr + "\n" + pivot
			} else {
				prevErr = rawErr
			}
			if stagnant {
				outcome.StoppedEarly = true
				outcome.StopReason = "stagnant_repeat_error"
				break
			}
			continue
		}

		// Persist standalone self-contained .lean artifact on success.
		if cachedMod != "" {
			standalone := EnsureCoreDefsFor(PreambleFor(neededPrior), conj.Statement) + thmSrc
			_ = os.WriteFile(leanPath, []byte(standalone), 0o644)
		}

		membrane.RecordOutcome(body, true, "")
		if hasObs {
			obs.OnAttemptResult(conj, body, true, "")
		}
		elapsed := time.Since(start).Milliseconds()
		used := extractUsedLemmas(body, prior)
		if lib != nil {
			lemma := VerifiedLemma{
				Name:       conj.Name,
				Statement:  conj.Statement,
				Domain:     conj.Domain,
				ProofBody:  strings.ReplaceAll(body, "\r\n", "\n"),
				Axioms:     axiomLine,
				LeanPath:   leanPath,
				VerifiedAt: time.Now().UTC().Format(time.RFC3339),
				ElapsedMs:  elapsed,
			}
			if err := lib.Add(lemma); err != nil {
				return nil, err
			}
		}

		mStats := membrane.Stats()
		outcome.EpistemicStatus = "PROVED"
		outcome.VerifiedByLean = true
		outcome.Axioms = axiomLine
		outcome.UsedLemmas = used
		outcome.AbsorbedLemmas = mStats.AbsorbedLemmas
		outcome.BlockedRepeats = mStats.BlockedRepeats
		outcome.LeanPath = leanPath
		outcome.LastError = ""
		outcome.ElapsedMs = elapsed
		return outcome, nil
	}

	mStats := membrane.Stats()
	outcome.EpistemicStatus = "UNKNOWN"
	outcome.VerifiedByLean = false
	outcome.AbsorbedLemmas = mStats.AbsorbedLemmas
	outcome.BlockedRepeats = mStats.BlockedRepeats
	outcome.LastError = prevErr
	outcome.ElapsedMs = time.Since(start).Milliseconds()
	return outcome, nil
}
