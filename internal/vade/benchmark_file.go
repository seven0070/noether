package vade

import (
	"bufio"
	"bytes"
	"encoding/json"
	"fmt"
	"os"
	"strings"
)

type rawBenchmarkCase struct {
	Name               string          `json:"name"`
	Statement          string          `json:"statement"`
	Domain             string          `json:"domain"`
	Category           string          `json:"category"`
	ExpectRefuted      *bool           `json:"expect_refuted"`
	Expected           *bool           `json:"expected"`
	MaxAttempts        int             `json:"max_attempts"`
	SkipCounterexample bool            `json:"skip_counterexample"`
	MaxContextLemmas   int             `json:"max_context_lemmas"`
	Conjecture         *LeanConjecture `json:"conjecture"`
}

// LoadBenchmarkCasesFromFile loads external benchmark cases from a JSON array
// (.json) or newline-delimited JSON (.jsonl) file. Format is auto-detected from
// the first non-whitespace byte ('[' for JSON array, '{' for JSONL).
func LoadBenchmarkCasesFromFile(path string) ([]BenchmarkCase, error) {
	path = strings.TrimSpace(path)
	if path == "" {
		return nil, fmt.Errorf("vade: benchmark file path is empty")
	}

	rawBytes, err := os.ReadFile(path)
	if err != nil {
		return nil, fmt.Errorf("vade: read benchmark file %q: %w", path, err)
	}

	// Strip optional UTF-8 BOM while preserving original line offsets for JSONL.
	noBOM := bytes.TrimPrefix(rawBytes, []byte{0xEF, 0xBB, 0xBF})
	trimmed := bytes.TrimSpace(noBOM)
	if len(trimmed) == 0 {
		return nil, fmt.Errorf("vade: benchmark file %q is empty", path)
	}

	seen := make(map[string]struct{})
	switch trimmed[0] {
	case '[':
		return parseBenchmarkJSONArray(path, trimmed, seen)
	case '{':
		return parseBenchmarkJSONL(path, noBOM, seen)
	default:
		return nil, fmt.Errorf("vade: benchmark file %q: expected JSON array '[' or JSONL object '{', got %q", path, trimmed[0])
	}
}

func parseBenchmarkJSONArray(path string, data []byte, seen map[string]struct{}) ([]BenchmarkCase, error) {
	var elems []json.RawMessage
	if err := json.Unmarshal(data, &elems); err != nil {
		return nil, fmt.Errorf("vade: benchmark file %q invalid JSON array: %w", path, err)
	}
	if len(elems) == 0 {
		return nil, fmt.Errorf("vade: benchmark file %q contains no benchmark cases", path)
	}

	cases := make([]BenchmarkCase, 0, len(elems))
	for i, elem := range elems {
		e := bytes.TrimSpace(elem)
		loc := fmt.Sprintf("entry %d", i+1)
		if len(e) == 0 || e[0] != '{' {
			return nil, fmt.Errorf("vade: benchmark file %q %s: expected JSON object", path, loc)
		}
		var raw rawBenchmarkCase
		if err := json.Unmarshal(e, &raw); err != nil {
			return nil, fmt.Errorf("vade: benchmark file %q %s invalid JSON: %w", path, loc, err)
		}
		bc, err := buildBenchmarkCase(raw, path, loc, seen)
		if err != nil {
			return nil, err
		}
		cases = append(cases, bc)
	}
	return cases, nil
}

func parseBenchmarkJSONL(path string, data []byte, seen map[string]struct{}) ([]BenchmarkCase, error) {
	sc := bufio.NewScanner(bytes.NewReader(data))
	sc.Buffer(make([]byte, 64*1024), 16*1024*1024)

	var cases []BenchmarkCase
	lineNo := 0
	for sc.Scan() {
		lineNo++
		line := strings.TrimSpace(sc.Text())
		if line == "" {
			continue
		}
		loc := fmt.Sprintf("line %d", lineNo)
		if line[0] != '{' {
			return nil, fmt.Errorf("vade: benchmark file %q %s: expected JSON object", path, loc)
		}
		var raw rawBenchmarkCase
		if err := json.Unmarshal([]byte(line), &raw); err != nil {
			return nil, fmt.Errorf("vade: benchmark file %q %s invalid JSON: %w", path, loc, err)
		}
		bc, err := buildBenchmarkCase(raw, path, loc, seen)
		if err != nil {
			return nil, err
		}
		cases = append(cases, bc)
	}
	if err := sc.Err(); err != nil {
		return nil, fmt.Errorf("vade: scan benchmark file %q: %w", path, err)
	}
	if len(cases) == 0 {
		return nil, fmt.Errorf("vade: benchmark file %q contains no benchmark cases", path)
	}
	return cases, nil
}

func buildBenchmarkCase(raw rawBenchmarkCase, path, loc string, seen map[string]struct{}) (BenchmarkCase, error) {
	name := strings.TrimSpace(raw.Name)
	stmt := raw.Statement
	domain := strings.TrimSpace(raw.Domain)
	maxAttempts := raw.MaxAttempts
	skipCounterexample := raw.SkipCounterexample
	maxContextLemmas := raw.MaxContextLemmas

	if raw.Conjecture != nil {
		if name == "" {
			name = strings.TrimSpace(raw.Conjecture.Name)
		}
		if strings.TrimSpace(stmt) == "" {
			stmt = raw.Conjecture.Statement
		}
		if domain == "" {
			domain = strings.TrimSpace(raw.Conjecture.Domain)
		}
		if maxAttempts == 0 {
			maxAttempts = raw.Conjecture.MaxAttempts
		}
		if !skipCounterexample {
			skipCounterexample = raw.Conjecture.SkipCounterexample
		}
		if maxContextLemmas == 0 {
			maxContextLemmas = raw.Conjecture.MaxContextLemmas
		}
	}

	stmt = normalizeBenchmarkStatement(stmt)

	if domain == "" {
		domain = strings.TrimSpace(raw.Category)
	}
	if domain == "" {
		domain = "external"
	}

	if name == "" {
		return BenchmarkCase{}, fmt.Errorf("vade: benchmark file %q %s: missing required field \"name\"", path, loc)
	}
	if stmt == "" {
		return BenchmarkCase{}, fmt.Errorf("vade: benchmark file %q %s (%q): missing required field \"statement\"", path, loc, name)
	}
	if _, dup := seen[name]; dup {
		return BenchmarkCase{}, fmt.Errorf("vade: benchmark file %q %s: duplicate benchmark name %q", path, loc, name)
	}
	seen[name] = struct{}{}

	expectRefuted := false
	if raw.ExpectRefuted != nil {
		expectRefuted = *raw.ExpectRefuted
	} else if raw.Expected != nil {
		expectRefuted = !*raw.Expected
	}

	return BenchmarkCase{
		Conjecture: LeanConjecture{
			Name:               name,
			Statement:          stmt,
			Domain:             domain,
			MaxAttempts:        maxAttempts,
			SkipCounterexample: skipCounterexample,
			MaxContextLemmas:   maxContextLemmas,
		},
		ExpectRefuted: expectRefuted,
	}, nil
}

// normalizeBenchmarkStatement folds multi-line Lean 4 propositions into
// layout-insensitive form compatible with ValidateLeanStatement.
// Single-line statements are only trimmed. Statements containing layout-sensitive
// `inductive ... where`, `structure ... where`, or `match ... with` blocks
// preserve line breaks and relative indentation (dedented to column 0).
// All other multi-line statements use a scope stack to terminate local `let` and
// `let rec` bindings with `; ` and parenthesize nested `let` blocks introduced
// after `=>`, `:=`, `then`, or `else` so Lean 4 parses the identical AST.
func normalizeBenchmarkStatement(stmt string) string {
	if !strings.ContainsAny(stmt, "\r\n") {
		return strings.TrimSpace(stmt)
	}
	norm := strings.ReplaceAll(stmt, "\r\n", "\n")
	norm = strings.ReplaceAll(norm, "\r", "\n")
	rawLines := strings.Split(norm, "\n")

	if hasLayoutSensitiveBlock(rawLines) {
		return normalizeLayoutSensitiveStatement(rawLines)
	}

	type normScopeKind int
	const (
		scopeLet normScopeKind = iota
		scopeLetRec
		scopeLetBody
	)
	type normScope struct {
		kind       normScopeKind
		indent     int
		parenDepth int
		wrapped    bool
	}

	var sb strings.Builder
	var stack []normScope
	prevEndedSemicolon := false
	prevContinuesExpr := false
	prevOpensLetRHS := false
	rawParenDepth := 0

	for _, raw := range rawLines {
		trimmed := strings.TrimSpace(raw)
		if trimmed == "" {
			continue
		}
		indent := leadingIndentWidth(raw)
		startsLetRec, startsLet := lineStartsLetKind(trimmed)
		endsLetRec, endsLet := lineEndsWithOpenLet(trimmed)
		startsIn := trimmed == "in" || strings.HasPrefix(trimmed, "in ")
		startsElse := trimmed == "else" || strings.HasPrefix(trimmed, "else ")
		startsThen := trimmed == "then" || strings.HasPrefix(trimmed, "then ")
		startsBar := strings.HasPrefix(trimmed, "|")
		isContinuation := startsElse || startsThen

		if sb.Len() == 0 {
			sb.WriteString(trimmed)
			if endsLetRec {
				stack = append(stack, normScope{kind: scopeLetRec, indent: indent, parenDepth: 0})
			} else if endsLet {
				stack = append(stack, normScope{kind: scopeLet, indent: indent, parenDepth: 0})
			}
			prevEndedSemicolon = strings.HasSuffix(trimmed, ";")
			prevContinuesExpr = lineContinuesLetExpr(trimmed)
			prevOpensLetRHS = lineOpensNestedLetScope(trimmed)
			rawParenDepth = updateParenDepth(rawParenDepth, trimmed)
			continue
		}

		// Close any scopes whose enclosing delimiter ends at the start of this line.
		leadCloses := leadingClosingDelims(trimmed)
		effectiveDepth := rawParenDepth - leadCloses
		if effectiveDepth < 0 {
			effectiveDepth = 0
		}

		needSemi := false
		wroteSep := false
		wrappedSameLevel := false

		for len(stack) > 0 {
			top := &stack[len(stack)-1]
			if effectiveDepth < top.parenDepth {
				if top.wrapped {
					sb.WriteByte(')')
				}
				stack = stack[:len(stack)-1]
				continue
			}
			if rawParenDepth > top.parenDepth {
				break
			}
			if startsBar && top.kind == scopeLetRec {
				break
			}
			if prevContinuesExpr {
				break
			}
			if isContinuation && indent >= top.indent {
				break
			}
			if indent > top.indent {
				break
			}
			// We are at rawParenDepth == top.parenDepth and indent <= top.indent.
			if top.kind == scopeLetBody {
				if indent < top.indent {
					if top.wrapped {
						sb.WriteByte(')')
					}
					stack = stack[:len(stack)-1]
					continue
				}
				break
			}
			if top.wrapped {
				if indent < top.indent {
					sb.WriteByte(')')
					stack = stack[:len(stack)-1]
					continue
				}
				// indent == top.indent inside a wrapped nested `let`/`let rec`.
				if prevEndedSemicolon || startsIn {
					sb.WriteByte(' ')
				} else {
					sb.WriteString("; ")
				}
				wroteSep = true
				needSemi = false
				if endsLetRec {
					top.kind = scopeLetRec
				} else if endsLet {
					top.kind = scopeLet
				} else {
					top.kind = scopeLetBody
				}
				wrappedSameLevel = true
				break
			}
			needSemi = true
			stack = stack[:len(stack)-1]
		}

		if !wroteSep {
			switch {
			case prevOpensLetRHS && (startsLet || startsLetRec) && (len(stack) == 0 || indent > stack[len(stack)-1].indent):
				sb.WriteString(" (")
				sb.WriteString(trimmed)
				kind := scopeLet
				if startsLetRec {
					kind = scopeLetRec
				}
				if endsLetRec || endsLet {
					stack = append(stack, normScope{kind: kind, indent: indent, parenDepth: rawParenDepth, wrapped: true})
				} else {
					stack = append(stack, normScope{kind: scopeLetBody, indent: indent, parenDepth: rawParenDepth, wrapped: true})
				}
				prevEndedSemicolon = strings.HasSuffix(trimmed, ";")
				prevContinuesExpr = lineContinuesLetExpr(trimmed)
				prevOpensLetRHS = lineOpensNestedLetScope(trimmed)
				rawParenDepth = updateParenDepth(rawParenDepth, trimmed)
				continue
			case needSemi && !prevEndedSemicolon && !startsIn && !isContinuation && !startsBar:
				sb.WriteString("; ")
			default:
				sb.WriteByte(' ')
			}
		}

		sb.WriteString(trimmed)
		if !wrappedSameLevel {
			if endsLetRec {
				stack = append(stack, normScope{kind: scopeLetRec, indent: indent, parenDepth: effectiveDepth})
			} else if endsLet {
				stack = append(stack, normScope{kind: scopeLet, indent: indent, parenDepth: effectiveDepth})
			}
		}
		prevEndedSemicolon = strings.HasSuffix(trimmed, ";")
		prevContinuesExpr = lineContinuesLetExpr(trimmed)
		prevOpensLetRHS = lineOpensNestedLetScope(trimmed)
		rawParenDepth = updateParenDepth(rawParenDepth, trimmed)
	}

	for i := len(stack) - 1; i >= 0; i-- {
		if stack[i].wrapped {
			sb.WriteByte(')')
		}
	}

	return sb.String()
}

func hasLayoutSensitiveBlock(rawLines []string) bool {
	hasMatch := false
	hasWith := false
	for _, raw := range rawLines {
		t := strings.TrimSpace(raw)
		if t == "" {
			continue
		}
		if strings.HasPrefix(t, "inductive ") || strings.HasPrefix(t, "structure ") {
			return true
		}
		if containsWord(t, "match") {
			hasMatch = true
		}
		if containsWord(t, "with") {
			hasWith = true
		}
	}
	return hasMatch && hasWith
}

func normalizeLayoutSensitiveStatement(rawLines []string) string {
	minIndent := -1
	nonEmpty := make([]string, 0, len(rawLines))
	for _, raw := range rawLines {
		r := strings.TrimRight(raw, " \t")
		if strings.TrimSpace(r) == "" {
			continue
		}
		w := leadingIndentWidth(r)
		if minIndent < 0 || w < minIndent {
			minIndent = w
		}
		nonEmpty = append(nonEmpty, r)
	}
	if len(nonEmpty) == 0 {
		return ""
	}
	if minIndent <= 0 {
		return strings.Join(nonEmpty, "\n")
	}
	for i, line := range nonEmpty {
		nonEmpty[i] = stripIndentWidth(line, minIndent)
	}
	return strings.Join(nonEmpty, "\n")
}

func stripIndentWidth(s string, width int) string {
	removed := 0
	for i := 0; i < len(s) && removed < width; i++ {
		switch s[i] {
		case ' ':
			removed++
		case '\t':
			removed += 4
			if removed > width {
				return strings.Repeat(" ", removed-width) + s[i+1:]
			}
		default:
			return s[i:]
		}
		if removed == width {
			return s[i+1:]
		}
	}
	return strings.TrimLeft(s, " \t")
}

func lineStartsLetKind(trimmed string) (startsLetRec, startsLet bool) {
	startsLetRec = trimmed == "let rec" || strings.HasPrefix(trimmed, "let rec ")
	startsLet = !startsLetRec && strings.HasPrefix(trimmed, "let ")
	return startsLetRec, startsLet
}

func lineEndsWithOpenLet(trimmed string) (endsLetRec, endsLet bool) {
	if strings.HasSuffix(trimmed, ";") {
		return false, false
	}
	lastSeg := trimmed
	depth := 0
	for i := len(trimmed) - 1; i >= 0; i-- {
		switch trimmed[i] {
		case ')', ']', '}':
			depth++
		case '(', '[', '{':
			if depth > 0 {
				depth--
			}
		case ';':
			if depth == 0 {
				lastSeg = strings.TrimSpace(trimmed[i+1:])
				i = -1
			}
		}
	}
	return lineStartsLetKind(lastSeg)
}

func lineOpensNestedLetScope(trimmed string) bool {
	for _, suf := range []string{"=>", ":=", "then", "else"} {
		if strings.HasSuffix(trimmed, suf) {
			if suf == "then" || suf == "else" {
				if len(trimmed) == len(suf) {
					return true
				}
				prev := trimmed[len(trimmed)-len(suf)-1]
				if prev == ' ' || prev == '\t' || prev == '(' {
					return true
				}
				continue
			}
			return true
		}
	}
	return false
}

func leadingClosingDelims(trimmed string) int {
	n := 0
	for i := 0; i < len(trimmed); i++ {
		switch trimmed[i] {
		case ')', ']', '}':
			n++
		default:
			return n
		}
	}
	return n
}

func containsWord(s, word string) bool {
	idx := 0
	for {
		pos := strings.Index(s[idx:], word)
		if pos < 0 {
			return false
		}
		start := idx + pos
		end := start + len(word)
		leftOK := start == 0 || !isIdentByte(s[start-1])
		rightOK := end == len(s) || !isIdentByte(s[end])
		if leftOK && rightOK {
			return true
		}
		idx = end
	}
}

func isIdentByte(b byte) bool {
	return (b >= 'a' && b <= 'z') || (b >= 'A' && b <= 'Z') || (b >= '0' && b <= '9') || b == '_'
}

func lineContinuesLetExpr(trimmed string) bool {
	for _, suf := range []string{":=", "=>", "->", "→", "(", "[", "{", ",", "+", "-", "*", "/", "^", "∧", "∨", "=", "≤", "≥", "<", ">", "≠", "then", "else"} {
		if strings.HasSuffix(trimmed, suf) {
			if suf == "then" || suf == "else" {
				if len(trimmed) == len(suf) {
					return true
				}
				prev := trimmed[len(trimmed)-len(suf)-1]
				if prev == ' ' || prev == '\t' || prev == '(' {
					return true
				}
				continue
			}
			return true
		}
	}
	return false
}

func updateParenDepth(depth int, line string) int {
	for i := 0; i < len(line); i++ {
		switch line[i] {
		case '(', '[', '{':
			depth++
		case ')', ']', '}':
			if depth > 0 {
				depth--
			}
		}
	}
	return depth
}

func leadingIndentWidth(s string) int {
	w := 0
	for i := 0; i < len(s); i++ {
		switch s[i] {
		case ' ':
			w++
		case '\t':
			w += 4
		default:
			return w
		}
	}
	return w
}
