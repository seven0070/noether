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
// layout-insensitive single-line form compatible with ValidateLeanStatement.
// Single-line statements are only trimmed. For multi-line statements, indented
// `let rec ... | ... => ...` and local `let <ident> [: <type>] := <expr>` blocks
// are terminated with `; ` before the body or subsequent `let`/`let rec`
// declaration so Lean 4 parses the identical AST.
func normalizeBenchmarkStatement(stmt string) string {
	if !strings.ContainsAny(stmt, "\r\n") {
		return strings.TrimSpace(stmt)
	}
	norm := strings.ReplaceAll(stmt, "\r\n", "\n")
	norm = strings.ReplaceAll(norm, "\r", "\n")
	rawLines := strings.Split(norm, "\n")

	var sb strings.Builder
	inLetRec := false
	inLet := false
	blockIndent := 0
	prevEndedSemicolon := false
	prevContinuesExpr := false
	parenDepth := 0

	for _, raw := range rawLines {
		trimmed := strings.TrimSpace(raw)
		if trimmed == "" {
			continue
		}
		indent := leadingIndentWidth(raw)
		startsLetRec := trimmed == "let rec" || strings.HasPrefix(trimmed, "let rec ")
		startsLet := !startsLetRec && strings.HasPrefix(trimmed, "let ")
		startsIn := trimmed == "in" || strings.HasPrefix(trimmed, "in ")

		if sb.Len() == 0 {
			sb.WriteString(trimmed)
			if startsLetRec {
				inLetRec = true
				blockIndent = indent
			} else if startsLet && !strings.HasSuffix(trimmed, ";") {
				inLet = true
				blockIndent = indent
			}
			prevEndedSemicolon = strings.HasSuffix(trimmed, ";")
			prevContinuesExpr = lineContinuesLetExpr(trimmed)
			parenDepth = updateParenDepth(parenDepth, trimmed)
			continue
		}

		switch {
		case inLetRec:
			if strings.HasPrefix(trimmed, "|") {
				sb.WriteByte(' ')
				sb.WriteString(trimmed)
			} else if parenDepth == 0 && indent <= blockIndent && !prevContinuesExpr {
				if prevEndedSemicolon || startsIn {
					sb.WriteByte(' ')
				} else {
					sb.WriteString("; ")
				}
				sb.WriteString(trimmed)
				if startsLetRec {
					inLetRec = true
					inLet = false
					blockIndent = indent
				} else if startsLet {
					inLetRec = false
					inLet = true
					blockIndent = indent
				} else {
					inLetRec = false
					inLet = false
				}
			} else {
				sb.WriteByte(' ')
				sb.WriteString(trimmed)
			}
		case inLet:
			if parenDepth == 0 && indent <= blockIndent && !prevContinuesExpr && !strings.HasPrefix(trimmed, "|") {
				if prevEndedSemicolon || startsIn {
					sb.WriteByte(' ')
				} else {
					sb.WriteString("; ")
				}
				sb.WriteString(trimmed)
				if startsLetRec {
					inLetRec = true
					inLet = false
					blockIndent = indent
				} else if startsLet {
					inLet = true
					blockIndent = indent
				} else {
					inLet = false
				}
			} else {
				sb.WriteByte(' ')
				sb.WriteString(trimmed)
			}
		default:
			sb.WriteByte(' ')
			sb.WriteString(trimmed)
			if startsLetRec {
				inLetRec = true
				blockIndent = indent
			} else if startsLet {
				inLet = true
				blockIndent = indent
			}
		}
		prevEndedSemicolon = strings.HasSuffix(trimmed, ";")
		prevContinuesExpr = lineContinuesLetExpr(trimmed)
		parenDepth = updateParenDepth(parenDepth, trimmed)
	}

	return sb.String()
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
