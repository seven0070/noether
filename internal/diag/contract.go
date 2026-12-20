package diag

import (
	"fmt"
	"sort"
	"strings"
)

// Span locates a half-open rune range on a single line (1-indexed).
type Span struct {
	File   string `json:"file"`
	Line   int    `json:"line"`
	Col    int    `json:"col"`
	EndCol int    `json:"end_col"`
}

func (s Span) String() string {
	return fmt.Sprintf("%s:%d:%d", s.File, s.Line, s.Col)
}

// Diagnostic is a structured compiler, verifier, or runtime diagnostic.
type Diagnostic struct {
	Code           string            `json:"code"`
	Severity       string            `json:"severity"` // "error"|"warning"|"note"
	Span           Span              `json:"span"`
	Message        string            `json:"message"`
	Expected       string            `json:"expected,omitempty"`
	Actual         string            `json:"actual,omitempty"`
	DimDiff        map[string]string `json:"dim_diff,omitempty"`
	Counterexample map[string]string `json:"counterexample,omitempty"`
	ProofStatus    string            `json:"proof_status,omitempty"`
	Hint           string            `json:"hint,omitempty"`
}

func (d Diagnostic) Error() string {
	return fmt.Sprintf("%s[%s]: %s (%s)", d.Severity, d.Code, d.Message, d.Span)
}

// Bag collects diagnostics in emission order.
type Bag struct {
	Items []Diagnostic
}

func (b *Bag) Add(d Diagnostic) { b.Items = append(b.Items, d) }
func (b *Bag) Error(code string, span Span, msg string) {
	b.Add(Diagnostic{Code: code, Severity: "error", Span: span, Message: msg})
}
func (b *Bag) Warn(code string, span Span, msg string) {
	b.Add(Diagnostic{Code: code, Severity: "warning", Span: span, Message: msg})
}
func (b *Bag) Note(code string, span Span, msg string) {
	b.Add(Diagnostic{Code: code, Severity: "note", Span: span, Message: msg})
}
func (b *Bag) Merge(other *Bag) {
	if b == nil || other == nil {
		return
	}
	b.Items = append(b.Items, other.Items...)
}
func (b *Bag) HasErrors() bool {
	if b == nil {
		return false
	}
	for _, d := range b.Items {
		if d.Severity == "error" {
			return true
		}
	}
	return false
}
func (b *Bag) Render(sources map[string]string) string {
	if b == nil || len(b.Items) == 0 {
		return ""
	}
	var sb strings.Builder
	for i, d := range b.Items {
		if i > 0 {
			sb.WriteByte('\n')
		}
		renderDiagnostic(&sb, d, sources)
	}
	return sb.String()
}

func renderDiagnostic(sb *strings.Builder, d Diagnostic, sources map[string]string) {
	sev := d.Severity
	if sev == "" {
		sev = "error"
	}
	fmt.Fprintf(sb, "%s[%s]: %s\n", sev, d.Code, d.Message)

	lineNum := d.Span.Line
	col := d.Span.Col
	if col < 1 {
		col = 1
	}
	if d.Span.File != "" || lineNum > 0 {
		fmt.Fprintf(sb, " --> %s\n", d.Span)
	}

	if sources != nil && d.Span.File != "" && lineNum > 0 {
		if src, ok := sources[d.Span.File]; ok {
			lines := strings.Split(src, "\n")
			if lineNum <= len(lines) {
				line := strings.TrimRight(lines[lineNum-1], "\r")
				lineRunes := []rune(line)
				gutter := fmt.Sprintf("%d", lineNum)
				pad := strings.Repeat(" ", len(gutter))
				fmt.Fprintf(sb, " %s |\n", pad)
				fmt.Fprintf(sb, " %s | %s\n", gutter, line)
				caretStart := col - 1
				if caretStart > len(lineRunes) {
					caretStart = len(lineRunes)
				}
				caretLen := 1
				if d.Span.EndCol > col {
					caretLen = d.Span.EndCol - col
				}
				var caretPad strings.Builder
				for j := 0; j < caretStart; j++ {
					if j < len(lineRunes) && lineRunes[j] == '\t' {
						caretPad.WriteByte('\t')
					} else {
						caretPad.WriteByte(' ')
					}
				}
				fmt.Fprintf(sb, " %s | %s%s\n", pad, caretPad.String(), strings.Repeat("^", caretLen))
			}
		}
	}

	if d.Expected != "" {
		fmt.Fprintf(sb, "   = expected: %s\n", d.Expected)
	}
	if d.Actual != "" {
		fmt.Fprintf(sb, "   = actual:   %s\n", d.Actual)
	}
	if d.ProofStatus != "" {
		fmt.Fprintf(sb, "   = proof_status: %s\n", d.ProofStatus)
	}
	if len(d.DimDiff) > 0 {
		keys := sortedKeys(d.DimDiff)
		parts := make([]string, 0, len(keys))
		for _, k := range keys {
			parts = append(parts, fmt.Sprintf("%s: %s", k, d.DimDiff[k]))
		}
		fmt.Fprintf(sb, "   = dim_diff: {%s}\n", strings.Join(parts, ", "))
	}
	if len(d.Counterexample) > 0 {
		keys := sortedKeys(d.Counterexample)
		parts := make([]string, 0, len(keys))
		for _, k := range keys {
			parts = append(parts, fmt.Sprintf("%s = %s", k, d.Counterexample[k]))
		}
		fmt.Fprintf(sb, "   = counterexample: {%s}\n", strings.Join(parts, ", "))
	}
	if d.Hint != "" {
		fmt.Fprintf(sb, "   = hint: %s\n", d.Hint)
	}
}

func sortedKeys(m map[string]string) []string {
	keys := make([]string, 0, len(m))
	for k := range m {
		keys = append(keys, k)
	}
	sort.Strings(keys)
	return keys
}

// RuntimeError wraps a structured Diagnostic for runtime faults.
type RuntimeError struct {
	Diag Diagnostic
}

func (e *RuntimeError) Error() string { return e.Diag.Error() }
