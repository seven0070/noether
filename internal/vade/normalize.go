package vade

import (
	"regexp"
	"strings"
)

var reRepeatedDeclHeader = regexp.MustCompile(`^(?:theorem|lemma|example)\s+.*:=\s*by\s*$`)

// NormalizeLeanProofBody cleans common LLM formatting defects before the
// anti-cheat guard runs:
//   - normalizes CRLF to LF and strips surrounding markdown fences;
//   - strips an accidental repeated `theorem/lemma/example ... := by` header
//     ONLY when followed by a non-empty tactic body (single-line payloads like
//     `theorem sneaky : False := by sorry` are left intact for the guard);
//   - strips a standalone leading `by` line when followed by tactic lines;
//   - expands leading tabs to 2 spaces and dedents the common leading indent
//     across all non-empty lines while preserving relative nested indentation.
func NormalizeLeanProofBody(body string) string {
	s := stripMarkdownFences(strings.ReplaceAll(body, "\r\n", "\n"))
	lines := strings.Split(s, "\n")

	// Trim leading and trailing blank lines.
	for len(lines) > 0 && strings.TrimSpace(lines[0]) == "" {
		lines = lines[1:]
	}
	for len(lines) > 0 && strings.TrimSpace(lines[len(lines)-1]) == "" {
		lines = lines[:len(lines)-1]
	}
	if len(lines) == 0 {
		return ""
	}

	// Strip accidental repeated header line only when tactic lines follow.
	if len(lines) > 1 {
		first := strings.TrimSpace(lines[0])
		if reRepeatedDeclHeader.MatchString(first) || first == "by" {
			lines = lines[1:]
			for len(lines) > 0 && strings.TrimSpace(lines[0]) == "" {
				lines = lines[1:]
			}
		}
	}
	if len(lines) == 0 {
		return ""
	}

	// Expand leading tabs to two spaces and compute minimum common leading indent.
	expanded := make([]string, len(lines))
	minIndent := -1
	for i, line := range lines {
		trimmedRight := strings.TrimRight(line, " \t")
		if strings.TrimSpace(trimmedRight) == "" {
			expanded[i] = ""
			continue
		}
		var lead strings.Builder
		idx := 0
		for idx < len(trimmedRight) {
			if trimmedRight[idx] == ' ' {
				lead.WriteByte(' ')
				idx++
			} else if trimmedRight[idx] == '\t' {
				lead.WriteString("  ")
				idx++
			} else {
				break
			}
		}
		indentLen := lead.Len()
		if minIndent < 0 || indentLen < minIndent {
			minIndent = indentLen
		}
		expanded[i] = lead.String() + trimmedRight[idx:]
	}

	if minIndent > 0 {
		for i, line := range expanded {
			if len(line) >= minIndent {
				expanded[i] = line[minIndent:]
			}
		}
	}

	return strings.Join(expanded, "\n")
}
