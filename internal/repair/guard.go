package repair

import (
	"regexp"
	"strings"
)

// ---------------------------------------------------------------------------
// HARD SOUNDNESS GUARD
//
// Auto-repair must never "succeed" by weakening what a program claims. The
// following source regions are PROTECTED and are never edited by any repair
// class, and any diagnostic located inside one is refused (reported as
// UNREPAIRABLE) instead of being patched:
//
//   * theorem declarations (statement, requires clause, `by` strategy)
//   * assert / assert_eq / assert_ne ... call statements (the expectation)
//   * requires / ensures / invariant / decreases clauses
//   * prove / certify obligations
//
// In addition, after every candidate edit the multiset of protected fragments is
// compared with the original; any difference rejects the candidate outright.
// ---------------------------------------------------------------------------

var (
	assertRe  = regexp.MustCompile(`\bassert\w*\s*\(`)
	clauseRe  = regexp.MustCompile(`\b(requires|ensures|invariant|decreases|prove|certify)\b`)
	theoremRe = regexp.MustCompile(`^\s*(pub\s+)?theorem\b`)
	byRe      = regexp.MustCompile(`^\s*by\b`)
)

// codeView blanks string-literal contents and drops // comments so that
// structural scanning (braces, keywords) never trips over text in strings/comments.
func codeView(line string) string {
	r := []rune(line)
	out := make([]rune, 0, len(r))
	inStr := false
	for i := 0; i < len(r); i++ {
		c := r[i]
		if inStr {
			if c == '\\' && i+1 < len(r) {
				out = append(out, ' ', ' ')
				i++
				continue
			}
			if c == '"' {
				inStr = false
				out = append(out, '"')
				continue
			}
			out = append(out, ' ')
			continue
		}
		if c == '"' {
			inStr = true
			out = append(out, '"')
			continue
		}
		if c == '/' && i+1 < len(r) && r[i+1] == '/' {
			break
		}
		out = append(out, c)
	}
	return string(out)
}

func depthDelta(s string, open, closeCh rune) int {
	d := 0
	for _, c := range s {
		if c == open {
			d++
		} else if c == closeCh {
			d--
		}
	}
	return d
}

// protectedLines returns the set of 1-based line numbers that are protected.
func protectedLines(lines []string) map[int]bool {
	prot := map[int]bool{}
	views := make([]string, len(lines))
	for i, l := range lines {
		views[i] = codeView(l)
	}
	for i := 0; i < len(lines); i++ {
		v := views[i]
		switch {
		case theoremRe.MatchString(v):
			depth, opened := 0, false
			j := i
			for ; j < len(lines); j++ {
				prot[j+1] = true
				depth += depthDelta(views[j], '{', '}')
				if strings.Contains(views[j], "{") {
					opened = true
				}
				if opened && depth <= 0 {
					break
				}
			}
			// a trailing "by strategy;" line belongs to the theorem too
			for k := j + 1; k < len(lines) && k <= j+2; k++ {
				if strings.TrimSpace(views[k]) == "" {
					continue
				}
				if byRe.MatchString(views[k]) {
					prot[k+1] = true
				}
				break
			}
			i = j
			continue
		}
		if loc := assertRe.FindStringIndex(v); loc != nil {
			depth := 0
			j := i
			start := loc[0]
			for ; j < len(lines); j++ {
				seg := views[j]
				if j == i {
					seg = seg[start:]
				}
				prot[j+1] = true
				depth += depthDelta(seg, '(', ')')
				if depth <= 0 {
					break
				}
			}
			// lines after the assert start on the same line may hold more statements; protect whole line
			i = j
			continue
		}
		if clauseRe.MatchString(v) {
			prot[i+1] = true
		}
	}
	return prot
}

func normSpace(s string) string { return strings.Join(strings.Fields(s), " ") }

// protectedFragments lists the whitespace-normalized text of every protected line in order.
func protectedFragments(lines []string) []string {
	prot := protectedLines(lines)
	var out []string
	for i, l := range lines {
		if prot[i+1] {
			out = append(out, normSpace(l))
		}
	}
	return out
}

func equalStrings(a, b []string) bool {
	if len(a) != len(b) {
		return false
	}
	for i := range a {
		if a[i] != b[i] {
			return false
		}
	}
	return true
}
