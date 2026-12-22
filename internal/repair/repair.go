package repair

import (
	"fmt"
	"os"
	"path/filepath"
	"regexp"
	"strings"

	"noether/internal/cells"
	"noether/internal/kernel"
)

// Result captures an isolated sandbox repair attempt and its verified outcome.
type Result struct {
	File           string        `json:"file"`
	BeforeStatus   kernel.Status `json:"before_status"`
	AfterStatus    kernel.Status `json:"after_status"`
	BeforeRefuted  int           `json:"before_refuted"`
	AfterRefuted   int           `json:"after_refuted"`
	Repaired       bool          `json:"repaired"`
	Strategy       string        `json:"strategy,omitempty"`
	Line           int           `json:"line,omitempty"`
	OldLine        string        `json:"old_line,omitempty"`
	NewLine        string        `json:"new_line,omitempty"`
	PatchedSource  string        `json:"patched_source,omitempty"`
	Diagnostics    []string      `json:"diagnostics,omitempty"`
}

var massVarRe = regexp.MustCompile(`(?m)^\s*(?:let|const)\s+([A-Za-z_][A-Za-z0-9_]*)\s*(?::[^=]*)?=.*\[kg\]`)

// Attempt runs Level 8 self-aware isolated auto-repair inside a disposable temp sandbox:
// diagnoses refuted symbol cells, synthesizes candidate line repairs, re-verifies each
// candidate with cells.Analyze, and promotes ONLY a candidate that achieves 0 refuted cells.
func Attempt(file string) (Result, error) {
	srcBytes, err := os.ReadFile(file)
	if err != nil {
		return Result{}, err
	}
	origSrc := string(srcBytes)

	tmpDir, err := os.MkdirTemp("", "noether-repair-*")
	if err != nil {
		return Result{}, err
	}
	defer os.RemoveAll(tmpDir)

	isoFile := filepath.Join(tmpDir, filepath.Base(file))
	if err := os.WriteFile(isoFile, srcBytes, 0o600); err != nil {
		return Result{}, err
	}

	before, err := cells.Analyze(isoFile)
	if err != nil {
		return Result{}, err
	}
	res := Result{
		File:          file,
		BeforeStatus:  before.OverallStatus,
		AfterStatus:   before.OverallStatus,
		BeforeRefuted: before.RefutedCells,
		AfterRefuted:  before.RefutedCells,
	}
	if before.RefutedCells == 0 {
		return res, nil
	}

	// Collect root-cause refuted cells (ones with their own diagnostic error code).
	var rootCells []cells.Cell
	for _, c := range before.Cells {
		if c.Status == kernel.StatusRefuted {
			if c.Code != "" {
				rootCells = append(rootCells, c)
				res.Diagnostics = append(res.Diagnostics, fmt.Sprintf("L%d [%s]: %s (%s)", c.Line, c.Code, c.Message, c.Hint))
			}
		}
	}

	lines := strings.Split(origSrc, "\n")
	massVars := findMassVars(origSrc)

	type candidate struct {
		strategy string
		lineIdx  int
		newLine  string
	}
	var cands []candidate

	for _, rc := range rootCells {
		idx := rc.Line - 1
		if idx < 0 || idx >= len(lines) {
			continue
		}
		orig := lines[idx]

		// Strategy 1: E_DIM_MISMATCH missing factor of M^+1 -> try multiplying right-hand term by known [kg] symbol.
		if rc.Code == "E_DIM_MISMATCH" && strings.Contains(rc.Hint, "M^+1") {
			for _, mv := range massVars {
				// If line has `= A - B` or `= A + B`, try `= A - mv * B` and `= mv * A - B`.
				if eqIdx := strings.Index(orig, "="); eqIdx >= 0 {
					lhs := orig[:eqIdx+1]
					rhs := strings.TrimSpace(orig[eqIdx+1:])
					for _, op := range []string{" - ", " + "} {
						if opIdx := strings.Index(rhs, op); opIdx > 0 {
							leftTerm := strings.TrimSpace(rhs[:opIdx])
							rightTerm := strings.TrimSpace(rhs[opIdx+len(op):])
							cands = append(cands,
								candidate{
									strategy: fmt.Sprintf("dim-balance(multiply RHS term by mass %s)", mv),
									lineIdx:  idx,
									newLine:  fmt.Sprintf("%s %s%s%s * %s", lhs, leftTerm, op, mv, rightTerm),
								},
								candidate{
									strategy: fmt.Sprintf("dim-balance(multiply LHS term by mass %s)", mv),
									lineIdx:  idx,
									newLine:  fmt.Sprintf("%s %s * %s%s%s", lhs, mv, leftTerm, op, rightTerm),
								},
							)
						}
					}
				}
			}
		}
	}

	// Verify every candidate inside the isolated sandbox; promote the first verified clean repair.
	for _, cand := range cands {
		patchedLines := append([]string(nil), lines...)
		patchedLines[cand.lineIdx] = cand.newLine
		patched := strings.Join(patchedLines, "\n")
		if err := os.WriteFile(isoFile, []byte(patched), 0o600); err != nil {
			continue
		}
		after, err := cells.Analyze(isoFile)
		if err != nil {
			continue
		}
		if after.RefutedCells == 0 && after.OverallStatus != kernel.StatusRefuted {
			res.Repaired = true
			res.AfterStatus = after.OverallStatus
			res.AfterRefuted = after.RefutedCells
			res.Strategy = cand.strategy
			res.Line = cand.lineIdx + 1
			res.OldLine = lines[cand.lineIdx]
			res.NewLine = cand.newLine
			res.PatchedSource = patched
			return res, nil
		}
	}

	return res, nil
}

func findMassVars(src string) []string {
	matches := massVarRe.FindAllStringSubmatch(src, -1)
	var out []string
	seen := make(map[string]bool)
	for _, m := range matches {
		if len(m) >= 2 && !seen[m[1]] {
			seen[m[1]] = true
			out = append(out, m[1])
		}
	}
	return out
}
