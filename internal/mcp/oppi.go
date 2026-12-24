package mcp

import (
	"fmt"
	"os"
	"path/filepath"
	"strconv"
	"strings"
	"time"
)

const (
	defaultMaxOutputChars = 12000
	defaultToolTimeout    = 60 * time.Second
	maxAllowedToolTimeout = 600 * time.Second
)

// stripProgressFrames removes \r progress-bar overwrites on every line,
// normalizing \r\n to \n first so normal line endings are preserved.
func stripProgressFrames(s string) string {
	s = strings.ReplaceAll(s, "\r\n", "\n")
	if !strings.ContainsRune(s, '\r') {
		return s
	}
	lines := strings.Split(s, "\n")
	for i, line := range lines {
		if idx := strings.LastIndexByte(line, '\r'); idx >= 0 {
			lines[i] = line[idx+1:]
		}
	}
	return strings.Join(lines, "\n")
}

// FormatToolOutput applies oppi-style output hygiene:
//   - strips \r progress-bar frames on each line,
//   - caps output at maxChars using 1/3 head + 2/3 tail snapped to line boundaries,
//   - spills the full output to <workspaceDir>/.mcp-output/out_<seq>.txt with grep/sed hints.
func FormatToolOutput(raw, workspaceDir string, seq, maxChars int) string {
	if maxChars <= 0 {
		maxChars = defaultMaxOutputChars
	}
	cleaned := stripProgressFrames(raw)
	if len(cleaned) <= maxChars {
		return cleaned
	}

	headBudget := maxChars / 3
	tailBudget := maxChars - headBudget

	// Snap head cut backward to a newline boundary when one exists.
	headEnd := headBudget
	if nl := strings.LastIndexByte(cleaned[:headEnd], '\n'); nl > 0 {
		headEnd = nl + 1
	}

	// Snap tail start forward to a newline boundary when one exists.
	tailStart := len(cleaned) - tailBudget
	if tailStart < headEnd {
		tailStart = headEnd
	} else if nl := strings.IndexByte(cleaned[tailStart:], '\n'); nl >= 0 && tailStart+nl+1 < len(cleaned) {
		tailStart = tailStart + nl + 1
	}

	omitted := cleaned[headEnd:tailStart]
	omittedChars := len(omitted)
	omittedLines := strings.Count(omitted, "\n")
	if omittedChars > 0 && !strings.HasSuffix(omitted, "\n") {
		omittedLines++
	}
	headLines := strings.Count(cleaned[:headEnd], "\n")
	totalLines := strings.Count(cleaned, "\n") + 1
	tailStartLine := headLines + omittedLines + 1

	savedNote := "full output not saved (no workspace dir)"
	if workspaceDir != "" {
		outDir := filepath.Join(workspaceDir, ".mcp-output")
		if err := os.MkdirAll(outDir, 0o755); err == nil {
			fullPath := filepath.Join(outDir, fmt.Sprintf("out_%d.txt", seq))
			if err := os.WriteFile(fullPath, []byte(cleaned), 0o644); err == nil {
				savedNote = fmt.Sprintf("full output saved to %s (total %d lines); inspect with `grep -n <pat> %s` or `sed -n '%d,%dp' %s`",
					fullPath, totalLines, fullPath, headLines+1, tailStartLine-1, fullPath)
			}
		}
	}

	marker := fmt.Sprintf("\n... [truncated %d lines / %d chars (kept 1/3 head + 2/3 tail); %s] ...\n",
		omittedLines, omittedChars, savedNote)
	return cleaned[:headEnd] + marker + cleaned[tailStart:]
}

func envMaxOutputChars() int {
	if v := strings.TrimSpace(os.Getenv("NOETHER_MCP_MAX_OUTPUT_CHARS")); v != "" {
		if n, err := strconv.Atoi(v); err == nil && n > 0 {
			return n
		}
	}
	return defaultMaxOutputChars
}

// toolAliases maps common LLM parameter hallucinations/aliases to canonical names.
var toolAliases = map[string]map[string]string{
	"noether_check_program": {
		"code":      "source",
		"program":   "source",
		"content":   "source",
		"file":      "name",
		"filename":  "name",
		"file_path": "name",
		"path":      "name",
	},
	"noether_algebra_check": {
		"left":       "lhs",
		"right":      "rhs",
		"polynomial": "poly",
		"expr":       "poly",
		"bound":      "lower_bound",
		"lb":         "lower_bound",
		"terms":      "sos_terms",
		"squares":    "sos_terms",
		"id":         "name",
		"task":       "name",
	},
	"noether_vade_probe": {
		"family":          "name",
		"num_colors":      "colors",
		"k":               "colors",
		"timeoutSeconds":  "timeout_sec",
		"timeout_seconds": "timeout_sec",
		"step":            "shift_step",
	},
	"noether_flashback": {
		"cmd":          "action",
		"op":           "action",
		"snapshot_id":  "id",
		"flashback_id": "id",
	},
}

// normalizeToolArgs returns a shallow copy of args with known aliases rewritten
// to canonical keys (never overwriting a canonical key that is already present).
func normalizeToolArgs(tool string, args map[string]any) map[string]any {
	out := make(map[string]any, len(args))
	for k, v := range args {
		out[k] = v
	}
	aliases, ok := toolAliases[tool]
	if !ok {
		return out
	}
	for alias, canon := range aliases {
		if _, hasCanon := out[canon]; !hasCanon {
			if val, hasAlias := out[alias]; hasAlias {
				out[canon] = val
				delete(out, alias)
			}
		}
	}
	return out
}

var toolParamSpecs = map[string]string{
	"noether_truth_sink":    "max_counterexamples (int, optional)",
	"noether_check_program": "source (string, required; aliases: code, program, content), name (string, optional; aliases: file, filename, file_path, path), timeout_sec (int, optional)",
	"noether_algebra_check": "name (string, required; aliases: id, task), kind ('poly_eq'|'sos', required), lhs (string; alias: left), rhs (string; alias: right), poly (string; aliases: polynomial, expr), lower_bound (string; aliases: bound, lb), vars (string[]), sos_terms ({coeff,poly}[]; aliases: terms, squares)",
	"noether_vade_probe":    "name (string, required; alias: family), a (int, required), b (int, required), colors (int, required; aliases: num_colors, k), shifts (int[], required), d (int), shift_step (int; alias: step), distinct (bool), max_n (int), auto_lift (bool), timeout_sec (int; aliases: timeoutSeconds, timeout_seconds)",
	"noether_ledger_audit":  "check_drat (bool), cross_check (bool), check_lean (bool)",
	"noether_flashback":     "action ('save'|'list'|'restore', required; aliases: cmd, op), label (string), id (string; aliases: snapshot_id, flashback_id)",
}

func missingArgError(tool, reason string) map[string]any {
	params := toolParamSpecs[tool]
	msg := fmt.Sprintf("%s. Accepted parameters for %s: %s", reason, tool, params)
	return map[string]any{
		"status":     "ERROR",
		"error":      msg,
		"parameters": params,
	}
}

func timeoutRecoveryError(tool string, timeout time.Duration) map[string]any {
	var hint string
	switch tool {
	case "noether_vade_probe":
		hint = fmt.Sprintf("Retry with a larger timeout_sec (max %ds), reduce max_n, or pass fewer shifts per call.", int(maxAllowedToolTimeout/time.Second))
	case "noether_check_program":
		hint = fmt.Sprintf("Retry with a larger timeout_sec (max %ds) or reduce search bounds/loops inside the .noe program.", int(maxAllowedToolTimeout/time.Second))
	default:
		hint = fmt.Sprintf("Tool exceeded default %s timeout; retry with a smaller scope or higher server timeout.", timeout)
	}
	return map[string]any{
		"status": "TIMEOUT",
		"error":  fmt.Sprintf("%s timed out after %s. %s", tool, timeout, hint),
	}
}

func resolveToolTimeout(defaultDur time.Duration, args map[string]any) time.Duration {
	if defaultDur <= 0 {
		defaultDur = defaultToolTimeout
	}
	if ts := intArg(args, "timeout_sec", 0); ts > 0 {
		d := time.Duration(ts) * time.Second
		if d > maxAllowedToolTimeout {
			return maxAllowedToolTimeout
		}
		return d
	}
	return defaultDur
}
