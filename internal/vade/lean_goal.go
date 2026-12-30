package vade

import (
	"context"
	"errors"
	"fmt"
	"os"
	"path/filepath"
	"strings"
	"time"
)

const (
	lgResultSchema    = "noether.lean-goal/v1"
	lgDefaultTimeout  = 45 * time.Second
)

// LeanGoalRequest specifies a pure-core Lean 4.37.1 one-tactic (or multi-tactic)
// goal-state evaluation request.
type LeanGoalRequest struct {
	Statement string        `json:"statement"`
	Tactics   []string      `json:"tactics"`
	Imports   []string      `json:"imports,omitempty"`
	Home      string        `json:"home,omitempty"`
	LakeDir   string        `json:"lake_dir,omitempty"`
	LeanBin   string        `json:"lean_bin,omitempty"`
	Timeout   time.Duration `json:"timeout,omitempty"`
}

// LeanGoalResult reports the exact remaining goals (or proof completion / compiler
// errors) returned by Lean 4.37.1 after applying the requested tactic(s).
type LeanGoalResult struct {
	Schema         string   `json:"schema"`
	OK             bool     `json:"ok"`
	Solved         bool     `json:"solved"`
	Statement      string   `json:"statement"`
	Tactics        []string `json:"tactics"`
	RemainingGoals []string `json:"remaining_goals"`
	CompilerErrors string   `json:"compiler_errors,omitempty"`
	LeanVersion    string   `json:"lean_version,omitempty"`
	ElapsedMs      int64    `json:"elapsed_ms"`
}

// parseLeanUnsolvedGoals extracts individual goal blocks from Lean 4.37.1's
// "unsolved goals" diagnostic output.
func parseLeanUnsolvedGoals(out string) []string {
	idx := strings.Index(out, "unsolved goals")
	if idx < 0 {
		return nil
	}
	body := out[idx+len("unsolved goals"):]
	// Strip leading newline / whitespace.
	body = strings.TrimLeft(body, ":\r\n ")
	if body == "" {
		return nil
	}
	lines := strings.Split(body, "\n")
	var goals []string
	var cur []string
	flush := func() {
		blk := strings.TrimSpace(strings.Join(cur, "\n"))
		if blk != "" {
			goals = append(goals, blk)
		}
		cur = nil
	}
	for _, raw := range lines {
		ln := strings.TrimRight(raw, "\r")
		trimmed := strings.TrimSpace(ln)
		// Stop if Lean emits a separate subsequent diagnostic header.
		if len(cur) > 0 && (strings.Contains(trimmed, ": error:") || strings.Contains(trimmed, ": warning:")) {
			flush()
			break
		}
		if trimmed == "" {
			flush()
			continue
		}
		if strings.HasPrefix(trimmed, "case ") && len(cur) > 0 {
			flush()
		}
		cur = append(cur, ln)
	}
	flush()
	return goals
}

func lgValidateImports(imports []string) ([]string, error) {
	clean := make([]string, 0, len(imports))
	seen := map[string]bool{}
	for _, raw := range imports {
		imp := strings.TrimSpace(raw)
		if imp == "" || seen[imp] {
			continue
		}
		var modName string
		switch {
		case strings.HasPrefix(imp, "NoetherSubstrate."):
			modName = strings.TrimPrefix(imp, "NoetherSubstrate.")
		case strings.HasPrefix(imp, "NoetherLib."):
			modName = strings.TrimPrefix(imp, "NoetherLib.")
		default:
			return nil, fmt.Errorf("vade: untrusted import %q (only NoetherSubstrate.<Mod> and NoetherLib.<Mod> allowed)", imp)
		}
		if err := vlValidateModuleName(modName); err != nil {
			return nil, fmt.Errorf("vade: invalid import module %q: %w", imp, err)
		}
		seen[imp] = true
		clean = append(clean, imp)
	}
	return clean, nil
}

// EvaluateLeanGoalStep runs a pure-core Lean 4.37.1 tactic probe in an isolated
// temp workspace and returns exact remaining goals (when tactics apply cleanly
// without finishing the proof), Solved=true (when zero goals remain), or exact
// compiler errors (when a tactic is invalid).
func EvaluateLeanGoalStep(ctx context.Context, req LeanGoalRequest) (*LeanGoalResult, error) {
	if ctx == nil {
		ctx = context.Background()
	}
	start := time.Now()
	stmt := strings.TrimSpace(req.Statement)
	if stmt == "" {
		return nil, errors.New("vade: lean-goal statement is required")
	}
	tactics := make([]string, 0, len(req.Tactics))
	for _, t := range req.Tactics {
		tt := strings.TrimSpace(t)
		if tt != "" {
			tactics = append(tactics, tt)
		}
	}
	if len(tactics) == 0 {
		return nil, errors.New("vade: lean-goal requires at least one tactic")
	}
	if vlForbiddenTokenRe.MatchString(stmt) {
		return nil, errors.New("vade: forbidden token detected in lean-goal statement")
	}
	for _, tac := range tactics {
		if vlForbiddenTokenRe.MatchString(tac) {
			return nil, fmt.Errorf("vade: forbidden token detected in tactic %q", tac)
		}
	}
	imports, err := lgValidateImports(req.Imports)
	if err != nil {
		return nil, err
	}

	leanBin, err := vlResolveLeanBin(req.LeanBin)
	if err != nil {
		return nil, err
	}
	timeout := req.Timeout
	if timeout <= 0 {
		timeout = lgDefaultTimeout
	}

	var src strings.Builder
	for _, imp := range imports {
		fmt.Fprintf(&src, "import %s\n", imp)
	}
	if len(imports) > 0 {
		src.WriteByte('\n')
	}
	fmt.Fprintf(&src, "theorem noether_goal_probe : %s := by\n", stmt)
	for _, tac := range tactics {
		fmt.Fprintf(&src, "  %s\n", tac)
	}

	tmpDir, err := os.MkdirTemp("", "noether-goal-*")
	if err != nil {
		return nil, fmt.Errorf("vade: create temp lean-goal dir: %w", err)
	}
	defer os.RemoveAll(tmpDir)

	probePath := filepath.Join(tmpDir, "GoalProbe.lean")
	if err := os.WriteFile(probePath, []byte(src.String()), 0o644); err != nil {
		return nil, fmt.Errorf("vade: write goal probe: %w", err)
	}

	var leanPathParts []string
	if lakeDir := strings.TrimSpace(req.LakeDir); lakeDir != "" {
		subOlean := filepath.Join(lakeDir, ".lake", "build", "lib", "lean")
		if info, sErr := os.Stat(subOlean); sErr == nil && info.IsDir() {
			leanPathParts = append(leanPathParts, subOlean)
		}
	}
	if home := strings.TrimSpace(req.Home); home != "" {
		resolved := ResolveNoetherHome(home)
		if st := InspectVerifiedLibrary(resolved); st != nil && st.Initialized && st.ActiveLibraryHash != "" {
			libOlean := filepath.Join(VerifiedLibraryRoot(resolved), "versions", st.ActiveLibraryHash, "olean")
			if info, sErr := os.Stat(libOlean); sErr == nil && info.IsDir() {
				leanPathParts = append(leanPathParts, libOlean)
			}
		}
	}
	cleanEnv := vlCleanLeanEnv(leanBin, tmpDir, strings.Join(leanPathParts, string(os.PathListSeparator)))
	outBytes, runErr := runSubprocessWithTimeout(ctx, timeout, leanBin, []string{probePath}, nil, cleanEnv)
	out := strings.TrimSpace(string(outBytes))
	leanVer := csDetectToolchainID(ctx, leanBin)

	res := &LeanGoalResult{
		Schema:         lgResultSchema,
		Statement:      stmt,
		Tactics:        tactics,
		RemainingGoals: []string{},
		LeanVersion:    leanVer,
		ElapsedMs:      time.Since(start).Milliseconds(),
	}

	if runErr == nil && vlCheckLeanOutputClean(out) == nil {
		res.OK = true
		res.Solved = true
		return res, nil
	}
	if goals := parseLeanUnsolvedGoals(out); len(goals) > 0 {
		res.OK = true
		res.Solved = false
		res.RemainingGoals = goals
		return res, nil
	}
	res.OK = false
	res.Solved = false
	res.CompilerErrors = out
	if res.CompilerErrors == "" && runErr != nil {
		res.CompilerErrors = runErr.Error()
	}
	return res, nil
}
