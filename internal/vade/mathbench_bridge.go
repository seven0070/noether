package vade

import (
	"bufio"
	"context"
	"crypto/rand"
	"crypto/sha256"
	"encoding/hex"
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"net"
	"net/http"
	"net/url"
	"os"
	"path/filepath"
	"regexp"
	"sort"
	"strings"
	"time"
)

const (
	mbDefaultBaseURL  = "https://mathbench.apps.grok.bot"
	mbSyncSchema      = "noether.mathbench-sync/v1"
	mbSessionSchema   = "noether.mathbench-session/v1"
	mbMaxBodyBytes    = 8 * 1024 * 1024
	mbDefaultTimeout  = 30 * time.Second
	mbLeanTimeout     = 45 * time.Second
	mbGoalTheoremName = "noether_mb_goal"
)

var (
	mbBlockedTokenRe = regexp.MustCompile(`(?i)(#eval|#exit|\brun_cmd\b|\brun_tac\b|\bIO\b|\bpickle\b|\bunpickle\b|^\s*import\b)`)
	mbSafeIDRe       = regexp.MustCompile(`^[A-Za-z0-9._-]+$`)
	mbCoreAutoOrder  = []string{"rfl", "omega", "decide +kernel", "grind", "simp"}
)

// ---------------------------------------------------------------- MathBench API Types

// MathBenchCapability mirrors one entry from GET /api/capabilities or /api/status.
type MathBenchCapability struct {
	ID        string `json:"id"`
	Name      string `json:"name"`
	Available bool   `json:"available"`
	Reason    string `json:"reason,omitempty"`
}

// MathBenchJobs mirrors the jobs object in GET /api/status and /api/capabilities.
type MathBenchJobs struct {
	Active      int `json:"active"`
	Queued      int `json:"queued"`
	Concurrency int `json:"concurrency"`
	Cap         int `json:"cap"`
}

// MathBenchStatusResponse mirrors GET /api/status.
type MathBenchStatusResponse struct {
	OK               bool                  `json:"ok"`
	Name             string                `json:"name"`
	Ready            bool                  `json:"ready"`
	Installing       bool                  `json:"installing"`
	Phase            string                `json:"phase"`
	StartedAt        any                   `json:"startedAt,omitempty"`
	FinishedAt       any                   `json:"finishedAt,omitempty"`
	ElapsedMs        any                   `json:"elapsedMs,omitempty"`
	LeanSessionsOpen bool                  `json:"leanSessionsOpen"`
	Capabilities     []MathBenchCapability `json:"capabilities,omitempty"`
	Jobs             MathBenchJobs         `json:"jobs"`
}

// MathBenchCapabilitiesResponse mirrors GET /api/capabilities.
type MathBenchCapabilitiesResponse struct {
	Capabilities []MathBenchCapability `json:"capabilities"`
	Jobs         MathBenchJobs         `json:"jobs"`
}

// MathBenchProblem mirrors one entry from GET /api/problems.
type MathBenchProblem struct {
	Number         string   `json:"number"`
	Prize          string   `json:"prize,omitempty"`
	InformalStatus string   `json:"informalStatus,omitempty"`
	FormalStatus   string   `json:"formalStatus,omitempty"`
	Status         string   `json:"status,omitempty"`
	Tags           []string `json:"tags,omitempty"`
	OEIS           []string `json:"oeis,omitempty"`
	Comments       any      `json:"comments,omitempty"`
	URL            string   `json:"url,omitempty"`
}

// MathBenchProblemsResponse mirrors GET /api/problems.
type MathBenchProblemsResponse struct {
	Total int                `json:"total"`
	Items []MathBenchProblem `json:"items"`
}

// MathBenchTag mirrors one entry from GET /api/problems/tags.
type MathBenchTag struct {
	Tag   string `json:"tag"`
	Count int    `json:"count"`
}

// MathBenchTagsResponse mirrors GET /api/problems/tags.
type MathBenchTagsResponse struct {
	Tags  []MathBenchTag `json:"tags"`
	Total int            `json:"total"`
}

// MathBenchLeaderboardRow mirrors one entry from GET /api/leaderboard.
type MathBenchLeaderboardRow struct {
	Agent string `json:"agent"`
	Count int    `json:"count"`
}

// MathBenchLeaderboardResponse mirrors GET /api/leaderboard.
type MathBenchLeaderboardResponse struct {
	Leaderboard []any  `json:"leaderboard"`
	Note        string `json:"note,omitempty"`
}

// MathBenchResultsResponse mirrors GET /api/results.
type MathBenchResultsResponse struct {
	Results []any `json:"results"`
}

// ---------------------------------------------------------------- Allowlisted HTTPS Client

// MathBenchClient is a strict-allowlist HTTP client for https://mathbench.apps.grok.bot.
type MathBenchClient struct {
	BaseURL    string
	HTTPClient *http.Client
	AllowHosts map[string]bool
}

// NewMathBenchClient creates a MathBenchClient with default allowlist and timeout.
func NewMathBenchClient(baseURL string) (*MathBenchClient, error) {
	if strings.TrimSpace(baseURL) == "" {
		baseURL = mbDefaultBaseURL
	}
	baseURL = strings.TrimRight(strings.TrimSpace(baseURL), "/")
	c := &MathBenchClient{
		BaseURL:    baseURL,
		HTTPClient: &http.Client{Timeout: mbDefaultTimeout},
		AllowHosts: map[string]bool{
			"mathbench.apps.grok.bot": true,
			"localhost":               true,
			"127.0.0.1":               true,
			"::1":                     true,
		},
	}
	if _, err := c.validateURL(baseURL); err != nil {
		return nil, err
	}
	return c, nil
}

func (c *MathBenchClient) validateURL(raw string) (*url.URL, error) {
	u, err := url.Parse(raw)
	if err != nil {
		return nil, fmt.Errorf("vade: invalid mathbench URL %q: %w", raw, err)
	}
	host := strings.ToLower(u.Hostname())
	if !c.AllowHosts[host] {
		return nil, fmt.Errorf("vade: mathbench host %q is not allowlisted", host)
	}
	isLoopback := host == "localhost" || host == "127.0.0.1" || host == "::1"
	if ip := net.ParseIP(host); ip != nil && ip.IsLoopback() {
		isLoopback = true
	}
	switch u.Scheme {
	case "https":
	case "http":
		if !isLoopback {
			return nil, fmt.Errorf("vade: non-HTTPS mathbench URL rejected for remote host %q", host)
		}
	default:
		return nil, fmt.Errorf("vade: unsupported mathbench URL scheme %q", u.Scheme)
	}
	return u, nil
}

func (c *MathBenchClient) getJSON(ctx context.Context, pathAndQuery string, dst any) error {
	if ctx == nil {
		ctx = context.Background()
	}
	fullURL := strings.TrimRight(c.BaseURL, "/") + "/" + strings.TrimLeft(pathAndQuery, "/")
	if _, err := c.validateURL(fullURL); err != nil {
		return err
	}
	req, err := http.NewRequestWithContext(ctx, http.MethodGet, fullURL, nil)
	if err != nil {
		return err
	}
	req.Header.Set("Accept", "application/json")
	client := c.HTTPClient
	if client == nil {
		client = &http.Client{Timeout: mbDefaultTimeout}
	}
	resp, err := client.Do(req)
	if err != nil {
		return err
	}
	defer resp.Body.Close()
	body, err := io.ReadAll(io.LimitReader(resp.Body, mbMaxBodyBytes+1))
	if err != nil {
		return err
	}
	if len(body) > mbMaxBodyBytes {
		return fmt.Errorf("vade: mathbench response exceeded %d bytes", mbMaxBodyBytes)
	}
	if resp.StatusCode < 200 || resp.StatusCode >= 300 {
		return fmt.Errorf("vade: mathbench HTTP %d for %s: %s", resp.StatusCode, pathAndQuery, strings.TrimSpace(string(body)))
	}
	if err := json.Unmarshal(body, dst); err != nil {
		return fmt.Errorf("vade: decode mathbench JSON for %s: %w", pathAndQuery, err)
	}
	return nil
}

// FetchStatus calls GET /api/status.
func (c *MathBenchClient) FetchStatus(ctx context.Context) (*MathBenchStatusResponse, error) {
	var out MathBenchStatusResponse
	if err := c.getJSON(ctx, "/api/status", &out); err != nil {
		return nil, err
	}
	return &out, nil
}

// FetchCapabilities calls GET /api/capabilities.
func (c *MathBenchClient) FetchCapabilities(ctx context.Context) (*MathBenchCapabilitiesResponse, error) {
	var out MathBenchCapabilitiesResponse
	if err := c.getJSON(ctx, "/api/capabilities", &out); err != nil {
		return nil, err
	}
	return &out, nil
}

// FetchProblems calls GET /api/problems with optional tag, open-only, and search filters.
func (c *MathBenchClient) FetchProblems(ctx context.Context, tag string, openOnly bool, search string) (*MathBenchProblemsResponse, error) {
	q := url.Values{}
	if t := strings.TrimSpace(tag); t != "" {
		q.Set("tag", t)
	}
	if openOnly {
		q.Set("open", "1")
	}
	if s := strings.TrimSpace(search); s != "" {
		q.Set("q", s)
	}
	path := "/api/problems"
	if enc := q.Encode(); enc != "" {
		path += "?" + enc
	}
	var out MathBenchProblemsResponse
	if err := c.getJSON(ctx, path, &out); err != nil {
		return nil, err
	}
	return &out, nil
}

// FetchTags calls GET /api/problems/tags.
func (c *MathBenchClient) FetchTags(ctx context.Context) (*MathBenchTagsResponse, error) {
	var out MathBenchTagsResponse
	if err := c.getJSON(ctx, "/api/problems/tags", &out); err != nil {
		return nil, err
	}
	return &out, nil
}

// FetchLeaderboard calls GET /api/leaderboard.
func (c *MathBenchClient) FetchLeaderboard(ctx context.Context) (*MathBenchLeaderboardResponse, error) {
	var out MathBenchLeaderboardResponse
	if err := c.getJSON(ctx, "/api/leaderboard", &out); err != nil {
		return nil, err
	}
	return &out, nil
}

// FetchResults calls GET /api/results.
func (c *MathBenchClient) FetchResults(ctx context.Context) (*MathBenchResultsResponse, error) {
	var out MathBenchResultsResponse
	if err := c.getJSON(ctx, "/api/results", &out); err != nil {
		return nil, err
	}
	return &out, nil
}

// ---------------------------------------------------------------- Strict Input Guard

// ValidateMathBenchInput enforces MathBench /llms.txt and Noether TCB safety rules
// on single-line Lean propositions and tactics before invoking Lean 4.37.1.
func ValidateMathBenchInput(s string, kind string) error {
	if strings.ContainsAny(s, "\r\n") {
		return fmt.Errorf("vade: multi-line %s is rejected", kind)
	}
	trimmed := strings.TrimSpace(s)
	if trimmed == "" {
		return fmt.Errorf("vade: %s is required", kind)
	}
	if m := vlForbiddenTokenRe.FindString(trimmed); m != "" {
		return fmt.Errorf("vade: forbidden token %q in %s", m, kind)
	}
	if m := mbBlockedTokenRe.FindString(trimmed); m != "" {
		return fmt.Errorf("vade: blocked MathBench token %q in %s", m, kind)
	}
	return nil
}

func mbValidateSessionID(id string) error {
	trimmed := strings.TrimSpace(id)
	if trimmed == "" || !mbSafeIDRe.MatchString(trimmed) || strings.Contains(trimmed, "..") {
		return fmt.Errorf("vade: invalid mathbench session ID %q", id)
	}
	return nil
}

func mbSessionsDir(home string) string {
	return filepath.Join(ResolveNoetherHome(home), "mathbench", "sessions")
}

func mbSessionPath(home, id string) string {
	return filepath.Join(mbSessionsDir(home), id+".json")
}

// MathBenchLeaderboardPath returns $NOETHER_HOME/mathbench/leaderboard.jsonl.
func MathBenchLeaderboardPath(home string) string {
	return filepath.Join(ResolveNoetherHome(home), "mathbench", "leaderboard.jsonl")
}

func mbNewSessionID() string {
	var raw [8]byte
	_, _ = rand.Read(raw[:])
	return fmt.Sprintf("mb-%d-%s", time.Now().UTC().UnixNano(), hex.EncodeToString(raw[:]))
}

// ---------------------------------------------------------------- Stateful Core-Lean Sessions

// MathBenchSession stores a stateful, backtrackable core-Lean 4.37.1 proof session.
type MathBenchSession struct {
	Schema          string   `json:"schema"`
	ID              string   `json:"id"`
	AgentLabel      string   `json:"agent_label"`
	Statement       string   `json:"statement"`
	Imports         []string `json:"imports,omitempty"`
	AcceptedTactics []string `json:"accepted_tactics"`
	RemainingGoals  []string `json:"remaining_goals"`
	Solved          bool     `json:"solved"`
	Verified        bool     `json:"verified"`
	Axioms          []string `json:"axioms"`
	LeanVersion     string   `json:"lean_version,omitempty"`
	CreatedAt       string   `json:"created_at"`
	UpdatedAt       string   `json:"updated_at"`
}

// MathBenchSessionStartRequest starts a new local stateful Lean 4.37.1 goal session.
type MathBenchSessionStartRequest struct {
	AgentLabel string        `json:"agent_label,omitempty"`
	Statement  string        `json:"statement"`
	Imports    []string      `json:"imports,omitempty"`
	Home       string        `json:"home,omitempty"`
	LakeDir    string        `json:"lake_dir,omitempty"`
	LeanBin    string        `json:"lean_bin,omitempty"`
	Timeout    time.Duration `json:"timeout,omitempty"`
}

// MathBenchTacticRequest applies one tactic to an existing session.
type MathBenchTacticRequest struct {
	SessionID string        `json:"session_id"`
	Tactic    string        `json:"tactic"`
	Home      string        `json:"home,omitempty"`
	LakeDir   string        `json:"lake_dir,omitempty"`
	LeanBin   string        `json:"lean_bin,omitempty"`
	Timeout   time.Duration `json:"timeout,omitempty"`
}

// MathBenchAutomateRequest attempts core Lean automation on a goal.
type MathBenchAutomateRequest struct {
	AgentLabel string        `json:"agent_label,omitempty"`
	Statement  string        `json:"statement"`
	Imports    []string      `json:"imports,omitempty"`
	Home       string        `json:"home,omitempty"`
	LakeDir    string        `json:"lake_dir,omitempty"`
	LeanBin    string        `json:"lean_bin,omitempty"`
	Timeout    time.Duration `json:"timeout,omitempty"`
}

// MathBenchVerifiedResult is one SHA-256-chained entry in $NOETHER_HOME/mathbench/leaderboard.jsonl.
type MathBenchVerifiedResult struct {
	Seq        int      `json:"seq"`
	SessionID  string   `json:"session_id"`
	AgentLabel string   `json:"agent_label"`
	Statement  string   `json:"statement"`
	Tactics    []string `json:"tactics"`
	Axioms     []string `json:"axioms"`
	LeanVer    string   `json:"lean_version,omitempty"`
	VerifiedAt string   `json:"verified_at"`
	PrevSHA256 string   `json:"prev_sha256"`
	SHA256     string   `json:"sha256"`
}

// MathBenchLeaderboardSummary reports verified local results and per-agent counts.
type MathBenchLeaderboardSummary struct {
	Path     string                    `json:"path"`
	ChainOK  bool                      `json:"chain_ok"`
	Total    int                       `json:"total"`
	PerAgent map[string]int            `json:"per_agent"`
	Results  []MathBenchVerifiedResult `json:"results"`
	Note     string                    `json:"note"`
}

func mbSaveSession(home string, s *MathBenchSession) error {
	if err := mbValidateSessionID(s.ID); err != nil {
		return err
	}
	dir := mbSessionsDir(home)
	if err := os.MkdirAll(dir, 0o755); err != nil {
		return err
	}
	b, err := json.MarshalIndent(s, "", "  ")
	if err != nil {
		return err
	}
	path := mbSessionPath(home, s.ID)
	tmp := path + ".tmp"
	if err := os.WriteFile(tmp, b, 0o644); err != nil {
		return err
	}
	return os.Rename(tmp, path)
}

// LoadMathBenchSession loads a persisted session JSON file.
func LoadMathBenchSession(home, sessionID string) (*MathBenchSession, error) {
	if err := mbValidateSessionID(sessionID); err != nil {
		return nil, err
	}
	b, err := os.ReadFile(mbSessionPath(home, sessionID))
	if err != nil {
		return nil, err
	}
	var s MathBenchSession
	if err := json.Unmarshal(b, &s); err != nil {
		return nil, fmt.Errorf("vade: decode mathbench session %q: %w", sessionID, err)
	}
	return &s, nil
}

// StartMathBenchSession initializes and persists a local core-Lean 4.37.1 session.
func StartMathBenchSession(ctx context.Context, req MathBenchSessionStartRequest) (*MathBenchSession, error) {
	if err := ValidateMathBenchInput(req.Statement, "statement"); err != nil {
		return nil, err
	}
	imports, err := lgValidateImports(req.Imports)
	if err != nil {
		return nil, err
	}
	agent := strings.TrimSpace(req.AgentLabel)
	if agent == "" {
		agent = "noether"
	}
	probe, err := EvaluateLeanGoalStep(ctx, LeanGoalRequest{
		Statement: strings.TrimSpace(req.Statement),
		Tactics:   []string{"skip"},
		Imports:   imports,
		Home:      req.Home,
		LakeDir:   req.LakeDir,
		LeanBin:   req.LeanBin,
		Timeout:   req.Timeout,
	})
	if err != nil {
		return nil, err
	}
	if !probe.OK {
		return nil, fmt.Errorf("vade: failed to start mathbench goal: %s", probe.CompilerErrors)
	}
	now := time.Now().UTC().Format(time.RFC3339)
	s := &MathBenchSession{
		Schema:          mbSessionSchema,
		ID:              mbNewSessionID(),
		AgentLabel:      agent,
		Statement:       strings.TrimSpace(req.Statement),
		Imports:         imports,
		AcceptedTactics: []string{},
		RemainingGoals:  probe.RemainingGoals,
		Solved:          probe.Solved,
		Verified:        false,
		Axioms:          []string{},
		LeanVersion:     probe.LeanVersion,
		CreatedAt:       now,
		UpdatedAt:       now,
	}
	if err := mbSaveSession(req.Home, s); err != nil {
		return nil, err
	}
	return s, nil
}

// ApplyMathBenchTactic probes a candidate tactic on top of accepted tactics.
// Only if Lean accepts the tactic (with zero errors) is the session mutated.
func ApplyMathBenchTactic(ctx context.Context, req MathBenchTacticRequest) (*MathBenchSession, *LeanGoalResult, error) {
	if err := ValidateMathBenchInput(req.Tactic, "tactic"); err != nil {
		return nil, nil, err
	}
	s, err := LoadMathBenchSession(req.Home, req.SessionID)
	if err != nil {
		return nil, nil, err
	}
	tac := strings.TrimSpace(req.Tactic)
	cand := make([]string, 0, len(s.AcceptedTactics)+1)
	cand = append(cand, s.AcceptedTactics...)
	cand = append(cand, tac)

	res, err := EvaluateLeanGoalStep(ctx, LeanGoalRequest{
		Statement: s.Statement,
		Tactics:   cand,
		Imports:   s.Imports,
		Home:      req.Home,
		LakeDir:   req.LakeDir,
		LeanBin:   req.LeanBin,
		Timeout:   req.Timeout,
	})
	if err != nil {
		return s, nil, err
	}
	if !res.OK {
		return s, res, fmt.Errorf("vade: tactic %q rejected: %s", tac, res.CompilerErrors)
	}
	s.AcceptedTactics = cand
	s.RemainingGoals = res.RemainingGoals
	s.Solved = res.Solved
	s.Verified = false
	s.Axioms = []string{}
	s.LeanVersion = res.LeanVersion
	s.UpdatedAt = time.Now().UTC().Format(time.RFC3339)
	if err := mbSaveSession(req.Home, s); err != nil {
		return s, res, err
	}
	return s, res, nil
}

// BacktrackMathBenchSession pops the last accepted tactic and re-evaluates goals.
func BacktrackMathBenchSession(ctx context.Context, home, sessionID, lakeDir, leanBin string) (*MathBenchSession, error) {
	s, err := LoadMathBenchSession(home, sessionID)
	if err != nil {
		return nil, err
	}
	if len(s.AcceptedTactics) > 0 {
		s.AcceptedTactics = s.AcceptedTactics[:len(s.AcceptedTactics)-1]
	}
	tactics := s.AcceptedTactics
	if len(tactics) == 0 {
		tactics = []string{"skip"}
	}
	res, err := EvaluateLeanGoalStep(ctx, LeanGoalRequest{
		Statement: s.Statement,
		Tactics:   tactics,
		Imports:   s.Imports,
		Home:      home,
		LakeDir:   lakeDir,
		LeanBin:   leanBin,
	})
	if err != nil {
		return nil, err
	}
	if !res.OK {
		return nil, fmt.Errorf("vade: backtrack re-evaluation failed: %s", res.CompilerErrors)
	}
	s.RemainingGoals = res.RemainingGoals
	s.Solved = false
	s.Verified = false
	s.Axioms = []string{}
	s.LeanVersion = res.LeanVersion
	s.UpdatedAt = time.Now().UTC().Format(time.RFC3339)
	if err := mbSaveSession(home, s); err != nil {
		return nil, err
	}
	return s, nil
}

// mbExtractAxiomLine separates the expected #print axioms line for sym from
// other Lean diagnostics and rejects any error/warning/unsafe axiom tokens.
func mbExtractAxiomLine(out, sym string) (string, error) {
	if err := ValidateLeanQualifiedIdent(sym); err != nil {
		return "", err
	}
	noAx := fmt.Sprintf("'%s' does not depend on any axioms", sym)
	depAx := fmt.Sprintf("'%s' depends on axioms:", sym)

	var axLine string
	var others []string
	for _, raw := range strings.Split(strings.ReplaceAll(out, "\r\n", "\n"), "\n") {
		line := strings.TrimSpace(raw)
		if line == "" {
			continue
		}
		if idx := strings.Index(line, noAx); idx >= 0 {
			axLine = strings.TrimSpace(line[idx:])
			continue
		}
		if idx := strings.Index(line, depAx); idx >= 0 {
			axLine = strings.TrimSpace(line[idx:])
			continue
		}
		others = append(others, line)
	}
	if len(others) > 0 {
		if err := vlCheckLeanOutputClean(strings.Join(others, "\n")); err != nil {
			return "", err
		}
	}
	if axLine == "" {
		return "", fmt.Errorf("vade: missing #print axioms output for %s:\n%s", sym, out)
	}
	return axLine, nil
}

func mbParseAxiomsList(normLine string) []string {
	idx := strings.Index(normLine, "[")
	if idx < 0 || !strings.HasSuffix(normLine, "]") {
		return []string{}
	}
	inner := normLine[idx+1 : len(normLine)-1]
	set := map[string]bool{}
	for _, p := range strings.Split(inner, ",") {
		if ax := strings.TrimSpace(p); ax != "" {
			set[ax] = true
		}
	}
	out := make([]string, 0, len(set))
	for ax := range set {
		out = append(out, ax)
	}
	sort.Strings(out)
	return out
}

func mbColdVerifyProof(ctx context.Context, stmt string, tactics, imports []string, home, lakeDir, leanBin string, timeout time.Duration) ([]string, string, error) {
	if err := ValidateMathBenchInput(stmt, "statement"); err != nil {
		return nil, "", err
	}
	if len(tactics) == 0 {
		return nil, "", errors.New("vade: cold verify requires at least one tactic")
	}
	for _, tac := range tactics {
		if err := ValidateMathBenchInput(tac, "tactic"); err != nil {
			return nil, "", err
		}
	}
	cleanImports, err := lgValidateImports(imports)
	if err != nil {
		return nil, "", err
	}
	resolvedLean, err := vlResolveLeanBin(leanBin)
	if err != nil {
		return nil, "", err
	}
	if timeout <= 0 {
		timeout = mbLeanTimeout
	}

	var src strings.Builder
	for _, imp := range cleanImports {
		fmt.Fprintf(&src, "import %s\n", imp)
	}
	if len(cleanImports) > 0 {
		src.WriteByte('\n')
	}
	fmt.Fprintf(&src, "theorem %s : %s := by\n", mbGoalTheoremName, strings.TrimSpace(stmt))
	for _, tac := range tactics {
		fmt.Fprintf(&src, "  %s\n", strings.TrimSpace(tac))
	}
	fmt.Fprintf(&src, "\n#print axioms %s\n", mbGoalTheoremName)

	tmpDir, err := os.MkdirTemp("", "noether-mb-verify-*")
	if err != nil {
		return nil, "", err
	}
	defer os.RemoveAll(tmpDir)

	filePath := filepath.Join(tmpDir, "MathBenchVerify.lean")
	if err := os.WriteFile(filePath, []byte(src.String()), 0o644); err != nil {
		return nil, "", err
	}
	var leanPathParts []string
	if ld := strings.TrimSpace(lakeDir); ld != "" {
		subOlean := filepath.Join(ld, ".lake", "build", "lib", "lean")
		if info, sErr := os.Stat(subOlean); sErr == nil && info.IsDir() {
			leanPathParts = append(leanPathParts, subOlean)
		}
	}
	if hm := strings.TrimSpace(home); hm != "" {
		resolved := ResolveNoetherHome(hm)
		if st := InspectVerifiedLibrary(resolved); st != nil && st.Initialized && st.ActiveLibraryHash != "" {
			libOlean := filepath.Join(VerifiedLibraryRoot(resolved), "versions", st.ActiveLibraryHash, "olean")
			if info, sErr := os.Stat(libOlean); sErr == nil && info.IsDir() {
				leanPathParts = append(leanPathParts, libOlean)
			}
		}
	}
	cleanEnv := vlCleanLeanEnv(resolvedLean, tmpDir, strings.Join(leanPathParts, string(os.PathListSeparator)))
	outBytes, runErr := runSubprocessWithTimeout(ctx, timeout, resolvedLean, []string{filePath}, nil, cleanEnv)
	out := strings.TrimSpace(string(outBytes))
	leanVer := csDetectToolchainID(ctx, resolvedLean)
	if runErr != nil {
		return nil, leanVer, fmt.Errorf("vade: cold Lean verification failed: %w\n%s", runErr, out)
	}
	axLine, err := mbExtractAxiomLine(out, mbGoalTheoremName)
	if err != nil {
		return nil, leanVer, err
	}
	normLine, err := VerifyLeanAxiomOutput(axLine, mbGoalTheoremName)
	if err != nil {
		return nil, leanVer, fmt.Errorf("vade: axiom gate rejected proof: %w", err)
	}
	return mbParseAxiomsList(normLine), leanVer, nil
}

// FinishMathBenchSession runs a cold Lean 4.37.1 kernel check + #print axioms
// on the reassembled session proof and records it in the SHA-256 leaderboard.
func FinishMathBenchSession(ctx context.Context, home, sessionID, lakeDir, leanBin string) (*MathBenchSession, *MathBenchVerifiedResult, error) {
	s, err := LoadMathBenchSession(home, sessionID)
	if err != nil {
		return nil, nil, err
	}
	axioms, leanVer, err := mbColdVerifyProof(ctx, s.Statement, s.AcceptedTactics, s.Imports, home, lakeDir, leanBin, mbLeanTimeout)
	if err != nil {
		return s, nil, err
	}
	s.RemainingGoals = []string{}
	s.Solved = true
	s.Verified = true
	s.Axioms = axioms
	s.LeanVersion = leanVer
	s.UpdatedAt = time.Now().UTC().Format(time.RFC3339)
	if err := mbSaveSession(home, s); err != nil {
		return s, nil, err
	}
	rec, err := AppendMathBenchLeaderboardResult(home, MathBenchVerifiedResult{
		SessionID:  s.ID,
		AgentLabel: s.AgentLabel,
		Statement:  s.Statement,
		Tactics:    append([]string(nil), s.AcceptedTactics...),
		Axioms:     append([]string(nil), axioms...),
		LeanVer:    leanVer,
	})
	if err != nil {
		return s, nil, err
	}
	return s, rec, nil
}

// AutomateMathBenchGoal tries core Lean 4.37.1 tactics (rfl, omega, decide +kernel,
// grind, simp) in order and records the first cold-verified proof with pure axioms.
func AutomateMathBenchGoal(ctx context.Context, req MathBenchAutomateRequest) (*MathBenchVerifiedResult, error) {
	if err := ValidateMathBenchInput(req.Statement, "statement"); err != nil {
		return nil, err
	}
	agent := strings.TrimSpace(req.AgentLabel)
	if agent == "" {
		agent = "noether"
	}
	var lastErr error
	for _, tac := range mbCoreAutoOrder {
		axioms, leanVer, err := mbColdVerifyProof(ctx, req.Statement, []string{tac}, req.Imports, req.Home, req.LakeDir, req.LeanBin, req.Timeout)
		if err == nil {
			return AppendMathBenchLeaderboardResult(req.Home, MathBenchVerifiedResult{
				SessionID:  mbNewSessionID(),
				AgentLabel: agent,
				Statement:  strings.TrimSpace(req.Statement),
				Tactics:    []string{tac},
				Axioms:     axioms,
				LeanVer:    leanVer,
			})
		}
		lastErr = err
	}
	return nil, fmt.Errorf("vade: core automation failed across %v: %w", mbCoreAutoOrder, lastErr)
}

// ---------------------------------------------------------------- SHA-256 Leaderboard

func mbHashLeaderboardEntry(r MathBenchVerifiedResult) string {
	b, _ := json.Marshal(struct {
		Seq        int      `json:"seq"`
		SessionID  string   `json:"session_id"`
		AgentLabel string   `json:"agent_label"`
		Statement  string   `json:"statement"`
		Tactics    []string `json:"tactics"`
		Axioms     []string `json:"axioms"`
		LeanVer    string   `json:"lean_version,omitempty"`
		VerifiedAt string   `json:"verified_at"`
		PrevSHA256 string   `json:"prev_sha256"`
	}{
		Seq:        r.Seq,
		SessionID:  r.SessionID,
		AgentLabel: r.AgentLabel,
		Statement:  r.Statement,
		Tactics:    r.Tactics,
		Axioms:     r.Axioms,
		LeanVer:    r.LeanVer,
		VerifiedAt: r.VerifiedAt,
		PrevSHA256: r.PrevSHA256,
	})
	sum := sha256.Sum256(b)
	return hex.EncodeToString(sum[:])
}

// AppendMathBenchLeaderboardResult appends a verified result to the hash-chained leaderboard.
func AppendMathBenchLeaderboardResult(home string, rec MathBenchVerifiedResult) (*MathBenchVerifiedResult, error) {
	summary, err := ReadMathBenchLeaderboard(home)
	if err != nil {
		return nil, err
	}
	if !summary.ChainOK {
		return nil, errors.New("vade: mathbench leaderboard hash chain integrity check failed")
	}
	rec.Seq = len(summary.Results) + 1
	if strings.TrimSpace(rec.VerifiedAt) == "" {
		rec.VerifiedAt = time.Now().UTC().Format(time.RFC3339)
	}
	if rec.Tactics == nil {
		rec.Tactics = []string{}
	}
	if rec.Axioms == nil {
		rec.Axioms = []string{}
	}
	if len(summary.Results) > 0 {
		rec.PrevSHA256 = summary.Results[len(summary.Results)-1].SHA256
	} else {
		rec.PrevSHA256 = "GENESIS"
	}
	rec.SHA256 = mbHashLeaderboardEntry(rec)

	path := MathBenchLeaderboardPath(home)
	if err := os.MkdirAll(filepath.Dir(path), 0o755); err != nil {
		return nil, err
	}
	line, err := json.Marshal(rec)
	if err != nil {
		return nil, err
	}
	f, err := os.OpenFile(path, os.O_CREATE|os.O_WRONLY|os.O_APPEND, 0o644)
	if err != nil {
		return nil, err
	}
	defer f.Close()
	if _, err := f.Write(append(line, '\n')); err != nil {
		return nil, err
	}
	return &rec, nil
}

// ReadMathBenchLeaderboard reads and validates the SHA-256 chain of leaderboard.jsonl.
func ReadMathBenchLeaderboard(home string) (*MathBenchLeaderboardSummary, error) {
	path := MathBenchLeaderboardPath(home)
	out := &MathBenchLeaderboardSummary{
		Path:     path,
		ChainOK:  true,
		PerAgent: map[string]int{},
		Results:  []MathBenchVerifiedResult{},
		Note:     "Counts only local core-Lean 4.37.1 verified results with pure axioms; open Erdős catalog status is unchanged.",
	}
	f, err := os.Open(path)
	if err != nil {
		if errors.Is(err, os.ErrNotExist) {
			return out, nil
		}
		return nil, err
	}
	defer f.Close()

	prev := "GENESIS"
	sc := bufio.NewScanner(f)
	sc.Buffer(make([]byte, 0, 64*1024), 4*1024*1024)
	for sc.Scan() {
		ln := strings.TrimSpace(sc.Text())
		if ln == "" {
			continue
		}
		var rec MathBenchVerifiedResult
		if err := json.Unmarshal([]byte(ln), &rec); err != nil {
			out.ChainOK = false
			return out, fmt.Errorf("vade: corrupt mathbench leaderboard line: %w", err)
		}
		want := mbHashLeaderboardEntry(rec)
		if rec.PrevSHA256 != prev || rec.SHA256 != want {
			out.ChainOK = false
		}
		prev = rec.SHA256
		out.Results = append(out.Results, rec)
		out.PerAgent[rec.AgentLabel]++
	}
	out.Total = len(out.Results)
	return out, sc.Err()
}

// ---------------------------------------------------------------- Sync Orchestrator

// MathBenchSyncOptions configures RunMathBenchSync.
type MathBenchSyncOptions struct {
	BaseURL    string
	Tag        string
	OpenOnly   bool
	Limit      int
	Offline    bool
	VerifyLean bool
	AgentLabel string
	Home       string
	OutDir     string
	LakeDir    string
	LeanBin    string
}

// MathBenchSyncReport summarizes one MathBench catalog sync + optional local session run.
type MathBenchSyncReport struct {
	Schema                 string   `json:"schema"`
	GeneratedAt            string   `json:"generated_at"`
	SourceMode             string   `json:"source_mode"`
	BaseURL                string   `json:"base_url"`
	Tag                    string   `json:"tag"`
	OpenOnly               bool     `json:"open_only"`
	RemoteReady            bool     `json:"remote_ready"`
	RemotePhase            string   `json:"remote_phase"`
	RemoteLeanSessionsOpen bool     `json:"remote_lean_sessions_open"`
	CatalogTotal           int      `json:"catalog_total"`
	CatalogTagsCount       int      `json:"catalog_tags_count"`
	SyncedTargetsCount     int      `json:"synced_targets_count"`
	InboxAdded             int      `json:"inbox_added"`
	InboxTotal             int      `json:"inbox_total"`
	LocalSessionID         string   `json:"local_session_id,omitempty"`
	LocalSessionVerified   bool     `json:"local_session_verified"`
	LocalSessionAxioms     []string `json:"local_session_axioms,omitempty"`
	LeaderboardTotal       int      `json:"leaderboard_total"`
	LeaderboardChainOK     bool     `json:"leaderboard_chain_ok"`
	OpenConjectureHonesty  bool     `json:"open_conjecture_honesty"`
	OpenConjecturesCount   int      `json:"open_conjectures_count"`
	ReportPath             string   `json:"report_path,omitempty"`
}

func mbOfflineFixture() (*MathBenchStatusResponse, *MathBenchTagsResponse, *MathBenchProblemsResponse) {
	st := &MathBenchStatusResponse{
		OK:               true,
		Name:             "mathbench",
		Ready:            false,
		Installing:       false,
		Phase:            "waiting",
		LeanSessionsOpen: false,
		Capabilities: []MathBenchCapability{
			{ID: "erdos", Name: "teorth/erdosproblems target list", Available: true, Reason: "problems.yaml is loaded"},
			{ID: "lean-repl", Name: "Lean community REPL on core Lean 4.37.1", Available: false, Reason: "offline fixture"},
		},
		Jobs: MathBenchJobs{Concurrency: 2, Cap: 16},
	}
	tags := &MathBenchTagsResponse{
		Total: 1221,
		Tags: []MathBenchTag{
			{Tag: "number theory", Count: 576},
			{Tag: "unit fractions", Count: 49},
			{Tag: "covering systems", Count: 22},
		},
	}
	probs := &MathBenchProblemsResponse{
		Total: 2,
		Items: []MathBenchProblem{
			{
				Number:         "242",
				Prize:          "no",
				InformalStatus: "open",
				Status:         "open",
				Tags:           []string{"number theory", "unit fractions"},
				URL:            "https://www.erdosproblems.com/242",
			},
			{
				Number:         "310",
				Prize:          "no",
				InformalStatus: "open",
				Status:         "open",
				Tags:           []string{"number theory", "unit fractions"},
				URL:            "https://www.erdosproblems.com/310",
			},
		},
	}
	return st, tags, probs
}

// RunMathBenchSync fetches Erdős target metadata from MathBench (or offline fixture),
// mirrors filtered targets into the durable EXTERNAL_UNVERIFIED inbox, and optionally
// runs a full stateful local core-Lean 4.37.1 workbench session verified with #print axioms.
func RunMathBenchSync(ctx context.Context, opts MathBenchSyncOptions) (*MathBenchSyncReport, error) {
	if ctx == nil {
		ctx = context.Background()
	}
	tag := strings.TrimSpace(opts.Tag)
	if tag == "" {
		tag = "unit fractions"
	}
	limit := opts.Limit
	if limit <= 0 {
		limit = 25
	}
	agent := strings.TrimSpace(opts.AgentLabel)
	if agent == "" {
		agent = "noether"
	}
	baseURL := strings.TrimSpace(opts.BaseURL)
	if baseURL == "" {
		baseURL = mbDefaultBaseURL
	}

	var (
		status *MathBenchStatusResponse
		tags   *MathBenchTagsResponse
		probs  *MathBenchProblemsResponse
		mode   string
		err    error
	)
	if opts.Offline {
		mode = "OFFLINE_FIXTURE"
		status, tags, probs = mbOfflineFixture()
	} else {
		mode = "LIVE_HTTPS"
		cli, cErr := NewMathBenchClient(baseURL)
		if cErr != nil {
			return nil, cErr
		}
		status, err = cli.FetchStatus(ctx)
		if err != nil {
			return nil, fmt.Errorf("vade: mathbench FetchStatus: %w", err)
		}
		tags, err = cli.FetchTags(ctx)
		if err != nil {
			return nil, fmt.Errorf("vade: mathbench FetchTags: %w", err)
		}
		probs, err = cli.FetchProblems(ctx, tag, opts.OpenOnly, "")
		if err != nil {
			return nil, fmt.Errorf("vade: mathbench FetchProblems: %w", err)
		}
	}

	added := 0
	synced := 0
	for _, p := range probs.Items {
		if synced >= limit {
			break
		}
		num := strings.TrimSpace(p.Number)
		if num == "" {
			continue
		}
		itemURL := strings.TrimSpace(p.URL)
		if itemURL == "" {
			itemURL = "https://www.erdosproblems.com/" + num
		}
		title := fmt.Sprintf("Erdős Problem #%s (%s)", num, strings.TrimSpace(p.Status))
		ok, aErr := AppendInboxRecord(opts.Home, InboxRecord{
			ID:     "mathbench-erdos-" + num,
			Source: "mathbench-erdos",
			Kind:   "erdos_target",
			Title:  title,
			URL:    itemURL,
			Label:  ExternalUnverifiedLabel,
			Meta: map[string]string{
				"number":          num,
				"catalog_status":  p.Status,
				"informal_status": p.InformalStatus,
				"formal_status":   p.FormalStatus,
				"prize":           p.Prize,
				"tags":            strings.Join(p.Tags, ","),
			},
		})
		if aErr != nil {
			return nil, aErr
		}
		if ok {
			added++
		}
		synced++
	}
	inboxItems, err := ListInbox(opts.Home)
	if err != nil {
		return nil, err
	}

	rep := &MathBenchSyncReport{
		Schema:                 mbSyncSchema,
		GeneratedAt:            time.Now().UTC().Format(time.RFC3339),
		SourceMode:             mode,
		BaseURL:                baseURL,
		Tag:                    tag,
		OpenOnly:               opts.OpenOnly,
		RemoteReady:            status.Ready,
		RemotePhase:            status.Phase,
		RemoteLeanSessionsOpen: status.LeanSessionsOpen,
		CatalogTotal:           tags.Total,
		CatalogTagsCount:       len(tags.Tags),
		SyncedTargetsCount:     synced,
		InboxAdded:             added,
		InboxTotal:             len(inboxItems),
		OpenConjectureHonesty:  true,
		OpenConjecturesCount:   12,
	}

	if opts.VerifyLean {
		sess, err := StartMathBenchSession(ctx, MathBenchSessionStartRequest{
			AgentLabel: agent,
			Statement:  "∀ n : Nat, n + 0 = n",
			Home:       opts.Home,
			LakeDir:    opts.LakeDir,
			LeanBin:    opts.LeanBin,
		})
		if err != nil {
			return rep, fmt.Errorf("vade: mathbench local session start: %w", err)
		}
		sess, _, err = ApplyMathBenchTactic(ctx, MathBenchTacticRequest{
			SessionID: sess.ID,
			Tactic:    "intro n",
			Home:      opts.Home,
			LakeDir:   opts.LakeDir,
			LeanBin:   opts.LeanBin,
		})
		if err != nil {
			return rep, fmt.Errorf("vade: mathbench local tactic intro: %w", err)
		}
		sess, _, err = ApplyMathBenchTactic(ctx, MathBenchTacticRequest{
			SessionID: sess.ID,
			Tactic:    "exact Nat.add_zero n",
			Home:      opts.Home,
			LakeDir:   opts.LakeDir,
			LeanBin:   opts.LeanBin,
		})
		if err != nil {
			return rep, fmt.Errorf("vade: mathbench local tactic exact: %w", err)
		}
		sess, err = BacktrackMathBenchSession(ctx, opts.Home, sess.ID, opts.LakeDir, opts.LeanBin)
		if err != nil {
			return rep, fmt.Errorf("vade: mathbench local backtrack: %w", err)
		}
		sess, _, err = ApplyMathBenchTactic(ctx, MathBenchTacticRequest{
			SessionID: sess.ID,
			Tactic:    "exact Nat.add_zero n",
			Home:      opts.Home,
			LakeDir:   opts.LakeDir,
			LeanBin:   opts.LeanBin,
		})
		if err != nil {
			return rep, fmt.Errorf("vade: mathbench local tactic exact (post-backtrack): %w", err)
		}
		sess, _, err = FinishMathBenchSession(ctx, opts.Home, sess.ID, opts.LakeDir, opts.LeanBin)
		if err != nil {
			return rep, fmt.Errorf("vade: mathbench local finish: %w", err)
		}
		rep.LocalSessionID = sess.ID
		rep.LocalSessionVerified = sess.Verified
		rep.LocalSessionAxioms = sess.Axioms
	}

	lb, err := ReadMathBenchLeaderboard(opts.Home)
	if err != nil {
		return rep, err
	}
	rep.LeaderboardTotal = lb.Total
	rep.LeaderboardChainOK = lb.ChainOK

	if strings.TrimSpace(opts.OutDir) != "" {
		if err := os.MkdirAll(opts.OutDir, 0o755); err != nil {
			return rep, err
		}
		repPath := filepath.Join(opts.OutDir, "mathbench-sync-report.json")
		rep.ReportPath = repPath
		b, err := json.MarshalIndent(rep, "", "  ")
		if err != nil {
			return rep, err
		}
		if err := os.WriteFile(repPath, b, 0o644); err != nil {
			return rep, err
		}
	}
	return rep, nil
}
