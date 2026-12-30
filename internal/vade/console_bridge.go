package vade

import (
	"bytes"
	"context"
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
	cbDefaultBaseURL   = "https://noether-console.apps.grok.bot"
	cbDefaultTokenEnv  = "NOETHER_CONSOLE_TOKEN"
	cbMaxBodyBytes     = 4 * 1024 * 1024 // 4 MiB cap on external REST payloads
	cbDefaultTimeout   = 30 * time.Second
	cbReportSchema     = "noether.console-sync/v1"
	cbExternalHintTag  = "EXTERNAL_REMOTE_HINT"
)

var cbHexPrefixRe = regexp.MustCompile(`^[0-9a-fA-F]{6,64}$`)

// ---------------------------------------------------------------- OpenAPI 3.0.3 DTOs for noether-console.apps.grok.bot

// ConsoleTarget mirrors each target entry in /api/v1/status and /api/v1/frontiers.
type ConsoleTarget struct {
	ID     string `json:"id"`
	Name   string `json:"name"`
	Status string `json:"status"`
}

// ConsoleStatusData mirrors data inside GET /api/v1/status.
type ConsoleStatusData struct {
	Generation         int             `json:"generation"`
	Stage              string          `json:"stage"`
	Diversity          float64         `json:"diversity"`
	ConceptLibrarySize int             `json:"concept_library_size"`
	StoreSize          int             `json:"store_size"`
	ChainOK            bool            `json:"chain_ok"`
	Judge              string          `json:"judge"`
	JudgeCachePresent  bool            `json:"judge_cache_present"`
	PremiseIndexBytes  int64           `json:"premise_index_bytes"`
	Targets            []ConsoleTarget `json:"targets"`
	Totals             map[string]any  `json:"totals,omitempty"`
	FeatureFlags       map[string]any  `json:"feature_flags,omitempty"`
}

// ConsoleStatusResponse is the response envelope of GET /api/v1/status.
type ConsoleStatusResponse struct {
	APIVersion string            `json:"apiVersion"`
	Timestamp  string            `json:"timestamp"`
	OK         bool              `json:"ok"`
	Command    string            `json:"command,omitempty"`
	ExitCode   int               `json:"exitCode"`
	Cached     bool              `json:"cached"`
	Data       ConsoleStatusData `json:"data"`
}

// ConsoleFrontiersResponse is the response envelope of GET /api/v1/frontiers.
type ConsoleFrontiersResponse struct {
	APIVersion string `json:"apiVersion"`
	Timestamp  string `json:"timestamp"`
	OK         bool   `json:"ok"`
	Data       struct {
		Targets []ConsoleTarget `json:"targets"`
	} `json:"data"`
}

// ConsoleWorldAgent mirrors an agent entry in GET /api/v1/world.
type ConsoleWorldAgent struct {
	ID         string  `json:"id"`
	Generation int     `json:"generation"`
	Fitness    float64 `json:"fitness"`
	X          int     `json:"x"`
	Y          int     `json:"y"`
}

// ConsoleWorldResponse is the response envelope of GET /api/v1/world.
type ConsoleWorldResponse struct {
	APIVersion  string              `json:"apiVersion"`
	Timestamp   string              `json:"timestamp"`
	OK          bool                `json:"ok"`
	Generation  int                 `json:"generation"`
	Tick        int                 `json:"tick"`
	Agents      []ConsoleWorldAgent `json:"agents"`
	ASCII       string              `json:"ascii,omitempty"`
	Metrics     map[string]any      `json:"metrics,omitempty"`
	SourceFiles []string            `json:"sourceFiles,omitempty"`
}

// ConsoleConceptRow mirrors a concept entry in GET /api/v1/library.
type ConsoleConceptRow struct {
	Family      string  `json:"family"`
	Fingerprint string  `json:"fingerprint"`
	Formal      string  `json:"formal"`
	Generation  *int    `json:"generation"`
	Kind        string  `json:"kind"`
	Label       string  `json:"label"`
	Owner       string  `json:"owner"`
	Statement   string  `json:"statement"`
	Utility     float64 `json:"utility"`
}

// ConsoleLibraryResponse is the response envelope of GET /api/v1/library.
type ConsoleLibraryResponse struct {
	APIVersion         string              `json:"apiVersion"`
	Timestamp          string              `json:"timestamp"`
	OK                 bool                `json:"ok"`
	Page               int                 `json:"page"`
	PageSize           int                 `json:"pageSize"`
	Total              int                 `json:"total"`
	Labels             []string            `json:"labels,omitempty"`
	Kinds              []string            `json:"kinds,omitempty"`
	Rows               []ConsoleConceptRow `json:"rows"`
	BestConcepts       []ConsoleConceptRow `json:"bestConcepts,omitempty"`
	BestProvedConcepts []ConsoleConceptRow `json:"bestProvedConcepts,omitempty"`
}

// ConsolePremiseResponse is the response envelope of GET /api/v1/premise?q=...
type ConsolePremiseResponse struct {
	APIVersion string `json:"apiVersion"`
	Timestamp  string `json:"timestamp"`
	OK         bool   `json:"ok"`
	Query      string `json:"query"`
	Data       struct {
		Method  string       `json:"method"`
		OK      bool         `json:"ok"`
		Query   string       `json:"query"`
		Results []PremiseHit `json:"results"`
	} `json:"data"`
}

// ConsoleResumeResponse is the response envelope of GET/POST /api/v1/resume.
type ConsoleResumeResponse struct {
	APIVersion    string         `json:"apiVersion"`
	Timestamp     string         `json:"timestamp"`
	OK            bool           `json:"ok"`
	ViewOnly      bool           `json:"viewOnly"`
	ResumeEnabled bool           `json:"resumeEnabled"`
	TokenRequired bool           `json:"tokenRequired"`
	Job           map[string]any `json:"job,omitempty"`
}

// ConsoleSnapshotFixture bundles all REST payloads for deterministic offline sync/tests.
type ConsoleSnapshotFixture struct {
	Status    ConsoleStatusResponse    `json:"status"`
	Frontiers ConsoleFrontiersResponse `json:"frontiers"`
	World     ConsoleWorldResponse     `json:"world"`
	Library   ConsoleLibraryResponse   `json:"library"`
}

// ---------------------------------------------------------------- Allowlisted HTTPS Client

// ConsoleClient is a strict-allowlist, zero-dependency HTTP client for
// https://noether-console.apps.grok.bot (and loopback httptest servers).
type ConsoleClient struct {
	BaseURL    string
	TokenEnv   string
	HTTPClient *http.Client
	AllowHosts map[string]bool
}

// NewConsoleClient creates a ConsoleClient with default host allowlist and timeout.
func NewConsoleClient(baseURL string) (*ConsoleClient, error) {
	if strings.TrimSpace(baseURL) == "" {
		baseURL = cbDefaultBaseURL
	}
	baseURL = strings.TrimRight(strings.TrimSpace(baseURL), "/")
	c := &ConsoleClient{
		BaseURL:  baseURL,
		TokenEnv: cbDefaultTokenEnv,
		HTTPClient: &http.Client{
			Timeout: cbDefaultTimeout,
		},
		AllowHosts: map[string]bool{
			"noether-console.apps.grok.bot": true,
			"localhost":                     true,
			"127.0.0.1":                     true,
			"::1":                           true,
		},
	}
	if err := c.validateURL(baseURL); err != nil {
		return nil, err
	}
	return c, nil
}

func (c *ConsoleClient) validateURL(rawURL string) error {
	u, err := url.Parse(rawURL)
	if err != nil {
		return fmt.Errorf("vade: invalid console URL %q: %w", rawURL, err)
	}
	host := strings.ToLower(u.Hostname())
	if !c.AllowHosts[host] {
		return fmt.Errorf("vade: console host %q not in allowlist", host)
	}
	isLoopback := host == "localhost" || host == "127.0.0.1" || host == "::1"
	if ip := net.ParseIP(host); ip != nil && ip.IsLoopback() {
		isLoopback = true
	}
	if u.Scheme != "https" && !(u.Scheme == "http" && isLoopback) {
		return fmt.Errorf("vade: console URL %q must use https (http allowed on loopback only)", rawURL)
	}
	return nil
}

func (c *ConsoleClient) getJSON(ctx context.Context, path string, out any) error {
	fullURL := c.BaseURL + path
	if err := c.validateURL(fullURL); err != nil {
		return err
	}
	req, err := http.NewRequestWithContext(ctx, http.MethodGet, fullURL, nil)
	if err != nil {
		return err
	}
	req.Header.Set("Accept", "application/json")
	req.Header.Set("User-Agent", "Noether/46.0")
	resp, err := c.HTTPClient.Do(req)
	if err != nil {
		return fmt.Errorf("vade: GET %s: %w", path, err)
	}
	defer resp.Body.Close()
	body, err := io.ReadAll(io.LimitReader(resp.Body, cbMaxBodyBytes+1))
	if err != nil {
		return err
	}
	if int64(len(body)) > cbMaxBodyBytes {
		return fmt.Errorf("vade: response from %s exceeded %d bytes", path, cbMaxBodyBytes)
	}
	if resp.StatusCode != http.StatusOK {
		return fmt.Errorf("vade: GET %s returned HTTP %d", path, resp.StatusCode)
	}
	if err := json.Unmarshal(body, out); err != nil {
		return fmt.Errorf("vade: decode %s: %w", path, err)
	}
	return nil
}

func (c *ConsoleClient) GetStatus(ctx context.Context) (*ConsoleStatusResponse, error) {
	var out ConsoleStatusResponse
	if err := c.getJSON(ctx, "/api/v1/status", &out); err != nil {
		return nil, err
	}
	return &out, nil
}

func (c *ConsoleClient) GetFrontiers(ctx context.Context) (*ConsoleFrontiersResponse, error) {
	var out ConsoleFrontiersResponse
	if err := c.getJSON(ctx, "/api/v1/frontiers", &out); err != nil {
		return nil, err
	}
	return &out, nil
}

func (c *ConsoleClient) GetWorld(ctx context.Context) (*ConsoleWorldResponse, error) {
	var out ConsoleWorldResponse
	if err := c.getJSON(ctx, "/api/v1/world", &out); err != nil {
		return nil, err
	}
	return &out, nil
}

func (c *ConsoleClient) GetLibrary(ctx context.Context, q, label, kind string, page int) (*ConsoleLibraryResponse, error) {
	vals := url.Values{}
	if q != "" {
		vals.Set("q", q)
	}
	if label != "" {
		vals.Set("label", label)
	}
	if kind != "" {
		vals.Set("kind", kind)
	}
	if page > 0 {
		vals.Set("page", fmt.Sprintf("%d", page))
	}
	path := "/api/v1/library"
	if enc := vals.Encode(); enc != "" {
		path += "?" + enc
	}
	var out ConsoleLibraryResponse
	if err := c.getJSON(ctx, path, &out); err != nil {
		return nil, err
	}
	return &out, nil
}

func (c *ConsoleClient) GetPremise(ctx context.Context, query string) (*ConsolePremiseResponse, error) {
	q := strings.TrimSpace(query)
	if q == "" {
		return nil, errors.New("vade: premise query must be non-empty")
	}
	if len(q) > bm25MaxQuery {
		q = q[:bm25MaxQuery]
	}
	var out ConsolePremiseResponse
	if err := c.getJSON(ctx, "/api/v1/premise?q="+url.QueryEscape(q), &out); err != nil {
		return nil, err
	}
	for i := range out.Data.Results {
		out.Data.Results[i].Source = cbExternalHintTag
	}
	return &out, nil
}

func (c *ConsoleClient) GetResumeStatus(ctx context.Context) (*ConsoleResumeResponse, error) {
	var out ConsoleResumeResponse
	if err := c.getJSON(ctx, "/api/v1/resume", &out); err != nil {
		return nil, err
	}
	return &out, nil
}

// PostResume triggers a bounded generation step via POST /api/v1/resume using
// an env-only bearer token (never logged or returned).
func (c *ConsoleClient) PostResume(ctx context.Context, target int) (*ConsoleResumeResponse, error) {
	if target < 1 || target > 100000 {
		return nil, fmt.Errorf("vade: resume target %d out of bounds [1..100000]", target)
	}
	tokenEnv := c.TokenEnv
	if tokenEnv == "" {
		tokenEnv = cbDefaultTokenEnv
	}
	token := strings.TrimSpace(os.Getenv(tokenEnv))
	if token == "" {
		return nil, fmt.Errorf("vade: bearer token env %s is unset (POST /api/v1/resume requires owner token)", tokenEnv)
	}
	fullURL := c.BaseURL + "/api/v1/resume"
	if err := c.validateURL(fullURL); err != nil {
		return nil, err
	}
	payload, _ := json.Marshal(map[string]int{"target": target})
	req, err := http.NewRequestWithContext(ctx, http.MethodPost, fullURL, bytes.NewReader(payload))
	if err != nil {
		return nil, err
	}
	req.Header.Set("Content-Type", "application/json")
	req.Header.Set("Accept", "application/json")
	req.Header.Set("Authorization", "Bearer "+token)
	resp, err := c.HTTPClient.Do(req)
	if err != nil {
		return nil, fmt.Errorf("vade: POST /api/v1/resume: %w", err)
	}
	defer resp.Body.Close()
	body, err := io.ReadAll(io.LimitReader(resp.Body, cbMaxBodyBytes))
	if err != nil {
		return nil, err
	}
	if resp.StatusCode != http.StatusOK {
		return nil, fmt.Errorf("vade: POST /api/v1/resume returned HTTP %d", resp.StatusCode)
	}
	var out ConsoleResumeResponse
	if err := json.Unmarshal(body, &out); err != nil {
		return nil, fmt.Errorf("vade: decode resume response: %w", err)
	}
	return &out, nil
}

// ---------------------------------------------------------------- Pure-Core Lean 4.37.1 Normalizer

// NormalizedConsoleConcept holds a sanitized, pure-core Lean 4.37.1 candidate module
// derived from an untrusted ConsoleConceptRow.
type NormalizedConsoleConcept struct {
	Fingerprint string `json:"fingerprint"`
	ModuleName  string `json:"module_name"`
	DeclName    string `json:"decl_name"`
	Label       string `json:"label"`
	Kind        string `json:"kind"`
	Owner       string `json:"owner"`
	Utility     float64 `json:"utility"`
	Source      string `json:"source"`
	Promoted    bool   `json:"promoted"`
	Status      string `json:"status"` // NORMALIZED | PROMOTED_LEAN_VERIFIED | REJECTED_PURE_CORE_LEAN | REJECTED_UNSAFE
	Reason      string `json:"reason,omitempty"`
}

// NormalizeConsoleConceptToPureCore translates an external Noether Console Lean 4
// snippet (using ℕ/ℤ/by ring/concept_{seq}) into a pure-core Lean 4.37.1 module
// with zero Mathlib and fail-closed rejection of any forbidden tokens or imports.
func NormalizeConsoleConceptToPureCore(row ConsoleConceptRow) (NormalizedConsoleConcept, error) {
	fp := strings.TrimSpace(row.Fingerprint)
	if !cbHexPrefixRe.MatchString(fp) {
		sum := sha256.Sum256([]byte(row.Formal + "|" + row.Statement))
		fp = hex.EncodeToString(sum[:])
	}
	shortFP := strings.ToLower(fp)
	if len(shortFP) > 10 {
		shortFP = shortFP[:10]
	}
	modName := "ConsoleConcept" + strings.ToUpper(shortFP)
	declName := "console_concept_" + shortFP

	out := NormalizedConsoleConcept{
		Fingerprint: fp,
		ModuleName:  modName,
		DeclName:    declName,
		Label:       row.Label,
		Kind:        row.Kind,
		Owner:       row.Owner,
		Utility:     row.Utility,
	}

	raw := strings.TrimSpace(row.Formal)
	if raw == "" {
		out.Status = "REJECTED_UNSAFE"
		out.Reason = "empty formal Lean snippet"
		return out, errors.New(out.Reason)
	}
	if strings.Contains(raw, "\nimport ") || strings.HasPrefix(raw, "import ") {
		out.Status = "REJECTED_UNSAFE"
		out.Reason = "external imports forbidden in harvested console concept"
		return out, errors.New(out.Reason)
	}
	if vlForbiddenTokenRe.MatchString(raw) {
		out.Status = "REJECTED_UNSAFE"
		out.Reason = "forbidden token detected in external concept"
		return out, errors.New(out.Reason)
	}

	// Deterministic syntax translation to pure-core Lean 4.37.1 (zero Mathlib).
	src := raw
	src = strings.ReplaceAll(src, "concept_{seq}", declName)
	src = strings.ReplaceAll(src, "ℕ", "Nat")
	src = strings.ReplaceAll(src, "ℤ", "Int")
	src = strings.ReplaceAll(src, ":= by ring", ":= by grind")
	if !strings.HasSuffix(src, "\n") {
		src += "\n"
	}

	if err := vlValidateModuleName(modName); err != nil {
		out.Status = "REJECTED_UNSAFE"
		out.Reason = err.Error()
		return out, err
	}
	stripped, _, err := vlValidateModuleSource(src)
	if err != nil {
		out.Status = "REJECTED_UNSAFE"
		out.Reason = err.Error()
		return out, err
	}
	if len(vlExtractPublicDecls(stripped)) == 0 {
		out.Status = "REJECTED_UNSAFE"
		out.Reason = "no public theorem/lemma/def after normalization"
		return out, errors.New(out.Reason)
	}

	out.Source = src
	out.Status = "NORMALIZED"
	return out, nil
}

// ---------------------------------------------------------------- Verbatim Fixture from noether-console.apps.grok.bot

// DefaultConsoleSnapshotFixture returns a deterministic offline fixture built
// from verbatim records captured from https://noether-console.apps.grok.bot.
func DefaultConsoleSnapshotFixture() ConsoleSnapshotFixture {
	gen303 := 303
	gen331 := 331
	targets := []ConsoleTarget{
		{ID: "erdos_straus", Name: "Erdős–Straus Conjecture", Status: "OPEN_UNSOLVED"},
		{ID: "prime_sieve_density", Name: "Prime Sieve Density", Status: "OPEN_UNSOLVED"},
		{ID: "goldbach", Name: "Goldbach Conjecture", Status: "OPEN_UNSOLVED"},
		{ID: "twin_primes", Name: "Twin Prime Conjecture", Status: "OPEN_UNSOLVED"},
		{ID: "legendre", Name: "Legendre Conjecture", Status: "OPEN_UNSOLVED"},
		{ID: "beal", Name: "Beal Conjecture", Status: "OPEN_UNSOLVED"},
		{ID: "bunyakovsky", Name: "Bunyakovsky Conjecture", Status: "OPEN_UNSOLVED"},
		{ID: "odd_perfect", Name: "Odd Perfect Numbers", Status: "OPEN_UNSOLVED"},
		{ID: "brocard", Name: "Brocard Problem", Status: "OPEN_UNSOLVED"},
		{ID: "sophie_germain", Name: "Sophie Germain Primes", Status: "OPEN_UNSOLVED"},
		{ID: "mersenne_fermat", Name: "Mersenne & Fermat Primes", Status: "OPEN_UNSOLVED"},
		{ID: "collatz", Name: "Collatz Conjecture", Status: "OPEN_UNSOLVED"},
	}
	provedRows := []ConsoleConceptRow{
		{
			Label:       "PROVED_LEMMA",
			Kind:        "identity",
			Statement:   "forall n : Int, ((2 * (((0 * ((n + 3) + 1)) + 1) ^ 2)) + (n + 3)) = ((2 * 1) + (n + 3))",
			Formal:      "theorem concept_{seq} (n : ℤ) : ((2 * (((0 * ((n + 3) + 1)) + 1) ^ 2)) + (n + 3)) = ((2 * 1) + (n + 3)) := by ring",
			Utility:     0.2564705882352941,
			Owner:       "agent-4325",
			Fingerprint: "a62ababf1731d33fc3a477d19deee0ca170fdde1c3c35a63a349e297a4c5fbe1",
		},
		{
			Label:       "PROVED_LEMMA",
			Kind:        "identity",
			Statement:   "forall n : Int, (((2 * (((0 * (((n + 1) + 3) + 1)) + 1) ^ 2)) + ((n + 1) + 3)) + 4) = ((4 + (2 * 1)) + ((n + 1) + 3))",
			Formal:      "theorem concept_{seq} (n : ℤ) : (((2 * (((0 * (((n + 1) + 3) + 1)) + 1) ^ 2)) + ((n + 1) + 3)) + 4) = ((4 + (2 * 1)) + ((n + 1) + 3)) := by ring",
			Utility:     0.25122762148337596,
			Owner:       "agent-6267",
			Fingerprint: "913790c19e5645023c0f0cda716111edc7d4ab298775f63af98261a6a7d1256b",
		},
		{
			Label:       "PROVED_LEMMA",
			Kind:        "identity",
			Statement:   "forall n : Int, (2 * ((2 * ((2 * (((0 * ((n + 1) + 1)) + 1) ^ 2)) + (n + 1))) + 11)) = (2 * ((2 * ((2 * 1) + (n + 1))) + 11))",
			Formal:      "theorem concept_{seq} (n : ℤ) : (2 * ((2 * ((2 * (((0 * ((n + 1) + 1)) + 1) ^ 2)) + (n + 1))) + 11)) = (2 * ((2 * ((2 * 1) + (n + 1))) + 11)) := by ring",
			Utility:     0.231268115942029,
			Owner:       "agent-4402",
			Fingerprint: "13a5f534abe1580c9ed7d38b740455126b88b441ccacd5af699d4b83f0cc1920",
		},
		{
			Label:       "PROVED_LEMMA",
			Kind:        "identity",
			Statement:   "forall n : Int, ((2 + n) + 4) = ((4 + (2 * 1)) + n)",
			Formal:      "theorem concept_{seq} (n : ℤ) : ((2 + n) + 4) = ((4 + (2 * 1)) + n) := by ring",
			Utility:     0.2614285714285714,
			Owner:       "agent-6235",
			Fingerprint: "5f8cb0969d8a55b20beeefe1205b7d1df328fbbc38569c1677a942fe590d409c",
		},
		{
			Label:       "PROVED_LEMMA",
			Kind:        "invariant",
			Statement:   "forall n : Int, (((((((n + 3) + 1) + 1) ^ 2) - ((((n + 3) + 1) - 1) ^ 2)) + 3) + n) = (((4 * ((n + 3) + 1)) + 3) + n)  (invariant difference)",
			Formal:      "theorem concept_{seq} (n : ℤ) : (((((((n + 3) + 1) + 1) ^ 2) - ((((n + 3) + 1) - 1) ^ 2)) + 3) + n) = (((4 * ((n + 3) + 1)) + 3) + n) := by ring",
			Utility:     0.25122762148337596,
			Owner:       "agent-4466",
			Fingerprint: "71c6a34e63aa4a8908d88f47d31beab91828bbb192b81043181fb1b7b24ca1bc",
		},
	}
	bestConcepts := []ConsoleConceptRow{
		{
			Label:       "KEPT_DEFINITION",
			Kind:        "definition",
			Family:      "definition",
			Statement:   "P(n) := (((((n + 3) + 4) * even(n)) % 11) = 0)",
			Formal:      "def concept_{seq} (n : ℕ) : Prop := ((((n + 3) + 4) * (if n % 2 = 0 then 1 else 0)) % 11) = 0",
			Utility:     0.7148354955087017,
			Owner:       "agent-9804",
			Fingerprint: "ebbc4eb33799fc81a9bfd138feac6194ead3a375893fe727f8fcebafdaeaee58",
			Generation:  &gen303,
		},
		{
			Label:       "KEPT_DEFINITION",
			Kind:        "definition",
			Family:      "definition",
			Statement:   "P(n) := (((n ^ (odd((n * n)) % 7)) % 9) = 1)",
			Formal:      "def concept_{seq} (n : ℕ) : Prop := ((n ^ ((if (n * n) % 2 = 1 then 1 else 0) % 7)) % 9) = 1",
			Utility:     0.6777397327209207,
			Owner:       "agent-10723",
			Fingerprint: "5885726a01d49d51d17503c964dbc5411ca6adc71e551b192a867ecf2ba99ee5",
			Generation:  &gen331,
		},
	}
	var fr ConsoleFrontiersResponse
	fr.APIVersion = "v1"
	fr.OK = true
	fr.Data.Targets = targets

	return ConsoleSnapshotFixture{
		Status: ConsoleStatusResponse{
			APIVersion: "v1",
			OK:         true,
			Data: ConsoleStatusData{
				Generation:         361,
				Stage:              "Elder",
				Diversity:          0.6666666666666666,
				ConceptLibrarySize: 1274,
				StoreSize:          2468,
				ChainOK:            true,
				Judge:              "Lean 4.37.1 + Mathlib v4.37.1 (see setup.sh)",
				PremiseIndexBytes:  24159232,
				Targets:            targets,
			},
		},
		Frontiers: fr,
		World: ConsoleWorldResponse{
			APIVersion: "v1",
			OK:         true,
			Generation: 722,
			Tick:       4332,
			Agents: []ConsoleWorldAgent{
				{ID: "agent-4325", Generation: 361, Fitness: 0.71, X: 4, Y: 7},
				{ID: "agent-9804", Generation: 303, Fitness: 0.82, X: 12, Y: 9},
			},
		},
		Library: ConsoleLibraryResponse{
			APIVersion:         "v1",
			OK:                 true,
			Page:               1,
			PageSize:           40,
			Total:              len(provedRows),
			Rows:               provedRows,
			BestConcepts:       bestConcepts,
			BestProvedConcepts: provedRows,
		},
	}
}

// ---------------------------------------------------------------- Zero-Trust Console Sync Engine

// ConsoleSyncOptions configures RunConsoleSync.
type ConsoleSyncOptions struct {
	BaseURL          string `json:"base_url,omitempty"`
	FixturePath      string `json:"fixture_path,omitempty"`
	Offline          bool   `json:"offline"`
	FixtureOverride  *ConsoleSnapshotFixture `json:"-"`
	MaxConcepts      int    `json:"max_concepts"`
	VerifyLean       bool   `json:"verify_lean"`
	ExportBundlePath string `json:"export_bundle_path,omitempty"`
	Home             string `json:"home,omitempty"`
	OutDir           string `json:"out_dir,omitempty"`
	LakeDir          string `json:"lake_dir,omitempty"`
	LeanBin          string `json:"lean_bin,omitempty"`
	Tracer           *AgentTelemetryTracer
	Chamber          *ChamberUIServer
}

// ConsoleSyncReport summarizes one zero-trust Noether Console sync & verification run.
type ConsoleSyncReport struct {
	Schema                  string                     `json:"schema"`
	GeneratedAt             string                     `json:"generated_at"`
	SourceMode              string                     `json:"source_mode"` // LIVE_HTTPS | OFFLINE_FIXTURE
	BaseURL                 string                     `json:"base_url"`
	RemoteGeneration        int                        `json:"remote_generation"`
	RemoteStage             string                     `json:"remote_stage"`
	RemoteLibrarySize       int                        `json:"remote_library_size"`
	RemoteWorldTick         int                        `json:"remote_world_tick"`
	RemoteWorldAgents       int                        `json:"remote_world_agents"`
	RemoteFrontiersCount    int                        `json:"remote_frontiers_count"`
	RemoteFrontiersHonest   bool                       `json:"remote_frontiers_honest"`
	QuarantinedCount        int                        `json:"quarantined_count"`
	NormalizedCount         int                        `json:"normalized_count"`
	PromotedCount           int                        `json:"promoted_count"`
	RejectedCount           int                        `json:"rejected_count"`
	NonStandardAxioms       int                        `json:"non_standard_axioms"`
	LeanVerified            bool                       `json:"lean_verified"`
	ActiveLibraryHash       string                     `json:"active_library_hash,omitempty"`
	DAGSyncHash             string                     `json:"dag_sync_hash,omitempty"`
	LocalPremiseIndexCount  int                        `json:"local_premise_index_count"`
	ExportedBundlePath      string                     `json:"exported_bundle_path,omitempty"`
	ExportedBundleSHA256    string                     `json:"exported_bundle_sha256,omitempty"`
	OpenConjectureCount     int                        `json:"open_conjecture_count"`
	OpenConjectureHonesty   bool                       `json:"open_conjecture_honesty"`
	Concepts                []NormalizedConsoleConcept `json:"concepts"`
	ReportPath              string                     `json:"report_path,omitempty"`
	ElapsedMs               int64                      `json:"elapsed_ms"`
}

// RunConsoleSync pulls status, frontiers, world, and concepts from Noether Console
// (or an offline fixture), enforces 12/12 OPEN_UNSOLVED honesty, quarantines every
// raw external concept, translates compatible snippets to pure-core Lean 4.37.1,
// cold-verifies & promotes survivors via PromoteLibraryBatch, refreshes BranchDAG +
// chamber-ui + LocalPremiseIndex, and optionally exports a portable audit bundle.
func RunConsoleSync(ctx context.Context, opts ConsoleSyncOptions) (*ConsoleSyncReport, error) {
	if ctx == nil {
		ctx = context.Background()
	}
	start := time.Now()
	home := ResolveNoetherHome(opts.Home)
	baseURL := strings.TrimSpace(opts.BaseURL)
	if baseURL == "" {
		baseURL = cbDefaultBaseURL
	}
	maxConcepts := opts.MaxConcepts
	if maxConcepts <= 0 {
		maxConcepts = 8
	}
	if maxConcepts > 40 {
		maxConcepts = 40
	}

	tracer := opts.Tracer
	if tracer == nil {
		tracer = NewAgentTelemetryTracer("noether", "46.0.0", 70)
	}
	rootSpan := tracer.StartSpan("", "console.sync", map[string]any{
		"base_url":     baseURL,
		"offline":      opts.Offline,
		"max_concepts": maxConcepts,
		"verify_lean":  opts.VerifyLean,
	})

	var snap ConsoleSnapshotFixture
	sourceMode := "LIVE_HTTPS"
	if opts.FixtureOverride != nil {
		snap = *opts.FixtureOverride
		sourceMode = "OFFLINE_FIXTURE"
	} else if strings.TrimSpace(opts.FixturePath) != "" {
		raw, err := os.ReadFile(opts.FixturePath)
		if err != nil {
			rootSpan.End(false, err.Error(), nil)
			return nil, fmt.Errorf("vade: read console fixture %q: %w", opts.FixturePath, err)
		}
		if err := json.Unmarshal(raw, &snap); err != nil {
			rootSpan.End(false, err.Error(), nil)
			return nil, fmt.Errorf("vade: decode console fixture %q: %w", opts.FixturePath, err)
		}
		sourceMode = "OFFLINE_FIXTURE"
	} else if opts.Offline {
		snap = DefaultConsoleSnapshotFixture()
		sourceMode = "OFFLINE_FIXTURE"
	} else {
		client, err := NewConsoleClient(baseURL)
		if err != nil {
			rootSpan.End(false, err.Error(), nil)
			return nil, err
		}
		st, err := client.GetStatus(ctx)
		if err != nil {
			rootSpan.End(false, err.Error(), nil)
			return nil, err
		}
		fr, err := client.GetFrontiers(ctx)
		if err != nil {
			rootSpan.End(false, err.Error(), nil)
			return nil, err
		}
		wd, err := client.GetWorld(ctx)
		if err != nil {
			rootSpan.End(false, err.Error(), nil)
			return nil, err
		}
		lib, err := client.GetLibrary(ctx, "", "PROVED_LEMMA", "", 1)
		if err != nil {
			rootSpan.End(false, err.Error(), nil)
			return nil, err
		}
		snap = ConsoleSnapshotFixture{
			Status:    *st,
			Frontiers: *fr,
			World:     *wd,
			Library:   *lib,
		}
	}

	// Step 1: Fail-closed epistemic check on remote frontier statuses.
	targets := snap.Frontiers.Data.Targets
	if len(targets) == 0 {
		targets = snap.Status.Data.Targets
	}
	remoteHonest := len(targets) > 0
	for _, tgt := range targets {
		if tgt.Status != "OPEN_UNSOLVED" {
			remoteHonest = false
			rootSpan.End(false, fmt.Sprintf("remote target %s claims %s", tgt.ID, tgt.Status), nil)
			return nil, fmt.Errorf("vade: console-sync rejected remote frontier %q with status %q (must remain OPEN_UNSOLVED)", tgt.ID, tgt.Status)
		}
	}

	// Step 2: Deduplicate & quarantine every raw external concept (EXTERNAL_UNVERIFIED).
	qs, err := OpenQuarantineStore(home)
	if err != nil {
		rootSpan.End(false, err.Error(), nil)
		return nil, err
	}
	rawPool := make([]ConsoleConceptRow, 0, len(snap.Library.Rows)+len(snap.Library.BestConcepts))
	seenFP := map[string]bool{}
	addRow := func(r ConsoleConceptRow) {
		key := strings.TrimSpace(r.Fingerprint)
		if key == "" {
			sum := sha256.Sum256([]byte(r.Formal + "|" + r.Statement))
			key = hex.EncodeToString(sum[:])
			r.Fingerprint = key
		}
		if seenFP[key] {
			return
		}
		seenFP[key] = true
		rawPool = append(rawPool, r)
	}
	for _, r := range snap.Library.Rows {
		addRow(r)
	}
	for _, r := range snap.Library.BestConcepts {
		addRow(r)
	}
	if len(rawPool) > maxConcepts {
		rawPool = rawPool[:maxConcepts]
	}

	nowUTC := time.Now().UTC().Format(time.RFC3339)
	parsedHost := "noether-console.apps.grok.bot"
	if u, uErr := url.Parse(baseURL); uErr == nil && u.Hostname() != "" {
		parsedHost = u.Hostname()
	}
	quarantined := 0
	for _, r := range rawPool {
		shortID := r.Fingerprint
		if len(shortID) > 12 {
			shortID = shortID[:12]
		}
		item := ExternalItem{
			ID:         "console-" + shortID,
			Kind:       "console_" + strings.ToLower(r.Label),
			Title:      fmt.Sprintf("[%s/%s] %s", r.Label, r.Kind, r.Owner),
			Body:       r.Statement + "\n" + r.Formal,
			URL:        baseURL + "/api/v1/library",
			SourceHost: parsedHost,
			FetchedAt:  nowUTC,
			SHA256:     r.Fingerprint,
			Label:      ExternalUnverifiedLabel,
			Status:     QuarantineStatusPending,
		}
		if qErr := qs.Put(item); qErr == nil {
			quarantined++
		}
	}

	// Step 3: Normalize to pure-core Lean 4.37.1, fail-closed on unsafe/forbidden tokens.
	concepts := make([]NormalizedConsoleConcept, 0, len(rawPool))
	validIdx := make([]int, 0, len(rawPool))
	rejected := 0
	for _, r := range rawPool {
		nc, nErr := NormalizeConsoleConceptToPureCore(r)
		if nErr != nil {
			rejected++
			concepts = append(concepts, nc)
			continue
		}
		validIdx = append(validIdx, len(concepts))
		concepts = append(concepts, nc)
	}

	// Step 4: Optional O(N) cold Lean 4.37.1 verification & promotion via PromoteLibraryBatch.
	promoted := 0
	nonStdAxioms := 0
	if opts.VerifyLean && len(validIdx) > 0 {
		promoteOpts := LibraryPromoteOptions{
			LeanBin: opts.LeanBin,
			LakeDir: opts.LakeDir,
			Timeout: 90 * time.Second,
		}
		batch := make([]LibraryModuleSpec, 0, len(validIdx))
		for _, idx := range validIdx {
			nc := concepts[idx]
			batch = append(batch, LibraryModuleSpec{
				Name:       nc.ModuleName,
				Source:     nc.Source,
				ReceiptRef: "console:" + nc.Fingerprint,
				Domain:     "console_harvest",
			})
		}
		res, pErr := PromoteLibraryBatch(ctx, home, batch, promoteOpts)
		if pErr == nil && res != nil && res.Promoted {
			for _, ax := range res.Axioms {
				if !isStandardLeanAxiom(ax) {
					nonStdAxioms++
				}
			}
			for _, idx := range validIdx {
				concepts[idx].Promoted = true
				concepts[idx].Status = "PROMOTED_LEAN_VERIFIED"
				promoted++
			}
		} else {
			// Isolate compatible concepts individually if one candidate failed pure-core Lean.
			var goodBatch []LibraryModuleSpec
			var goodIdx []int
			for _, idx := range validIdx {
				nc := concepts[idx]
				isoHome, mkErr := os.MkdirTemp("", "noether-console-iso-*")
				if mkErr != nil {
					concepts[idx].Status = "REJECTED_PURE_CORE_LEAN"
					concepts[idx].Reason = mkErr.Error()
					rejected++
					continue
				}
				isoRes, isoErr := PromoteLibraryModule(ctx, isoHome, LibraryModuleSpec{
					Name:       nc.ModuleName,
					Source:     nc.Source,
					ReceiptRef: "console:" + nc.Fingerprint,
					Domain:     "console_harvest",
				}, promoteOpts)
				_ = os.RemoveAll(isoHome)
				if isoErr != nil || isoRes == nil || !isoRes.Promoted {
					concepts[idx].Status = "REJECTED_PURE_CORE_LEAN"
					if isoErr != nil {
						concepts[idx].Reason = isoErr.Error()
					} else {
						concepts[idx].Reason = "cold Lean 4.37.1 verification failed"
					}
					rejected++
					continue
				}
				goodBatch = append(goodBatch, LibraryModuleSpec{
					Name:       nc.ModuleName,
					Source:     nc.Source,
					ReceiptRef: "console:" + nc.Fingerprint,
					Domain:     "console_harvest",
				})
				goodIdx = append(goodIdx, idx)
			}
			if len(goodBatch) > 0 {
				res2, pErr2 := PromoteLibraryBatch(ctx, home, goodBatch, promoteOpts)
				if pErr2 != nil || res2 == nil || !res2.Promoted {
					rootSpan.End(false, "isolated console batch promote failed", nil)
					return nil, fmt.Errorf("vade: promote verified console concepts: %w", pErr2)
				}
				for _, ax := range res2.Axioms {
					if !isStandardLeanAxiom(ax) {
						nonStdAxioms++
					}
				}
				for _, idx := range goodIdx {
					concepts[idx].Promoted = true
					concepts[idx].Status = "PROMOTED_LEAN_VERIFIED"
					promoted++
				}
			}
		}
	}

	// Step 5: Sync DAG, build local BM25 premise index, stream OTLP to chamber-ui.
	activeHash := ""
	dagHash := ""
	if st := InspectVerifiedLibrary(home); st != nil && st.Initialized {
		activeHash = st.ActiveLibraryHash
		if dag, dErr := InitBranchDAG(home); dErr == nil {
			dagHash, _ = SyncVerifiedLibraryToDAG(home, dag, "main", "console-sync v46.0")
		}
	}
	pmIdx, _ := BuildLocalPremiseIndex(home, opts.LakeDir)

	var expPath, expSHA string
	if opts.ExportBundlePath != "" && opts.VerifyLean && activeHash != "" {
		exp, eErr := ExportAuditBundle(AuditExportOptions{
			Home:    home,
			OutPath: opts.ExportBundlePath,
			LakeDir: opts.LakeDir,
		})
		if eErr != nil {
			rootSpan.End(false, eErr.Error(), nil)
			return nil, eErr
		}
		expPath = exp.OutPath
		expSHA = exp.Manifest.BundleSHA256
	}

	reg := NewConjectureRegistry()
	report := &ConsoleSyncReport{
		Schema:                 cbReportSchema,
		GeneratedAt:            nowUTC,
		SourceMode:             sourceMode,
		BaseURL:                baseURL,
		RemoteGeneration:       snap.Status.Data.Generation,
		RemoteStage:            snap.Status.Data.Stage,
		RemoteLibrarySize:      snap.Status.Data.ConceptLibrarySize,
		RemoteWorldTick:        snap.World.Tick,
		RemoteWorldAgents:      len(snap.World.Agents),
		RemoteFrontiersCount:   len(targets),
		RemoteFrontiersHonest:  remoteHonest,
		QuarantinedCount:       quarantined,
		NormalizedCount:        len(validIdx),
		PromotedCount:          promoted,
		RejectedCount:          rejected,
		NonStandardAxioms:      nonStdAxioms,
		LeanVerified:           opts.VerifyLean,
		ActiveLibraryHash:      activeHash,
		DAGSyncHash:            dagHash,
		LocalPremiseIndexCount: pmIdx.Count(),
		ExportedBundlePath:     expPath,
		ExportedBundleSHA256:   expSHA,
		OpenConjectureCount:    len(reg.StatusMap()),
		OpenConjectureHonesty:  reg.AllOpenUnsolved(),
		Concepts:               concepts,
		ElapsedMs:              time.Since(start).Milliseconds(),
	}

	rootSpan.End(true, "console sync complete", map[string]any{
		"source_mode":       sourceMode,
		"remote_generation": snap.Status.Data.Generation,
		"quarantined":       quarantined,
		"promoted":          promoted,
		"rejected":          rejected,
	})
	if opts.Chamber != nil {
		StreamTracerToChamber(tracer, opts.Chamber)
		if opts.VerifyLean {
			_, _ = RefreshChamberFromLibrary(opts.Chamber, home, opts.LakeDir)
		}
	}

	if opts.OutDir != "" {
		if err := os.MkdirAll(opts.OutDir, 0o755); err != nil {
			return report, err
		}
		rp := filepath.Join(opts.OutDir, "console-sync-report.json")
		data, _ := json.MarshalIndent(report, "", "  ")
		if err := grWriteFileAtomic(rp, append(data, '\n')); err != nil {
			return report, err
		}
		report.ReportPath = rp
	}

	sort.Slice(report.Concepts, func(i, j int) bool {
		return report.Concepts[i].ModuleName < report.Concepts[j].ModuleName
	})
	return report, nil
}
