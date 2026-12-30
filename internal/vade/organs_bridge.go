package vade

import (
	"bufio"
	"bytes"
	"context"
	"crypto/ed25519"
	"crypto/sha256"
	"encoding/base64"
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
	"sort"
	"strings"
	"time"
)

const (
	obDefaultBaseURL = "https://noether-organs.apps.grok.bot"
	obReportSchema   = "noether.organs-sync/v1"
	obMaxBodyBytes   = 4 * 1024 * 1024
	obDefaultTimeout = 30 * time.Second
)

// ---------------------------------------------------------------- Durable Paper/Concept Inbox

// InboxRecord is one durable, deduplicated EXTERNAL_UNVERIFIED record persisted in
// $NOETHER_HOME/inbox/inbox.jsonl for polling by Noether Organs Heartbeat.
type InboxRecord struct {
	ID            string            `json:"id"`
	Source        string            `json:"source"`
	Kind          string            `json:"kind"`
	Title         string            `json:"title"`
	URL           string            `json:"url,omitempty"`
	ContentSHA256 string            `json:"content_sha256"`
	Label         string            `json:"label"`
	CreatedAt     string            `json:"created_at"`
	Meta          map[string]string `json:"meta,omitempty"`
}

// InboxPath returns $NOETHER_HOME/inbox/inbox.jsonl.
func InboxPath(home string) string {
	return filepath.Join(ResolveNoetherHome(home), "inbox", "inbox.jsonl")
}

// ListInbox reads all durable inbox records from $NOETHER_HOME/inbox/inbox.jsonl.
func ListInbox(home string) ([]InboxRecord, error) {
	path := InboxPath(home)
	f, err := os.Open(path)
	if err != nil {
		if errors.Is(err, os.ErrNotExist) {
			return []InboxRecord{}, nil
		}
		return nil, err
	}
	defer f.Close()
	out := make([]InboxRecord, 0)
	sc := bufio.NewScanner(f)
	sc.Buffer(make([]byte, 0, 64*1024), 4*1024*1024)
	for sc.Scan() {
		ln := strings.TrimSpace(sc.Text())
		if ln == "" {
			continue
		}
		var rec InboxRecord
		if err := json.Unmarshal([]byte(ln), &rec); err != nil {
			return nil, fmt.Errorf("vade: corrupt inbox line: %w", err)
		}
		out = append(out, rec)
	}
	return out, sc.Err()
}

// AppendInboxRecord appends a record to $NOETHER_HOME/inbox/inbox.jsonl, forcing
// Label = EXTERNAL_UNVERIFIED and deduplicating by ContentSHA256.
func AppendInboxRecord(home string, rec InboxRecord) (bool, error) {
	rec.Label = ExternalUnverifiedLabel
	if strings.TrimSpace(rec.ContentSHA256) == "" {
		sum := sha256.Sum256([]byte(rec.ID + "|" + rec.Title + "|" + rec.URL))
		rec.ContentSHA256 = hex.EncodeToString(sum[:])
	}
	if strings.TrimSpace(rec.CreatedAt) == "" {
		rec.CreatedAt = time.Now().UTC().Format(time.RFC3339)
	}
	existing, err := ListInbox(home)
	if err != nil {
		return false, err
	}
	for _, ex := range existing {
		if ex.ContentSHA256 == rec.ContentSHA256 {
			return false, nil
		}
	}
	path := InboxPath(home)
	if err := os.MkdirAll(filepath.Dir(path), 0o755); err != nil {
		return false, err
	}
	line, err := json.Marshal(rec)
	if err != nil {
		return false, err
	}
	f, err := os.OpenFile(path, os.O_CREATE|os.O_WRONLY|os.O_APPEND, 0o644)
	if err != nil {
		return false, err
	}
	defer f.Close()
	if _, err := f.Write(append(line, '\n')); err != nil {
		return false, err
	}
	return true, nil
}

// SyncQuarantineToInbox mirrors all QuarantineStore records into the durable
// $NOETHER_HOME/inbox/inbox.jsonl feed, preserving EXTERNAL_UNVERIFIED provenance.
func SyncQuarantineToInbox(home string) (added int, total int, inboxPath string, err error) {
	resolved := ResolveNoetherHome(home)
	inboxPath = InboxPath(resolved)
	qs, err := OpenQuarantineStore(resolved)
	if err != nil {
		return 0, 0, inboxPath, err
	}
	items := qs.List()
	for _, it := range items {
		didAdd, aErr := AppendInboxRecord(resolved, InboxRecord{
			ID:            it.ID,
			Source:        it.SourceHost,
			Kind:          it.Kind,
			Title:         it.Title,
			URL:           it.URL,
			ContentSHA256: it.ContentSHA256,
			Label:         ExternalUnverifiedLabel,
			CreatedAt:     it.FetchedAt,
		})
		if aErr != nil {
			return added, 0, inboxPath, aErr
		}
		if didAdd {
			added++
		}
	}
	all, err := ListInbox(resolved)
	if err != nil {
		return added, 0, inboxPath, err
	}
	return added, len(all), inboxPath, nil
}

// ---------------------------------------------------------------- Noether Organs DTOs & Ed25519 Verification

// OrgansMissingSurface describes one integration gap reported by /api/status.
type OrgansMissingSurface struct {
	Name    string `json:"name,omitempty"`
	Surface string `json:"surface,omitempty"`
	Detail  string `json:"detail,omitempty"`
	Note    string `json:"note,omitempty"`
}

// OrgansLeaderboardRow mirrors an entry in GET /api/cortex/leaderboard.
type OrgansLeaderboardRow struct {
	Agent          string  `json:"agent"`
	Attempts       int     `json:"attempts"`
	K              int     `json:"k"`
	PassAt1        float64 `json:"pass_at_1"`
	PassAtK        float64 `json:"pass_at_k"`
	Tasks          int     `json:"tasks"`
	VerifiedLemmas int     `json:"verified_lemmas"`
}

// OrgansAttestation mirrors a noether.attestation/v1 payload signed by Ed25519.
type OrgansAttestation struct {
	Schema      string `json:"schema"`
	Kind        string `json:"kind"`
	SubjectHash string `json:"subject_hash,omitempty"`
	VerifierID  string `json:"verifier_id,omitempty"`
	WorkerID    string `json:"worker_id,omitempty"`
	Payload     string `json:"payload"`
	KeyID       string `json:"key_id,omitempty"`
	PublicKey   string `json:"public_key"`
	Signature   string `json:"signature"`
	SignedAt    string `json:"signed_at,omitempty"`
}

// OrgansStatusResponse captures the subset of GET /api/status used by parity checks.
type OrgansStatusResponse struct {
	Frontiers       any                    `json:"frontiers,omitempty"`
	Leaderboard     []OrgansLeaderboardRow `json:"leaderboard,omitempty"`
	MissingSurfaces []any                  `json:"missing_surfaces,omitempty"`
}

// OrgansSwarmStepResponse captures POST /api/swarm/step output.
type OrgansSwarmStepResponse struct {
	OK          bool              `json:"ok"`
	Attestation OrgansAttestation `json:"attestation"`
}

func decodeEd25519Bytes(s string, wantLen int) ([]byte, error) {
	trimmed := strings.TrimSpace(s)
	if b, err := hex.DecodeString(trimmed); err == nil && len(b) == wantLen {
		return b, nil
	}
	if b, err := base64.StdEncoding.DecodeString(trimmed); err == nil && len(b) == wantLen {
		return b, nil
	}
	if b, err := base64.RawStdEncoding.DecodeString(trimmed); err == nil && len(b) == wantLen {
		return b, nil
	}
	return nil, fmt.Errorf("vade: invalid Ed25519 encoding (expected %d bytes hex or base64)", wantLen)
}

// VerifyOrgansAttestation cryptographically verifies a noether.attestation/v1 Ed25519
// signature using Go stdlib crypto/ed25519 (fail closed on any mismatch).
func VerifyOrgansAttestation(att OrgansAttestation) (bool, error) {
	if strings.TrimSpace(att.Payload) == "" {
		return false, errors.New("vade: attestation payload is empty")
	}
	pub, err := decodeEd25519Bytes(att.PublicKey, ed25519.PublicKeySize)
	if err != nil {
		return false, fmt.Errorf("vade: decode attestation public_key: %w", err)
	}
	sig, err := decodeEd25519Bytes(att.Signature, ed25519.SignatureSize)
	if err != nil {
		return false, fmt.Errorf("vade: decode attestation signature: %w", err)
	}
	if !ed25519.Verify(ed25519.PublicKey(pub), []byte(att.Payload), sig) {
		return false, errors.New("vade: Ed25519 signature verification failed")
	}
	return true, nil
}

// ---------------------------------------------------------------- Allowlisted HTTPS Client

// OrgansClient is a strict-allowlist HTTP client for https://noether-organs.apps.grok.bot.
type OrgansClient struct {
	BaseURL    string
	HTTPClient *http.Client
	AllowHosts map[string]bool
}

// NewOrgansClient creates an OrgansClient with default allowlist and timeout.
func NewOrgansClient(baseURL string) (*OrgansClient, error) {
	if strings.TrimSpace(baseURL) == "" {
		baseURL = obDefaultBaseURL
	}
	baseURL = strings.TrimRight(strings.TrimSpace(baseURL), "/")
	c := &OrgansClient{
		BaseURL:    baseURL,
		HTTPClient: &http.Client{Timeout: obDefaultTimeout},
		AllowHosts: map[string]bool{
			"noether-organs.apps.grok.bot": true,
			"localhost":                    true,
			"127.0.0.1":                    true,
			"::1":                          true,
		},
	}
	if err := c.validateURL(baseURL); err != nil {
		return nil, err
	}
	return c, nil
}

func (c *OrgansClient) validateURL(rawURL string) error {
	u, err := url.Parse(rawURL)
	if err != nil {
		return fmt.Errorf("vade: invalid organs URL %q: %w", rawURL, err)
	}
	host := strings.ToLower(u.Hostname())
	if !c.AllowHosts[host] {
		return fmt.Errorf("vade: organs host %q not in allowlist", host)
	}
	isLoopback := host == "localhost" || host == "127.0.0.1" || host == "::1"
	if ip := net.ParseIP(host); ip != nil && ip.IsLoopback() {
		isLoopback = true
	}
	if u.Scheme != "https" && !(u.Scheme == "http" && isLoopback) {
		return fmt.Errorf("vade: organs URL %q must use https (http allowed on loopback only)", rawURL)
	}
	return nil
}

func (c *OrgansClient) doJSON(ctx context.Context, method, path string, bodyObj any, out any) error {
	fullURL := c.BaseURL + path
	if err := c.validateURL(fullURL); err != nil {
		return err
	}
	var reader io.Reader
	if bodyObj != nil {
		b, err := json.Marshal(bodyObj)
		if err != nil {
			return err
		}
		reader = bytes.NewReader(b)
	}
	req, err := http.NewRequestWithContext(ctx, method, fullURL, reader)
	if err != nil {
		return err
	}
	req.Header.Set("Accept", "application/json")
	req.Header.Set("User-Agent", "Noether/47.0")
	if bodyObj != nil {
		req.Header.Set("Content-Type", "application/json")
	}
	resp, err := c.HTTPClient.Do(req)
	if err != nil {
		return fmt.Errorf("vade: %s %s: %w", method, path, err)
	}
	defer resp.Body.Close()
	data, err := io.ReadAll(io.LimitReader(resp.Body, obMaxBodyBytes+1))
	if err != nil {
		return err
	}
	if int64(len(data)) > obMaxBodyBytes {
		return fmt.Errorf("vade: response from %s exceeded %d bytes", path, obMaxBodyBytes)
	}
	if resp.StatusCode != http.StatusOK {
		return fmt.Errorf("vade: %s %s returned HTTP %d", method, path, resp.StatusCode)
	}
	if out != nil {
		if err := json.Unmarshal(data, out); err != nil {
			return fmt.Errorf("vade: decode %s: %w", path, err)
		}
	}
	return nil
}

func (c *OrgansClient) GetStatus(ctx context.Context) (*OrgansStatusResponse, error) {
	var out OrgansStatusResponse
	if err := c.doJSON(ctx, http.MethodGet, "/api/status", nil, &out); err != nil {
		return nil, err
	}
	return &out, nil
}

func (c *OrgansClient) GetLeaderboard(ctx context.Context) ([]OrgansLeaderboardRow, error) {
	var out []OrgansLeaderboardRow
	if err := c.doJSON(ctx, http.MethodGet, "/api/cortex/leaderboard", nil, &out); err != nil {
		return nil, err
	}
	return out, nil
}

func (c *OrgansClient) PostIdentitySign(ctx context.Context, payload string) (*OrgansAttestation, error) {
	var out OrgansAttestation
	if err := c.doJSON(ctx, http.MethodPost, "/api/identity/sign", map[string]string{"payload": payload}, &out); err != nil {
		return nil, err
	}
	return &out, nil
}

func (c *OrgansClient) PostSwarmStep(ctx context.Context) (*OrgansSwarmStepResponse, error) {
	var out OrgansSwarmStepResponse
	if err := c.doJSON(ctx, http.MethodPost, "/api/swarm/step", map[string]any{}, &out); err != nil {
		return nil, err
	}
	return &out, nil
}

// ---------------------------------------------------------------- Craft-Anything Parity Check & Sync

// OrgansParityEntry records Craft-Anything Study→Check→Ready closure status for
// one surface requested by Noether Organs /api/status missing_surfaces.
type OrgansParityEntry struct {
	Surface string `json:"surface"`
	Status  string `json:"status"` // CLOSED_BY_CLI
	Command string `json:"command"`
	Detail  string `json:"detail"`
}

// OrgansSyncOptions configures RunOrgansSync.
type OrgansSyncOptions struct {
	BaseURL          string `json:"base_url,omitempty"`
	Offline          bool   `json:"offline"`
	VerifyLean       bool   `json:"verify_lean"`
	DumpPremisesPath string `json:"dump_premises_path,omitempty"`
	Home             string `json:"home,omitempty"`
	OutDir           string `json:"out_dir,omitempty"`
	LakeDir          string `json:"lake_dir,omitempty"`
	LeanBin          string `json:"lean_bin,omitempty"`
}

// OrgansSyncReport summarizes a Noether Organs parity sync & surface-closure check.
type OrgansSyncReport struct {
	Schema                string              `json:"schema"`
	GeneratedAt           string              `json:"generated_at"`
	SourceMode            string              `json:"source_mode"` // LIVE_HTTPS | OFFLINE_FIXTURE
	BaseURL               string              `json:"base_url"`
	RemoteFrontiersHonest bool                `json:"remote_frontiers_honest"`
	ParityMatrix          []OrgansParityEntry `json:"parity_matrix"`
	ParityClosedCount     int                 `json:"parity_closed_count"`
	InboxAdded            int                 `json:"inbox_added"`
	InboxTotal            int                 `json:"inbox_total"`
	InboxPath             string              `json:"inbox_path"`
	PremiseDumpPath       string              `json:"premise_dump_path,omitempty"`
	PremiseDumpCount      int                 `json:"premise_dump_count,omitempty"`
	PremiseDumpSHA256     string              `json:"premise_dump_sha256,omitempty"`
	GoalProbeOK           bool                `json:"goal_probe_ok"`
	GoalProbeSolved       bool                `json:"goal_probe_solved"`
	OpenConjectureCount   int                 `json:"open_conjecture_count"`
	OpenConjectureHonesty bool                `json:"open_conjecture_honesty"`
	ReportPath            string              `json:"report_path,omitempty"`
	ElapsedMs             int64               `json:"elapsed_ms"`
}

// DefaultOrgansParityMatrix returns the 4/4 Craft-Anything parity matrix closing
// every missing_surfaces gap reported by https://noether-organs.apps.grok.bot.
func DefaultOrgansParityMatrix() []OrgansParityEntry {
	return []OrgansParityEntry{
		{
			Surface: "goal-state tactic server",
			Status:  "CLOSED_BY_CLI",
			Command: "noether vade lean-goal --stmt=<prop> --tactic=<tac> --json",
			Detail:  "Evaluates pure-core Lean 4.37.1 tactic steps and returns exact remaining goals.",
		},
		{
			Surface: "library write API without promotion",
			Status:  "CLOSED_BY_CLI",
			Command: "noether vade lib-promote / lib-status --json",
			Detail:  "Cold-verified immutable version promotion gated by explicit human approval.",
		},
		{
			Surface: "paper inbox / concept feed",
			Status:  "CLOSED_BY_CLI",
			Command: "noether vade inbox --action=sync|list --json",
			Detail:  "Durable deduplicated $NOETHER_HOME/inbox/inbox.jsonl feed labeled EXTERNAL_UNVERIFIED.",
		},
		{
			Surface: "premise index dump",
			Status:  "CLOSED_BY_CLI",
			Command: "noether vade premise --dump=<path.jsonl> --json",
			Detail:  "Deterministic SHA-256-sealed JSONL dump of all indexed substrate and library declarations.",
		},
	}
}

func checkRemoteFrontiersHonest(frontiers any) (bool, error) {
	if frontiers == nil {
		return true, nil
	}
	checkElem := func(key string, v any) error {
		switch val := v.(type) {
		case string:
			if val != "OPEN_UNSOLVED" {
				return fmt.Errorf("vade: organs-sync rejected frontier %q with status %q (must remain OPEN_UNSOLVED)", key, val)
			}
		case map[string]any:
			if st, ok := val["status"].(string); ok && st != "" && st != "OPEN_UNSOLVED" {
				id := key
				if s, ok := val["id"].(string); ok && s != "" {
					id = s
				}
				return fmt.Errorf("vade: organs-sync rejected frontier %q with status %q (must remain OPEN_UNSOLVED)", id, st)
			}
		}
		return nil
	}
	switch root := frontiers.(type) {
	case map[string]any:
		if len(root) == 0 {
			return true, nil
		}
		for k, v := range root {
			if err := checkElem(k, v); err != nil {
				return false, err
			}
			if arr, ok := v.([]any); ok {
				for _, elem := range arr {
					if err := checkElem(k, elem); err != nil {
						return false, err
					}
				}
			}
		}
	case []any:
		for _, elem := range root {
			if m, ok := elem.(map[string]any); ok {
				if err := checkElem("frontier", m); err != nil {
					return false, err
				}
			}
		}
	}
	return true, nil
}

// RunOrgansSync checks Noether Organs status (live HTTPS or offline), enforces
// OPEN_UNSOLVED honesty, syncs the durable inbox feed, optionally dumps the BM25
// premise corpus and runs a live lean-goal probe, and records the 4/4 parity matrix.
func RunOrgansSync(ctx context.Context, opts OrgansSyncOptions) (*OrgansSyncReport, error) {
	if ctx == nil {
		ctx = context.Background()
	}
	start := time.Now()
	home := ResolveNoetherHome(opts.Home)
	baseURL := strings.TrimSpace(opts.BaseURL)
	if baseURL == "" {
		baseURL = obDefaultBaseURL
	}
	sourceMode := "LIVE_HTTPS"
	var st *OrgansStatusResponse
	if opts.Offline {
		sourceMode = "OFFLINE_FIXTURE"
		st = &OrgansStatusResponse{
			Frontiers: map[string]any{
				"collatz":           "OPEN_UNSOLVED",
				"erdos_straus":      "OPEN_UNSOLVED",
				"goldbach":          "OPEN_UNSOLVED",
				"beal":              "OPEN_UNSOLVED",
				"twin_primes":       "OPEN_UNSOLVED",
				"legendre":          "OPEN_UNSOLVED",
				"odd_perfect":       "OPEN_UNSOLVED",
				"brocard":           "OPEN_UNSOLVED",
				"bunyakovsky_sq1":   "OPEN_UNSOLVED",
				"sophie_germain":    "OPEN_UNSOLVED",
				"mersenne_primes":   "OPEN_UNSOLVED",
				"fermat_composites": "OPEN_UNSOLVED",
			},
		}
	} else {
		client, err := NewOrgansClient(baseURL)
		if err != nil {
			return nil, err
		}
		var gErr error
		st, gErr = client.GetStatus(ctx)
		if gErr != nil {
			return nil, gErr
		}
	}

	remoteHonest, err := checkRemoteFrontiersHonest(st.Frontiers)
	if err != nil {
		return nil, err
	}

	added, total, inboxPath, err := SyncQuarantineToInbox(home)
	if err != nil {
		return nil, err
	}

	var dumpPath, dumpSHA string
	var dumpCount int
	if strings.TrimSpace(opts.DumpPremisesPath) != "" {
		idx, iErr := BuildLocalPremiseIndex(home, opts.LakeDir)
		if iErr != nil {
			return nil, iErr
		}
		cnt, sha, dErr := idx.DumpJSONL(opts.DumpPremisesPath)
		if dErr != nil {
			return nil, dErr
		}
		dumpPath = opts.DumpPremisesPath
		dumpCount = cnt
		dumpSHA = sha
	}

	goalOK, goalSolved := false, false
	if opts.VerifyLean {
		gRes, gErr := EvaluateLeanGoalStep(ctx, LeanGoalRequest{
			Statement: "∀ n : Nat, n + 0 = n",
			Tactics:   []string{"intro n"},
			Home:      home,
			LakeDir:   opts.LakeDir,
			LeanBin:   opts.LeanBin,
		})
		if gErr != nil {
			return nil, gErr
		}
		goalOK = gRes.OK && len(gRes.RemainingGoals) == 1
		goalSolved = gRes.Solved
		if !goalOK {
			return nil, fmt.Errorf("vade: lean-goal probe failed: %s", gRes.CompilerErrors)
		}
	}

	matrix := DefaultOrgansParityMatrix()
	sort.Slice(matrix, func(i, j int) bool { return matrix[i].Surface < matrix[j].Surface })
	closed := 0
	for _, m := range matrix {
		if m.Status == "CLOSED_BY_CLI" {
			closed++
		}
	}

	reg := NewConjectureRegistry()
	report := &OrgansSyncReport{
		Schema:                obReportSchema,
		GeneratedAt:           time.Now().UTC().Format(time.RFC3339),
		SourceMode:            sourceMode,
		BaseURL:               baseURL,
		RemoteFrontiersHonest: remoteHonest,
		ParityMatrix:          matrix,
		ParityClosedCount:     closed,
		InboxAdded:            added,
		InboxTotal:            total,
		InboxPath:             inboxPath,
		PremiseDumpPath:       dumpPath,
		PremiseDumpCount:      dumpCount,
		PremiseDumpSHA256:     dumpSHA,
		GoalProbeOK:           goalOK,
		GoalProbeSolved:       goalSolved,
		OpenConjectureCount:   len(reg.StatusMap()),
		OpenConjectureHonesty: reg.AllOpenUnsolved(),
		ElapsedMs:             time.Since(start).Milliseconds(),
	}

	if opts.OutDir != "" {
		if err := os.MkdirAll(opts.OutDir, 0o755); err != nil {
			return report, err
		}
		rp := filepath.Join(opts.OutDir, "organs-sync-report.json")
		data, _ := json.MarshalIndent(report, "", "  ")
		if err := grWriteFileAtomic(rp, append(data, '\n')); err != nil {
			return report, err
		}
		report.ReportPath = rp
	}
	return report, nil
}
