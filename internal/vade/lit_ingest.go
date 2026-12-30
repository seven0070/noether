package vade

import (
	"bytes"
	"compress/gzip"
	"context"
	"crypto/sha256"
	"encoding/hex"
	"encoding/json"
	"encoding/xml"
	"errors"
	"fmt"
	"html"
	"io"
	"math"
	"net/http"
	"net/url"
	"os"
	"path/filepath"
	"regexp"
	"sort"
	"strings"
	"sync"
	"time"
)

const (
	// ExternalUnverifiedLabel marks every ingested external artifact upon arrival.
	ExternalUnverifiedLabel = "EXTERNAL_UNVERIFIED"
	// QuarantineStatusPending is the mandatory initial status for ingested external items.
	QuarantineStatusPending = "QUARANTINED"
	// QuarantineStatusPromoted is reached only after verifier pass AND explicit human approval.
	QuarantineStatusPromoted = "PROMOTED"

	// ArxivLiveSampleURL is the public arXiv math.NT API sample endpoint.
	ArxivLiveSampleURL = "https://export.arxiv.org/api/query?search_query=cat:math.NT&start=0&max_results=3&sortBy=submittedDate&sortOrder=descending"
	// MathOverflowLiveSampleURL is the public StackExchange MathOverflow API sample endpoint.
	MathOverflowLiveSampleURL = "https://api.stackexchange.com/2.3/questions?order=desc&sort=activity&site=mathoverflow&pagesize=3"
)

// DefaultIngestAllowlist returns the default allowlist of public research hosts.
func DefaultIngestAllowlist() map[string]bool {
	return map[string]bool{
		"export.arxiv.org":         true,
		"arxiv.org":                true,
		"api.stackexchange.com":    true,
		"mathoverflow.net":         true,
		"leanprover.zulipchat.com": true,
		"api.github.com":           true,
		"github.com":               true,
	}
}

// DefaultFrontierTerms returns the transparent keyword weights for triage ranking
// (NOT a truth signal; title hits weigh 2x body hits).
func DefaultFrontierTerms() map[string]float64 {
	return map[string]float64{
		"conjecture":     3.0,
		"lemma":          2.0,
		"theorem":        2.0,
		"proof":          2.0,
		"prime":          1.5,
		"goldbach":       3.0,
		"collatz":        3.0,
		"riemann":        3.0,
		"lean":           1.5,
		"formal":         1.0,
		"counterexample": 2.5,
		"bound":          1.0,
		"number theory":  2.0,
		"diophantine":    2.0,
		"modular":        1.5,
	}
}

// IngestFetcher retrieves raw bytes for an allowlisted URL. Injectable for offline tests.
type IngestFetcher func(ctx context.Context, rawURL string) (body []byte, statusCode int, err error)

// ParsedLiteratureRecord is a normalized record emitted by a source parser.
type ParsedLiteratureRecord struct {
	Title      string            `json:"title"`
	Body       string            `json:"body"`
	ExternalID string            `json:"external_id,omitempty"`
	Extra      map[string]any    `json:"extra,omitempty"`
	Tags       []string          `json:"tags,omitempty"`
	Meta       map[string]string `json:"meta,omitempty"`
}

// ExternalItem represents a quarantined external web/literature artifact with provenance.
type ExternalItem struct {
	ID            string             `json:"id"`
	Kind          string             `json:"kind"`
	Title         string             `json:"title"`
	Body          string             `json:"body"`
	URL           string             `json:"url"`
	SourceHost    string             `json:"source_host"`
	FetchedAt     string             `json:"fetched_at"`
	SHA256        string             `json:"sha256"`
	ContentSHA256 string             `json:"content_sha256"`
	Label         string             `json:"label"`
	Status        string             `json:"status"`
	Relevance     RelevanceScore     `json:"relevance"`
	Extra         map[string]any     `json:"extra,omitempty"`
	Reviewer      string             `json:"reviewer,omitempty"`
	PromotedAt    string             `json:"promoted_at,omitempty"`
	PromotedBy    string             `json:"promoted_by,omitempty"`
	Attestation   *SignedAttestation `json:"attestation,omitempty"`
}

// RelevanceScore holds the transparent keyword triage score and per-term hit counts.
type RelevanceScore struct {
	Score float64        `json:"score"`
	Hits  map[string]int `json:"hits"`
}

// DuplicateReport records a cross-source duplicate detected by normalized ContentSHA256.
type DuplicateReport struct {
	ContentSHA256   string `json:"content_sha256"`
	KeptID          string `json:"kept_id"`
	KeptSource      string `json:"kept_source"`
	DuplicateID     string `json:"duplicate_id"`
	DuplicateSource string `json:"duplicate_source"`
	Title           string `json:"title"`
}

// IngestCacheEntry is persisted under $NOETHER_HOME/ingest/cache/<sha256>.json.
type IngestCacheEntry struct {
	URL       string `json:"url"`
	FetchedAt string `json:"fetched_at"`
	BodyHex   string `json:"body_hex"`
}

// HostRateLimiter enforces a minimum interval between requests to the same host.
type HostRateLimiter struct {
	mu          sync.Mutex
	minInterval time.Duration
	nowFn       func() time.Time
	sleepFn     func(time.Duration)
	last        map[string]time.Time
}

// NewHostRateLimiter constructs a per-host rate limiter with injectable clock/sleep.
func NewHostRateLimiter(minInterval time.Duration, nowFn func() time.Time, sleepFn func(time.Duration)) *HostRateLimiter {
	if nowFn == nil {
		nowFn = time.Now
	}
	if sleepFn == nil {
		sleepFn = time.Sleep
	}
	return &HostRateLimiter{
		minInterval: minInterval,
		nowFn:       nowFn,
		sleepFn:     sleepFn,
		last:        make(map[string]time.Time),
	}
}

// Wait blocks (via sleepFn) until minInterval has passed since the previous call for host.
func (r *HostRateLimiter) Wait(host string) time.Time {
	r.mu.Lock()
	defer r.mu.Unlock()
	now := r.nowFn()
	if prev, ok := r.last[host]; ok {
		elapsed := now.Sub(prev)
		if elapsed < r.minInterval {
			r.sleepFn(r.minInterval - elapsed)
			now = r.nowFn()
		}
	}
	r.last[host] = now
	return now
}

// DefaultIngestFetcher performs a plain HTTP GET with an honest User-Agent and gzip handling.
func DefaultIngestFetcher(ctx context.Context, rawURL string) ([]byte, int, error) {
	req, err := http.NewRequestWithContext(ctx, http.MethodGet, rawURL, nil)
	if err != nil {
		return nil, 0, err
	}
	req.Header.Set("User-Agent", "noether-v40-ingest/1.0 (research ingestion)")
	client := &http.Client{Timeout: 30 * time.Second}
	resp, err := client.Do(req)
	if err != nil {
		return nil, 0, err
	}
	defer resp.Body.Close()
	body, err := io.ReadAll(io.LimitReader(resp.Body, 4<<20))
	if err != nil {
		return nil, resp.StatusCode, err
	}
	if len(body) >= 2 && body[0] == 0x1f && body[1] == 0x8b {
		gz, gzErr := gzip.NewReader(bytes.NewReader(body))
		if gzErr == nil {
			defer gz.Close()
			if inflated, rErr := io.ReadAll(io.LimitReader(gz, 8<<20)); rErr == nil {
				body = inflated
			}
		}
	}
	return body, resp.StatusCode, nil
}

// ---------------------------------------------------------------- parsers

type arxivAtomFeed struct {
	Entries []struct {
		ID      string `xml:"id"`
		Title   string `xml:"title"`
		Summary string `xml:"summary"`
		Authors []struct {
			Name string `xml:"name"`
		} `xml:"author"`
	} `xml:"entry"`
}

// ParseArxivAtomXML parses an arXiv Atom XML feed into normalized literature records.
func ParseArxivAtomXML(xmlBytes []byte) ([]ParsedLiteratureRecord, error) {
	var feed arxivAtomFeed
	if err := xml.Unmarshal(xmlBytes, &feed); err != nil {
		return nil, fmt.Errorf("vade: parse arxiv atom xml: %w", err)
	}
	out := make([]ParsedLiteratureRecord, 0, len(feed.Entries))
	for _, e := range feed.Entries {
		authors := make([]string, 0, len(e.Authors))
		for _, a := range e.Authors {
			name := strings.TrimSpace(a.Name)
			if name != "" {
				authors = append(authors, name)
			}
		}
		out = append(out, ParsedLiteratureRecord{
			Title:      strings.TrimSpace(e.Title),
			Body:       strings.TrimSpace(e.Summary),
			ExternalID: strings.TrimSpace(e.ID),
			Extra:      map[string]any{"authors": authors},
		})
	}
	return out, nil
}

// ParseStackExchangeJSON parses StackExchange / MathOverflow API JSON responses.
func ParseStackExchangeJSON(payload []byte) ([]ParsedLiteratureRecord, error) {
	var doc struct {
		Items []struct {
			Title      string   `json:"title"`
			Body       string   `json:"body"`
			QuestionID any      `json:"question_id"`
			Tags       []string `json:"tags"`
			Link       string   `json:"link"`
		} `json:"items"`
	}
	if err := json.Unmarshal(payload, &doc); err != nil {
		return nil, fmt.Errorf("vade: parse stackexchange json: %w", err)
	}
	out := make([]ParsedLiteratureRecord, 0, len(doc.Items))
	for _, q := range doc.Items {
		extID := ""
		if q.QuestionID != nil {
			extID = fmt.Sprint(q.QuestionID)
		}
		out = append(out, ParsedLiteratureRecord{
			Title:      q.Title,
			Body:       q.Body,
			ExternalID: extID,
			Tags:       q.Tags,
			Extra: map[string]any{
				"tags": q.Tags,
				"link": q.Link,
			},
		})
	}
	return out, nil
}

// ParseZulipJSON parses Lean Zulip archive/API JSON ({messages:[...]}).
func ParseZulipJSON(payload []byte) ([]ParsedLiteratureRecord, error) {
	var doc struct {
		Messages []struct {
			ID             any    `json:"id"`
			Subject        string `json:"subject"`
			Content        string `json:"content"`
			SenderFullName string `json:"sender_full_name"`
		} `json:"messages"`
	}
	if err := json.Unmarshal(payload, &doc); err != nil {
		return nil, fmt.Errorf("vade: parse zulip json: %w", err)
	}
	out := make([]ParsedLiteratureRecord, 0, len(doc.Messages))
	for _, m := range doc.Messages {
		extID := ""
		if m.ID != nil {
			extID = fmt.Sprint(m.ID)
		}
		out = append(out, ParsedLiteratureRecord{
			Title:      m.Subject,
			Body:       m.Content,
			ExternalID: extID,
			Extra:      map[string]any{"sender": m.SenderFullName},
		})
	}
	return out, nil
}

// ParseGitHubJSON parses a GitHub REST release/issue object or array of objects.
func ParseGitHubJSON(payload []byte) ([]ParsedLiteratureRecord, error) {
	trimmed := bytes.TrimSpace(payload)
	if len(trimmed) == 0 {
		return nil, errors.New("vade: empty github json payload")
	}
	type ghRow struct {
		ID      any    `json:"id"`
		Name    string `json:"name"`
		Title   string `json:"title"`
		Body    string `json:"body"`
		TagName string `json:"tag_name"`
		HTMLURL string `json:"html_url"`
	}
	var rows []ghRow
	if trimmed[0] == '[' {
		if err := json.Unmarshal(trimmed, &rows); err != nil {
			return nil, fmt.Errorf("vade: parse github json array: %w", err)
		}
	} else {
		var single ghRow
		if err := json.Unmarshal(trimmed, &single); err != nil {
			return nil, fmt.Errorf("vade: parse github json object: %w", err)
		}
		rows = []ghRow{single}
	}
	out := make([]ParsedLiteratureRecord, 0, len(rows))
	for _, r := range rows {
		title := r.Name
		if title == "" {
			title = r.Title
		}
		extID := ""
		if r.ID != nil {
			extID = fmt.Sprint(r.ID)
		}
		out = append(out, ParsedLiteratureRecord{
			Title:      title,
			Body:       r.Body,
			ExternalID: extID,
			Extra: map[string]any{
				"tag":      r.TagName,
				"html_url": r.HTMLURL,
			},
		})
	}
	return out, nil
}

var (
	htmlSkipBlockRe = regexp.MustCompile(`(?is)<(script|style|noscript)\b[^>]*>.*?</(script|style|noscript)>`)
	htmlTitleRe     = regexp.MustCompile(`(?is)<title\b[^>]*>(.*?)</title>`)
	htmlTagRe       = regexp.MustCompile(`(?s)<[^>]+>`)
	wsCollapseRe    = regexp.MustCompile(`\s+`)
)

// ExtractHTMLText extracts title and visible body text from HTML, stripping
// script/style/noscript blocks and HTML tags. Zero external dependencies.
func ExtractHTMLText(raw []byte) ParsedLiteratureRecord {
	s := string(raw)
	s = htmlSkipBlockRe.ReplaceAllString(s, " ")
	title := ""
	if m := htmlTitleRe.FindStringSubmatch(s); len(m) == 2 {
		title = strings.TrimSpace(wsCollapseRe.ReplaceAllString(html.UnescapeString(htmlTagRe.ReplaceAllString(m[1], " ")), " "))
		s = htmlTitleRe.ReplaceAllString(s, " ")
	}
	text := html.UnescapeString(htmlTagRe.ReplaceAllString(s, " "))
	body := strings.TrimSpace(wsCollapseRe.ReplaceAllString(text, " "))
	return ParsedLiteratureRecord{
		Title: title,
		Body:  body,
	}
}

func parseByKind(kind string, body []byte) ([]ParsedLiteratureRecord, error) {
	switch strings.ToLower(strings.TrimSpace(kind)) {
	case "arxiv":
		return ParseArxivAtomXML(body)
	case "mathoverflow", "stackexchange":
		return ParseStackExchangeJSON(body)
	case "zulip":
		return ParseZulipJSON(body)
	case "github":
		return ParseGitHubJSON(body)
	case "web", "html":
		return []ParsedLiteratureRecord{ExtractHTMLText(body)}, nil
	default:
		return nil, fmt.Errorf("vade: unknown ingest kind %q", kind)
	}
}

// ---------------------------------------------------------------- dedup + rank

// NormalizedContentSHA256 computes a source-independent SHA-256 over normalized title+body.
func NormalizedContentSHA256(title, body string) string {
	norm := strings.TrimSpace(wsCollapseRe.ReplaceAllString(strings.ToLower(title+"\n"+body), " "))
	sum := sha256.Sum256([]byte(norm))
	return hex.EncodeToString(sum[:])
}

// DeduplicateExternalItems removes cross-source duplicates by ContentSHA256,
// preserving the first copy and reporting every duplicate explicitly.
func DeduplicateExternalItems(items []ExternalItem) ([]ExternalItem, []DuplicateReport) {
	seen := make(map[string]ExternalItem, len(items))
	unique := make([]ExternalItem, 0, len(items))
	dups := make([]DuplicateReport, 0)
	for _, it := range items {
		h := it.ContentSHA256
		if h == "" {
			h = NormalizedContentSHA256(it.Title, it.Body)
		}
		if prev, ok := seen[h]; ok {
			dups = append(dups, DuplicateReport{
				ContentSHA256:   h,
				KeptID:          prev.ID,
				KeptSource:      prev.Kind,
				DuplicateID:     it.ID,
				DuplicateSource: it.Kind,
				Title:           it.Title,
			})
			continue
		}
		seen[h] = it
		unique = append(unique, it)
	}
	return unique, dups
}

// RankFrontierRelevance scores an item by frontier keywords; title hits weigh 2x body hits.
// This is a transparent triage score only — never a truth signal.
func RankFrontierRelevance(title, body string, terms map[string]float64) RelevanceScore {
	if len(terms) == 0 {
		terms = DefaultFrontierTerms()
	}
	tl := strings.ToLower(title)
	bl := strings.ToLower(body)
	hits := make(map[string]int)
	total := 0.0
	for term, weight := range terms {
		tlow := strings.ToLower(term)
		n := 2*strings.Count(tl, tlow) + strings.Count(bl, tlow)
		if n > 0 {
			hits[term] = n
			total += weight * float64(n)
		}
	}
	rounded := math.Round(total*1000) / 1000
	return RelevanceScore{Score: rounded, Hits: hits}
}

// RankExternalItems returns a copy sorted by descending relevance score.
func RankExternalItems(items []ExternalItem, terms map[string]float64) []ExternalItem {
	out := make([]ExternalItem, len(items))
	copy(out, items)
	for i := range out {
		if out[i].ContentSHA256 == "" {
			out[i].ContentSHA256 = NormalizedContentSHA256(out[i].Title, out[i].Body)
		}
		out[i].Relevance = RankFrontierRelevance(out[i].Title, out[i].Body, terms)
	}
	sort.SliceStable(out, func(i, j int) bool {
		return out[i].Relevance.Score > out[j].Relevance.Score
	})
	return out
}

// ---------------------------------------------------------------- quarantine store

// QuarantineStore persists quarantined external items atomically under
// $NOETHER_HOME/ingest/quarantine.json.
type QuarantineStore struct {
	mu    sync.Mutex
	path  string
	items map[string]ExternalItem
}

// OpenQuarantineStore opens or creates the quarantine store under home.
func OpenQuarantineStore(home string) (*QuarantineStore, error) {
	resolved := ResolveNoetherHome(home)
	path := filepath.Join(resolved, "ingest", "quarantine.json")
	qs := &QuarantineStore{
		path:  path,
		items: make(map[string]ExternalItem),
	}
	if raw, err := os.ReadFile(path); err == nil && len(bytes.TrimSpace(raw)) > 0 {
		var list []ExternalItem
		if err := json.Unmarshal(raw, &list); err != nil {
			return nil, fmt.Errorf("vade: decode quarantine store %s: %w", path, err)
		}
		for _, it := range list {
			qs.items[it.ID] = it
		}
	} else if err != nil && !errors.Is(err, os.ErrNotExist) {
		return nil, fmt.Errorf("vade: read quarantine store %s: %w", path, err)
	}
	return qs, nil
}

// Path returns the backing JSON file path.
func (q *QuarantineStore) Path() string {
	return q.path
}

// Put stores an item, forcing EXTERNAL_UNVERIFIED / QUARANTINED if not already present.
func (q *QuarantineStore) Put(item ExternalItem) error {
	q.mu.Lock()
	defer q.mu.Unlock()
	if item.ID == "" {
		return errors.New("vade: quarantine item requires non-empty id")
	}
	if item.Label == "" {
		item.Label = ExternalUnverifiedLabel
	}
	if item.Status == "" {
		item.Status = QuarantineStatusPending
	}
	if item.ContentSHA256 == "" {
		item.ContentSHA256 = NormalizedContentSHA256(item.Title, item.Body)
	}
	q.items[item.ID] = item
	return q.saveLocked()
}

// List returns all items sorted by ID.
func (q *QuarantineStore) List() []ExternalItem {
	q.mu.Lock()
	defer q.mu.Unlock()
	out := make([]ExternalItem, 0, len(q.items))
	for _, it := range q.items {
		out = append(out, it)
	}
	sort.Slice(out, func(i, j int) bool { return out[i].ID < out[j].ID })
	return out
}

// Get returns an item by ID.
func (q *QuarantineStore) Get(id string) (ExternalItem, bool) {
	q.mu.Lock()
	defer q.mu.Unlock()
	it, ok := q.items[id]
	return it, ok
}

// PromoteQuarantinedItem is the ONLY exit from quarantine.
// It fails closed unless BOTH verifierPassed == true AND humanApproved == true.
func (q *QuarantineStore) PromoteQuarantinedItem(id string, verifierPassed bool, humanApproved bool, reviewer string) error {
	q.mu.Lock()
	defer q.mu.Unlock()
	it, ok := q.items[id]
	if !ok {
		return fmt.Errorf("vade: unknown quarantined item %q", id)
	}
	if !humanApproved {
		return errors.New("vade: promotion refused: explicit human approval required")
	}
	if !verifierPassed {
		return errors.New("vade: promotion refused: verifier pass required")
	}
	it.Status = QuarantineStatusPromoted
	it.PromotedBy = "verifier+human_gate"
	it.Reviewer = strings.TrimSpace(reviewer)
	it.PromotedAt = time.Now().UTC().Format(time.RFC3339)
	q.items[id] = it
	return q.saveLocked()
}

func (q *QuarantineStore) saveLocked() error {
	list := make([]ExternalItem, 0, len(q.items))
	for _, it := range q.items {
		list = append(list, it)
	}
	sort.Slice(list, func(i, j int) bool { return list[i].ID < list[j].ID })
	data, err := json.MarshalIndent(list, "", "  ")
	if err != nil {
		return err
	}
	return grWriteFileAtomic(q.path, append(data, '\n'))
}

// ---------------------------------------------------------------- ingestor

// LiteratureIngestor enforces allowlist, per-host rate limiting, on-disk caching,
// provenance hashing, and fail-closed quarantine storage.
type LiteratureIngestor struct {
	home        string
	cacheDir    string
	allowlist   map[string]bool
	fetcher     IngestFetcher
	rateLimiter *HostRateLimiter
	nowFn       func() time.Time
	store       *QuarantineStore
	terms       map[string]float64
}

// IngestOptions configures a LiteratureIngestor.
type IngestOptions struct {
	Home        string
	Allowlist   map[string]bool
	Fetcher     IngestFetcher
	RateLimiter *HostRateLimiter
	NowFn       func() time.Time
	Terms       map[string]float64
}

// NewLiteratureIngestor creates a LiteratureIngestor backed by $NOETHER_HOME/ingest/.
func NewLiteratureIngestor(opts IngestOptions) (*LiteratureIngestor, error) {
	home := ResolveNoetherHome(opts.Home)
	cacheDir := filepath.Join(home, "ingest", "cache")
	if err := os.MkdirAll(cacheDir, 0o755); err != nil {
		return nil, err
	}
	store, err := OpenQuarantineStore(home)
	if err != nil {
		return nil, err
	}
	allow := opts.Allowlist
	if allow == nil {
		allow = DefaultIngestAllowlist()
	}
	fetcher := opts.Fetcher
	if fetcher == nil {
		fetcher = DefaultIngestFetcher
	}
	rl := opts.RateLimiter
	if rl == nil {
		rl = NewHostRateLimiter(1*time.Second, nil, nil)
	}
	nowFn := opts.NowFn
	if nowFn == nil {
		nowFn = time.Now
	}
	terms := opts.Terms
	if terms == nil {
		terms = DefaultFrontierTerms()
	}
	return &LiteratureIngestor{
		home:        home,
		cacheDir:    cacheDir,
		allowlist:   allow,
		fetcher:     fetcher,
		rateLimiter: rl,
		nowFn:       nowFn,
		store:       store,
		terms:       terms,
	}, nil
}

// Store returns the backing QuarantineStore.
func (li *LiteratureIngestor) Store() *QuarantineStore {
	return li.store
}

func (li *LiteratureIngestor) checkURL(rawURL string) (string, error) {
	parsed, err := url.Parse(rawURL)
	if err != nil {
		return "", fmt.Errorf("vade: invalid url %q: %w", rawURL, err)
	}
	if parsed.Scheme != "https" && parsed.Scheme != "http" {
		return "", fmt.Errorf("vade: scheme not allowed: %q", parsed.Scheme)
	}
	host := strings.ToLower(parsed.Hostname())
	if !li.allowlist[host] {
		return "", fmt.Errorf("vade: host not on allowlist: %q", host)
	}
	return host, nil
}

func (li *LiteratureIngestor) cachePath(rawURL string) string {
	sum := sha256.Sum256([]byte(rawURL))
	return filepath.Join(li.cacheDir, hex.EncodeToString(sum[:])+".json")
}

func (li *LiteratureIngestor) fetchCached(ctx context.Context, rawURL, host string) ([]byte, string, bool, error) {
	cpath := li.cachePath(rawURL)
	if raw, err := os.ReadFile(cpath); err == nil {
		var entry IngestCacheEntry
		if err := json.Unmarshal(raw, &entry); err == nil {
			body, hErr := hex.DecodeString(entry.BodyHex)
			if hErr == nil {
				return body, entry.FetchedAt, true, nil
			}
		}
	}
	li.rateLimiter.Wait(host)
	body, status, err := li.fetcher(ctx, rawURL)
	if err != nil {
		return nil, "", false, fmt.Errorf("vade: fetch failed for %s: %w", rawURL, err)
	}
	if status != http.StatusOK {
		return nil, "", false, fmt.Errorf("vade: fetch failed: HTTP %d for %s", status, rawURL)
	}
	fetchedAt := li.nowFn().UTC().Format(time.RFC3339)
	entry := IngestCacheEntry{
		URL:       rawURL,
		FetchedAt: fetchedAt,
		BodyHex:   hex.EncodeToString(body),
	}
	data, err := json.Marshal(entry)
	if err != nil {
		return nil, "", false, err
	}
	if err := grWriteFileAtomic(cpath, data); err != nil {
		return nil, "", false, err
	}
	return body, fetchedAt, false, nil
}

// Ingest fetches (or reads from cache), parses, hashes, ranks, and quarantines items.
func (li *LiteratureIngestor) Ingest(ctx context.Context, rawURL, kind string) ([]ExternalItem, bool, error) {
	host, err := li.checkURL(rawURL)
	if err != nil {
		return nil, false, err
	}
	if _, err := parseByKind(kind, nil); err != nil && strings.Contains(err.Error(), "unknown ingest kind") {
		return nil, false, err
	}
	body, fetchedAt, fromCache, err := li.fetchCached(ctx, rawURL, host)
	if err != nil {
		return nil, fromCache, err
	}
	recs, err := parseByKind(kind, body)
	if err != nil {
		return nil, fromCache, err
	}
	digestBytes := sha256.Sum256(body)
	digest := hex.EncodeToString(digestBytes[:])
	items := make([]ExternalItem, 0, len(recs))
	for i, rec := range recs {
		idSeed := fmt.Sprintf("%s#%d#%s", rawURL, i, digest)
		idSum := sha256.Sum256([]byte(idSeed))
		id := hex.EncodeToString(idSum[:])[:16]
		extra := make(map[string]any, len(rec.Extra)+1)
		for k, v := range rec.Extra {
			extra[k] = v
		}
		if rec.ExternalID != "" {
			extra["external_id"] = rec.ExternalID
		}
		item := ExternalItem{
			ID:            id,
			Kind:          strings.ToLower(strings.TrimSpace(kind)),
			Title:         rec.Title,
			Body:          rec.Body,
			URL:           rawURL,
			SourceHost:    host,
			FetchedAt:     fetchedAt,
			SHA256:        digest,
			ContentSHA256: NormalizedContentSHA256(rec.Title, rec.Body),
			Label:         ExternalUnverifiedLabel,
			Status:        QuarantineStatusPending,
			Relevance:     RankFrontierRelevance(rec.Title, rec.Body, li.terms),
			Extra:         extra,
		}
		if err := li.store.Put(item); err != nil {
			return nil, fromCache, err
		}
		items = append(items, item)
	}
	return items, fromCache, nil
}
