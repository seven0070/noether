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
	"net/http"
	"os"
	"strings"
	"sync"
	"time"
)

// CassetteMode selects whether CassetteTransport records, replays, or passes through.
type CassetteMode string

const (
	// CassetteOff disables cassette interception.
	CassetteOff CassetteMode = "off"
	// CassetteRecord forwards requests to base and persists secret-free responses.
	CassetteRecord CassetteMode = "record"
	// CassetteReplay serves recorded responses with zero network calls and fails closed on miss.
	CassetteReplay CassetteMode = "replay"

	cassetteSchema = "noether.llm-cassette/v1"
)

// CassetteEntry stores a single recorded HTTP exchange with all auth headers stripped.
type CassetteEntry struct {
	KeySHA256    string `json:"key_sha256"`
	Method       string `json:"method"`
	URL          string `json:"url"`
	RequestBody  string `json:"request_body"`
	StatusCode   int    `json:"status_code"`
	ResponseBody string `json:"response_body"`
	RecordedAt   string `json:"recorded_at"`
}

// CassetteFile is the JSON envelope persisted on disk for deterministic offline CI replay.
type CassetteFile struct {
	Schema  string                   `json:"schema"`
	Entries map[string]CassetteEntry `json:"entries"`
}

// ComputeCassetteKey hashes method + URL + request body (NEVER headers or API keys).
func ComputeCassetteKey(method, rawURL string, body []byte) string {
	h := sha256.New()
	_, _ = h.Write([]byte(strings.ToUpper(strings.TrimSpace(method))))
	_, _ = h.Write([]byte{0})
	_, _ = h.Write([]byte(strings.TrimSpace(rawURL)))
	_, _ = h.Write([]byte{0})
	_, _ = h.Write(body)
	return hex.EncodeToString(h.Sum(nil))
}

// CassetteTransport is a zero-dependency http.RoundTripper supporting secret-free
// recording and strictly offline deterministic replay.
type CassetteTransport struct {
	mu      sync.Mutex
	path    string
	mode    CassetteMode
	base    http.RoundTripper
	file    CassetteFile
	replays int
	records int
}

// NewCassetteTransport constructs a CassetteTransport backed by path.
func NewCassetteTransport(path string, mode CassetteMode, base http.RoundTripper) (*CassetteTransport, error) {
	switch mode {
	case CassetteOff, CassetteRecord, CassetteReplay:
	default:
		return nil, fmt.Errorf("vade: unknown cassette mode %q", mode)
	}
	ct := &CassetteTransport{
		path: path,
		mode: mode,
		base: base,
		file: CassetteFile{
			Schema:  cassetteSchema,
			Entries: make(map[string]CassetteEntry),
		},
	}
	if mode == CassetteReplay || (mode == CassetteRecord && path != "") {
		raw, err := os.ReadFile(path)
		if err != nil {
			if mode == CassetteReplay {
				return nil, fmt.Errorf("vade: open replay cassette %s: %w", path, err)
			}
		} else if len(bytes.TrimSpace(raw)) > 0 {
			if err := json.Unmarshal(raw, &ct.file); err != nil {
				return nil, fmt.Errorf("vade: decode cassette %s: %w", path, err)
			}
			if ct.file.Entries == nil {
				ct.file.Entries = make(map[string]CassetteEntry)
			}
		}
	}
	return ct, nil
}

// Mode returns the transport mode.
func (c *CassetteTransport) Mode() CassetteMode { return c.mode }

// Replays returns how many exchanges were served from the replay cassette.
func (c *CassetteTransport) Replays() int {
	c.mu.Lock()
	defer c.mu.Unlock()
	return c.replays
}

// Records returns how many exchanges were recorded.
func (c *CassetteTransport) Records() int {
	c.mu.Lock()
	defer c.mu.Unlock()
	return c.records
}

// PutEntry inserts a deterministic entry (used when building offline replay fixtures).
func (c *CassetteTransport) PutEntry(method, rawURL string, reqBody []byte, statusCode int, respBody []byte) string {
	key := ComputeCassetteKey(method, rawURL, reqBody)
	c.mu.Lock()
	defer c.mu.Unlock()
	c.file.Entries[key] = CassetteEntry{
		KeySHA256:    key,
		Method:       strings.ToUpper(strings.TrimSpace(method)),
		URL:          strings.TrimSpace(rawURL),
		RequestBody:  string(reqBody),
		StatusCode:   statusCode,
		ResponseBody: string(respBody),
		RecordedAt:   time.Now().UTC().Format(time.RFC3339),
	}
	return key
}

// Save writes the cassette file atomically with zero auth headers or API keys.
func (c *CassetteTransport) Save() error {
	if strings.TrimSpace(c.path) == "" {
		return errors.New("vade: cassette path required to save")
	}
	c.mu.Lock()
	data, err := json.MarshalIndent(c.file, "", "  ")
	c.mu.Unlock()
	if err != nil {
		return err
	}
	return grWriteFileAtomic(c.path, append(data, '\n'))
}

// RoundTrip implements http.RoundTripper.
func (c *CassetteTransport) RoundTrip(req *http.Request) (*http.Response, error) {
	if req == nil {
		return nil, errors.New("vade: nil http request")
	}
	var reqBody []byte
	if req.Body != nil {
		var err error
		reqBody, err = io.ReadAll(io.LimitReader(req.Body, 4<<20))
		if err != nil {
			return nil, err
		}
		req.Body = io.NopCloser(bytes.NewReader(reqBody))
	}

	if c.mode == CassetteOff {
		base := c.base
		if base == nil {
			base = http.DefaultTransport
		}
		return base.RoundTrip(req)
	}

	key := ComputeCassetteKey(req.Method, req.URL.String(), reqBody)
	if c.mode == CassetteReplay {
		c.mu.Lock()
		entry, ok := c.file.Entries[key]
		if ok {
			c.replays++
		}
		c.mu.Unlock()
		if !ok {
			return nil, fmt.Errorf("vade: cassette replay miss for %s %s (key=%s)", req.Method, req.URL.String(), key[:12])
		}
		return &http.Response{
			StatusCode: entry.StatusCode,
			Status:     fmt.Sprintf("%d %s", entry.StatusCode, http.StatusText(entry.StatusCode)),
			Header:     http.Header{"Content-Type": []string{"application/json"}},
			Body:       io.NopCloser(strings.NewReader(entry.ResponseBody)),
			Request:    req,
		}, nil
	}

	// CassetteRecord: forward to base, read response, persist secret-free entry.
	base := c.base
	if base == nil {
		base = http.DefaultTransport
	}
	resp, err := base.RoundTrip(req)
	if err != nil {
		return nil, err
	}
	respBody, err := io.ReadAll(io.LimitReader(resp.Body, 4<<20))
	_ = resp.Body.Close()
	if err != nil {
		return nil, err
	}
	c.mu.Lock()
	c.file.Entries[key] = CassetteEntry{
		KeySHA256:    key,
		Method:       strings.ToUpper(strings.TrimSpace(req.Method)),
		URL:          strings.TrimSpace(req.URL.String()),
		RequestBody:  string(reqBody),
		StatusCode:   resp.StatusCode,
		ResponseBody: string(respBody),
		RecordedAt:   time.Now().UTC().Format(time.RFC3339),
	}
	c.records++
	c.mu.Unlock()
	if c.path != "" {
		if err := c.Save(); err != nil {
			return nil, err
		}
	}
	resp.Body = io.NopCloser(bytes.NewReader(respBody))
	return resp, nil
}

// CassetteJSONSender returns an HTTPJSONSender backed by rt and timeout.
func CassetteJSONSender(rt http.RoundTripper, timeout time.Duration) HTTPJSONSender {
	if timeout <= 0 {
		timeout = 30 * time.Second
	}
	client := &http.Client{Transport: rt, Timeout: timeout}
	return func(ctx context.Context, endpoint string, payload []byte, headers map[string]string) ([]byte, error) {
		req, err := http.NewRequestWithContext(ctx, http.MethodPost, endpoint, bytes.NewReader(payload))
		if err != nil {
			return nil, err
		}
		req.Header.Set("Content-Type", "application/json")
		for k, v := range headers {
			req.Header.Set(k, v)
		}
		resp, err := client.Do(req)
		if err != nil {
			return nil, err
		}
		defer resp.Body.Close()
		body, err := io.ReadAll(io.LimitReader(resp.Body, 4<<20))
		if err != nil {
			return nil, err
		}
		if resp.StatusCode < 200 || resp.StatusCode >= 300 {
			return nil, fmt.Errorf("vade: proposer HTTP %d", resp.StatusCode)
		}
		return body, nil
	}
}
