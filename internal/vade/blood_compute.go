package vade

import (
	"bytes"
	"context"
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"net/http"
	"net/url"
	"strings"
	"time"
)

const (
	bcDefaultSource   = "noether-v25.4"
	bcDefaultTimeout  = 15 * time.Second
	bcMaxRetries      = 3
	bcRetryBaseDelay  = 25 * time.Millisecond
	bcMaxPollAttempts = 120
	bcMaxBodyBytes    = 4 << 20
)

// BloodComputeClient is a stdlib-only HTTP client for an external Blood/Wasm
// compute room used strictly as a heuristic screening accelerator.
type BloodComputeClient struct {
	BaseURL    string
	RoomID     string
	Key        string
	Source     string // default "noether-v25.4"
	HTTPClient *http.Client
}

// BloodRoomInfo holds the raw metadata returned by a Blood Compute room.
type BloodRoomInfo struct {
	Raw map[string]any `json:"raw"`
}

// BloodCommandRequest describes a command payload submitted to Blood Compute.
type BloodCommandRequest struct {
	RoomID   string `json:"roomId"`
	Key      string `json:"key"`
	Command  string `json:"command"` // "help"|"status"|"capabilities"|"run_swarm"|"run_job"|"run_sandbox"|"run_math"|"run_fleet"
	Source   string `json:"source,omitempty"`
	Agents   int    `json:"agents,omitempty"`
	Groups   int    `json:"groups,omitempty"`
	Values   int    `json:"values,omitempty"`
	Shards   int    `json:"shards,omitempty"`
	Workers  int    `json:"workers,omitempty"`
	Swarms   int    `json:"swarms,omitempty"`
	Computes int    `json:"computes,omitempty"`
	Limit    int    `json:"limit,omitempty"`
	Seed     int    `json:"seed,omitempty"`
}

// BloodCommandResponse captures the command identifier, status, and raw JSON
// payload returned by Blood Compute.
type BloodCommandResponse struct {
	CommandID string         `json:"commandId"`
	Status    string         `json:"status"`
	Raw       map[string]any `json:"raw"`
}

// BloodScreenSummary summarizes a Blood Compute heuristic math screen.
// PruningClass is unconditionally PruningHeuristic; outputs are never treated
// as universal Lean 4 proofs.
type BloodScreenSummary struct {
	Command      string         `json:"command"`
	CommandID    string         `json:"command_id"`
	Status       string         `json:"status"`
	PruningClass string         `json:"pruning_class"` // ALWAYS PruningHeuristic (never treated as universal Lean proof!)
	Completed    bool           `json:"completed"`
	ElapsedMs    int64          `json:"elapsed_ms"`
	Payload      map[string]any `json:"payload,omitempty"`
}

// NewBloodComputeClient constructs a BloodComputeClient with default source
// and bounded HTTP timeout.
func NewBloodComputeClient(baseURL, roomID, key string) *BloodComputeClient {
	return &BloodComputeClient{
		BaseURL: strings.TrimRight(strings.TrimSpace(baseURL), "/"),
		RoomID:  strings.TrimSpace(roomID),
		Key:     strings.TrimSpace(key),
		Source:  bcDefaultSource,
		HTTPClient: &http.Client{
			Timeout: bcDefaultTimeout,
		},
	}
}

// GetRoomInfo fetches metadata for the configured Blood Compute room.
func (c *BloodComputeClient) GetRoomInfo(ctx context.Context) (*BloodRoomInfo, error) {
	base, err := c.bcBaseURL()
	if err != nil {
		return nil, err
	}
	q := url.Values{}
	if c.RoomID != "" {
		q.Set("roomId", c.RoomID)
	}
	if c.Key != "" {
		q.Set("key", c.Key)
	}
	endpoint := base + "/api/room"
	if enc := q.Encode(); enc != "" {
		endpoint += "?" + enc
	}
	raw, err := c.bcDoJSONWithRetry(ctx, http.MethodGet, endpoint, nil)
	if err != nil {
		return nil, err
	}
	return &BloodRoomInfo{Raw: raw}, nil
}

// SubmitCommand submits a command to Blood Compute with bounded retries on
// transient 5xx/network errors.
func (c *BloodComputeClient) SubmitCommand(ctx context.Context, req BloodCommandRequest) (*BloodCommandResponse, error) {
	base, err := c.bcBaseURL()
	if err != nil {
		return nil, err
	}
	if strings.TrimSpace(req.Command) == "" {
		return nil, errors.New("vade: blood compute command is empty")
	}
	if req.RoomID == "" {
		req.RoomID = c.RoomID
	}
	if req.Key == "" {
		req.Key = c.Key
	}
	if req.Source == "" {
		if strings.TrimSpace(c.Source) != "" {
			req.Source = strings.TrimSpace(c.Source)
		} else {
			req.Source = bcDefaultSource
		}
	}

	body, err := json.Marshal(req)
	if err != nil {
		return nil, fmt.Errorf("vade: marshal blood command request: %w", err)
	}
	raw, err := c.bcDoJSONWithRetry(ctx, http.MethodPost, base+"/api/command", body)
	if err != nil {
		return nil, err
	}
	return bcParseCommandResponse(raw), nil
}

// PollResult polls Blood Compute for the result of commandID until a terminal
// status is reached or ctx is canceled. Transient 5xx/network errors are
// retried with bounded backoff.
func (c *BloodComputeClient) PollResult(ctx context.Context, commandID string, pollInterval time.Duration) (*BloodCommandResponse, error) {
	base, err := c.bcBaseURL()
	if err != nil {
		return nil, err
	}
	commandID = strings.TrimSpace(commandID)
	if commandID == "" {
		return nil, errors.New("vade: blood compute command_id is empty")
	}
	if pollInterval <= 0 {
		pollInterval = 100 * time.Millisecond
	}

	q := url.Values{}
	if c.RoomID != "" {
		q.Set("roomId", c.RoomID)
	}
	if c.Key != "" {
		q.Set("key", c.Key)
	}
	q.Set("commandId", commandID)
	endpoint := base + "/api/result?" + q.Encode()

	for attempt := 0; attempt < bcMaxPollAttempts; attempt++ {
		if ctx != nil && ctx.Err() != nil {
			return nil, ctx.Err()
		}
		raw, err := c.bcDoJSONWithRetry(ctx, http.MethodGet, endpoint, nil)
		if err != nil {
			return nil, err
		}
		resp := bcParseCommandResponse(raw)
		if resp.CommandID == "" {
			resp.CommandID = commandID
		}
		if bcIsTerminalStatus(resp.Status) {
			return resp, nil
		}
		if err := bcSleepCtx(ctx, pollInterval); err != nil {
			return nil, err
		}
	}
	return nil, fmt.Errorf("vade: blood compute poll exceeded %d attempts for command %q", bcMaxPollAttempts, commandID)
}

// RunMathScreen submits a "run_math" heuristic screen and polls until
// completion. The returned BloodScreenSummary unconditionally carries
// PruningClass = PruningHeuristic.
func (c *BloodComputeClient) RunMathScreen(ctx context.Context, limit, swarms int) (*BloodScreenSummary, error) {
	if limit <= 0 {
		limit = 100
	}
	if swarms <= 0 {
		swarms = 1
	}
	start := time.Now()
	submitResp, err := c.SubmitCommand(ctx, BloodCommandRequest{
		RoomID:  c.RoomID,
		Key:     c.Key,
		Command: "run_math",
		Source:  c.Source,
		Limit:   limit,
		Swarms:  swarms,
	})
	if err != nil {
		return nil, err
	}

	finalResp := submitResp
	if !bcIsTerminalStatus(submitResp.Status) && strings.TrimSpace(submitResp.CommandID) != "" {
		polled, err := c.PollResult(ctx, submitResp.CommandID, 50*time.Millisecond)
		if err != nil {
			return nil, err
		}
		finalResp = polled
	}

	cmdID := finalResp.CommandID
	if cmdID == "" {
		cmdID = submitResp.CommandID
	}
	return &BloodScreenSummary{
		Command:      "run_math",
		CommandID:    cmdID,
		Status:       finalResp.Status,
		PruningClass: PruningHeuristic,
		Completed:    bcIsCompletedStatus(finalResp.Status),
		ElapsedMs:    time.Since(start).Milliseconds(),
		Payload:      finalResp.Raw,
	}, nil
}

func (c *BloodComputeClient) bcBaseURL() (string, error) {
	if c == nil {
		return "", errors.New("vade: nil BloodComputeClient")
	}
	base := strings.TrimRight(strings.TrimSpace(c.BaseURL), "/")
	if base == "" {
		return "", errors.New("vade: blood compute base_url is empty")
	}
	return base, nil
}

func (c *BloodComputeClient) bcClient() *http.Client {
	if c != nil && c.HTTPClient != nil {
		return c.HTTPClient
	}
	return &http.Client{Timeout: bcDefaultTimeout}
}

func (c *BloodComputeClient) bcDoJSONWithRetry(ctx context.Context, method, endpoint string, body []byte) (map[string]any, error) {
	if ctx == nil {
		ctx = context.Background()
	}
	httpClient := c.bcClient()
	var lastErr error

	for attempt := 0; attempt <= bcMaxRetries; attempt++ {
		if err := ctx.Err(); err != nil {
			return nil, err
		}
		var reqBody io.Reader
		if body != nil {
			reqBody = bytes.NewReader(body)
		}
		req, err := http.NewRequestWithContext(ctx, method, endpoint, reqBody)
		if err != nil {
			return nil, fmt.Errorf("vade: build blood compute request: %w", err)
		}
		req.Header.Set("Accept", "application/json")
		if body != nil {
			req.Header.Set("Content-Type", "application/json")
		}

		resp, err := httpClient.Do(req)
		if err != nil {
			lastErr = fmt.Errorf("vade: blood compute %s %s: %w", method, endpoint, err)
			if ctx.Err() != nil || attempt == bcMaxRetries {
				return nil, lastErr
			}
			if sleepErr := bcSleepCtx(ctx, bcRetryBaseDelay*time.Duration(attempt+1)); sleepErr != nil {
				return nil, sleepErr
			}
			continue
		}

		respBytes, readErr := io.ReadAll(io.LimitReader(resp.Body, bcMaxBodyBytes))
		_ = resp.Body.Close()
		if readErr != nil {
			lastErr = fmt.Errorf("vade: read blood compute response: %w", readErr)
			if attempt == bcMaxRetries {
				return nil, lastErr
			}
			if sleepErr := bcSleepCtx(ctx, bcRetryBaseDelay*time.Duration(attempt+1)); sleepErr != nil {
				return nil, sleepErr
			}
			continue
		}

		if resp.StatusCode >= 500 || resp.StatusCode == http.StatusTooManyRequests {
			lastErr = fmt.Errorf("vade: blood compute transient HTTP %d: %s", resp.StatusCode, strings.TrimSpace(string(respBytes)))
			if attempt == bcMaxRetries {
				return nil, lastErr
			}
			if sleepErr := bcSleepCtx(ctx, bcRetryBaseDelay*time.Duration(attempt+1)); sleepErr != nil {
				return nil, sleepErr
			}
			continue
		}

		if resp.StatusCode < 200 || resp.StatusCode >= 300 {
			return nil, fmt.Errorf("vade: blood compute HTTP %d: %s", resp.StatusCode, strings.TrimSpace(string(respBytes)))
		}

		trimmed := bytes.TrimSpace(respBytes)
		if len(trimmed) == 0 {
			return map[string]any{}, nil
		}
		var parsed map[string]any
		if err := json.Unmarshal(trimmed, &parsed); err != nil {
			return nil, fmt.Errorf("vade: decode blood compute JSON: %w", err)
		}
		if parsed == nil {
			parsed = map[string]any{}
		}
		return parsed, nil
	}

	if lastErr != nil {
		return nil, lastErr
	}
	return nil, errors.New("vade: blood compute request failed")
}

func bcParseCommandResponse(raw map[string]any) *BloodCommandResponse {
	if raw == nil {
		raw = map[string]any{}
	}
	cmdID := bcExtractString(raw, "commandId", "command_id", "id")
	status := bcExtractString(raw, "status", "state")
	return &BloodCommandResponse{
		CommandID: cmdID,
		Status:    status,
		Raw:       raw,
	}
}

func bcExtractString(m map[string]any, keys ...string) string {
	for _, k := range keys {
		if v, ok := m[k]; ok {
			if s, ok := v.(string); ok && strings.TrimSpace(s) != "" {
				return strings.TrimSpace(s)
			}
		}
	}
	return ""
}

func bcIsTerminalStatus(status string) bool {
	switch strings.ToLower(strings.TrimSpace(status)) {
	case "completed", "done", "ok", "succeeded", "success", "finished",
		"failed", "error", "cancelled", "canceled", "timeout", "rejected":
		return true
	default:
		return false
	}
}

func bcIsCompletedStatus(status string) bool {
	switch strings.ToLower(strings.TrimSpace(status)) {
	case "completed", "done", "ok", "succeeded", "success", "finished":
		return true
	default:
		return false
	}
}

func bcSleepCtx(ctx context.Context, d time.Duration) error {
	if d <= 0 {
		return nil
	}
	t := time.NewTimer(d)
	defer t.Stop()
	if ctx == nil {
		<-t.C
		return nil
	}
	select {
	case <-ctx.Done():
		return ctx.Err()
	case <-t.C:
		return nil
	}
}
