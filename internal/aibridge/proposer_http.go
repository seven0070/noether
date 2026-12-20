package aibridge

import (
	"bytes"
	"context"
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"net/http"
	"os"
	"strings"
	"time"
)

// HTTPProposerConfig configures an optional OpenAI-compatible HTTP proposer.
// It runs strictly outside the Noether verification sandbox.
type HTTPProposerConfig struct {
	Endpoint     string
	APIKey       string
	Model        string
	SystemPrompt string
	MaxSteps     int
	Timeout      time.Duration
	Client       *http.Client
}

// HTTPProposer proposes candidate Noether conjectures via an OpenAI-compatible
// /v1/chat/completions endpoint.
type HTTPProposer struct {
	cfg HTTPProposerConfig
	idx int
}

// NewHTTPProposerFromEnv constructs an HTTPProposer from:
//   - NOETHER_AI_ENDPOINT
//   - NOETHER_AI_API_KEY
//   - NOETHER_AI_MODEL
//
// Returns a clear error if required environment variables are unset.
func NewHTTPProposerFromEnv() (*HTTPProposer, error) {
	endpoint := strings.TrimSpace(os.Getenv("NOETHER_AI_ENDPOINT"))
	apiKey := strings.TrimSpace(os.Getenv("NOETHER_AI_API_KEY"))
	model := strings.TrimSpace(os.Getenv("NOETHER_AI_MODEL"))
	var missing []string
	if endpoint == "" {
		missing = append(missing, "NOETHER_AI_ENDPOINT")
	}
	if apiKey == "" {
		missing = append(missing, "NOETHER_AI_API_KEY")
	}
	if model == "" {
		missing = append(missing, "NOETHER_AI_MODEL")
	}
	if len(missing) > 0 {
		return nil, fmt.Errorf("HTTP proposer requires unset environment variable(s): %s", strings.Join(missing, ", "))
	}
	return NewHTTPProposer(HTTPProposerConfig{
		Endpoint: endpoint,
		APIKey:   apiKey,
		Model:    model,
	})
}

// NewHTTPProposer constructs an HTTPProposer with explicit configuration.
func NewHTTPProposer(cfg HTTPProposerConfig) (*HTTPProposer, error) {
	if strings.TrimSpace(cfg.Endpoint) == "" {
		return nil, errors.New("HTTP proposer endpoint is required")
	}
	if strings.TrimSpace(cfg.APIKey) == "" {
		return nil, errors.New("HTTP proposer API key is required")
	}
	if strings.TrimSpace(cfg.Model) == "" {
		return nil, errors.New("HTTP proposer model is required")
	}
	if cfg.MaxSteps <= 0 {
		cfg.MaxSteps = 4
	}
	if cfg.Timeout <= 0 {
		cfg.Timeout = 30 * time.Second
	}
	if cfg.Client == nil {
		cfg.Client = &http.Client{Timeout: cfg.Timeout}
	}
	if cfg.SystemPrompt == "" {
		cfg.SystemPrompt = "You are a formal mathematics proposer for Noether. Return ONLY a JSON object with keys {\"mode\":\"conjecture\",\"source\":\"<noether code>\",\"strict\":true}."
	}
	return &HTTPProposer{cfg: cfg}, nil
}

type chatMessage struct {
	Role    string `json:"role"`
	Content string `json:"content"`
}

type chatRequest struct {
	Model    string        `json:"model"`
	Messages []chatMessage `json:"messages"`
}

type chatResponse struct {
	Choices []struct {
		Message chatMessage `json:"message"`
	} `json:"choices"`
}

// Next sends prior verification history to the configured OpenAI-compatible
// endpoint and returns the next candidate verification Request.
func (p *HTTPProposer) Next(history []LoopStep) (Request, bool, error) {
	if p == nil || p.idx >= p.cfg.MaxSteps {
		return Request{}, false, nil
	}
	p.idx++

	msgs := []chatMessage{
		{Role: "system", Content: p.cfg.SystemPrompt},
	}
	if len(history) == 0 {
		msgs = append(msgs, chatMessage{
			Role:    "user",
			Content: "Propose a verifiable Noether mathematical conjecture.",
		})
	} else {
		last := history[len(history)-1]
		fb, _ := json.Marshal(last.Response)
		msgs = append(msgs, chatMessage{
			Role:    "user",
			Content: fmt.Sprintf("Previous candidate (id=%s):\n%s\n\nVerifier response:\n%s\n\nRevise and propose the next Noether verification request JSON.", last.Request.ID, last.Request.Source, string(fb)),
		})
	}

	body, err := json.Marshal(chatRequest{
		Model:    p.cfg.Model,
		Messages: msgs,
	})
	if err != nil {
		return Request{}, false, err
	}

	url := strings.TrimRight(p.cfg.Endpoint, "/")
	if !strings.HasSuffix(url, "/chat/completions") {
		if strings.HasSuffix(url, "/v1") {
			url += "/chat/completions"
		} else {
			url += "/v1/chat/completions"
		}
	}

	ctx, cancel := context.WithTimeout(context.Background(), p.cfg.Timeout)
	defer cancel()
	httpReq, err := http.NewRequestWithContext(ctx, http.MethodPost, url, bytes.NewReader(body))
	if err != nil {
		return Request{}, false, err
	}
	httpReq.Header.Set("Content-Type", "application/json")
	httpReq.Header.Set("Authorization", "Bearer "+p.cfg.APIKey)

	resp, err := p.cfg.Client.Do(httpReq)
	if err != nil {
		return Request{}, false, fmt.Errorf("HTTP proposer request failed: %w", err)
	}
	defer resp.Body.Close()

	respBytes, err := io.ReadAll(io.LimitReader(resp.Body, MaxRequestBytes+1))
	if err != nil {
		return Request{}, false, fmt.Errorf("HTTP proposer read failed: %w", err)
	}
	if len(respBytes) > MaxRequestBytes {
		return Request{}, false, fmt.Errorf("HTTP proposer response exceeds %d bytes", MaxRequestBytes)
	}
	if resp.StatusCode < 200 || resp.StatusCode >= 300 {
		return Request{}, false, fmt.Errorf("HTTP proposer returned status %d: %s", resp.StatusCode, strings.TrimSpace(string(respBytes)))
	}

	var cr chatResponse
	if err := json.Unmarshal(respBytes, &cr); err != nil {
		return Request{}, false, fmt.Errorf("HTTP proposer invalid chat completion JSON: %w", err)
	}
	if len(cr.Choices) == 0 {
		return Request{}, false, errors.New("HTTP proposer returned no choices")
	}
	content := strings.TrimSpace(cr.Choices[0].Message.Content)
	if req, err := DecodeStrictRequest([]byte(content)); err == nil {
		if req.ID == "" {
			req.ID = fmt.Sprintf("http-step-%d", p.idx)
		}
		if req.Mode == "" {
			req.Mode = "conjecture"
		}
		return req, true, nil
	}

	// Fallback: treat plain text content as raw Noether conjecture source.
	return Request{
		ID:     fmt.Sprintf("http-step-%d", p.idx),
		Mode:   "conjecture",
		Source: content,
		Strict: true,
	}, true, nil
}
