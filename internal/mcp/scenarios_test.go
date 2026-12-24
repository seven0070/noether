package mcp

import (
	"bytes"
	"context"
	"encoding/json"
	"fmt"
	"net/http"
	"net/http/httptest"
	"os"
	"path/filepath"
	"strings"
	"testing"
	"time"
)

func TestOppiProgressBarStripAndHeadTailTruncation(t *testing.T) {
	ws := t.TempDir()

	// Build a long output containing:
	//  - \r progress-bar spam that must be stripped to final frame,
	//  - an early head error (first 1/3),
	//  - filler lines in the middle,
	//  - a final tail error (last 2/3).
	var sb strings.Builder
	sb.WriteString("progress 1%\rprogress 50%\rprogress 100% done\n")
	sb.WriteString("HEAD_ERROR: line 2 root cause\n")
	for i := 1; i <= 400; i++ {
		fmt.Fprintf(&sb, "filler line %04d: solver searching branch %d\n", i, i)
	}
	sb.WriteString("TAIL_ERROR: final failure line\n")

	out := FormatToolOutput(sb.String(), ws, 7, 1200)

	if strings.Contains(out, "progress 1%") || strings.Contains(out, "progress 50%") || strings.ContainsRune(out, '\r') {
		t.Fatalf("expected \\r progress frames to be stripped, got:\n%s", out[:min(len(out), 300)])
	}
	if !strings.Contains(out, "progress 100% done") {
		t.Fatalf("expected final progress frame preserved, got:\n%s", out[:min(len(out), 300)])
	}
	if !strings.Contains(out, "HEAD_ERROR: line 2 root cause") {
		t.Fatalf("expected 1/3 head error preserved, got:\n%s", out)
	}
	if !strings.Contains(out, "TAIL_ERROR: final failure line") {
		t.Fatalf("expected 2/3 tail error preserved, got:\n%s", out)
	}
	if !strings.Contains(out, "grep -n") || !strings.Contains(out, "sed -n") {
		t.Fatalf("expected grep/sed inspection hints in truncation marker, got:\n%s", out)
	}

	// Verify full untruncated output was spilled to <workspace>/.mcp-output/out_7.txt.
	spillPath := filepath.Join(ws, ".mcp-output", "out_7.txt")
	spilled, err := os.ReadFile(spillPath)
	if err != nil {
		t.Fatalf("expected spill file %s to exist: %v", spillPath, err)
	}
	if !strings.Contains(string(spilled), "filler line 0200:") {
		t.Fatalf("spill file missing middle filler lines")
	}
	if strings.ContainsRune(string(spilled), '\r') {
		t.Fatalf("spill file should already have \\r progress frames stripped")
	}
}

func TestOppiAliasNormalizationAndMissingArgSchema(t *testing.T) {
	ws := t.TempDir()
	srv, err := NewServer(Config{WorkspaceDir: ws})
	if err != nil {
		t.Fatal(err)
	}
	h := srv.Handler()

	// 1. noether_check_program with LLM aliases: code -> source, path -> name.
	progResp := postRPC(t, h, 1, "tools/call", map[string]any{
		"name": "noether_check_program",
		"arguments": map[string]any{
			"code": "fn sq(x: Int) -> Int { x * x }\nsq(9)\n",
			"path": "alias_test.noe",
		},
	})
	progText := extractToolText(t, progResp)
	if !strings.Contains(progText, `"value": "81"`) {
		t.Fatalf("expected alias code/path to return 81, got:\n%s", progText)
	}

	// 2. noether_algebra_check with LLM aliases: left -> lhs, right -> rhs, id -> name.
	algResp := postRPC(t, h, 2, "tools/call", map[string]any{
		"name": "noether_algebra_check",
		"arguments": map[string]any{
			"id":    "alias_diff_sq",
			"kind":  "poly_eq",
			"left":  "(x + y)*(x - y)",
			"right": "x^2 - y^2",
		},
	})
	algText := extractToolText(t, algResp)
	if !strings.Contains(algText, `"epistemic_status": "PROVED"`) {
		t.Fatalf("expected alias left/right/id to prove identity, got:\n%s", algText)
	}

	// 3. noether_flashback with LLM alias: cmd -> action.
	fbResp := postRPC(t, h, 3, "tools/call", map[string]any{
		"name":      "noether_flashback",
		"arguments": map[string]any{"cmd": "save", "label": "alias_fb"},
	})
	fbText := extractToolText(t, fbResp)
	if !strings.Contains(fbText, `"label": "alias_fb"`) {
		t.Fatalf("expected alias cmd=save to succeed, got:\n%s", fbText)
	}

	// 4. Missing required arg returns full parameter schema for self-correction.
	missResp := postRPC(t, h, 4, "tools/call", map[string]any{
		"name":      "noether_algebra_check",
		"arguments": map[string]any{"kind": "poly_eq"},
	})
	missMap := missResp.Result.(map[string]any)
	if missMap["isError"] != true {
		t.Fatalf("expected isError=true for missing lhs/rhs, got %+v", missMap)
	}
	missText := extractToolText(t, missResp)
	for _, param := range []string{"lhs", "rhs", "poly", "lower_bound", "sos_terms"} {
		if !strings.Contains(missText, param) {
			t.Fatalf("missing-arg error should list parameter %q, got:\n%s", param, missText)
		}
	}
}

func TestOppiToolSchemaTokenBudget(t *testing.T) {
	ws := t.TempDir()
	srv, err := NewServer(Config{WorkspaceDir: ws})
	if err != nil {
		t.Fatal(err)
	}
	h := srv.Handler()

	initResp := postRPC(t, h, 1, "initialize", map[string]any{})
	toolsResp := postRPC(t, h, 2, "tools/list", nil)

	initBytes, _ := json.Marshal(initResp.Result)
	toolsBytes, _ := json.Marshal(toolsResp.Result)
	totalBytes := len(initBytes) + len(toolsBytes)

	if totalBytes >= 6500 {
		t.Fatalf("tool schema + initialize JSON too bloated: %d bytes (limit 6500)\ninit=%s\ntools=%s",
			totalBytes, string(initBytes), string(toolsBytes))
	}

	// Ensure initialize instructions name the exact 6 tools.
	initStr := string(initBytes)
	for _, name := range []string{
		"noether_truth_sink",
		"noether_check_program",
		"noether_algebra_check",
		"noether_vade_probe",
		"noether_ledger_audit",
		"noether_flashback",
	} {
		if !strings.Contains(initStr, name) {
			t.Fatalf("initialize instructions missing tool %q: %s", name, initStr)
		}
	}
	t.Logf("MCP schema budget: init=%d bytes + tools=%d bytes = %d bytes total", len(initBytes), len(toolsBytes), totalBytes)
}

func TestOppiTimeoutRecoveryHint(t *testing.T) {
	ws := t.TempDir()
	srv, err := NewServer(Config{
		WorkspaceDir:       ws,
		DefaultToolTimeout: 10 * time.Millisecond,
	})
	if err != nil {
		t.Fatal(err)
	}

	// Exercise pre-expired caller deadline via callTool directly.
	expiredCtx, cancel := context.WithDeadline(context.Background(), time.Now().Add(-1*time.Second))
	defer cancel()
	res, rpcErr := srv.callTool(expiredCtx, "noether_vade_probe", map[string]any{
		"name":   "slow_probe",
		"a":      1,
		"b":      1,
		"colors": 3,
		"shifts": []int{0},
	})
	if rpcErr != nil {
		t.Fatalf("unexpected RPC error: %+v", rpcErr)
	}
	resMap := res.(map[string]any)
	if resMap["isError"] != true {
		t.Fatalf("expected isError=true on timeout, got %+v", resMap)
	}
	txt := resMap["content"].([]map[string]any)[0]["text"].(string)
	if !strings.Contains(txt, "TIMEOUT") || !strings.Contains(txt, "timeout_sec") || !strings.Contains(txt, "max_n") {
		t.Fatalf("expected actionable timeout recovery hint, got:\n%s", txt)
	}

	// Also verify HTTP path with a valid long-enough timeout succeeds cleanly.
	payload, _ := json.Marshal(map[string]any{
		"jsonrpc": "2.0",
		"id":      99,
		"method":  "tools/call",
		"params": map[string]any{
			"name":      "noether_truth_sink",
			"arguments": map[string]any{"max_counterexamples": 5},
		},
	})
	rec := httptest.NewRecorder()
	srv.Handler().ServeHTTP(rec, httptest.NewRequest(http.MethodPost, "/mcp", bytes.NewReader(payload)))
	if rec.Code != http.StatusOK {
		t.Fatalf("expected HTTP 200, got %d", rec.Code)
	}
}

func extractToolText(t *testing.T, resp rpcResponse) string {
	t.Helper()
	return resp.Result.(map[string]any)["content"].([]any)[0].(map[string]any)["text"].(string)
}
