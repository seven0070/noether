package mcp

import (
	"bytes"
	"encoding/json"
	"net/http"
	"net/http/httptest"
	"strings"
	"testing"

	"noether/internal/narrate"
)

func postRPC(t *testing.T, h http.Handler, id int, method string, params any) rpcResponse {
	t.Helper()
	payload := map[string]any{
		"jsonrpc": "2.0",
		"id":      id,
		"method":  method,
	}
	if params != nil {
		payload["params"] = params
	}
	b, _ := json.Marshal(payload)
	req := httptest.NewRequest(http.MethodPost, "/mcp", bytes.NewReader(b))
	req.Header.Set("Content-Type", "application/json")
	rec := httptest.NewRecorder()
	h.ServeHTTP(rec, req)
	if rec.Code != http.StatusOK {
		t.Fatalf("POST /mcp (%s) HTTP %d: %s", method, rec.Code, rec.Body.String())
	}
	var resp rpcResponse
	if err := json.Unmarshal(rec.Body.Bytes(), &resp); err != nil {
		t.Fatalf("decode rpcResponse: %v (%s)", err, rec.Body.String())
	}
	if resp.Error != nil {
		t.Fatalf("unexpected RPC error on %s: %+v", method, resp.Error)
	}
	return resp
}

func TestMCPEndToEndBlackWidowWeb(t *testing.T) {
	ws := t.TempDir()
	srv, err := NewServer(Config{
		WorkspaceDir: ws,
		Persona:      narrate.PersonaReferee,
	})
	if err != nil {
		t.Fatal(err)
	}
	h := srv.Handler()

	// 1. Cockpit HTML renders cleanly.
	recUI := httptest.NewRecorder()
	h.ServeHTTP(recUI, httptest.NewRequest(http.MethodGet, "/", nil))
	if recUI.Code != http.StatusOK || !strings.Contains(recUI.Body.String(), "Speaking Code") {
		t.Fatalf("cockpit UI failed: code=%d", recUI.Code)
	}

	// 2. MCP initialize & tools/list.
	initResp := postRPC(t, h, 1, "initialize", map[string]any{})
	initMap := initResp.Result.(map[string]any)
	if initMap["protocolVersion"] != protocolVersion {
		t.Fatalf("unexpected protocolVersion: %+v", initMap)
	}
	toolsResp := postRPC(t, h, 2, "tools/list", nil)
	tools := toolsResp.Result.(map[string]any)["tools"].([]any)
	if len(tools) < 6 {
		t.Fatalf("expected >= 6 MCP tools, got %d", len(tools))
	}

	// 3. Execute a real .noe program through noether_check_program.
	progResp := postRPC(t, h, 3, "tools/call", map[string]any{
		"name": "noether_check_program",
		"arguments": map[string]any{
			"name":   "hello_math.noe",
			"source": "fn mul(a: Int, b: Int) -> Int { a * b }\nmul(6, 7)\n",
		},
	})
	progText := progResp.Result.(map[string]any)["content"].([]any)[0].(map[string]any)["text"].(string)
	if !strings.Contains(progText, `"value": "42"`) {
		t.Fatalf("expected value 42 from .noe program, got:\n%s", progText)
	}

	// 4. Algebra prove + refute + hallucination rejection through frozen internal/kernel.
	algOk := postRPC(t, h, 4, "tools/call", map[string]any{
		"name": "noether_algebra_check",
		"arguments": map[string]any{
			"name": "diff_squares",
			"kind": "poly_eq",
			"lhs":  "(a + b)*(a - b)",
			"rhs":  "a^2 - b^2",
		},
	})
	algOkText := algOk.Result.(map[string]any)["content"].([]any)[0].(map[string]any)["text"].(string)
	if !strings.Contains(algOkText, `"epistemic_status": "PROVED"`) {
		t.Fatalf("expected PROVED algebra identity, got:\n%s", algOkText)
	}

	// Save Flashback #1 (after 1 proved algebra entry).
	fbSave := postRPC(t, h, 5, "tools/call", map[string]any{
		"name":      "noether_flashback",
		"arguments": map[string]any{"action": "save", "label": "after_diff_squares"},
	})
	fbText := fbSave.Result.(map[string]any)["content"].([]any)[0].(map[string]any)["text"].(string)
	var fbParsed struct {
		Flashback struct {
			ID string `json:"id"`
		} `json:"flashback"`
	}
	if err := json.Unmarshal([]byte(fbText), &fbParsed); err != nil || fbParsed.Flashback.ID == "" {
		t.Fatalf("failed parsing flashback id: %v (%s)", err, fbText)
	}

	// Refute a false identity -> populates FailureMemory + ledger entry #2.
	algBad := postRPC(t, h, 6, "tools/call", map[string]any{
		"name": "noether_algebra_check",
		"arguments": map[string]any{
			"name": "bad_square",
			"kind": "poly_eq",
			"lhs":  "(x + y)^2",
			"rhs":  "x^2 + y^2",
		},
	})
	algBadText := algBad.Result.(map[string]any)["content"].([]any)[0].(map[string]any)["text"].(string)
	if !strings.Contains(algBadText, `"epistemic_status": "REFUTED"`) {
		t.Fatalf("expected REFUTED false identity, got:\n%s", algBadText)
	}

	// 5. Run a fast 2-color SAT portfolio probe via noether_vade_probe.
	probeResp := postRPC(t, h, 7, "tools/call", map[string]any{
		"name": "noether_vade_probe",
		"arguments": map[string]any{
			"name":     "r2_schur_probe",
			"a":        1,
			"b":        1,
			"colors":   2,
			"distinct": false,
			"shifts":   []int{0, 1},
			"max_n":    20,
		},
	})
	probeText := probeResp.Result.(map[string]any)["content"].([]any)[0].(map[string]any)["text"].(string)
	if !strings.Contains(probeText, `"0": 5`) || !strings.Contains(probeText, `"1": 9`) {
		t.Fatalf("expected Schur 2-color exact 5 and 9, got:\n%s", probeText)
	}

	// 6. Pinned Truth Sink resource MUST contain both proved theorems & refuted counterexample!
	sinkRes := postRPC(t, h, 8, "resources/read", map[string]any{"uri": "noether://truth-sink"})
	sinkText := sinkRes.Result.(map[string]any)["contents"].([]any)[0].(map[string]any)["text"].(string)
	if !strings.Contains(sinkText, "NOETHER PINNED TRUTH & FAILURE SINK") ||
		!strings.Contains(sinkText, "diff_squares") ||
		!strings.Contains(sinkText, "bad_square") ||
		!strings.Contains(sinkText, "r2_schur_probe") {
		t.Fatalf("truth sink missing expected facts:\n%s", sinkText)
	}

	// 7. Full SHA-256 ledger audit MUST pass with DRAT + kernel certs verified!
	auditResp := postRPC(t, h, 9, "tools/call", map[string]any{
		"name":      "noether_ledger_audit",
		"arguments": map[string]any{"check_drat": true},
	})
	auditText := auditResp.Result.(map[string]any)["content"].([]any)[0].(map[string]any)["text"].(string)
	if !strings.Contains(auditText, `"valid": true`) || !strings.Contains(auditText, `"certs_checked": 2`) || !strings.Contains(auditText, `"drat_checked": 2`) {
		t.Fatalf("expected valid ledger audit with 2 certs and 2 DRATs, got:\n%s", auditText)
	}

	// 8. Restore Flashback #1 -> ledger rolls back cleanly to 1 entry!
	_ = postRPC(t, h, 10, "tools/call", map[string]any{
		"name":      "noether_flashback",
		"arguments": map[string]any{"action": "restore", "id": fbParsed.Flashback.ID},
	})
	sinkAfter := postRPC(t, h, 11, "tools/call", map[string]any{
		"name":      "noether_truth_sink",
		"arguments": map[string]any{},
	})
	sinkAfterText := sinkAfter.Result.(map[string]any)["content"].([]any)[0].(map[string]any)["text"].(string)
	if !strings.Contains(sinkAfterText, `"ledger_entries": 1`) {
		t.Fatalf("expected flashback restore to rewind ledger to 1 entry, got:\n%s", sinkAfterText)
	}

	// 9. Hub collected one-way narration events for every step.
	if len(srv.Hub().History()) < 5 {
		t.Fatalf("expected >= 5 narration events, got %d", len(srv.Hub().History()))
	}
}
