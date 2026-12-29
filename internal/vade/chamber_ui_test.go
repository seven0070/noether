package vade

import (
	"bytes"
	"encoding/json"
	"io"
	"net/http"
	"net/http/httptest"
	"strings"
	"testing"
)

func TestChamberUIServerZeroCDNAndAllEndpoints(t *testing.T) {
	home := t.TempDir()
	srv, err := NewChamberUIServer(home)
	if err != nil {
		t.Fatalf("NewChamberUIServer: %v", err)
	}
	srv.SetLemmas([]ChamberLemmaNode{
		{Name: "A", Statement: "n+0=n", Status: "VERIFIED_BY_GATE", DependsOn: []string{"B"}},
		{Name: "B", Statement: "(n+0)+0=n", Status: "VERIFIED_BY_GATE", DependsOn: []string{"A"}}, // intentional cycle
	})
	_ = srv.QuarantineStore().Put(ExternalItem{
		ID:         "q1",
		Kind:       "arxiv",
		Title:      "Sample Paper",
		Body:       "Lemma",
		SourceHost: "export.arxiv.org",
	})

	ts := httptest.NewServer(srv.Handler())
	defer ts.Close()

	// GET / MUST be zero-CDN (no external http:// or https:// references).
	resp, err := http.Get(ts.URL + "/")
	if err != nil {
		t.Fatalf("GET /: %v", err)
	}
	htmlBytes, _ := io.ReadAll(resp.Body)
	resp.Body.Close()
	html := string(htmlBytes)
	if resp.StatusCode != 200 || !strings.Contains(html, "OPEN_UNSOLVED") || !strings.Contains(html, "proof-graph") {
		t.Fatalf("unexpected UI response status=%d", resp.StatusCode)
	}
	if strings.Contains(html, "http://") || strings.Contains(html, "https://") {
		t.Fatal("UI HTML must contain zero external CDN/HTTP URLs")
	}

	// POST /v1/traces (OTLP/JSON)
	otlp := `{"resourceSpans":[{"resource":{"attributes":[{"key":"service.name","value":{"stringValue":"noether-test"}}]},"scopeSpans":[{"spans":[{"traceId":"t1","spanId":"s1","name":"prove","startTimeUnixNano":"100","endTimeUnixNano":"200","status":{"code":2}}]}]}]}`
	resp, err = http.Post(ts.URL+"/v1/traces", "application/json", strings.NewReader(otlp))
	if err != nil || resp.StatusCode != 200 {
		t.Fatalf("POST /v1/traces failed: status=%v err=%v", resp, err)
	}
	resp.Body.Close()

	// POST /v1/traces/protobuf (raw wire span)
	pbSpan, err := EncodeOTLPWireSpan(OTLPWireSpan{
		TraceID: "0102030405060708090a0b0c0d0e0f10",
		SpanID:  "0102030405060708",
		Name:    "pb_span",
		StartNS: 10,
		EndNS:   20,
	})
	if err != nil {
		t.Fatalf("EncodeOTLPWireSpan: %v", err)
	}
	resp, err = http.Post(ts.URL+"/v1/traces/protobuf", "application/x-protobuf", bytes.NewReader(pbSpan))
	if err != nil || resp.StatusCode != 200 {
		t.Fatalf("POST /v1/traces/protobuf failed: err=%v", err)
	}
	resp.Body.Close()

	// GET /api/metrics/summary
	resp, err = http.Get(ts.URL + "/api/metrics/summary")
	if err != nil {
		t.Fatalf("GET /api/metrics/summary: %v", err)
	}
	var sum map[string]any
	_ = json.NewDecoder(resp.Body).Decode(&sum)
	resp.Body.Close()
	if sum["total_spans"].(float64) != 2 || sum["error_spans"].(float64) != 1 {
		t.Fatalf("unexpected metrics summary: %+v", sum)
	}

	// GET /api/graph (cycle-safe!)
	resp, err = http.Get(ts.URL + "/api/graph")
	if err != nil {
		t.Fatalf("GET /api/graph: %v", err)
	}
	var graph ChamberGraphResponse
	_ = json.NewDecoder(resp.Body).Decode(&graph)
	resp.Body.Close()
	if len(graph.Nodes) != 2 || len(graph.Edges) != 2 {
		t.Fatalf("unexpected graph: %+v", graph)
	}

	// GET /api/frontier (12/12 OPEN_UNSOLVED)
	resp, err = http.Get(ts.URL + "/api/frontier")
	if err != nil {
		t.Fatalf("GET /api/frontier: %v", err)
	}
	var fr map[string]any
	_ = json.NewDecoder(resp.Body).Decode(&fr)
	resp.Body.Close()
	if fr["open_conjecture_honesty"] != true || fr["open_conjectures"].(float64) != 12 {
		t.Fatalf("unexpected frontier response: %+v", fr)
	}

	// Gate enqueue + persisted decision
	resp, err = http.Post(ts.URL+"/api/gate", "application/json", strings.NewReader(`{"title":"Promote A?","detail":"check"}`))
	if err != nil || resp.StatusCode != 201 {
		t.Fatalf("POST /api/gate failed: err=%v", err)
	}
	var created ChamberGateItem
	_ = json.NewDecoder(resp.Body).Decode(&created)
	resp.Body.Close()

	resp, err = http.Post(ts.URL+"/api/gate/decision", "application/json", strings.NewReader(`{"id":1,"decision":"APPROVED"}`))
	if err != nil || resp.StatusCode != 200 {
		t.Fatalf("POST /api/gate/decision failed: err=%v", err)
	}
	resp.Body.Close()

	// Reopen server to verify persistence.
	srv2, err := NewChamberUIServer(home)
	if err != nil {
		t.Fatalf("reopen NewChamberUIServer: %v", err)
	}
	if len(srv2.gateItems) != 1 || srv2.gateItems[0].Status != "APPROVED" {
		t.Fatalf("gate decision did not persist: %+v", srv2.gateItems)
	}

	// Quarantine promote refuses without verifier+human, succeeds with both.
	resp, err = http.Post(ts.URL+"/api/quarantine/promote", "application/json", strings.NewReader(`{"id":"q1","verifier_passed":true,"human_approved":false,"reviewer":"bob"}`))
	if err != nil || resp.StatusCode != http.StatusForbidden {
		t.Fatalf("expected 403 without human approval, got %v err=%v", resp, err)
	}
	resp.Body.Close()

	resp, err = http.Post(ts.URL+"/api/quarantine/promote", "application/json", strings.NewReader(`{"id":"q1","verifier_passed":true,"human_approved":true,"reviewer":"bob"}`))
	if err != nil || resp.StatusCode != http.StatusOK {
		t.Fatalf("expected 200 with verifier+human, got %v err=%v", resp, err)
	}
	resp.Body.Close()

	// GET /api/events?once=1 emits hello and closes cleanly.
	resp, err = http.Get(ts.URL + "/api/events?once=1")
	if err != nil {
		t.Fatalf("GET /api/events?once=1: %v", err)
	}
	evBytes, _ := io.ReadAll(resp.Body)
	resp.Body.Close()
	if !strings.Contains(string(evBytes), `"type":"hello"`) {
		t.Fatalf("unexpected SSE event payload: %s", string(evBytes))
	}
}
