package vade

import (
	"context"
	"encoding/json"
	"fmt"
	"io"
	"net/http"
	"net/http/httptest"
	"os"
	"path/filepath"
	"regexp"
	"strconv"
	"sync"
	"testing"
)

var (
	otHex32Re = regexp.MustCompile(`^[0-9a-f]{32}$`)
	otHex16Re = regexp.MustCompile(`^[0-9a-f]{16}$`)
)

func TestTelemetryOTELW3CIDsAndParentChildLinkage(t *testing.T) {
	t1 := NewAgentTelemetryTracer("noether", "39.0.0", 42)
	t2 := NewAgentTelemetryTracer("noether", "39.0.0", 42)

	if !otHex32Re.MatchString(t1.TraceID()) {
		t.Fatalf("expected 32 lowercase hex TraceID, got %q", t1.TraceID())
	}
	if t1.TraceID() != t2.TraceID() {
		t.Fatalf("expected deterministic TraceID for same seed, got %q vs %q", t1.TraceID(), t2.TraceID())
	}

	root := t1.StartSpan("", "radar.campaign", map[string]any{
		"seed":    42,
		"strict":  true,
		"zero":    0,
		"falsish": false,
		"ratio":   0.75,
		"stage":   "root",
	})
	if !otHex16Re.MatchString(root.SpanID) {
		t.Fatalf("expected 16 lowercase hex SpanID, got %q", root.SpanID)
	}

	child := t1.StartSpan(root.SpanID, "gate.eval.A", map[string]any{"candidate": "NoetherLib.RadarHelperA"})
	childDone := child.End(true, "proved", map[string]any{"axioms_clean": true})
	rootDone := root.End(false, "synthetic error check", nil)

	// Calling End again must be a no-op.
	rootAgain := root.End(true, "should-not-overwrite", nil)
	if rootAgain.Status.Code != OTLPSpanStatusError {
		t.Fatalf("expected idempotent End() to preserve ERROR status, got %d", rootAgain.Status.Code)
	}
	if t1.SpanCount() != 2 {
		t.Fatalf("expected 2 recorded spans, got %d", t1.SpanCount())
	}

	if childDone.TraceID != t1.TraceID() || rootDone.TraceID != t1.TraceID() {
		t.Fatalf("span TraceID mismatch: root=%q child=%q tracer=%q", rootDone.TraceID, childDone.TraceID, t1.TraceID())
	}
	if rootDone.ParentSpanID != "" {
		t.Fatalf("expected empty ParentSpanID on root span, got %q", rootDone.ParentSpanID)
	}
	if childDone.ParentSpanID != rootDone.SpanID {
		t.Fatalf("expected child ParentSpanID=%q, got %q", rootDone.SpanID, childDone.ParentSpanID)
	}
	if childDone.Status.Code != OTLPSpanStatusOK || childDone.Kind != OTLPSpanKindInternal {
		t.Fatalf("unexpected child span status/kind: status=%+v kind=%d", childDone.Status, childDone.Kind)
	}
	if rootDone.Status.Code != OTLPSpanStatusError {
		t.Fatalf("expected root span status ERROR (2), got %d", rootDone.Status.Code)
	}

	startNs, err := strconv.ParseInt(childDone.StartTimeUnixNano, 10, 64)
	if err != nil {
		t.Fatalf("invalid StartTimeUnixNano %q: %v", childDone.StartTimeUnixNano, err)
	}
	endNs, err := strconv.ParseInt(childDone.EndTimeUnixNano, 10, 64)
	if err != nil {
		t.Fatalf("invalid EndTimeUnixNano %q: %v", childDone.EndTimeUnixNano, err)
	}
	if endNs < startNs {
		t.Fatalf("expected EndTimeUnixNano >= StartTimeUnixNano, got %d < %d", endNs, startNs)
	}

	// Deterministic span ID check on second tracer with same seed.
	root2 := t2.StartSpan("", "radar.campaign", nil)
	if root2.SpanID != root.SpanID {
		t.Fatalf("expected deterministic SpanID for same seed, got %q vs %q", root2.SpanID, root.SpanID)
	}

	// Crypto-random mode when seed == 0.
	r1 := NewAgentTelemetryTracer("", "", 0)
	r2 := NewAgentTelemetryTracer("", "", 0)
	if !otHex32Re.MatchString(r1.TraceID()) || !otHex32Re.MatchString(r2.TraceID()) {
		t.Fatalf("expected valid random 32-hex TraceIDs, got %q and %q", r1.TraceID(), r2.TraceID())
	}
	if r1.TraceID() == r2.TraceID() {
		t.Fatalf("expected distinct crypto-random TraceIDs, both were %q", r1.TraceID())
	}
	rSpan := r1.StartSpan("", "random.span", nil)
	if !otHex16Re.MatchString(rSpan.SpanID) {
		t.Fatalf("expected valid random 16-hex SpanID, got %q", rSpan.SpanID)
	}
}

func TestTelemetryOTELConcurrentSpansAndMetrics(t *testing.T) {
	tracer := NewAgentTelemetryTracer("noether", "39.0.0", 7)
	const workers = 12
	const perWorker = 10

	var wg sync.WaitGroup
	wg.Add(workers)
	for w := 0; w < workers; w++ {
		workerID := w
		go func() {
			defer wg.Done()
			for i := 0; i < perWorker; i++ {
				sp := tracer.StartSpan("", fmt.Sprintf("worker.%d.iter.%d", workerID, i), map[string]any{
					"worker": workerID,
					"iter":   i,
				})
				tracer.RecordCounter("verified_wins", 1, map[string]any{"worker": workerID})
				tracer.RecordGauge("unknown_rate", "ratio", 0.25, nil)
				tracer.RecordHistogramMs("gate_duration_ms", 12.5, nil)
				sp.End(true, "ok", nil)
				_ = tracer.EvaluateAlerts()
				_ = tracer.BuildTracesEnvelope()
				_ = tracer.BuildMetricsEnvelope()
			}
		}()
	}
	wg.Wait()

	expectedSpans := workers * perWorker
	if tracer.SpanCount() != expectedSpans {
		t.Fatalf("expected %d spans, got %d", expectedSpans, tracer.SpanCount())
	}

	env := tracer.BuildTracesEnvelope()
	spans := env.ResourceSpans[0].ScopeSpans[0].Spans
	seen := make(map[string]struct{}, len(spans))
	for _, s := range spans {
		if !otHex16Re.MatchString(s.SpanID) {
			t.Fatalf("invalid SpanID %q", s.SpanID)
		}
		if _, dup := seen[s.SpanID]; dup {
			t.Fatalf("duplicate SpanID %q", s.SpanID)
		}
		seen[s.SpanID] = struct{}{}
	}

	metricsEnv := tracer.BuildMetricsEnvelope()
	expectedMetrics := workers * perWorker * 3
	if len(metricsEnv.Metrics) != expectedMetrics {
		t.Fatalf("expected %d metric points, got %d", expectedMetrics, len(metricsEnv.Metrics))
	}
}

func TestTelemetryOTELResourceSpansJSONSchema(t *testing.T) {
	tracer := NewAgentTelemetryTracer("noether", "39.0.0", 99)
	sp := tracer.StartSpan("", "library.promote.A", map[string]any{
		"module":    "NoetherLib.RadarHelperA",
		"promoted":  true,
		"attempt":   1,
		"zero_flag": false,
	})
	sp.End(true, "promoted", nil)
	tracer.RecordCounter("verified_wins", 1, map[string]any{"domain": "number_theory"})

	rawTraces, err := json.Marshal(tracer.BuildTracesEnvelope())
	if err != nil {
		t.Fatalf("marshal traces envelope: %v", err)
	}

	var doc map[string]any
	if err := json.Unmarshal(rawTraces, &doc); err != nil {
		t.Fatalf("unmarshal traces envelope: %v", err)
	}
	rsList, ok := doc["resourceSpans"].([]any)
	if !ok || len(rsList) != 1 {
		t.Fatalf("expected resourceSpans array of length 1, got %#v", doc["resourceSpans"])
	}
	rs := rsList[0].(map[string]any)
	res := rs["resource"].(map[string]any)
	if _, ok := res["attributes"].([]any); !ok {
		t.Fatalf("expected resource.attributes array, got %#v", res["attributes"])
	}
	ssList, ok := rs["scopeSpans"].([]any)
	if !ok || len(ssList) != 1 {
		t.Fatalf("expected scopeSpans array of length 1, got %#v", rs["scopeSpans"])
	}
	ss := ssList[0].(map[string]any)
	scope := ss["scope"].(map[string]any)
	if scope["name"] != "noether.vade" || scope["version"] != "39.0.0" {
		t.Fatalf("unexpected scope: %#v", scope)
	}
	spans, ok := ss["spans"].([]any)
	if !ok || len(spans) != 1 {
		t.Fatalf("expected 1 span in scopeSpans, got %#v", ss["spans"])
	}
	spanMap := spans[0].(map[string]any)
	for _, field := range []string{"traceId", "spanId", "name", "kind", "startTimeUnixNano", "endTimeUnixNano", "status"} {
		if _, exists := spanMap[field]; !exists {
			t.Fatalf("missing required OTLP span field %q in %#v", field, spanMap)
		}
	}

	rawMetrics, err := json.Marshal(tracer.BuildMetricsEnvelope())
	if err != nil {
		t.Fatalf("marshal metrics envelope: %v", err)
	}
	var mdoc map[string]any
	if err := json.Unmarshal(rawMetrics, &mdoc); err != nil {
		t.Fatalf("unmarshal metrics envelope: %v", err)
	}
	if mdoc["service"] != "noether" || mdoc["version"] != "39.0.0" || mdoc["traceId"] != tracer.TraceID() {
		t.Fatalf("unexpected metrics envelope header: %#v", mdoc)
	}
}

func TestTelemetryOTELEvaluateAlerts(t *testing.T) {
	clean := NewAgentTelemetryTracer("noether", "39.0.0", 11)
	clean.RecordGauge("unknown_rate", "ratio", 0.5, nil)
	if alerts := clean.EvaluateAlerts(); len(alerts) != 0 {
		t.Fatalf("expected 0 alerts on clean tracer, got %+v", alerts)
	}

	bad := NewAgentTelemetryTracer("noether", "39.0.0", 12)
	bad.RecordCounter("false_promotions", 1, nil)
	bad.RecordCounter("library_tamper_detected", 2, nil)
	bad.RecordGauge("unknown_rate", "ratio", 0.75, nil)
	bad.RecordCounter("gate_rejections", 3, nil)

	alerts := bad.EvaluateAlerts()
	if len(alerts) != 4 {
		t.Fatalf("expected 4 alerts, got %d: %+v", len(alerts), alerts)
	}

	byMetric := make(map[string]TelemetryAlert, len(alerts))
	for _, a := range alerts {
		byMetric[a.Metric] = a
	}

	if a, ok := byMetric["false_promotions"]; !ok || a.Severity != "CRITICAL" || a.Value != 1 {
		t.Fatalf("expected CRITICAL alert for false_promotions=1, got %+v", a)
	}
	if a, ok := byMetric["library_tamper_detected"]; !ok || a.Severity != "CRITICAL" || a.Value != 2 {
		t.Fatalf("expected CRITICAL alert for library_tamper_detected=2, got %+v", a)
	}
	if a, ok := byMetric["unknown_rate"]; !ok || a.Severity != "WARN" || a.Value != 0.75 {
		t.Fatalf("expected WARN alert for unknown_rate=0.75, got %+v", a)
	}
	if a, ok := byMetric["gate_rejections"]; !ok || a.Severity != "WARN" || a.Value != 3 {
		t.Fatalf("expected WARN alert for gate_rejections=3, got %+v", a)
	}
}

func TestTelemetryOTELWriteOTLPFiles(t *testing.T) {
	tracer := NewAgentTelemetryTracer("noether", "39.0.0", 21)
	sp := tracer.StartSpan("", "radar.digest", map[string]any{"modules": 2})
	sp.End(true, "digest generated", nil)
	tracer.RecordGauge("active_library_modules", "1", 2, nil)

	if _, _, err := tracer.WriteOTLPFiles(""); err == nil {
		t.Fatalf("expected error for empty outDir")
	}

	outDir := filepath.Join(t.TempDir(), "otlp-out")
	tracesPath, metricsPath, err := tracer.WriteOTLPFiles(outDir)
	if err != nil {
		t.Fatalf("WriteOTLPFiles failed: %v", err)
	}
	if filepath.Base(tracesPath) != "traces.otlp.json" {
		t.Fatalf("unexpected traces filename: %q", tracesPath)
	}
	if filepath.Base(metricsPath) != "metrics.otlp.json" {
		t.Fatalf("unexpected metrics filename: %q", metricsPath)
	}

	tracesBytes, err := os.ReadFile(tracesPath)
	if err != nil {
		t.Fatalf("read traces file: %v", err)
	}
	var tracesEnv OTLPResourceSpansEnvelope
	if err := json.Unmarshal(tracesBytes, &tracesEnv); err != nil {
		t.Fatalf("unmarshal traces file: %v", err)
	}
	if len(tracesEnv.ResourceSpans) != 1 || len(tracesEnv.ResourceSpans[0].ScopeSpans[0].Spans) != 1 {
		t.Fatalf("unexpected traces file contents: %+v", tracesEnv)
	}

	metricsBytes, err := os.ReadFile(metricsPath)
	if err != nil {
		t.Fatalf("read metrics file: %v", err)
	}
	var metricsEnv OTLPMetricsEnvelope
	if err := json.Unmarshal(metricsBytes, &metricsEnv); err != nil {
		t.Fatalf("unmarshal metrics file: %v", err)
	}
	if metricsEnv.TraceID != tracer.TraceID() || len(metricsEnv.Metrics) != 1 {
		t.Fatalf("unexpected metrics file contents: %+v", metricsEnv)
	}
}

func TestTelemetryOTELPostOTLPTraces(t *testing.T) {
	tracer := NewAgentTelemetryTracer("noether", "39.0.0", 33)
	sp := tracer.StartSpan("", "gate.adversarial_guard", map[string]any{"trap": "sorry"})
	sp.End(true, "blocked", nil)

	var (
		gotMethod      string
		gotContentType string
		gotAuth        string
		gotBody        []byte
	)
	srv := httptest.NewServer(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		gotMethod = r.Method
		gotContentType = r.Header.Get("Content-Type")
		gotAuth = r.Header.Get("Authorization")
		gotBody, _ = io.ReadAll(r.Body)
		w.WriteHeader(http.StatusOK)
	}))
	defer srv.Close()

	if err := tracer.PostOTLPTraces(context.Background(), srv.URL, "test-secret-token"); err != nil {
		t.Fatalf("PostOTLPTraces failed: %v", err)
	}
	if gotMethod != http.MethodPost {
		t.Fatalf("expected POST, got %q", gotMethod)
	}
	if gotContentType != "application/json" {
		t.Fatalf("expected Content-Type application/json, got %q", gotContentType)
	}
	if gotAuth != "Bearer test-secret-token" {
		t.Fatalf("expected Authorization Bearer header, got %q", gotAuth)
	}

	var decoded OTLPResourceSpansEnvelope
	if err := json.Unmarshal(gotBody, &decoded); err != nil {
		t.Fatalf("collector received invalid JSON: %v", err)
	}
	if len(decoded.ResourceSpans) != 1 || len(decoded.ResourceSpans[0].ScopeSpans[0].Spans) != 1 {
		t.Fatalf("unexpected decoded collector payload: %+v", decoded)
	}
	if decoded.ResourceSpans[0].ScopeSpans[0].Spans[0].Name != "gate.adversarial_guard" {
		t.Fatalf("unexpected span name in payload: %q", decoded.ResourceSpans[0].ScopeSpans[0].Spans[0].Name)
	}

	// Non-2xx status must return an error.
	errSrv := httptest.NewServer(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		w.WriteHeader(http.StatusBadGateway)
	}))
	defer errSrv.Close()
	if err := tracer.PostOTLPTraces(context.Background(), errSrv.URL, ""); err == nil {
		t.Fatalf("expected error on HTTP 502 from collector")
	}

	// Empty endpoint must return an error.
	if err := tracer.PostOTLPTraces(context.Background(), "", ""); err == nil {
		t.Fatalf("expected error on empty endpoint")
	}
}
