package vade

import (
	"bytes"
	"context"
	"crypto/rand"
	"crypto/sha256"
	"encoding/hex"
	"encoding/json"
	"fmt"
	"io"
	"net/http"
	"os"
	"path/filepath"
	"sort"
	"strconv"
	"strings"
	"sync"
	"time"
)

const (
	// OTLPSpanStatusUnset is the OTLP status code for an unset span status.
	OTLPSpanStatusUnset = 0
	// OTLPSpanStatusOK is the OTLP status code for a successful span.
	OTLPSpanStatusOK = 1
	// OTLPSpanStatusError is the OTLP status code for a failed span.
	OTLPSpanStatusError = 2

	// OTLPSpanKindInternal is the OTLP span kind for internal operations.
	OTLPSpanKindInternal = 1

	// OTLPScopeName is the instrumentation scope name for Noether VADE telemetry.
	OTLPScopeName = "noether.vade"
	// OTLPDefaultServiceName is the default service name when none is supplied.
	OTLPDefaultServiceName = "noether"
	// OTLPDefaultVersion is the default telemetry version when none is supplied.
	OTLPDefaultVersion = "39.0.0"
)

// OTLPAnyValue represents an OTLP/JSON attribute value union.
type OTLPAnyValue struct {
	StringValue *string  `json:"stringValue,omitempty"`
	IntValue    *int64   `json:"intValue,omitempty"`
	DoubleValue *float64 `json:"doubleValue,omitempty"`
	BoolValue   *bool    `json:"boolValue,omitempty"`
}

// OTLPKeyValue represents a key-value attribute in OTLP/JSON format.
type OTLPKeyValue struct {
	Key   string       `json:"key"`
	Value OTLPAnyValue `json:"value"`
}

// OTLPSpanStatus represents the OTLP/JSON span status.
type OTLPSpanStatus struct {
	Code    int    `json:"code"`
	Message string `json:"message,omitempty"`
}

// OTLPSpan represents a single W3C-traced OTLP/JSON span.
type OTLPSpan struct {
	TraceID           string         `json:"traceId"`
	SpanID            string         `json:"spanId"`
	ParentSpanID      string         `json:"parentSpanId,omitempty"`
	Name              string         `json:"name"`
	Kind              int            `json:"kind"`
	StartTimeUnixNano string         `json:"startTimeUnixNano"`
	EndTimeUnixNano   string         `json:"endTimeUnixNano"`
	Attributes        []OTLPKeyValue `json:"attributes,omitempty"`
	Status            OTLPSpanStatus `json:"status"`
}

// OTLPResource describes the resource producing telemetry.
type OTLPResource struct {
	Attributes []OTLPKeyValue `json:"attributes,omitempty"`
}

// OTLPInstrumentationScope identifies the instrumentation library.
type OTLPInstrumentationScope struct {
	Name    string `json:"name"`
	Version string `json:"version,omitempty"`
}

// OTLPScopeSpans groups spans emitted by a single instrumentation scope.
type OTLPScopeSpans struct {
	Scope OTLPInstrumentationScope `json:"scope"`
	Spans []OTLPSpan               `json:"spans"`
}

// OTLPResourceSpans groups scope spans for a single resource.
type OTLPResourceSpans struct {
	Resource   OTLPResource     `json:"resource"`
	ScopeSpans []OTLPScopeSpans `json:"scopeSpans"`
}

// OTLPResourceSpansEnvelope is the standard OTLP/JSON traces export envelope.
type OTLPResourceSpansEnvelope struct {
	ResourceSpans []OTLPResourceSpans `json:"resourceSpans"`
}

// OTLPMetricPoint represents a single telemetry metric observation.
type OTLPMetricPoint struct {
	Name         string         `json:"name"`
	Unit         string         `json:"unit,omitempty"`
	Kind         string         `json:"kind"`
	Value        float64        `json:"value"`
	Attributes   []OTLPKeyValue `json:"attributes,omitempty"`
	TimeUnixNano string         `json:"timeUnixNano"`
}

// OTLPMetricsEnvelope is the JSON envelope for exported Noether metrics.
type OTLPMetricsEnvelope struct {
	Service string            `json:"service"`
	Version string            `json:"version"`
	TraceID string            `json:"traceId"`
	Metrics []OTLPMetricPoint `json:"metrics"`
}

// TelemetryAlert describes a rule-based observability alert derived from metrics.
type TelemetryAlert struct {
	Severity string  `json:"severity"`
	Code     string  `json:"code"`
	Message  string  `json:"message"`
	Metric   string  `json:"metric"`
	Value    float64 `json:"value"`
}

// ActiveSpan represents an in-flight span created by AgentTelemetryTracer.
type ActiveSpan struct {
	TraceID      string
	SpanID       string
	ParentSpanID string
	Name         string

	mu        sync.Mutex
	tracer    *AgentTelemetryTracer
	startTime time.Time
	attrs     map[string]any
	ended     bool
	finished  OTLPSpan
}

// AgentTelemetryTracer is a thread-safe OpenTelemetry OTLP/JSON tracer and
// metrics recorder for Noether agent workflows.
type AgentTelemetryTracer struct {
	mu          sync.Mutex
	serviceName string
	version     string
	traceID     string
	seed        int64
	spanSeq     uint64
	spans       []OTLPSpan
	metrics     []OTLPMetricPoint
	counters    map[string]float64
	gauges      map[string]float64
}

// NewAgentTelemetryTracer constructs a new thread-safe tracer. When seed != 0,
// the 32-hex W3C TraceID and all 16-hex SpanIDs are generated deterministically
// from the seed; when seed == 0, they are generated via crypto/rand.
func NewAgentTelemetryTracer(serviceName, version string, seed int64) *AgentTelemetryTracer {
	svc := strings.TrimSpace(serviceName)
	if svc == "" {
		svc = OTLPDefaultServiceName
	}
	ver := strings.TrimSpace(version)
	if ver == "" {
		ver = OTLPDefaultVersion
	}

	var traceID string
	if seed != 0 {
		traceID = otDeterministicHexID(fmt.Sprintf("noether.otlp.trace:%s:%s:%d", svc, ver, seed), 16)
	} else {
		traceID = otRandomHexID(16)
	}

	return &AgentTelemetryTracer{
		serviceName: svc,
		version:     ver,
		traceID:     traceID,
		seed:        seed,
		spans:       make([]OTLPSpan, 0),
		metrics:     make([]OTLPMetricPoint, 0),
		counters:    make(map[string]float64),
		gauges:      make(map[string]float64),
	}
}

// TraceID returns the tracer's 32-character lowercase hex W3C TraceID.
func (t *AgentTelemetryTracer) TraceID() string {
	return t.traceID
}

// SpanCount returns the number of completed spans recorded by the tracer.
func (t *AgentTelemetryTracer) SpanCount() int {
	t.mu.Lock()
	defer t.mu.Unlock()
	return len(t.spans)
}

// StartSpan begins a new span linked to parentSpanID (empty for root spans).
func (t *AgentTelemetryTracer) StartSpan(parentSpanID, name string, attrs map[string]any) *ActiveSpan {
	spanID := t.otNextSpanID()
	return &ActiveSpan{
		TraceID:      t.traceID,
		SpanID:       spanID,
		ParentSpanID: parentSpanID,
		Name:         name,
		tracer:       t,
		startTime:    time.Now().UTC(),
		attrs:        otCloneAttrMap(attrs),
	}
}

// End finishes the active span, records it on the parent tracer, and returns
// the completed OTLPSpan. Calling End more than once is a no-op and returns
// the already-recorded span.
func (s *ActiveSpan) End(ok bool, msg string, extraAttrs map[string]any) OTLPSpan {
	s.mu.Lock()
	defer s.mu.Unlock()
	if s.ended {
		return s.finished
	}

	merged := otCloneAttrMap(s.attrs)
	for k, v := range extraAttrs {
		merged[k] = v
	}

	endTime := time.Now().UTC()
	if endTime.Before(s.startTime) {
		endTime = s.startTime
	}

	status := OTLPSpanStatus{
		Code:    OTLPSpanStatusOK,
		Message: msg,
	}
	if !ok {
		status.Code = OTLPSpanStatusError
	}

	span := OTLPSpan{
		TraceID:           s.TraceID,
		SpanID:            s.SpanID,
		ParentSpanID:      s.ParentSpanID,
		Name:              s.Name,
		Kind:              OTLPSpanKindInternal,
		StartTimeUnixNano: strconv.FormatInt(s.startTime.UnixNano(), 10),
		EndTimeUnixNano:   strconv.FormatInt(endTime.UnixNano(), 10),
		Attributes:        otMapToAttributes(merged),
		Status:            status,
	}

	s.ended = true
	s.finished = span
	if s.tracer != nil {
		s.tracer.otRecordSpan(span)
	}
	return span
}

// RecordCounter records a counter delta and accumulates the running total for
// alert evaluation.
func (t *AgentTelemetryTracer) RecordCounter(name string, delta float64, attrs map[string]any) {
	now := strconv.FormatInt(time.Now().UTC().UnixNano(), 10)
	pt := OTLPMetricPoint{
		Name:         name,
		Unit:         "1",
		Kind:         "counter",
		Value:        delta,
		Attributes:   otMapToAttributes(attrs),
		TimeUnixNano: now,
	}
	t.mu.Lock()
	defer t.mu.Unlock()
	t.counters[name] += delta
	t.metrics = append(t.metrics, pt)
}

// RecordGauge records a gauge observation and stores its latest value for alert
// evaluation.
func (t *AgentTelemetryTracer) RecordGauge(name, unit string, value float64, attrs map[string]any) {
	now := strconv.FormatInt(time.Now().UTC().UnixNano(), 10)
	pt := OTLPMetricPoint{
		Name:         name,
		Unit:         unit,
		Kind:         "gauge",
		Value:        value,
		Attributes:   otMapToAttributes(attrs),
		TimeUnixNano: now,
	}
	t.mu.Lock()
	defer t.mu.Unlock()
	t.gauges[name] = value
	t.metrics = append(t.metrics, pt)
}

// RecordHistogramMs records a millisecond duration histogram observation.
func (t *AgentTelemetryTracer) RecordHistogramMs(name string, ms float64, attrs map[string]any) {
	now := strconv.FormatInt(time.Now().UTC().UnixNano(), 10)
	pt := OTLPMetricPoint{
		Name:         name,
		Unit:         "ms",
		Kind:         "histogram_ms",
		Value:        ms,
		Attributes:   otMapToAttributes(attrs),
		TimeUnixNano: now,
	}
	t.mu.Lock()
	defer t.mu.Unlock()
	t.metrics = append(t.metrics, pt)
}

// EvaluateAlerts inspects recorded counters and gauges and emits deterministic
// TelemetryAlerts:
//   - CRITICAL when false_promotions > 0 or library_tamper_detected > 0
//   - WARN when unknown_rate > 0.5 or gate_rejections > 0
func (t *AgentTelemetryTracer) EvaluateAlerts() []TelemetryAlert {
	t.mu.Lock()
	defer t.mu.Unlock()

	alerts := make([]TelemetryAlert, 0)

	if v, ok := t.otMetricValueLocked("false_promotions"); ok && v > 0 {
		alerts = append(alerts, TelemetryAlert{
			Severity: "CRITICAL",
			Code:     "FALSE_PROMOTION_DETECTED",
			Message:  fmt.Sprintf("detected %.0f false promotion(s) bypassing verification gate", v),
			Metric:   "false_promotions",
			Value:    v,
		})
	}
	if v, ok := t.otMetricValueLocked("library_tamper_detected"); ok && v > 0 {
		alerts = append(alerts, TelemetryAlert{
			Severity: "CRITICAL",
			Code:     "LIBRARY_TAMPER_DETECTED",
			Message:  fmt.Sprintf("detected %.0f runtime library integrity tamper event(s)", v),
			Metric:   "library_tamper_detected",
			Value:    v,
		})
	}
	if v, ok := t.otMetricValueLocked("unknown_rate"); ok && v > 0.5 {
		alerts = append(alerts, TelemetryAlert{
			Severity: "WARN",
			Code:     "HIGH_UNKNOWN_RATE",
			Message:  fmt.Sprintf("unknown outcome rate %.3f exceeds 0.500 threshold", v),
			Metric:   "unknown_rate",
			Value:    v,
		})
	}
	if v, ok := t.otMetricValueLocked("gate_rejections"); ok && v > 0 {
		alerts = append(alerts, TelemetryAlert{
			Severity: "WARN",
			Code:     "GATE_REJECTIONS_RECORDED",
			Message:  fmt.Sprintf("verification gate blocked %.0f invalid or adversarial candidate(s)", v),
			Metric:   "gate_rejections",
			Value:    v,
		})
	}

	return alerts
}

// BuildTracesEnvelope builds a standard OTLP/JSON resourceSpans envelope from
// all completed spans.
func (t *AgentTelemetryTracer) BuildTracesEnvelope() OTLPResourceSpansEnvelope {
	t.mu.Lock()
	spansCopy := make([]OTLPSpan, len(t.spans))
	copy(spansCopy, t.spans)
	serviceName := t.serviceName
	version := t.version
	traceID := t.traceID
	t.mu.Unlock()

	return OTLPResourceSpansEnvelope{
		ResourceSpans: []OTLPResourceSpans{
			{
				Resource: OTLPResource{
					Attributes: otMapToAttributes(map[string]any{
						"service.name":     serviceName,
						"service.version":  version,
						"noether.trace_id": traceID,
					}),
				},
				ScopeSpans: []OTLPScopeSpans{
					{
						Scope: OTLPInstrumentationScope{
							Name:    OTLPScopeName,
							Version: version,
						},
						Spans: spansCopy,
					},
				},
			},
		},
	}
}

// BuildMetricsEnvelope builds the JSON metrics envelope from all recorded
// metric points.
func (t *AgentTelemetryTracer) BuildMetricsEnvelope() OTLPMetricsEnvelope {
	t.mu.Lock()
	metricsCopy := make([]OTLPMetricPoint, len(t.metrics))
	copy(metricsCopy, t.metrics)
	serviceName := t.serviceName
	version := t.version
	traceID := t.traceID
	t.mu.Unlock()

	return OTLPMetricsEnvelope{
		Service: serviceName,
		Version: version,
		TraceID: traceID,
		Metrics: metricsCopy,
	}
}

// WriteOTLPFiles writes traces.otlp.json and metrics.otlp.json into outDir.
func (t *AgentTelemetryTracer) WriteOTLPFiles(outDir string) (tracesPath, metricsPath string, err error) {
	if strings.TrimSpace(outDir) == "" {
		return "", "", fmt.Errorf("telemetry_otel: outDir must be non-empty")
	}
	if err := os.MkdirAll(outDir, 0o755); err != nil {
		return "", "", fmt.Errorf("telemetry_otel: create output dir: %w", err)
	}

	tracesData, err := json.MarshalIndent(t.BuildTracesEnvelope(), "", "  ")
	if err != nil {
		return "", "", fmt.Errorf("telemetry_otel: marshal traces envelope: %w", err)
	}
	tracesData = append(tracesData, '\n')

	metricsData, err := json.MarshalIndent(t.BuildMetricsEnvelope(), "", "  ")
	if err != nil {
		return "", "", fmt.Errorf("telemetry_otel: marshal metrics envelope: %w", err)
	}
	metricsData = append(metricsData, '\n')

	tracesPath = filepath.Join(outDir, "traces.otlp.json")
	if err := os.WriteFile(tracesPath, tracesData, 0o644); err != nil {
		return "", "", fmt.Errorf("telemetry_otel: write traces file: %w", err)
	}

	metricsPath = filepath.Join(outDir, "metrics.otlp.json")
	if err := os.WriteFile(metricsPath, metricsData, 0o644); err != nil {
		return "", "", fmt.Errorf("telemetry_otel: write metrics file: %w", err)
	}

	return tracesPath, metricsPath, nil
}

// PostOTLPTraces exports the OTLP/JSON traces envelope via HTTP POST to an
// explicit OTLP/HTTP collector endpoint with a 10-second timeout.
func (t *AgentTelemetryTracer) PostOTLPTraces(ctx context.Context, endpoint string, bearerToken string) error {
	target := strings.TrimSpace(endpoint)
	if target == "" {
		return fmt.Errorf("telemetry_otel: endpoint must be non-empty")
	}
	if ctx == nil {
		ctx = context.Background()
	}

	payload, err := json.Marshal(t.BuildTracesEnvelope())
	if err != nil {
		return fmt.Errorf("telemetry_otel: marshal traces payload: %w", err)
	}

	req, err := http.NewRequestWithContext(ctx, http.MethodPost, target, bytes.NewReader(payload))
	if err != nil {
		return fmt.Errorf("telemetry_otel: build request: %w", err)
	}
	req.Header.Set("Content-Type", "application/json")
	if tok := strings.TrimSpace(bearerToken); tok != "" {
		req.Header.Set("Authorization", "Bearer "+tok)
	}

	client := &http.Client{Timeout: 10 * time.Second}
	resp, err := client.Do(req)
	if err != nil {
		return fmt.Errorf("telemetry_otel: post traces to %s: %w", target, err)
	}
	defer resp.Body.Close()
	_, _ = io.Copy(io.Discard, io.LimitReader(resp.Body, 4096))

	if resp.StatusCode < 200 || resp.StatusCode >= 300 {
		return fmt.Errorf("telemetry_otel: collector returned HTTP %d", resp.StatusCode)
	}
	return nil
}

func (t *AgentTelemetryTracer) otNextSpanID() string {
	t.mu.Lock()
	t.spanSeq++
	seq := t.spanSeq
	seed := t.seed
	traceID := t.traceID
	t.mu.Unlock()

	if seed != 0 {
		return otDeterministicHexID(fmt.Sprintf("noether.otlp.span:%s:%d", traceID, seq), 8)
	}
	return otRandomHexID(8)
}

func (t *AgentTelemetryTracer) otRecordSpan(span OTLPSpan) {
	t.mu.Lock()
	defer t.mu.Unlock()
	t.spans = append(t.spans, span)
}

func (t *AgentTelemetryTracer) otMetricValueLocked(name string) (float64, bool) {
	cv, cok := t.counters[name]
	gv, gok := t.gauges[name]
	if cok && gok {
		if gv > cv {
			return gv, true
		}
		return cv, true
	}
	if cok {
		return cv, true
	}
	if gok {
		return gv, true
	}
	return 0, false
}

func otDeterministicHexID(material string, byteLen int) string {
	sum := sha256.Sum256([]byte(material))
	buf := make([]byte, byteLen)
	copy(buf, sum[:byteLen])
	if otAllZero(buf) {
		buf[byteLen-1] = 1
	}
	return hex.EncodeToString(buf)
}

func otRandomHexID(byteLen int) string {
	buf := make([]byte, byteLen)
	if _, err := rand.Read(buf); err != nil {
		// Fallback to timestamp hash if entropy source fails.
		return otDeterministicHexID(fmt.Sprintf("fallback:%d", time.Now().UTC().UnixNano()), byteLen)
	}
	if otAllZero(buf) {
		buf[byteLen-1] = 1
	}
	return hex.EncodeToString(buf)
}

func otAllZero(b []byte) bool {
	for _, v := range b {
		if v != 0 {
			return false
		}
	}
	return true
}

func otCloneAttrMap(attrs map[string]any) map[string]any {
	if len(attrs) == 0 {
		return make(map[string]any)
	}
	out := make(map[string]any, len(attrs))
	for k, v := range attrs {
		out[k] = v
	}
	return out
}

func otMapToAttributes(attrs map[string]any) []OTLPKeyValue {
	if len(attrs) == 0 {
		return nil
	}
	keys := make([]string, 0, len(attrs))
	for k := range attrs {
		keys = append(keys, k)
	}
	sort.Strings(keys)

	out := make([]OTLPKeyValue, 0, len(keys))
	for _, k := range keys {
		v := attrs[k]
		if v == nil {
			continue
		}
		out = append(out, OTLPKeyValue{
			Key:   k,
			Value: otToAnyValue(v),
		})
	}
	if len(out) == 0 {
		return nil
	}
	return out
}

func otToAnyValue(v any) OTLPAnyValue {
	switch val := v.(type) {
	case string:
		s := val
		return OTLPAnyValue{StringValue: &s}
	case bool:
		b := val
		return OTLPAnyValue{BoolValue: &b}
	case int:
		i := int64(val)
		return OTLPAnyValue{IntValue: &i}
	case int8:
		i := int64(val)
		return OTLPAnyValue{IntValue: &i}
	case int16:
		i := int64(val)
		return OTLPAnyValue{IntValue: &i}
	case int32:
		i := int64(val)
		return OTLPAnyValue{IntValue: &i}
	case int64:
		i := val
		return OTLPAnyValue{IntValue: &i}
	case uint:
		i := int64(val)
		return OTLPAnyValue{IntValue: &i}
	case uint8:
		i := int64(val)
		return OTLPAnyValue{IntValue: &i}
	case uint16:
		i := int64(val)
		return OTLPAnyValue{IntValue: &i}
	case uint32:
		i := int64(val)
		return OTLPAnyValue{IntValue: &i}
	case uint64:
		i := int64(val)
		return OTLPAnyValue{IntValue: &i}
	case float32:
		f := float64(val)
		return OTLPAnyValue{DoubleValue: &f}
	case float64:
		f := val
		return OTLPAnyValue{DoubleValue: &f}
	case fmt.Stringer:
		s := val.String()
		return OTLPAnyValue{StringValue: &s}
	default:
		s := fmt.Sprintf("%v", val)
		return OTLPAnyValue{StringValue: &s}
	}
}
