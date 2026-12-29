package vade

import (
	"context"
	"encoding/json"
	"fmt"
	"io"
	"math"
	"net/http"
	"os"
	"path/filepath"
	"sort"
	"strconv"
	"strings"
	"sync"
	"time"
)

// ChamberLemmaNode is a lemma entry surfaced by the Live Time Chamber UI & proof graph.
type ChamberLemmaNode struct {
	Name      string   `json:"name"`
	Statement string   `json:"statement"`
	Status    string   `json:"status"`
	DependsOn []string `json:"depends_on,omitempty"`
}

// ChamberGateItem is a persisted human-approval queue record.
type ChamberGateItem struct {
	ID        int    `json:"id"`
	Title     string `json:"title"`
	Detail    string `json:"detail,omitempty"`
	Status    string `json:"status"` // PENDING | APPROVED | REJECTED
	CreatedAt string `json:"created_at"`
	DecidedAt string `json:"decided_at,omitempty"`
}

// ChamberMetricRow stores one ingested observational metric point.
type ChamberMetricRow struct {
	Name    string  `json:"name"`
	Service string  `json:"service"`
	TimeNS  uint64  `json:"time_ns"`
	Value   float64 `json:"value"`
}

// ChamberGraphNode represents a positioned proof graph node.
type ChamberGraphNode struct {
	Name   string `json:"name"`
	Status string `json:"status"`
	Depth  int    `json:"depth"`
}

// ChamberGraphEdge connects a dependency lemma to its dependent lemma.
type ChamberGraphEdge struct {
	From string `json:"from"`
	To   string `json:"to"`
}

// ChamberGraphResponse is returned by GET /api/graph.
type ChamberGraphResponse struct {
	Nodes []ChamberGraphNode `json:"nodes"`
	Edges []ChamberGraphEdge `json:"edges"`
}

// ChamberUIServer serves the self-contained, zero-CDN Live Visual Time Chamber
// and observational OTLP collector endpoints.
type ChamberUIServer struct {
	home     string
	gatePath string

	mu         sync.Mutex
	spans      []OTLPWireSpan
	metrics    []ChamberMetricRow
	lemmas     []ChamberLemmaNode
	gateItems  []ChamberGateItem
	nextGateID int
	subs       map[chan string]struct{}
	quarantine *QuarantineStore
}

// NewChamberUIServer creates a ChamberUIServer backed by $NOETHER_HOME/chamber/.
func NewChamberUIServer(home string) (*ChamberUIServer, error) {
	resolved := ResolveNoetherHome(home)
	chamberDir := filepath.Join(resolved, "chamber")
	if err := os.MkdirAll(chamberDir, 0o755); err != nil {
		return nil, err
	}
	qs, err := OpenQuarantineStore(resolved)
	if err != nil {
		return nil, err
	}
	srv := &ChamberUIServer{
		home:       resolved,
		gatePath:   filepath.Join(chamberDir, "gate_queue.json"),
		spans:      make([]OTLPWireSpan, 0),
		metrics:    make([]ChamberMetricRow, 0),
		lemmas:     make([]ChamberLemmaNode, 0),
		gateItems:  make([]ChamberGateItem, 0),
		nextGateID: 1,
		subs:       make(map[chan string]struct{}),
		quarantine: qs,
	}
	if raw, err := os.ReadFile(srv.gatePath); err == nil && len(raw) > 0 {
		var list []ChamberGateItem
		if err := json.Unmarshal(raw, &list); err == nil {
			srv.gateItems = list
			for _, g := range list {
				if g.ID >= srv.nextGateID {
					srv.nextGateID = g.ID + 1
				}
			}
		}
	}
	return srv, nil
}

// SetLemmas configures the proof/lemma explorer items rendered by /api/lemmas and /api/graph.
func (s *ChamberUIServer) SetLemmas(lemmas []ChamberLemmaNode) {
	s.mu.Lock()
	defer s.mu.Unlock()
	s.lemmas = append([]ChamberLemmaNode(nil), lemmas...)
}

// QuarantineStore exposes the underlying quarantine store.
func (s *ChamberUIServer) QuarantineStore() *QuarantineStore {
	return s.quarantine
}

func (s *ChamberUIServer) saveGateLocked() error {
	data, err := json.MarshalIndent(s.gateItems, "", "  ")
	if err != nil {
		return err
	}
	return grWriteFileAtomic(s.gatePath, append(data, '\n'))
}

func (s *ChamberUIServer) publish(eventType string, detail any) {
	payload, _ := json.Marshal(map[string]any{
		"type":   eventType,
		"detail": detail,
		"at":     time.Now().UTC().Format(time.RFC3339),
	})
	msg := string(payload)
	s.mu.Lock()
	defer s.mu.Unlock()
	for ch := range s.subs {
		select {
		case ch <- msg:
		default:
		}
	}
}

// Handler returns the http.Handler serving the UI, collector, and JSON/SSE APIs.
func (s *ChamberUIServer) Handler() http.Handler {
	mux := http.NewServeMux()
	mux.HandleFunc("/", s.handleRoot)
	mux.HandleFunc("/v1/traces", s.handleIngestOTLPJSON)
	mux.HandleFunc("/v1/metrics", s.handleIngestOTLPJSON)
	mux.HandleFunc("/v1/traces/protobuf", s.handleIngestProtobufSpan)
	mux.HandleFunc("/api/traces", s.handleGetTraces)
	mux.HandleFunc("/api/metrics", s.handleGetMetrics)
	mux.HandleFunc("/api/metrics/summary", s.handleGetMetricsSummary)
	mux.HandleFunc("/api/graph", s.handleGetGraph)
	mux.HandleFunc("/api/lemmas", s.handleGetLemmas)
	mux.HandleFunc("/api/frontier", s.handleGetFrontier)
	mux.HandleFunc("/api/quarantine", s.handleGetQuarantine)
	mux.HandleFunc("/api/quarantine/promote", s.handlePromoteQuarantine)
	mux.HandleFunc("/api/gate", s.handleGate)
	mux.HandleFunc("/api/gate/decision", s.handleGateDecision)
	mux.HandleFunc("/api/events", s.handleEvents)
	return mux
}

// StartChamberUIServer starts the Live Visual Time Chamber bound to addr (default 127.0.0.1:8765).
func StartChamberUIServer(ctx context.Context, home, addr string) error {
	if strings.TrimSpace(addr) == "" {
		addr = "127.0.0.1:8765"
	}
	srv, err := NewChamberUIServer(home)
	if err != nil {
		return err
	}
	httpSrv := &http.Server{
		Addr:    addr,
		Handler: srv.Handler(),
	}
	go func() {
		<-ctx.Done()
		shutdownCtx, cancel := context.WithTimeout(context.Background(), 3*time.Second)
		defer cancel()
		_ = httpSrv.Shutdown(shutdownCtx)
	}()
	err = httpSrv.ListenAndServe()
	if err == http.ErrServerClosed {
		return nil
	}
	return err
}

func (s *ChamberUIServer) writeJSON(w http.ResponseWriter, code int, v any) {
	w.Header().Set("Content-Type", "application/json")
	w.WriteHeader(code)
	_ = json.NewEncoder(w).Encode(v)
}

func (s *ChamberUIServer) handleRoot(w http.ResponseWriter, r *http.Request) {
	if r.URL.Path != "/" {
		s.writeJSON(w, http.StatusNotFound, map[string]string{"error": "not found"})
		return
	}
	w.Header().Set("Content-Type", "text/html; charset=utf-8")
	w.WriteHeader(http.StatusOK)
	_, _ = w.Write([]byte(chamberUIHTML))
}

func (s *ChamberUIServer) handleIngestOTLPJSON(w http.ResponseWriter, r *http.Request) {
	if r.Method != http.MethodPost {
		s.writeJSON(w, http.StatusMethodNotAllowed, map[string]string{"error": "method not allowed"})
		return
	}
	body, err := io.ReadAll(io.LimitReader(r.Body, 4<<20))
	if err != nil {
		s.writeJSON(w, http.StatusBadRequest, map[string]string{"error": err.Error()})
		return
	}
	var payload struct {
		ResourceSpans []struct {
			Resource struct {
				Attributes []OTLPKeyValue `json:"attributes"`
			} `json:"resource"`
			ScopeSpans []struct {
				Spans []struct {
					TraceID           string         `json:"traceId"`
					SpanID            string         `json:"spanId"`
					ParentSpanID      string         `json:"parentSpanId"`
					Name              string         `json:"name"`
					StartTimeUnixNano any            `json:"startTimeUnixNano"`
					EndTimeUnixNano   any            `json:"endTimeUnixNano"`
					Status            OTLPSpanStatus `json:"status"`
				} `json:"spans"`
			} `json:"scopeSpans"`
		} `json:"resourceSpans"`
		ResourceMetrics []struct {
			Resource struct {
				Attributes []OTLPKeyValue `json:"attributes"`
			} `json:"resource"`
			ScopeMetrics []struct {
				Metrics []struct {
					Name  string `json:"name"`
					Gauge struct {
						DataPoints []struct {
							TimeUnixNano any     `json:"timeUnixNano"`
							AsDouble     float64 `json:"asDouble"`
							AsInt        any     `json:"asInt"`
						} `json:"dataPoints"`
					} `json:"gauge"`
					Sum struct {
						DataPoints []struct {
							TimeUnixNano any     `json:"timeUnixNano"`
							AsDouble     float64 `json:"asDouble"`
							AsInt        any     `json:"asInt"`
						} `json:"dataPoints"`
					} `json:"sum"`
				} `json:"metrics"`
			} `json:"scopeMetrics"`
		} `json:"resourceMetrics"`
	}
	if err := json.Unmarshal(body, &payload); err != nil {
		s.writeJSON(w, http.StatusBadRequest, map[string]string{"error": err.Error()})
		return
	}
	ingestedSpans, ingestedMetrics := 0, 0
	s.mu.Lock()
	for _, rs := range payload.ResourceSpans {
		svc := extractServiceAttr(rs.Resource.Attributes)
		for _, ss := range rs.ScopeSpans {
			for _, sp := range ss.Spans {
				s.spans = append(s.spans, OTLPWireSpan{
					TraceID:      sp.TraceID,
					SpanID:       sp.SpanID,
					ParentSpanID: sp.ParentSpanID,
					Name:         sp.Name,
					Service:      svc,
					StartNS:      anyToUint64(sp.StartTimeUnixNano),
					EndNS:        anyToUint64(sp.EndTimeUnixNano),
					StatusCode:   sp.Status.Code,
				})
				ingestedSpans++
			}
		}
	}
	for _, rm := range payload.ResourceMetrics {
		svc := extractServiceAttr(rm.Resource.Attributes)
		for _, sm := range rm.ScopeMetrics {
			for _, m := range sm.Metrics {
				for _, dp := range m.Gauge.DataPoints {
					val := dp.AsDouble
					if val == 0 && dp.AsInt != nil {
						val = float64(anyToUint64(dp.AsInt))
					}
					s.metrics = append(s.metrics, ChamberMetricRow{
						Name: m.Name, Service: svc, TimeNS: anyToUint64(dp.TimeUnixNano), Value: val,
					})
					ingestedMetrics++
				}
				for _, dp := range m.Sum.DataPoints {
					val := dp.AsDouble
					if val == 0 && dp.AsInt != nil {
						val = float64(anyToUint64(dp.AsInt))
					}
					s.metrics = append(s.metrics, ChamberMetricRow{
						Name: m.Name, Service: svc, TimeNS: anyToUint64(dp.TimeUnixNano), Value: val,
					})
					ingestedMetrics++
				}
			}
		}
	}
	s.mu.Unlock()
	res := map[string]any{
		"spans":   ingestedSpans,
		"metrics": ingestedMetrics,
		"label":   ObservationalOnlyLabel,
	}
	s.publish("ingest", res)
	s.writeJSON(w, http.StatusOK, res)
}

func (s *ChamberUIServer) handleIngestProtobufSpan(w http.ResponseWriter, r *http.Request) {
	if r.Method != http.MethodPost {
		s.writeJSON(w, http.StatusMethodNotAllowed, map[string]string{"error": "method not allowed"})
		return
	}
	raw, err := io.ReadAll(io.LimitReader(r.Body, 1<<20))
	if err != nil {
		s.writeJSON(w, http.StatusBadRequest, map[string]string{"error": err.Error()})
		return
	}
	sp, err := DecodeOTLPWireSpan(raw)
	if err != nil {
		s.writeJSON(w, http.StatusBadRequest, map[string]string{"error": err.Error()})
		return
	}
	if sp.Service == "" {
		sp.Service = "protobuf"
	}
	s.mu.Lock()
	s.spans = append(s.spans, sp)
	s.mu.Unlock()
	res := map[string]any{"spans": 1, "name": sp.Name, "label": ObservationalOnlyLabel}
	s.publish("ingest_protobuf", res)
	s.writeJSON(w, http.StatusOK, res)
}

func (s *ChamberUIServer) handleGetTraces(w http.ResponseWriter, r *http.Request) {
	q := r.URL.Query()
	traceID := q.Get("trace_id")
	svc := q.Get("service")
	errorsOnly := q.Get("errors") == "1"
	s.mu.Lock()
	out := make([]OTLPWireSpan, 0)
	for _, sp := range s.spans {
		if traceID != "" && sp.TraceID != traceID {
			continue
		}
		if svc != "" && sp.Service != svc {
			continue
		}
		if errorsOnly && sp.StatusCode != OTLPSpanStatusError {
			continue
		}
		out = append(out, sp)
	}
	s.mu.Unlock()
	s.writeJSON(w, http.StatusOK, out)
}

func (s *ChamberUIServer) handleGetMetrics(w http.ResponseWriter, r *http.Request) {
	name := r.URL.Query().Get("name")
	s.mu.Lock()
	out := make([]ChamberMetricRow, 0)
	for _, m := range s.metrics {
		if name != "" && m.Name != name {
			continue
		}
		out = append(out, m)
	}
	s.mu.Unlock()
	s.writeJSON(w, http.StatusOK, out)
}

func (s *ChamberUIServer) handleGetMetricsSummary(w http.ResponseWriter, _ *http.Request) {
	s.mu.Lock()
	totalSpans := len(s.spans)
	errSpans := 0
	for _, sp := range s.spans {
		if sp.StatusCode == OTLPSpanStatusError {
			errSpans++
		}
	}
	lemmaCount := len(s.lemmas)
	gatePending, gateDecided := 0, 0
	for _, g := range s.gateItems {
		if g.Status == "PENDING" {
			gatePending++
		} else {
			gateDecided++
		}
	}
	s.mu.Unlock()
	errRate := 0.0
	if totalSpans > 0 {
		errRate = math.Round(float64(errSpans)/float64(totalSpans)*10000) / 10000
	}
	quarantined := len(s.quarantine.List())
	s.writeJSON(w, http.StatusOK, map[string]any{
		"total_spans":      totalSpans,
		"error_spans":      errSpans,
		"error_rate":       errRate,
		"lemmas":           lemmaCount,
		"quarantined":      quarantined,
		"gate_pending":     gatePending,
		"gate_decided":     gateDecided,
		"open_conjectures": 12,
		"label":            ObservationalOnlyLabel,
	})
}

func (s *ChamberUIServer) handleGetGraph(w http.ResponseWriter, _ *http.Request) {
	s.mu.Lock()
	lemmas := append([]ChamberLemmaNode(nil), s.lemmas...)
	s.mu.Unlock()
	byName := make(map[string]ChamberLemmaNode, len(lemmas))
	for _, l := range lemmas {
		byName[l.Name] = l
	}
	// Cycle-safe DFS depth calculation.
	var depthFn func(name string, seen map[string]bool) int
	depthFn = func(name string, seen map[string]bool) int {
		if seen[name] {
			return 0
		}
		l, ok := byName[name]
		if !ok || len(l.DependsOn) == 0 {
			return 0
		}
		seen[name] = true
		maxD := 0
		for _, dep := range l.DependsOn {
			if d := 1 + depthFn(dep, seen); d > maxD {
				maxD = d
			}
		}
		delete(seen, name)
		return maxD
	}
	nodes := make([]ChamberGraphNode, 0, len(lemmas))
	edges := make([]ChamberGraphEdge, 0)
	for _, l := range lemmas {
		nodes = append(nodes, ChamberGraphNode{
			Name:   l.Name,
			Status: l.Status,
			Depth:  depthFn(l.Name, map[string]bool{}),
		})
		for _, dep := range l.DependsOn {
			edges = append(edges, ChamberGraphEdge{From: dep, To: l.Name})
		}
	}
	s.writeJSON(w, http.StatusOK, ChamberGraphResponse{Nodes: nodes, Edges: edges})
}

func (s *ChamberUIServer) handleGetLemmas(w http.ResponseWriter, _ *http.Request) {
	s.mu.Lock()
	out := append([]ChamberLemmaNode(nil), s.lemmas...)
	s.mu.Unlock()
	s.writeJSON(w, http.StatusOK, out)
}

func (s *ChamberUIServer) handleGetFrontier(w http.ResponseWriter, _ *http.Request) {
	reg := NewConjectureRegistry()
	statuses := reg.StatusMap()
	names := make([]string, 0, len(statuses))
	for k := range statuses {
		names = append(names, k)
	}
	sort.Strings(names)
	s.writeJSON(w, http.StatusOK, map[string]any{
		"open_conjectures":         len(statuses),
		"open_conjecture_statuses": statuses,
		"open_conjecture_honesty":  reg.AllOpenUnsolved(),
		"names":                    names,
		"label":                    ObservationalOnlyLabel,
	})
}

func (s *ChamberUIServer) handleGetQuarantine(w http.ResponseWriter, _ *http.Request) {
	s.writeJSON(w, http.StatusOK, s.quarantine.List())
}

func (s *ChamberUIServer) handlePromoteQuarantine(w http.ResponseWriter, r *http.Request) {
	if r.Method != http.MethodPost {
		s.writeJSON(w, http.StatusMethodNotAllowed, map[string]string{"error": "method not allowed"})
		return
	}
	var req struct {
		ID             string `json:"id"`
		VerifierPassed bool   `json:"verifier_passed"`
		HumanApproved  bool   `json:"human_approved"`
		Reviewer       string `json:"reviewer"`
	}
	if err := json.NewDecoder(io.LimitReader(r.Body, 1<<20)).Decode(&req); err != nil {
		s.writeJSON(w, http.StatusBadRequest, map[string]string{"error": err.Error()})
		return
	}
	if err := s.quarantine.PromoteQuarantinedItem(req.ID, req.VerifierPassed, req.HumanApproved, req.Reviewer); err != nil {
		s.writeJSON(w, http.StatusForbidden, map[string]string{"error": err.Error()})
		return
	}
	it, _ := s.quarantine.Get(req.ID)
	s.publish("quarantine_promoted", map[string]string{"id": req.ID, "reviewer": req.Reviewer})
	s.writeJSON(w, http.StatusOK, it)
}

func (s *ChamberUIServer) handleGate(w http.ResponseWriter, r *http.Request) {
	switch r.Method {
	case http.MethodGet:
		status := r.URL.Query().Get("status")
		s.mu.Lock()
		out := make([]ChamberGateItem, 0, len(s.gateItems))
		for _, g := range s.gateItems {
			if status != "" && g.Status != status {
				continue
			}
			out = append(out, g)
		}
		s.mu.Unlock()
		s.writeJSON(w, http.StatusOK, out)
	case http.MethodPost:
		var req struct {
			Title  string `json:"title"`
			Detail string `json:"detail"`
		}
		if err := json.NewDecoder(io.LimitReader(r.Body, 1<<20)).Decode(&req); err != nil || strings.TrimSpace(req.Title) == "" {
			s.writeJSON(w, http.StatusBadRequest, map[string]string{"error": "title required"})
			return
		}
		s.mu.Lock()
		item := ChamberGateItem{
			ID:        s.nextGateID,
			Title:     req.Title,
			Detail:    req.Detail,
			Status:    "PENDING",
			CreatedAt: time.Now().UTC().Format(time.RFC3339),
		}
		s.nextGateID++
		s.gateItems = append(s.gateItems, item)
		err := s.saveGateLocked()
		s.mu.Unlock()
		if err != nil {
			s.writeJSON(w, http.StatusInternalServerError, map[string]string{"error": err.Error()})
			return
		}
		s.publish("gate_added", item)
		s.writeJSON(w, http.StatusCreated, item)
	default:
		s.writeJSON(w, http.StatusMethodNotAllowed, map[string]string{"error": "method not allowed"})
	}
}

func (s *ChamberUIServer) handleGateDecision(w http.ResponseWriter, r *http.Request) {
	if r.Method != http.MethodPost {
		s.writeJSON(w, http.StatusMethodNotAllowed, map[string]string{"error": "method not allowed"})
		return
	}
	var req struct {
		ID       int    `json:"id"`
		Decision string `json:"decision"` // APPROVED | REJECTED
	}
	if err := json.NewDecoder(io.LimitReader(r.Body, 1<<20)).Decode(&req); err != nil {
		s.writeJSON(w, http.StatusBadRequest, map[string]string{"error": err.Error()})
		return
	}
	dec := strings.ToUpper(strings.TrimSpace(req.Decision))
	if dec != "APPROVED" && dec != "REJECTED" {
		s.writeJSON(w, http.StatusBadRequest, map[string]string{"error": "decision must be APPROVED or REJECTED"})
		return
	}
	s.mu.Lock()
	var updated *ChamberGateItem
	for i := range s.gateItems {
		if s.gateItems[i].ID == req.ID && s.gateItems[i].Status == "PENDING" {
			s.gateItems[i].Status = dec
			s.gateItems[i].DecidedAt = time.Now().UTC().Format(time.RFC3339)
			cp := s.gateItems[i]
			updated = &cp
			break
		}
	}
	if updated == nil {
		s.mu.Unlock()
		s.writeJSON(w, http.StatusNotFound, map[string]string{"error": "pending gate item not found"})
		return
	}
	err := s.saveGateLocked()
	s.mu.Unlock()
	if err != nil {
		s.writeJSON(w, http.StatusInternalServerError, map[string]string{"error": err.Error()})
		return
	}
	s.publish("gate_decided", updated)
	s.writeJSON(w, http.StatusOK, updated)
}

func (s *ChamberUIServer) handleEvents(w http.ResponseWriter, r *http.Request) {
	once := r.URL.Query().Get("once") == "1"
	flusher, ok := w.(http.Flusher)
	if !ok {
		s.writeJSON(w, http.StatusInternalServerError, map[string]string{"error": "streaming unsupported"})
		return
	}
	w.Header().Set("Content-Type", "text/event-stream")
	w.Header().Set("Cache-Control", "no-cache")
	w.Header().Set("Connection", "keep-alive")
	hello, _ := json.Marshal(map[string]string{
		"type":  "hello",
		"label": ObservationalOnlyLabel,
	})
	_, _ = fmt.Fprintf(w, "data: %s\n\n", hello)
	flusher.Flush()
	if once {
		return
	}
	ch := make(chan string, 16)
	s.mu.Lock()
	s.subs[ch] = struct{}{}
	s.mu.Unlock()
	defer func() {
		s.mu.Lock()
		delete(s.subs, ch)
		s.mu.Unlock()
	}()
	ticker := time.NewTicker(15 * time.Second)
	defer ticker.Stop()
	for {
		select {
		case <-r.Context().Done():
			return
		case msg := <-ch:
			_, _ = fmt.Fprintf(w, "data: %s\n\n", msg)
			flusher.Flush()
		case <-ticker.C:
			_, _ = fmt.Fprint(w, ": heartbeat\n\n")
			flusher.Flush()
		}
	}
}

func extractServiceAttr(attrs []OTLPKeyValue) string {
	for _, a := range attrs {
		if a.Key == "service.name" && a.Value.StringValue != nil {
			return *a.Value.StringValue
		}
	}
	return "unknown"
}

func anyToUint64(v any) uint64 {
	switch x := v.(type) {
	case float64:
		return uint64(x)
	case string:
		u, _ := strconv.ParseUint(x, 10, 64)
		return u
	case json.Number:
		u, _ := strconv.ParseUint(x.String(), 10, 64)
		return u
	default:
		return 0
	}
}

// Zero-CDN self-contained dark dashboard HTML (no external URLs, scripts, or fonts).
const chamberUIHTML = `<!DOCTYPE html>
<html lang="en"><head><meta charset="utf-8">
<title>Noether v40.0 Time Chamber — Live</title>
<style>
body{font-family:system-ui,sans-serif;margin:1.5rem;background:#0a0e14;color:#e6edf3}
h1{margin:.2rem 0}h2{color:#7ee0a3;font-size:1rem;margin:.2rem 0 .6rem}
.grid{display:grid;grid-template-columns:repeat(auto-fit,minmax(320px,1fr));gap:1rem}
.card{background:#11161f;border:1px solid #26303f;border-radius:10px;padding:1rem}
.muted{color:#8b949e;font-size:.85rem}
button{background:#238636;color:#fff;border:0;border-radius:6px;padding:.3rem .8rem;cursor:pointer}
button.reject{background:#b62324}
li{margin:.4rem 0}code{color:#ffa657}
.bar-row{display:flex;align-items:center;gap:.5rem;margin:.3rem 0}
.bar-track{flex:1;background:#1c2430;border-radius:4px;height:14px}
.bar-fill{background:linear-gradient(90deg,#238636,#7ee0a3);height:14px;border-radius:4px}
.bar-fill.err{background:linear-gradient(90deg,#b62324,#ff7b72)}
#events{max-height:240px;overflow:auto;font-size:.82rem;font-family:ui-monospace,monospace}
svg text{fill:#e6edf3;font-size:11px}
svg .edge{stroke:#3d4a5f;stroke-width:1.5}
svg .node{fill:#161e2a;stroke:#7ee0a3}
</style></head><body>
<h1>Noether v40.0 Time Chamber — Live</h1>
<p class="muted">Zero-CDN local chamber. Telemetry is observational only, outside the trust boundary — not proof. External items stay quarantined until verifier + human gate. All 12 conjectures remain OPEN_UNSOLVED.</p>
<div class="grid">
<section class="card"><h2>Frontier metrics</h2><div id="frontier-chart"></div><pre id="frontier" class="muted">loading...</pre></section>
<section class="card"><h2>Proof dependency graph</h2><div id="proof-graph"></div></section>
<section class="card"><h2>Proof / lemma explorer</h2><ul id="lemmas"></ul><div id="lemma-detail" class="muted">Click a lemma for detail.</div></section>
<section class="card"><h2>Quarantine queue (EXTERNAL_UNVERIFIED)</h2><ul id="quarantine"></ul></section>
<section class="card"><h2>Human gate queue</h2><ul id="gate"></ul></section>
<section class="card"><h2>Live event stream (SSE)</h2><div id="events"></div></section>
</div>
<script>
function bars(el,rows){
  el.innerHTML='';
  const max=Math.max(1,...rows.map(r=>r.value));
  rows.forEach(r=>{
    const row=document.createElement('div');row.className='bar-row';
    row.innerHTML='<span style="width:130px">'+r.label+'</span>'+
      '<span class="bar-track"><span class="bar-fill '+(r.err?'err':'')+'" style="display:block;width:'+Math.round(100*r.value/max)+'%"></span></span>'+
      '<span>'+r.value+'</span>';
    el.appendChild(row);
  });
}
function graph(el,data){
  const nodes=data.nodes||[],edges=data.edges||[],W=460,H=Math.max(120,60*nodes.length);
  const pos={};nodes.forEach((n,i)=>pos[n.name]=[70+(n.depth||0)*140,35+i*50]);
  let svg='<svg width="'+W+'" height="'+H+'" role="img" aria-label="proof dependency graph">';
  edges.forEach(e=>{const a=pos[e.from],b=pos[e.to];if(a&&b)svg+='<line class="edge" x1="'+a[0]+'" y1="'+a[1]+'" x2="'+b[0]+'" y2="'+b[1]+'"/>';});
  nodes.forEach(n=>{const p=pos[n.name];svg+='<circle class="node" cx="'+p[0]+'" cy="'+p[1]+'" r="9"/><text x="'+(p[0]+14)+'" y="'+(p[1]+4)+'">'+n.name+' ['+n.status+']</text>';});
  el.innerHTML=svg+'</svg>';
}
async function refresh(){
  const summary=await (await fetch('/api/metrics/summary')).json();
  bars(document.getElementById('frontier-chart'),[
    {label:'spans',value:summary.total_spans},
    {label:'error spans',value:summary.error_spans,err:true},
    {label:'gate pending',value:summary.gate_pending},
    {label:'quarantined',value:summary.quarantined},
    {label:'lemmas',value:summary.lemmas}
  ]);
  document.getElementById('frontier').textContent=JSON.stringify(summary,null,2);
  graph(document.getElementById('proof-graph'),await (await fetch('/api/graph')).json());
  const lemmas=await (await fetch('/api/lemmas')).json();
  const ul=document.getElementById('lemmas');ul.innerHTML='';
  (lemmas||[]).forEach(l=>{const li=document.createElement('li');li.innerHTML='<code>'+l.name+'</code> - '+l.status;li.style.cursor='pointer';li.onclick=()=>document.getElementById('lemma-detail').textContent=l.name+': '+l.statement+' ['+l.status+']';ul.appendChild(li);});
  const q=await (await fetch('/api/quarantine')).json();
  const qul=document.getElementById('quarantine');qul.innerHTML='';
  (q||[]).forEach(it=>{const li=document.createElement('li');li.textContent=it.title+' ['+it.label+'/'+it.status+']';qul.appendChild(li);});
  const gate=await (await fetch('/api/gate')).json();
  const gul=document.getElementById('gate');gul.innerHTML='';
  (gate||[]).forEach(g=>{const li=document.createElement('li');li.textContent='#'+g.id+' '+g.title+' - '+g.status+' ';if(g.status==='PENDING'){const ok=document.createElement('button');ok.textContent='Approve';ok.onclick=async()=>{await fetch('/api/gate/decision',{method:'POST',headers:{'Content-Type':'application/json'},body:JSON.stringify({id:g.id,decision:'APPROVED'})});refresh();};const no=document.createElement('button');no.textContent='Reject';no.className='reject';no.onclick=async()=>{await fetch('/api/gate/decision',{method:'POST',headers:{'Content-Type':'application/json'},body:JSON.stringify({id:g.id,decision:'REJECTED'})});refresh();};li.append(ok,' ',no);}gul.appendChild(li);});
}
const events=new EventSource('/api/events');
events.onmessage=e=>{const box=document.getElementById('events');const div=document.createElement('div');div.textContent=new Date().toISOString()+' '+e.data;box.prepend(div);refresh();};
refresh();
</script></body></html>`
