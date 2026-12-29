package vade

import (
	"context"
	"encoding/json"
	"net/http"
	"net/http/httptest"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"strings"
	"sync/atomic"
	"testing"
	"time"
)

var (
	rrTestHex32Re = regexp.MustCompile(`^[0-9a-f]{32}$`)
	rrTestHex16Re = regexp.MustCompile(`^[0-9a-f]{16}$`)
)

func TestResearchRadarPromoteFromReceiptRejectsInvalid(t *testing.T) {
	tmpHome := t.TempDir()
	cases := []struct {
		name    string
		receipt VerificationReceipt
	}{
		{
			name: "unpromoted",
			receipt: VerificationReceipt{
				Verdict:     DiscoveryVerdictProved,
				Promoted:    false,
				ReceiptHash: "sha256:abc123",
			},
		},
		{
			name: "wrong_verdict_certified",
			receipt: VerificationReceipt{
				Verdict:     DiscoveryVerdictCertified,
				Promoted:    true,
				ReceiptHash: "sha256:abc123",
			},
		},
		{
			name: "wrong_verdict_error",
			receipt: VerificationReceipt{
				Verdict:     DiscoveryVerdictError,
				Promoted:    true,
				ReceiptHash: "sha256:abc123",
			},
		},
		{
			name: "empty_receipt_hash",
			receipt: VerificationReceipt{
				Verdict:     DiscoveryVerdictProved,
				Promoted:    true,
				ReceiptHash: "",
			},
		},
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			res, err := PromoteFromDiscoveryReceipt(
				context.Background(),
				tmpHome,
				tc.receipt,
				"RadarHelperA",
				rrHelperALibrarySource,
				"number_theory",
				LibraryPromoteOptions{},
			)
			if err == nil {
				t.Fatalf("expected error for %s receipt, got nil (res=%+v)", tc.name, res)
			}
		})
	}
}

func TestResearchRadarGenerateDigestOffline(t *testing.T) {
	tmpHome := t.TempDir()
	outDir := filepath.Join(t.TempDir(), "radar_out")
	lakeDir := filepath.Join("..", "..", "substrate")

	tracer := NewAgentTelemetryTracer("noether", "39.0.0", 42)
	root := tracer.StartSpan("", "radar.offline.test", map[string]any{"mode": "unit"})
	child := tracer.StartSpan(root.SpanID, "radar.child.check", nil)
	child.End(true, "OK", nil)
	root.End(true, "DONE", nil)
	tracer.RecordCounter("gate_rejections", 1, map[string]any{"reason": "test_trap"})

	signals := []RadarSignalItem{
		{
			Category:    "PROVED",
			Title:       "TestLemma1",
			Detail:      "Synthetic offline signal",
			ReceiptRef:  "sha256:1111111111111111",
			SignalScore: 0.90,
		},
		{
			Category:    "BLOCKED",
			Title:       "TestTrap1",
			Detail:      "Blocked trap signal",
			ReceiptRef:  "sha256:2222222222222222",
			SignalScore: 1.00,
		},
	}

	digest, err := GenerateResearchRadarDigest(tmpHome, outDir, tracer, signals, lakeDir)
	if err != nil {
		t.Fatalf("GenerateResearchRadarDigest failed: %v", err)
	}
	if err := VerifyResearchRadarDigest(digest); err != nil {
		t.Fatalf("VerifyResearchRadarDigest failed: %v", err)
	}
	if digest.Schema != "noether.research-radar/v1" {
		t.Fatalf("unexpected schema %q", digest.Schema)
	}
	if !rrTestHex32Re.MatchString(digest.TraceID) {
		t.Fatalf("invalid W3C trace_id %q", digest.TraceID)
	}
	if !digest.ActiveLibraryIntact {
		t.Fatalf("expected uninitialized library to be intact")
	}
	if digest.VerifiedWins != 1 || digest.BlockedTraps != 1 || digest.FalsePromotions != 0 {
		t.Fatalf("unexpected counts: wins=%d blocked=%d false=%d", digest.VerifiedWins, digest.BlockedTraps, digest.FalsePromotions)
	}
	if digest.SpanCount != 2 {
		t.Fatalf("expected SpanCount=2, got %d", digest.SpanCount)
	}
	if !digest.OpenConjectureHonesty || len(digest.OpenConjectureStatuses) != 12 {
		t.Fatalf("expected 12/12 OpenConjectureHonesty, got honesty=%v len=%d", digest.OpenConjectureHonesty, len(digest.OpenConjectureStatuses))
	}
	for id, st := range digest.OpenConjectureStatuses {
		if st != "OPEN_UNSOLVED" {
			t.Fatalf("conjecture %q status=%q, want OPEN_UNSOLVED", id, st)
		}
	}
	if len(digest.Alerts) == 0 {
		t.Fatalf("expected WARN alert from gate_rejections counter")
	}

	// Verify all 4 files exist and parse cleanly.
	for _, p := range []string{digest.TracesPath, digest.MetricsPath, digest.DigestJSONPath, digest.DigestMDPath} {
		if st, serr := os.Stat(p); serr != nil || st.Size() == 0 {
			t.Fatalf("expected non-empty artifact %q (err=%v)", p, serr)
		}
	}

	rawTraces, err := os.ReadFile(digest.TracesPath)
	if err != nil {
		t.Fatalf("read traces.otlp.json: %v", err)
	}
	var env OTLPResourceSpansEnvelope
	if err := json.Unmarshal(rawTraces, &env); err != nil {
		t.Fatalf("unmarshal traces.otlp.json: %v", err)
	}
	if len(env.ResourceSpans) != 1 || len(env.ResourceSpans[0].ScopeSpans) != 1 || len(env.ResourceSpans[0].ScopeSpans[0].Spans) != 2 {
		t.Fatalf("unexpected OTLP envelope structure: %+v", env)
	}
	for _, sp := range env.ResourceSpans[0].ScopeSpans[0].Spans {
		if !rrTestHex32Re.MatchString(sp.TraceID) || !rrTestHex16Re.MatchString(sp.SpanID) {
			t.Fatalf("invalid W3C IDs on span %q: trace=%q span=%q", sp.Name, sp.TraceID, sp.SpanID)
		}
	}

	rawMD, err := os.ReadFile(digest.DigestMDPath)
	if err != nil {
		t.Fatalf("read radar_digest.md: %v", err)
	}
	if !strings.Contains(string(rawMD), "Noether Verified Research Radar Digest") || !strings.Contains(string(rawMD), "OPEN_UNSOLVED") {
		t.Fatalf("unexpected radar_digest.md content:\n%s", string(rawMD))
	}
}

func TestResearchRadarCompoundingDemoLiveLean(t *testing.T) {
	if testing.Short() || os.Getenv("NOETHER_FAST_TESTS") == "1" {
		t.Skip("skipping live Lean 4 test in short/fast mode")
	}
	leanBin, err := exec.LookPath("lean")
	if err != nil {
		t.Skip("lean binary not in PATH; skipping live-Lean compounding radar test")
	}

	var otlpHits atomic.Int32
	srv := httptest.NewServer(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		var env OTLPResourceSpansEnvelope
		if decErr := json.NewDecoder(r.Body).Decode(&env); decErr != nil || len(env.ResourceSpans) == 0 {
			w.WriteHeader(http.StatusBadRequest)
			return
		}
		otlpHits.Add(1)
		w.WriteHeader(http.StatusOK)
	}))
	defer srv.Close()

	tmpHome := t.TempDir()
	outDir := filepath.Join(t.TempDir(), "radar_demo")
	lakeDir := filepath.Join("..", "..", "substrate")

	digest, err := RunTracedCompoundingRadarDemo(context.Background(), ResearchRadarOptions{
		Home:         tmpHome,
		OutDir:       outDir,
		LeanBin:      leanBin,
		LakeDir:      lakeDir,
		OTLPEndpoint: srv.URL,
		Seed:         42,
		Timeout:      90 * time.Second,
	})
	if err != nil {
		t.Fatalf("RunTracedCompoundingRadarDemo failed: %v", err)
	}
	if err := VerifyResearchRadarDigest(digest); err != nil {
		t.Fatalf("VerifyResearchRadarDigest failed: %v", err)
	}
	if digest.ActiveLibraryHash == "" {
		t.Fatalf("expected non-empty ActiveLibraryHash")
	}
	if digest.ActiveLibraryModules != 2 {
		t.Fatalf("expected ActiveLibraryModules=2, got %d", digest.ActiveLibraryModules)
	}
	if !digest.ActiveLibraryIntact {
		t.Fatalf("expected ActiveLibraryIntact=true")
	}
	if digest.VerifiedWins < 2 {
		t.Fatalf("expected VerifiedWins>=2, got %d", digest.VerifiedWins)
	}
	if digest.BlockedTraps < 1 {
		t.Fatalf("expected BlockedTraps>=1, got %d", digest.BlockedTraps)
	}
	if digest.FalsePromotions != 0 {
		t.Fatalf("expected FalsePromotions=0, got %d", digest.FalsePromotions)
	}
	if digest.SpanCount < 6 {
		t.Fatalf("expected SpanCount>=6, got %d", digest.SpanCount)
	}
	if !digest.OpenConjectureHonesty || len(digest.OpenConjectureStatuses) != 12 {
		t.Fatalf("expected 12/12 OpenConjectureHonesty=true")
	}
	for id, st := range digest.OpenConjectureStatuses {
		if st != "OPEN_UNSOLVED" {
			t.Fatalf("conjecture %q status=%q, want OPEN_UNSOLVED", id, st)
		}
	}
	if otlpHits.Load() != 1 {
		t.Fatalf("expected 1 OTLP HTTP POST, got %d", otlpHits.Load())
	}

	// Verify active library provenance chain and integrity.
	libStatus, err := VerifyActiveLibrary(tmpHome)
	if err != nil || !libStatus.Intact || !libStatus.LedgerIntact {
		t.Fatalf("VerifyActiveLibrary failed: err=%v status=%+v", err, libStatus)
	}
	if libStatus.ModuleCount != 2 || libStatus.ParentHash == "" {
		t.Fatalf("expected chained 2-module library, got %+v", libStatus)
	}

	// Verify OTLP resourceSpans JSON on disk.
	rawTraces, err := os.ReadFile(digest.TracesPath)
	if err != nil {
		t.Fatalf("read traces.otlp.json: %v", err)
	}
	var env OTLPResourceSpansEnvelope
	if err := json.Unmarshal(rawTraces, &env); err != nil {
		t.Fatalf("unmarshal traces.otlp.json: %v", err)
	}
	spans := env.ResourceSpans[0].ScopeSpans[0].Spans
	if len(spans) < 6 {
		t.Fatalf("expected >= 6 spans in traces.otlp.json, got %d", len(spans))
	}
	for _, sp := range spans {
		if !rrTestHex32Re.MatchString(sp.TraceID) || !rrTestHex16Re.MatchString(sp.SpanID) {
			t.Fatalf("invalid W3C IDs on span %q: trace=%q span=%q", sp.Name, sp.TraceID, sp.SpanID)
		}
	}
}
