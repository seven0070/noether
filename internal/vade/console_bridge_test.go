package vade

import (
	"context"
	"encoding/json"
	"net/http"
	"net/http/httptest"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"
)

func TestConsoleClientHTTPMockAndSecurity(t *testing.T) {
	// 1. Reject non-allowlisted host fail-closed.
	if _, err := NewConsoleClient("https://evil.example.com"); err == nil {
		t.Fatal("expected non-allowlisted host to be rejected")
	}
	// 2. Reject plaintext http on non-loopback allowlisted host.
	if _, err := NewConsoleClient("http://noether-console.apps.grok.bot"); err == nil {
		t.Fatal("expected http:// on non-loopback host to be rejected")
	}

	fix := DefaultConsoleSnapshotFixture()
	const testToken = "secret-console-owner-token"

	srv := httptest.NewServer(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		w.Header().Set("Content-Type", "application/json")
		switch r.URL.Path {
		case "/api/v1/status":
			_ = json.NewEncoder(w).Encode(fix.Status)
		case "/api/v1/frontiers":
			_ = json.NewEncoder(w).Encode(fix.Frontiers)
		case "/api/v1/world":
			_ = json.NewEncoder(w).Encode(fix.World)
		case "/api/v1/library":
			_ = json.NewEncoder(w).Encode(fix.Library)
		case "/api/v1/premise":
			var resp ConsolePremiseResponse
			resp.APIVersion = "v1"
			resp.OK = true
			resp.Query = r.URL.Query().Get("q")
			resp.Data.Method = "bm25_fields"
			resp.Data.OK = true
			resp.Data.Query = resp.Query
			resp.Data.Results = []PremiseHit{
				{Name: "Nat.gcd_comm", Kind: "theorem", Namespace: "Nat", Score: 9.5, Signature: "theorem Nat.gcd_comm (m n : Nat) : Nat.gcd m n = Nat.gcd n m"},
			}
			_ = json.NewEncoder(w).Encode(resp)
		case "/api/v1/resume":
			if r.Method == http.MethodGet {
				_ = json.NewEncoder(w).Encode(ConsoleResumeResponse{APIVersion: "v1", OK: true, ViewOnly: true, TokenRequired: true})
				return
			}
			if r.Header.Get("Authorization") != "Bearer "+testToken {
				w.WriteHeader(http.StatusUnauthorized)
				return
			}
			_ = json.NewEncoder(w).Encode(ConsoleResumeResponse{APIVersion: "v1", OK: true, ResumeEnabled: true})
		default:
			w.WriteHeader(http.StatusNotFound)
		}
	}))
	defer srv.Close()

	client, err := NewConsoleClient(srv.URL)
	if err != nil {
		t.Fatalf("NewConsoleClient loopback: %v", err)
	}
	ctx := context.Background()
	st, err := client.GetStatus(ctx)
	if err != nil || !st.OK || st.Data.Generation != 361 || st.Data.Stage != "Elder" {
		t.Fatalf("GetStatus failed: err=%v st=%+v", err, st)
	}
	pm, err := client.GetPremise(ctx, "gcd")
	if err != nil || len(pm.Data.Results) != 1 || pm.Data.Results[0].Source != cbExternalHintTag {
		t.Fatalf("GetPremise failed or missing EXTERNAL_REMOTE_HINT tag: err=%v pm=%+v", err, pm)
	}

	// POST /api/v1/resume fails closed without token env.
	t.Setenv("NOETHER_CONSOLE_TOKEN", "")
	if _, err := client.PostResume(ctx, 362); err == nil {
		t.Fatal("expected PostResume without token to fail")
	}
	t.Setenv("NOETHER_CONSOLE_TOKEN", testToken)
	if res, err := client.PostResume(ctx, 362); err != nil || !res.OK {
		t.Fatalf("PostResume with bearer token failed: err=%v res=%+v", err, res)
	}

	// End-to-end RunConsoleSync against mock HTTP server (offline Lean=false).
	home := t.TempDir()
	outDir := t.TempDir()
	chamber, err := NewChamberUIServer(home)
	if err != nil {
		t.Fatal(err)
	}
	rep, err := RunConsoleSync(ctx, ConsoleSyncOptions{
		BaseURL:     srv.URL,
		MaxConcepts: 8,
		VerifyLean:  false,
		Home:        home,
		OutDir:      outDir,
		LakeDir:     "../../substrate",
		Chamber:     chamber,
	})
	if err != nil {
		t.Fatalf("RunConsoleSync against mock server: %v", err)
	}
	if rep.SourceMode != "LIVE_HTTPS" || rep.QuarantinedCount != 7 || rep.NormalizedCount != 7 || rep.RejectedCount != 0 {
		t.Fatalf("unexpected sync report: %+v", rep)
	}
	if !rep.RemoteFrontiersHonest || !rep.OpenConjectureHonesty || rep.OpenConjectureCount != 12 {
		t.Fatalf("unexpected honesty flags: %+v", rep)
	}
	if rep.LocalPremiseIndexCount < 150 {
		t.Fatalf("expected >= 150 local premises indexed, got %d", rep.LocalPremiseIndexCount)
	}
	// Verify all 7 raw items exist in QuarantineStore labeled EXTERNAL_UNVERIFIED.
	qs, err := OpenQuarantineStore(home)
	if err != nil {
		t.Fatal(err)
	}
	if len(qs.List()) != 7 {
		t.Fatalf("expected 7 quarantined items, got %d", len(qs.List()))
	}
}

func TestConsoleSyncRejectsTamperedFrontierAndForbiddenTokens(t *testing.T) {
	// 1. Remote fixture falsely claiming Goldbach is SOLVED -> MUST fail closed!
	badFix := DefaultConsoleSnapshotFixture()
	badFix.Frontiers.Data.Targets[2].Status = "SOLVED"
	if _, err := RunConsoleSync(context.Background(), ConsoleSyncOptions{
		FixtureOverride: &badFix,
		VerifyLean:      false,
		Home:            t.TempDir(),
	}); err == nil || !strings.Contains(err.Error(), "OPEN_UNSOLVED") {
		t.Fatalf("expected remote SOLVED claim to fail closed, got err=%v", err)
	}

	// 2. Adversarial concepts containing sorry/axiom/import Mathlib -> MUST be rejected!
	traps := []ConsoleConceptRow{
		{Fingerprint: "deadbeef0001", Label: "PROVED_LEMMA", Formal: "theorem concept_{seq} : False := by sorry"},
		{Fingerprint: "deadbeef0002", Label: "PROVED_LEMMA", Formal: "axiom bad_ax : False"},
		{Fingerprint: "deadbeef0003", Label: "PROVED_LEMMA", Formal: "import Mathlib\ntheorem concept_{seq} : True := trivial"},
	}
	for _, tr := range traps {
		if nc, err := NormalizeConsoleConceptToPureCore(tr); err == nil || nc.Status != "REJECTED_UNSAFE" {
			t.Fatalf("expected trap %s rejected, got status=%s err=%v", tr.Fingerprint, nc.Status, err)
		}
	}
}

func TestConsoleSyncLiveLeanAuditAndPremiseSearch(t *testing.T) {
	if testing.Short() || os.Getenv("NOETHER_FAST_TESTS") == "1" {
		t.Skip("skipping live Lean 4 console-sync test in short/fast mode")
	}
	leanBin, err := exec.LookPath("lean")
	if err != nil {
		t.Skip("lean not installed; skipping live Lean 4 console-sync test")
	}

	// Use verbatim fixture PLUS 1 adversarial sorry trap to verify mixed batch isolation.
	fix := DefaultConsoleSnapshotFixture()
	fix.Library.Rows = append(fix.Library.Rows, ConsoleConceptRow{
		Label:       "PROVED_LEMMA",
		Kind:        "adversarial_trap",
		Statement:   "False",
		Formal:      "theorem concept_{seq} : False := by sorry",
		Owner:       "redteam-agent",
		Fingerprint: "badcafe000000000000000000000000000000000000000000000000000000001",
	})

	home := t.TempDir()
	outDir := t.TempDir()
	bundlePath := filepath.Join(t.TempDir(), "console-sync-audit.tar.gz")
	chamber, err := NewChamberUIServer(home)
	if err != nil {
		t.Fatal(err)
	}

	rep, err := RunConsoleSync(context.Background(), ConsoleSyncOptions{
		FixtureOverride:  &fix,
		MaxConcepts:      10,
		VerifyLean:       true,
		ExportBundlePath: bundlePath,
		Home:             home,
		OutDir:           outDir,
		LakeDir:          "../../substrate",
		LeanBin:          leanBin,
		Chamber:          chamber,
	})
	if err != nil {
		t.Fatalf("RunConsoleSync live Lean: %v", err)
	}
	if rep.PromotedCount != 7 || rep.RejectedCount != 1 || rep.NonStandardAxioms != 0 || !rep.OpenConjectureHonesty {
		t.Fatalf("expected 7 promoted, 1 trap rejected, 0 non-std axioms: %+v", rep)
	}
	if rep.ExportedBundleSHA256 == "" || rep.DAGSyncHash == "" {
		t.Fatalf("expected exported bundle SHA256 and DAG sync hash: %+v", rep)
	}

	// Verify newly promoted Console concepts are immediately searchable via LocalPremiseIndex.
	idx, err := BuildLocalPremiseIndex(home, "../../substrate")
	if err != nil {
		t.Fatalf("BuildLocalPremiseIndex after sync: %v", err)
	}
	hits := idx.Search("console concept a62ababf17", 5)
	if len(hits.Results) == 0 || hits.Results[0].Source != "VERIFIED_LIBRARY" {
		t.Fatalf("expected harvested concept in VERIFIED_LIBRARY BM25 index, got %+v", hits)
	}

	// Delete original home and cold-audit the exported .tar.gz bundle!
	if err := os.RemoveAll(home); err != nil {
		t.Fatal(err)
	}
	auditRep, err := AuditBundle(context.Background(), AuditVerifyOptions{
		BundlePath: bundlePath,
		LakeDir:    "../../substrate",
		LeanBin:    leanBin,
		VerifyLean: true,
	})
	if err != nil || !auditRep.Verified || !auditRep.LeanRebuilt || auditRep.NonStandardAxioms != 0 || len(auditRep.ModulesVerified) != 7 {
		t.Fatalf("AuditBundle of console-sync bundle failed: err=%v rep=%+v", err, auditRep)
	}
}
