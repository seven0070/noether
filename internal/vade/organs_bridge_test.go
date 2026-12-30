package vade

import (
	"context"
	"crypto/ed25519"
	"crypto/rand"
	"crypto/sha256"
	"encoding/hex"
	"encoding/json"
	"net/http"
	"net/http/httptest"
	"os"
	"path/filepath"
	"strings"
	"testing"
)

func TestOrgansBridgeClientParityInboxAndEd25519(t *testing.T) {
	// 1. Allowlist & HTTPS enforcement.
	if _, err := NewOrgansClient("https://evil.example.com"); err == nil {
		t.Fatal("expected non-allowlisted host to be rejected")
	}
	if _, err := NewOrgansClient("http://noether-organs.apps.grok.bot"); err == nil {
		t.Fatal("expected plaintext http on non-loopback host to be rejected")
	}

	// 2. Stdlib Ed25519 attestation sign/verify & tamper rejection.
	pub, priv, err := ed25519.GenerateKey(rand.Reader)
	if err != nil {
		t.Fatal(err)
	}
	payload := "lean-true-intro|true|c8ba0794"
	sig := ed25519.Sign(priv, []byte(payload))
	att := OrgansAttestation{
		Schema:    "noether.attestation/v1",
		Kind:      "worker_result",
		Payload:   payload,
		PublicKey: hex.EncodeToString(pub),
		Signature: hex.EncodeToString(sig),
	}
	if ok, err := VerifyOrgansAttestation(att); !ok || err != nil {
		t.Fatalf("expected valid Ed25519 attestation to verify: ok=%v err=%v", ok, err)
	}
	badAtt := att
	badAtt.Payload += "|tampered"
	if ok, err := VerifyOrgansAttestation(badAtt); ok || err == nil {
		t.Fatal("expected tampered Ed25519 attestation to fail closed")
	}

	// 3. Mock Organs HTTPS server.
	srv := httptest.NewServer(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		w.Header().Set("Content-Type", "application/json")
		switch r.URL.Path {
		case "/api/status":
			_ = json.NewEncoder(w).Encode(OrgansStatusResponse{
				Frontiers: map[string]any{"collatz": "OPEN_UNSOLVED", "erdos_straus": "OPEN_UNSOLVED"},
				Leaderboard: []OrgansLeaderboardRow{
					{Agent: "live-api", Attempts: 1, K: 4, PassAt1: 1, PassAtK: 1, VerifiedLemmas: 1},
				},
			})
		case "/api/identity/sign":
			_ = json.NewEncoder(w).Encode(att)
		case "/api/swarm/step":
			_ = json.NewEncoder(w).Encode(OrgansSwarmStepResponse{OK: true, Attestation: att})
		default:
			w.WriteHeader(http.StatusNotFound)
		}
	}))
	defer srv.Close()

	// Seed quarantine with 1 item to verify durable inbox sync.
	home := t.TempDir()
	qs, err := OpenQuarantineStore(home)
	if err != nil {
		t.Fatal(err)
	}
	if err := qs.Put(ExternalItem{
		ID:         "arxiv-2301-00001",
		Kind:       "arxiv",
		Title:      "Sample Paper",
		Body:       "Unverified preprint body",
		URL:        "https://arxiv.org/abs/2301.00001",
		SourceHost: "arxiv.org",
	}); err != nil {
		t.Fatal(err)
	}

	dumpPath := filepath.Join(t.TempDir(), "premises.jsonl")
	outDir := t.TempDir()
	rep, err := RunOrgansSync(context.Background(), OrgansSyncOptions{
		BaseURL:          srv.URL,
		Offline:          false,
		VerifyLean:       false,
		DumpPremisesPath: dumpPath,
		Home:             home,
		OutDir:           outDir,
		LakeDir:          "../../substrate",
	})
	if err != nil {
		t.Fatalf("RunOrgansSync mock: %v", err)
	}
	if rep.ParityClosedCount != 4 || len(rep.ParityMatrix) != 4 || !rep.RemoteFrontiersHonest || !rep.OpenConjectureHonesty {
		t.Fatalf("unexpected parity report: %+v", rep)
	}
	if rep.InboxAdded != 1 || rep.InboxTotal != 1 {
		t.Fatalf("expected 1 durable inbox record synced, got added=%d total=%d", rep.InboxAdded, rep.InboxTotal)
	}
	items, err := ListInbox(home)
	if err != nil || len(items) != 1 || items[0].Label != ExternalUnverifiedLabel {
		t.Fatalf("unexpected inbox items: err=%v items=%+v", err, items)
	}
	// Idempotent second sync adds 0 duplicates.
	added2, total2, _, err := SyncQuarantineToInbox(home)
	if err != nil || added2 != 0 || total2 != 1 {
		t.Fatalf("expected idempotent sync (0 added, 1 total), got %d/%d err=%v", added2, total2, err)
	}

	// Verify DumpJSONL SHA-256 matches actual file bytes.
	rawDump, err := os.ReadFile(dumpPath)
	if err != nil {
		t.Fatal(err)
	}
	sum := sha256.Sum256(rawDump)
	if hex.EncodeToString(sum[:]) != rep.PremiseDumpSHA256 || rep.PremiseDumpCount < 150 {
		t.Fatalf("premise dump mismatch: count=%d sha=%s want=%s", rep.PremiseDumpCount, rep.PremiseDumpSHA256, hex.EncodeToString(sum[:]))
	}

	// Verify remote SOLVED claim fails closed.
	badSrv := httptest.NewServer(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		_ = json.NewEncoder(w).Encode(OrgansStatusResponse{
			Frontiers: map[string]any{"collatz": "SOLVED"},
		})
	}))
	defer badSrv.Close()
	if _, err := RunOrgansSync(context.Background(), OrgansSyncOptions{
		BaseURL:    badSrv.URL,
		VerifyLean: false,
		Home:       t.TempDir(),
	}); err == nil || !strings.Contains(err.Error(), "OPEN_UNSOLVED") {
		t.Fatalf("expected remote SOLVED claim to fail closed, got %v", err)
	}
}
