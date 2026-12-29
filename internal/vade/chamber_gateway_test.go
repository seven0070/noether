package vade

import (
	"os"
	"bytes"
	"context"
	"encoding/json"
	"net/http"
	"net/http/httptest"
	"os/exec"
	"path/filepath"
	"testing"
	"time"
)

func TestChamberGatewayConfigValidation(t *testing.T) {
	if err := ValidateChamberGatewayConfig(ChamberGatewayConfig{Addr: "127.0.0.1:8767", Token: ""}); err == nil {
		t.Fatal("expected empty token to be rejected")
	}
	if err := ValidateChamberGatewayConfig(ChamberGatewayConfig{Addr: "0.0.0.0:8767", Token: "secret", AllowNonLoopback: false}); err == nil {
		t.Fatal("expected non-loopback addr without AllowNonLoopback to be rejected")
	}
	if err := ValidateChamberGatewayConfig(ChamberGatewayConfig{Addr: "0.0.0.0:8767", Token: "secret", AllowNonLoopback: true}); err != nil {
		t.Fatalf("expected non-loopback addr with AllowNonLoopback=true to pass, got %v", err)
	}
	if err := ValidateChamberGatewayConfig(ChamberGatewayConfig{Addr: "127.0.0.1:8767", Token: "secret"}); err != nil {
		t.Fatalf("expected loopback addr with token to pass, got %v", err)
	}
	if err := ValidateChamberGatewayConfig(ChamberGatewayConfig{Addr: "localhost:8767", Token: "secret"}); err != nil {
		t.Fatalf("expected localhost addr with token to pass, got %v", err)
	}
	if err := ValidateChamberGatewayConfig(ChamberGatewayConfig{Addr: "bad-addr", Token: "secret"}); err == nil {
		t.Fatal("expected malformed addr to be rejected")
	}
}

func TestChamberGatewayHeadMasterEdicts(t *testing.T) {
	edicts := DefaultHeadMasterEdicts()
	want := []string{
		"deploy_verification_guild",
		"research_sprint",
		"festival_of_rest",
		"climate_shield",
		"austerity",
		"open_frontier",
	}
	if len(edicts) != len(want) {
		t.Fatalf("edicts count=%d, want %d", len(edicts), len(want))
	}
	base := DefaultTimeChamberSettings()
	for i, name := range want {
		if edicts[i].Name != name {
			t.Fatalf("edict[%d]=%q, want %q", i, edicts[i].Name, name)
		}
		next, applied, err := ApplyHeadMasterEdict(name, base)
		if err != nil {
			t.Fatalf("ApplyHeadMasterEdict(%q): %v", name, err)
		}
		if applied.Name != name {
			t.Fatalf("applied name=%q, want %q", applied.Name, name)
		}
		if next.TimeDilation < 1 || next.StaminaDrainPerDay <= 0 || next.GrowthPctPerDay <= 0 {
			t.Fatalf("edict %q produced invalid settings: %+v", name, next)
		}
	}
	if _, _, err := ApplyHeadMasterEdict("unknown_edict", base); err == nil {
		t.Fatal("expected unknown edict to return error")
	}
}

func TestChamberGatewayAuthCORSAndApprovalGate(t *testing.T) {
	const token = "unit-test-token-42"
	const origin = "https://noether-time-chamber.apps.grok.bot"
	handler := NewChamberGatewayHandler(ChamberGatewayConfig{
		AllowedOrigin:        origin,
		Token:                token,
		RequireHumanApproval: true,
		Timeout:              15 * time.Second,
	})
	srv := httptest.NewServer(handler)
	defer srv.Close()
	client := srv.Client()

	// CORS preflight
	optReq, _ := http.NewRequest(http.MethodOptions, srv.URL+"/dispatch", nil)
	optResp, err := client.Do(optReq)
	if err != nil {
		t.Fatalf("OPTIONS /dispatch: %v", err)
	}
	_ = optResp.Body.Close()
	if optResp.StatusCode != http.StatusNoContent {
		t.Fatalf("OPTIONS status=%d, want 204", optResp.StatusCode)
	}
	if got := optResp.Header.Get("Access-Control-Allow-Origin"); got != origin {
		t.Fatalf("CORS Allow-Origin=%q, want %q", got, origin)
	}

	// Unauthenticated /dispatch -> 401
	unauthReq, _ := http.NewRequest(http.MethodPost, srv.URL+"/dispatch", bytes.NewReader([]byte(`{"profession":"Security Engineer","action_kind":"verify"}`)))
	unauthResp, err := client.Do(unauthReq)
	if err != nil {
		t.Fatalf("unauth POST /dispatch: %v", err)
	}
	_ = unauthResp.Body.Close()
	if unauthResp.StatusCode != http.StatusUnauthorized {
		t.Fatalf("unauth POST status=%d, want 401", unauthResp.StatusCode)
	}

	// Unauthenticated /status -> 401
	stUnauth, err := client.Get(srv.URL + "/status")
	if err != nil {
		t.Fatalf("unauth GET /status: %v", err)
	}
	_ = stUnauth.Body.Close()
	if stUnauth.StatusCode != http.StatusUnauthorized {
		t.Fatalf("unauth GET /status=%d, want 401", stUnauth.StatusCode)
	}

	// Wrong token via X-Noether-Token -> 401
	badReq, _ := http.NewRequest(http.MethodPost, srv.URL+"/dispatch", bytes.NewReader([]byte(`{"profession":"Security Engineer","action_kind":"verify"}`)))
	badReq.Header.Set("X-Noether-Token", "wrong-token")
	badResp, err := client.Do(badReq)
	if err != nil {
		t.Fatalf("bad token POST /dispatch: %v", err)
	}
	_ = badResp.Body.Close()
	if badResp.StatusCode != http.StatusUnauthorized {
		t.Fatalf("bad token POST status=%d, want 401", badResp.StatusCode)
	}

	// Approval gate blocks publish, external_write, and spend without HumanApproved=true
	for _, kind := range []string{"publish", "external_write", "spend"} {
		body, _ := json.Marshal(ChamberDispatchRequest{
			TaskID:        "gate-" + kind,
			Profession:    "Security Engineer",
			ActionKind:    kind,
			HumanApproved: false,
		})
		req, _ := http.NewRequest(http.MethodPost, srv.URL+"/dispatch", bytes.NewReader(body))
		req.Header.Set("Authorization", "Bearer "+token)
		req.Header.Set("Content-Type", "application/json")
		resp, err := client.Do(req)
		if err != nil {
			t.Fatalf("POST %s: %v", kind, err)
		}
		var out ChamberDispatchResponse
		_ = json.NewDecoder(resp.Body).Decode(&out)
		_ = resp.Body.Close()
		if resp.StatusCode != http.StatusForbidden {
			t.Fatalf("action %q status=%d, want 403", kind, resp.StatusCode)
		}
		if out.Status != "APPROVAL_REQUIRED" || !out.RequiresHumanApproval || out.Promoted {
			t.Fatalf("action %q unexpected response: %+v", kind, out)
		}
	}

	// Ledger must remain empty and intact after refused approval-gated actions.
	ledReq, _ := http.NewRequest(http.MethodGet, srv.URL+"/ledger", nil)
	ledReq.Header.Set("X-Noether-Token", token)
	ledResp, err := client.Do(ledReq)
	if err != nil {
		t.Fatalf("GET /ledger: %v", err)
	}
	var ledBody struct {
		Intact       bool `json:"intact"`
		EntriesCount int  `json:"entries_count"`
	}
	_ = json.NewDecoder(ledResp.Body).Decode(&ledBody)
	_ = ledResp.Body.Close()
	if !ledBody.Intact || ledBody.EntriesCount != 0 {
		t.Fatalf("expected intact empty ledger after 403 refusals, got intact=%v count=%d", ledBody.Intact, ledBody.EntriesCount)
	}

	// Forbidden token in Proof Engineer dispatch is rejected and appended to ledger.
	trapBody, _ := json.Marshal(ChamberDispatchRequest{
		TaskID:     "trap-001",
		Profession: "Proof Engineer",
		ActionKind: "verify",
		ProofBody:  "theorem bad : False := by sorry",
	})
	trapReq, _ := http.NewRequest(http.MethodPost, srv.URL+"/dispatch", bytes.NewReader(trapBody))
	trapReq.Header.Set("Authorization", "Bearer "+token)
	trapReq.Header.Set("Content-Type", "application/json")
	trapResp, err := client.Do(trapReq)
	if err != nil {
		t.Fatalf("POST sorry trap: %v", err)
	}
	var trapOut ChamberDispatchResponse
	_ = json.NewDecoder(trapResp.Body).Decode(&trapOut)
	_ = trapResp.Body.Close()
	if trapResp.StatusCode != http.StatusOK || trapOut.Status != "REJECTED" || trapOut.Promoted || !trapOut.LedgerIntact {
		t.Fatalf("unexpected sorry trap response: code=%d resp=%+v", trapResp.StatusCode, trapOut)
	}

	// Verify all 10 open conjectures strictly OPEN_UNSOLVED on /status.
	stReq, _ := http.NewRequest(http.MethodGet, srv.URL+"/status", nil)
	stReq.Header.Set("Authorization", "Bearer "+token)
	stResp, err := client.Do(stReq)
	if err != nil {
		t.Fatalf("GET /status: %v", err)
	}
	var stBody struct {
		OpenConjectureHonesty  bool              `json:"open_conjecture_honesty"`
		OpenConjectureStatuses map[string]string `json:"open_conjecture_statuses"`
	}
	_ = json.NewDecoder(stResp.Body).Decode(&stBody)
	_ = stResp.Body.Close()
	if !stBody.OpenConjectureHonesty || len(stBody.OpenConjectureStatuses) != 10 {
		t.Fatalf("expected 10 honest open conjectures, got honesty=%v count=%d", stBody.OpenConjectureHonesty, len(stBody.OpenConjectureStatuses))
	}
	for _, name := range []string{"erdos_straus", "collatz", "beal", "odd_perfect", "brocard", "goldbach", "twin_primes", "legendre", "fermat_primes", "mersenne_primes"} {
		if stBody.OpenConjectureStatuses[name] != "OPEN_UNSOLVED" {
			t.Fatalf("conjecture %q=%q, want OPEN_UNSOLVED", name, stBody.OpenConjectureStatuses[name])
		}
	}
}

func TestChamberGatewayPhase4DemoLiveLean(t *testing.T) {
	if testing.Short() || os.Getenv("NOETHER_FAST_TESTS") == "1" {
		t.Skip("skipping live Lean 4 test in short/fast mode")
	}
	leanBin, err := exec.LookPath("lean")
	if err != nil {
		t.Skip("lean not found in PATH; skipping live Phase 4 gateway demo test")
	}
	repoRoot := filepath.Join("..", "..")
	outDir := t.TempDir()

	rep, err := RunChamberPhase4Demo(context.Background(), ChamberGatewayConfig{
		SubjectRoot:          repoRoot,
		OutDir:               outDir,
		LeanBin:              leanBin,
		LakeDir:              filepath.Join(repoRoot, "substrate"),
		RequireHumanApproval: true,
		Timeout:              90 * time.Second,
	})
	if err != nil {
		t.Fatalf("RunChamberPhase4Demo: %v", err)
	}
	if rep.Phase != string(ChamberPhaseLiveNoether) {
		t.Fatalf("phase=%q, want %q", rep.Phase, ChamberPhaseLiveNoether)
	}
	if !rep.AllSoundnessGatesPassed {
		t.Fatalf("expected AllSoundnessGatesPassed=true, got report: %+v", rep)
	}
	if !rep.FermatMersenneVerified || !rep.SorryTrapRejected || !rep.SubjectUntouched || !rep.OpenConjectureHonesty {
		t.Fatalf("invariant failed: fermat=%v sorry=%v untouched=%v honesty=%v",
			rep.FermatMersenneVerified, rep.SorryTrapRejected, rep.SubjectUntouched, rep.OpenConjectureHonesty)
	}
	if rep.EdictsCount != 6 || !rep.UnauthBlocked401 || !rep.PublishApprovalBlocked403 {
		t.Fatalf("security gates failed: edicts=%d 401=%v 403=%v",
			rep.EdictsCount, rep.UnauthBlocked401, rep.PublishApprovalBlocked403)
	}
	if !rep.LedgerIntact || !rep.TamperCheckDetected || rep.LedgerEntries < 6 {
		t.Fatalf("ledger failed: intact=%v tamper=%v entries=%d",
			rep.LedgerIntact, rep.TamperCheckDetected, rep.LedgerEntries)
	}
}
