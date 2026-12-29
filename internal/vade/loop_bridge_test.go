package vade

import (
	"bytes"
	"context"
	"encoding/json"
	"math"
	"net/http"
	"net/http/httptest"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"
	"time"
)

func TestLoopBridgeWallDiagnoserAndComputeScheduler(t *testing.T) {
	// 1. Counterexample wall: missing n >= 1 guard.
	diagGuard := DiagnoseLoopWall(LoopWallInput{
		GoalName:       "collatz_even_strict_descent_unguarded",
		Statement:      "∀ n : Nat, (if n % 2 = 0 then n / 2 else 3 * n + 1) < n ∨ n % 2 = 1",
		Domain:         "collatz",
		Counterexample: "n = 0",
		FailureCount:   1,
	})
	if diagGuard.FailureMode != "counterexample_missing_guard" {
		t.Fatalf("expected counterexample_missing_guard, got %q", diagGuard.FailureMode)
	}
	if len(diagGuard.RefinedHypotheses) == 0 || !strings.Contains(diagGuard.RefinedHypotheses[0].Statement, "n ≥ 1") {
		t.Fatalf("expected refined hypothesis with n ≥ 1 guard, got %+v", diagGuard.RefinedHypotheses)
	}
	if len(diagGuard.SubLemmas) == 0 {
		t.Fatalf("expected non-empty sub_lemmas for missing guard wall")
	}
	if !strings.Contains(strings.ToLower(diagGuard.Notes), "untrusted") {
		t.Fatalf("expected untrusted epistemic note, got %q", diagGuard.Notes)
	}

	// 2. Counterexample wall: geomSum 5 (2*k+1) % 4 = 2 failing at k = 1.
	diagGeom := DiagnoseLoopWall(LoopWallInput{
		GoalName:       "odd_perfect_geom_sum_5_mod4_naive",
		Statement:      "∀ k : Nat, geomSum 5 (2 * k + 1) % 4 = 2",
		Domain:         "odd_perfect",
		Counterexample: "k = 1",
		FailureCount:   1,
	})
	if diagGeom.FailureMode != "counterexample_congruence_refinement" {
		t.Fatalf("expected counterexample_congruence_refinement, got %q", diagGeom.FailureMode)
	}
	if len(diagGeom.RefinedHypotheses) == 0 || !strings.Contains(diagGeom.RefinedHypotheses[0].Statement, "4 * k + 1") {
		t.Fatalf("expected 4 * k + 1 refinement, got %+v", diagGeom.RefinedHypotheses)
	}
	if len(diagGeom.SubLemmas) == 0 {
		t.Fatalf("expected sub_lemma for geomSum 5 mod 4")
	}

	// 3. Blocking residue wall: Erdős–Straus Mordell-hard residues mod 840.
	diagES := DiagnoseLoopWall(LoopWallInput{
		GoalName:         "erdos_straus_mod840_cover",
		Statement:        "∀ n : Nat, n ≥ 2 → ∃ x y z : Nat, 4 * x * y * z = n * (y * z + x * z + x * y)",
		Domain:           "erdos_straus",
		BlockingModulus:  840,
		BlockingResidues: []int{1, 121, 169, 289, 361, 529},
	})
	if diagES.FailureMode != "blocking_residue_quadratic_obstruction" {
		t.Fatalf("expected blocking_residue_quadratic_obstruction, got %q", diagES.FailureMode)
	}
	if len(diagES.SubLemmas) == 0 || len(diagES.RefinedHypotheses) == 0 {
		t.Fatalf("expected sub_lemmas and refined_hypotheses for erdos_straus wall")
	}
	if !strings.Contains(diagES.Notes, "all_squares=true") || !strings.Contains(diagES.Notes, "all_mod24_eq1=true") {
		t.Fatalf("expected quadratic & mod-24 structural diagnosis in notes, got %q", diagES.Notes)
	}

	// 4. Blocking residue wall: Collatz mod 32768 and Beal mod 9.
	diagCollatz := DiagnoseLoopWall(LoopWallInput{
		GoalName:         "collatz_mod32768_stopping",
		Statement:        "collatz stopping density mod 32768",
		Domain:           "collatz",
		BlockingModulus:  32768,
		BlockingResidues: []int{27, 31, 47, 63, 71},
	})
	if diagCollatz.FailureMode != "blocking_residue_density_barrier" {
		t.Fatalf("expected blocking_residue_density_barrier, got %q", diagCollatz.FailureMode)
	}
	diagBeal := DiagnoseLoopWall(LoopWallInput{
		GoalName:         "beal_mod9_coprime",
		Statement:        "beal coprime mod 9 obstruction",
		Domain:           "beal",
		BlockingModulus:  9,
		BlockingResidues: []int{1, 4, 7},
	})
	if diagBeal.FailureMode != "blocking_residue_modular_obstruction" {
		t.Fatalf("expected blocking_residue_modular_obstruction, got %q", diagBeal.FailureMode)
	}

	// 5. Compute-rate scheduler over default verified frontier observations.
	obs := DefaultFrontierComputeObservations()
	for _, frontier := range []string{"erdos_straus", "collatz", "odd_perfect", "beal", "brocard"} {
		if len(obs[frontier]) == 0 {
			t.Fatalf("missing default observations for frontier %q", frontier)
		}
	}
	decisions := ScheduleLoopCompute(obs)
	if len(decisions) != 5 {
		t.Fatalf("expected 5 compute decisions, got %d", len(decisions))
	}
	for _, dec := range decisions {
		if dec.Action == "" || dec.NextFamily == "" || dec.Reason == "" {
			t.Fatalf("incomplete compute decision: %+v", dec)
		}
		rates := dec.Rates[dec.Frontier]
		if len(rates) == 0 {
			t.Fatalf("missing rates for decision %+v", dec)
		}
		for _, r := range rates {
			wantRate := r.Gain / r.CPUSeconds
			if math.Abs(r.Rate-wantRate) > 1e-5 {
				t.Fatalf("frontier %s scale %s rate mismatch: got %f, want %f", dec.Frontier, r.Scale, r.Rate, wantRate)
			}
			if r.GainPerArtifact <= 0 {
				t.Fatalf("expected positive GainPerArtifact for %s/%s, got %f", dec.Frontier, r.Scale, r.GainPerArtifact)
			}
		}
	}
}

func TestLoopBridgeSyncAndRoundTripLiveLean(t *testing.T) {
	if testing.Short() || os.Getenv("NOETHER_FAST_TESTS") == "1" {
		t.Skip("skipping live Lean 4 test in short/fast mode")
	}
	leanBin, err := exec.LookPath("lean")
	if err != nil {
		t.Skip("lean not installed on PATH; skipping live Lean loop-sync test")
	}

	subjectDir := t.TempDir()
	if err := os.WriteFile(filepath.Join(subjectDir, "README.md"), []byte("# Noether Loop Subject Fixture\n"), 0o644); err != nil {
		t.Fatalf("write fixture readme: %v", err)
	}
	if err := os.WriteFile(filepath.Join(subjectDir, "sample.go"), []byte("package sample\n\nfunc Identity(x int) int { return x }\n"), 0o644); err != nil {
		t.Fatalf("write fixture go file: %v", err)
	}

	outDir := filepath.Join(t.TempDir(), "loop_out")
	ctx, cancel := context.WithTimeout(context.Background(), 2*time.Minute)
	defer cancel()

	rep, err := RunNoetherLoopSync(ctx, LoopSyncOptions{
		SubjectRoot: subjectDir,
		OutDir:      outDir,
		Generations: 2,
		LeanBin:     leanBin,
		Timeout:     45 * time.Second,
	})
	if err != nil {
		t.Fatalf("RunNoetherLoopSync failed: %v", err)
	}

	if rep.GenerationsRun != 2 {
		t.Fatalf("expected GenerationsRun=2, got %d", rep.GenerationsRun)
	}
	if rep.ProvedCount <= 0 {
		t.Fatalf("expected ProvedCount > 0, got %d", rep.ProvedCount)
	}
	if rep.RefutedCount < 2 {
		t.Fatalf("expected RefutedCount >= 2, got %d", rep.RefutedCount)
	}
	if rep.WallsDiagnosed < 2 {
		t.Fatalf("expected WallsDiagnosed >= 2, got %d", rep.WallsDiagnosed)
	}
	if rep.RefinedProvedCount < 2 {
		t.Fatalf("expected RefinedProvedCount >= 2, got %d", rep.RefinedProvedCount)
	}
	if !rep.GrowOriginalUntouched {
		t.Fatalf("expected GrowOriginalUntouched=true")
	}
	if !rep.AllSoundnessGatesPassed {
		t.Fatalf("expected AllSoundnessGatesPassed=true (proved=%d refuted=%d walls=%d refined=%d lib=%d)",
			rep.ProvedCount, rep.RefutedCount, rep.WallsDiagnosed, rep.RefinedProvedCount, rep.LibraryCount)
	}
	if !rep.OpenConjectureHonesty {
		t.Fatalf("expected OpenConjectureHonesty=true")
	}
	for _, name := range []string{"erdos_straus", "collatz", "beal", "odd_perfect", "brocard"} {
		if got := rep.OpenConjectureStatuses[name]; got != "OPEN_UNSOLVED" {
			t.Fatalf("expected open conjecture %q to be OPEN_UNSOLVED, got %q", name, got)
		}
	}
	if len(rep.ExportedFiles) != 5 {
		t.Fatalf("expected 5 exported interchange files, got %d: %v", len(rep.ExportedFiles), rep.ExportedFiles)
	}
	for _, f := range rep.ExportedFiles {
		info, err := os.Stat(f)
		if err != nil || info.Size() == 0 {
			t.Fatalf("expected non-empty exported file %q, err=%v", f, err)
		}
	}
	if len(rep.ManifestSHA256) != 64 {
		t.Fatalf("expected 64-char SHA-256 manifest hash, got %q", rep.ManifestSHA256)
	}
	if _, err := os.Stat(rep.ManifestPath); err != nil {
		t.Fatalf("expected manifest file at %q: %v", rep.ManifestPath, err)
	}

	// Verify round-trip import of exported Noether Loop interchange bundle.
	bundle, err := ImportNoetherLoopBundle(outDir)
	if err != nil {
		t.Fatalf("ImportNoetherLoopBundle failed: %v", err)
	}
	if len(bundle.Conjectures) < 7 {
		t.Fatalf("expected >= 7 pending conjectures in bundle, got %d", len(bundle.Conjectures))
	}
	if len(bundle.Library) != rep.LibraryCount || len(bundle.Library) < 7 {
		t.Fatalf("expected library round-trip count %d (>=7), got %d", rep.LibraryCount, len(bundle.Library))
	}
	libNames := make(map[string]bool, len(bundle.Library))
	for _, rec := range bundle.Library {
		libNames[rec.Name] = true
	}
	for _, conj := range bundle.Conjectures {
		if libNames[conj.Name] {
			t.Fatalf("pending conjecture %q overlaps already-proved library.jsonl", conj.Name)
		}
	}
	if len(bundle.Strategies) != rep.StrategyCount || len(bundle.Strategies) == 0 {
		t.Fatalf("expected strategy round-trip count %d (>0), got %d", rep.StrategyCount, len(bundle.Strategies))
	}
	if bundle.Plan == nil || len(bundle.Plan.Commands) < 2 {
		t.Fatalf("expected valid plan.json with CLI commands, got %+v", bundle.Plan)
	}
	joinedCmds := strings.Join(bundle.Plan.Commands, "\n")
	if !strings.Contains(joinedCmds, "noether vade lean-prove --conjectures=") {
		t.Fatalf("expected lean-prove command in plan.json, got %q", joinedCmds)
	}
	if !strings.Contains(joinedCmds, "noether vade grow --action=status --state=") {
		t.Fatalf("expected grow status command in plan.json, got %q", joinedCmds)
	}
}

func TestLoopBridgeKernelHTTPServer(t *testing.T) {
	// 1. Security config validation: empty token & non-loopback guard.
	if _, err := NewLoopKernelHandler(LoopKernelConfig{Addr: "127.0.0.1:8766", Token: ""}); err == nil {
		t.Fatalf("expected error for empty auth token")
	}
	if _, err := NewLoopKernelHandler(LoopKernelConfig{Addr: "0.0.0.0:8766", Token: "secret-token", AllowNonLoopback: false}); err == nil {
		t.Fatalf("expected error for non-loopback addr without AllowNonLoopback")
	}
	if _, err := ValidateLoopKernelConfig(LoopKernelConfig{Addr: "0.0.0.0:8766", Token: "secret-token", AllowNonLoopback: true}); err != nil {
		t.Fatalf("expected non-loopback addr to pass when AllowNonLoopback=true: %v", err)
	}

	const testToken = "noether-loop-test-token-55"
	const testOrigin = "https://noether-loop.apps.grok.bot"
	handler, err := NewLoopKernelHandler(LoopKernelConfig{
		Addr:          "127.0.0.1:8766",
		AllowedOrigin: testOrigin,
		Token:         testToken,
		LeanBin:       "lean",
		Timeout:       30 * time.Second,
	})
	if err != nil {
		t.Fatalf("NewLoopKernelHandler failed: %v", err)
	}

	srv := httptest.NewServer(handler)
	defer srv.Close()
	client := srv.Client()

	// 2. Unauthorized requests: missing token & wrong token -> 401.
	resp, err := client.Get(srv.URL + "/health")
	if err != nil {
		t.Fatalf("GET /health (no auth): %v", err)
	}
	resp.Body.Close()
	if resp.StatusCode != http.StatusUnauthorized {
		t.Fatalf("expected 401 without token, got %d", resp.StatusCode)
	}

	reqWrong, _ := http.NewRequest(http.MethodGet, srv.URL+"/health", nil)
	reqWrong.Header.Set("Authorization", "Bearer wrong-token")
	resp, err = client.Do(reqWrong)
	if err != nil {
		t.Fatalf("GET /health (wrong auth): %v", err)
	}
	resp.Body.Close()
	if resp.StatusCode != http.StatusUnauthorized {
		t.Fatalf("expected 401 with wrong token, got %d", resp.StatusCode)
	}

	// 3. CORS preflight OPTIONS -> 204 with strict origin header.
	reqOpt, _ := http.NewRequest(http.MethodOptions, srv.URL+"/verify", nil)
	reqOpt.Header.Set("Origin", testOrigin)
	resp, err = client.Do(reqOpt)
	if err != nil {
		t.Fatalf("OPTIONS /verify: %v", err)
	}
	resp.Body.Close()
	if resp.StatusCode != http.StatusNoContent {
		t.Fatalf("expected 204 on OPTIONS preflight, got %d", resp.StatusCode)
	}
	if got := resp.Header.Get("Access-Control-Allow-Origin"); got != testOrigin {
		t.Fatalf("expected Access-Control-Allow-Origin %q, got %q", testOrigin, got)
	}

	// 4. GET /health with valid Bearer token -> 200.
	reqHealth, _ := http.NewRequest(http.MethodGet, srv.URL+"/health", nil)
	reqHealth.Header.Set("Authorization", "Bearer "+testToken)
	resp, err = client.Do(reqHealth)
	if err != nil {
		t.Fatalf("GET /health: %v", err)
	}
	var healthBody map[string]string
	if err := json.NewDecoder(resp.Body).Decode(&healthBody); err != nil {
		resp.Body.Close()
		t.Fatalf("decode /health: %v", err)
	}
	resp.Body.Close()
	if resp.StatusCode != http.StatusOK || healthBody["status"] != "ok" || healthBody["mode"] != "live_kernel" {
		t.Fatalf("unexpected /health response: code=%d body=%+v", resp.StatusCode, healthBody)
	}

	// 5. POST /verify with valid pure-core Lean 4 proof -> verified=true, soundness_passed=true.
	if _, leanErr := exec.LookPath("lean"); leanErr == nil {
		validPayload, _ := json.Marshal(LoopVerifyRequest{
			Name:      "loop_bridge_smoke_add_comm",
			Statement: "∀ a b : Nat, a + b = b + a",
			ProofBody: "by intro a b; omega",
		})
		reqVerify, _ := http.NewRequest(http.MethodPost, srv.URL+"/verify", bytes.NewReader(validPayload))
		reqVerify.Header.Set("X-Noether-Token", testToken)
		reqVerify.Header.Set("Content-Type", "application/json")
		resp, err = client.Do(reqVerify)
		if err != nil {
			t.Fatalf("POST /verify (valid): %v", err)
		}
		var validResp LoopVerifyResponse
		if err := json.NewDecoder(resp.Body).Decode(&validResp); err != nil {
			resp.Body.Close()
			t.Fatalf("decode /verify valid: %v", err)
		}
		resp.Body.Close()
		if resp.StatusCode != http.StatusOK || !validResp.Verified || !validResp.SoundnessPassed {
			t.Fatalf("expected valid proof to pass kernel & soundness gate, got code=%d resp=%+v", resp.StatusCode, validResp)
		}
	} else {
		t.Log("lean not installed on PATH; skipping live /verify positive proof check")
	}

	// 6. POST /verify rejects `sorry` and `axiom`.
	for _, badCase := range []struct {
		label string
		req   LoopVerifyRequest
	}{
		{
			label: "sorry",
			req: LoopVerifyRequest{
				Name:      "bad_sorry",
				Statement: "∀ n : Nat, n = n + 1",
				ProofBody: "by sorry",
			},
		},
		{
			label: "axiom",
			req: LoopVerifyRequest{
				Name:   "bad_axiom",
				Source: "axiom bogus : False\ntheorem bad_axiom : False := bogus\n",
			},
		},
	} {
		payload, _ := json.Marshal(badCase.req)
		reqBad, _ := http.NewRequest(http.MethodPost, srv.URL+"/verify", bytes.NewReader(payload))
		reqBad.Header.Set("Authorization", "Bearer "+testToken)
		reqBad.Header.Set("Content-Type", "application/json")
		resp, err := client.Do(reqBad)
		if err != nil {
			t.Fatalf("POST /verify (%s): %v", badCase.label, err)
		}
		var badResp LoopVerifyResponse
		if err := json.NewDecoder(resp.Body).Decode(&badResp); err != nil {
			resp.Body.Close()
			t.Fatalf("decode /verify (%s): %v", badCase.label, err)
		}
		resp.Body.Close()
		if badResp.Verified || badResp.SoundnessPassed {
			t.Fatalf("expected /verify to reject %s, got %+v", badCase.label, badResp)
		}
	}

	// 7. POST /diagnose returns valid LoopWallDiagnosis.
	diagPayload, _ := json.Marshal(LoopWallInput{
		GoalName:         "erdos_straus_wall_http",
		Statement:        "erdos straus mod 840",
		Domain:           "erdos_straus",
		BlockingModulus:  840,
		BlockingResidues: []int{1, 121, 169, 289, 361, 529},
	})
	reqDiag, _ := http.NewRequest(http.MethodPost, srv.URL+"/diagnose", bytes.NewReader(diagPayload))
	reqDiag.Header.Set("Authorization", "Bearer "+testToken)
	reqDiag.Header.Set("Content-Type", "application/json")
	resp, err = client.Do(reqDiag)
	if err != nil {
		t.Fatalf("POST /diagnose: %v", err)
	}
	var diagResp LoopWallDiagnosis
	if err := json.NewDecoder(resp.Body).Decode(&diagResp); err != nil {
		resp.Body.Close()
		t.Fatalf("decode /diagnose: %v", err)
	}
	resp.Body.Close()
	if resp.StatusCode != http.StatusOK || diagResp.FailureMode != "blocking_residue_quadratic_obstruction" || len(diagResp.SubLemmas) == 0 {
		t.Fatalf("unexpected /diagnose response: code=%d resp=%+v", resp.StatusCode, diagResp)
	}
}
