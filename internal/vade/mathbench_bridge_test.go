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

func TestMathBenchClientAndSyncMockAndOffline(t *testing.T) {
	// Allowlist must reject non-allowlisted hosts and non-HTTPS remote URLs.
	if _, err := NewMathBenchClient("https://evil.example.com"); err == nil {
		t.Fatal("expected allowlist rejection for evil.example.com")
	}
	if _, err := NewMathBenchClient("http://mathbench.apps.grok.bot"); err == nil {
		t.Fatal("expected non-HTTPS rejection for remote host")
	}

	mux := http.NewServeMux()
	mux.HandleFunc("/api/status", func(w http.ResponseWriter, r *http.Request) {
		_ = json.NewEncoder(w).Encode(map[string]any{
			"ok":               true,
			"name":             "mathbench",
			"ready":            false,
			"installing":       false,
			"phase":            "waiting",
			"leanSessionsOpen": false,
			"capabilities": []map[string]any{
				{"id": "erdos", "name": "teorth/erdosproblems target list", "available": true, "reason": "problems.yaml is loaded"},
			},
			"jobs": map[string]any{"active": 0, "queued": 0, "concurrency": 2, "cap": 16},
		})
	})
	mux.HandleFunc("/api/capabilities", func(w http.ResponseWriter, r *http.Request) {
		_ = json.NewEncoder(w).Encode(map[string]any{
			"capabilities": []map[string]any{
				{"id": "erdos", "name": "teorth/erdosproblems target list", "available": true},
			},
			"jobs": map[string]any{"active": 0, "queued": 0, "concurrency": 2, "cap": 16},
		})
	})
	mux.HandleFunc("/api/problems/tags", func(w http.ResponseWriter, r *http.Request) {
		_ = json.NewEncoder(w).Encode(map[string]any{
			"total": 1221,
			"tags": []map[string]any{
				{"tag": "number theory", "count": 576},
				{"tag": "unit fractions", "count": 49},
			},
		})
	})
	mux.HandleFunc("/api/problems", func(w http.ResponseWriter, r *http.Request) {
		if r.URL.Query().Get("tag") != "unit fractions" || r.URL.Query().Get("open") != "1" {
			http.Error(w, "unexpected query", http.StatusBadRequest)
			return
		}
		_ = json.NewEncoder(w).Encode(map[string]any{
			"total": 2,
			"items": []map[string]any{
				{
					"number":         "242",
					"prize":          "no",
					"informalStatus": "open",
					"formalStatus":   "",
					"status":         "open",
					"tags":           []string{"number theory", "unit fractions"},
					"oeis":           []string{},
					"comments":       nil,
					"url":            "https://www.erdosproblems.com/242",
				},
				{
					"number":         "310",
					"prize":          "$500",
					"informalStatus": "open",
					"status":         "open",
					"tags":           []string{"unit fractions"},
					"url":            "https://www.erdosproblems.com/310",
				},
			},
		})
	})
	mux.HandleFunc("/api/leaderboard", func(w http.ResponseWriter, r *http.Request) {
		_ = json.NewEncoder(w).Encode(map[string]any{"leaderboard": []any{}, "note": "core-Lean only"})
	})
	mux.HandleFunc("/api/results", func(w http.ResponseWriter, r *http.Request) {
		_ = json.NewEncoder(w).Encode(map[string]any{"results": []any{}})
	})
	srv := httptest.NewServer(mux)
	defer srv.Close()

	home := t.TempDir()
	outDir := filepath.Join(t.TempDir(), "out")
	rep, err := RunMathBenchSync(context.Background(), MathBenchSyncOptions{
		BaseURL:    srv.URL,
		Tag:        "unit fractions",
		OpenOnly:   true,
		Limit:      10,
		VerifyLean: false,
		Home:       home,
		OutDir:     outDir,
	})
	if err != nil {
		t.Fatalf("mock RunMathBenchSync failed: %v", err)
	}
	if rep.SourceMode != "LIVE_HTTPS" || rep.CatalogTotal != 1221 || rep.SyncedTargetsCount != 2 || rep.InboxAdded != 2 {
		t.Fatalf("unexpected sync report: %+v", rep)
	}
	if !rep.OpenConjectureHonesty || rep.OpenConjecturesCount != 12 {
		t.Fatalf("honesty flags broken: %+v", rep)
	}

	// Re-running must deduplicate inbox records.
	rep2, err := RunMathBenchSync(context.Background(), MathBenchSyncOptions{
		Offline:    true,
		Tag:        "unit fractions",
		OpenOnly:   true,
		VerifyLean: false,
		Home:       home,
	})
	if err != nil {
		t.Fatalf("offline RunMathBenchSync failed: %v", err)
	}
	if rep2.SourceMode != "OFFLINE_FIXTURE" || rep2.InboxTotal != 2 {
		t.Fatalf("expected offline fixture with deduplicated inbox total=2, got %+v", rep2)
	}
	items, err := ListInbox(home)
	if err != nil {
		t.Fatalf("ListInbox failed: %v", err)
	}
	for _, it := range items {
		if it.Label != ExternalUnverifiedLabel {
			t.Fatalf("expected EXTERNAL_UNVERIFIED label, got %q", it.Label)
		}
	}

	// Verify leaderboard hash-chain integrity and tamper detection.
	lbHome := t.TempDir()
	if _, err := AppendMathBenchLeaderboardResult(lbHome, MathBenchVerifiedResult{
		SessionID:  "mb-1",
		AgentLabel: "noether",
		Statement:  "1 + 1 = 2",
		Tactics:    []string{"rfl"},
		Axioms:     []string{},
	}); err != nil {
		t.Fatalf("append leaderboard failed: %v", err)
	}
	lb, err := ReadMathBenchLeaderboard(lbHome)
	if err != nil || !lb.ChainOK || lb.Total != 1 || lb.PerAgent["noether"] != 1 {
		t.Fatalf("unexpected leaderboard summary: %+v err=%v", lb, err)
	}
	// Tamper with leaderboard file and verify ChainOK flips to false.
	raw, err := os.ReadFile(MathBenchLeaderboardPath(lbHome))
	if err != nil {
		t.Fatal(err)
	}
	tampered := strings.Replace(string(raw), "1 + 1 = 2", "1 + 1 = 3", 1)
	if err := os.WriteFile(MathBenchLeaderboardPath(lbHome), []byte(tampered), 0o644); err != nil {
		t.Fatal(err)
	}
	lbBad, err := ReadMathBenchLeaderboard(lbHome)
	if err != nil || lbBad.ChainOK {
		t.Fatalf("expected tampered chain detection (ChainOK=false), got %+v err=%v", lbBad, err)
	}
}

func TestMathBenchInputGuardRejectsUnsafe(t *testing.T) {
	badInputs := []string{
		"",
		"1 + 1 = 2\n#eval 1",
		"#eval 42",
		"native_decide",
		"sorry",
		"axiom bad : False",
		"IO.println \"x\"",
		"run_cmd pure ()",
		"run_tac pure ()",
		"pickle obj",
		"unpickle obj",
		"import Mathlib",
	}
	for _, bad := range badInputs {
		if err := ValidateMathBenchInput(bad, "tactic"); err == nil {
			t.Errorf("expected ValidateMathBenchInput to reject %q", bad)
		}
	}
	if err := ValidateMathBenchInput("∀ n : Nat, n + 0 = n", "statement"); err != nil {
		t.Fatalf("unexpected rejection of valid statement: %v", err)
	}

	// Axiom output gate must reject compiler-trust and sorry axioms.
	for _, badOut := range []string{
		"'noether_mb_goal' depends on axioms: [Lean.ofReduceBool]",
		"'noether_mb_goal' depends on axioms: [Lean.trustCompiler]",
		"'noether_mb_goal' depends on axioms: [sorryAx]",
	} {
		if _, err := VerifyLeanAxiomOutput(badOut, mbGoalTheoremName); err == nil {
			t.Errorf("expected axiom gate to reject %q", badOut)
		}
	}
}

func TestMathBenchLiveSessionAndAutomate(t *testing.T) {
	if testing.Short() || os.Getenv("NOETHER_FAST_TESTS") == "1" {
		t.Skip("skipping live Lean 4.37.1 MathBench test under -short / NOETHER_FAST_TESTS=1")
	}
	leanBin, err := exec.LookPath("lean")
	if err != nil {
		t.Skip("lean not found on PATH")
	}
	home := t.TempDir()
	ctx := context.Background()

	sess, err := StartMathBenchSession(ctx, MathBenchSessionStartRequest{
		AgentLabel: "noether-test",
		Statement:  "∀ n : Nat, n + 0 = n",
		Home:       home,
		LeanBin:    leanBin,
	})
	if err != nil {
		t.Fatalf("StartMathBenchSession failed: %v", err)
	}
	if len(sess.RemainingGoals) == 0 || sess.Solved {
		t.Fatalf("expected unsolved initial goal, got %+v", sess)
	}

	// Invalid tactic must fail without mutating accepted tactics.
	sessAfterBad, _, err := ApplyMathBenchTactic(ctx, MathBenchTacticRequest{
		SessionID: sess.ID,
		Tactic:    "rfl",
		Home:      home,
		LeanBin:   leanBin,
	})
	if err == nil {
		t.Fatal("expected invalid tactic rfl on ∀ n, n + 0 = n to fail")
	}
	if len(sessAfterBad.AcceptedTactics) != 0 {
		t.Fatalf("expected accepted tactics untouched after bad tactic, got %v", sessAfterBad.AcceptedTactics)
	}

	// Apply intro n -> remaining goal still open.
	sess, step, err := ApplyMathBenchTactic(ctx, MathBenchTacticRequest{
		SessionID: sess.ID,
		Tactic:    "intro n",
		Home:      home,
		LeanBin:   leanBin,
	})
	if err != nil || !step.OK || step.Solved || len(sess.AcceptedTactics) != 1 {
		t.Fatalf("intro n step failed: sess=%+v step=%+v err=%v", sess, step, err)
	}

	// Apply exact Nat.add_zero n -> solved, then backtrack -> unsolved again.
	sess, step, err = ApplyMathBenchTactic(ctx, MathBenchTacticRequest{
		SessionID: sess.ID,
		Tactic:    "exact Nat.add_zero n",
		Home:      home,
		LeanBin:   leanBin,
	})
	if err != nil || !step.Solved || len(sess.AcceptedTactics) != 2 {
		t.Fatalf("exact step failed: sess=%+v step=%+v err=%v", sess, step, err)
	}
	sess, err = BacktrackMathBenchSession(ctx, home, sess.ID, "", leanBin)
	if err != nil || sess.Solved || len(sess.AcceptedTactics) != 1 {
		t.Fatalf("backtrack failed: sess=%+v err=%v", sess, err)
	}

	// Re-apply and finish with cold #print axioms check.
	sess, _, err = ApplyMathBenchTactic(ctx, MathBenchTacticRequest{
		SessionID: sess.ID,
		Tactic:    "exact Nat.add_zero n",
		Home:      home,
		LeanBin:   leanBin,
	})
	if err != nil {
		t.Fatalf("re-apply failed: %v", err)
	}
	sess, rec, err := FinishMathBenchSession(ctx, home, sess.ID, "", leanBin)
	if err != nil || !sess.Verified || rec == nil {
		t.Fatalf("FinishMathBenchSession failed: sess=%+v rec=%+v err=%v", sess, rec, err)
	}

	// Core automation on 1 + 1 = 2.
	autoRec, err := AutomateMathBenchGoal(ctx, MathBenchAutomateRequest{
		AgentLabel: "noether-test",
		Statement:  "1 + 1 = 2",
		Home:       home,
		LeanBin:    leanBin,
	})
	if err != nil || autoRec == nil {
		t.Fatalf("AutomateMathBenchGoal failed: %v", err)
	}
	lb, err := ReadMathBenchLeaderboard(home)
	if err != nil || !lb.ChainOK || lb.Total != 2 || lb.PerAgent["noether-test"] != 2 {
		t.Fatalf("unexpected leaderboard after live session + automate: %+v err=%v", lb, err)
	}
}
