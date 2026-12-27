package vade

import (
	"context"
	"encoding/json"
	"net/http"
	"net/http/httptest"
	"os"
	"strings"
	"sync/atomic"
	"testing"
	"time"
)

func TestDistRunnerFaultTolerantLiveLean(t *testing.T) {
	leanBin := findLeanBinary(t)
	outDir := t.TempDir()

	rep, err := RunDistributedSearch(context.Background(), NewLemmaLibrary(), DistRunConfig{
		OutDir:                    outDir,
		LeanBin:                   leanBin,
		Workers:                   3,
		LeaseTTL:                  120 * time.Millisecond,
		MaxRetries:                3,
		MaxLeanCallsPerJob:        6,
		MaxNodesPerJob:            12,
		Seed:                      42,
		Goals:                     DefaultDistClusterFixture(),
		SimulateWorkerCrashOnce:   true,
		SimulateDuplicateDelivery: true,
	})
	if err != nil {
		t.Fatalf("RunDistributedSearch: %v", err)
	}

	if rep.TotalJobs != 6 {
		t.Fatalf("TotalJobs = %d, want 6", rep.TotalJobs)
	}
	if rep.DeduplicatedSubmits != 2 {
		t.Fatalf("DeduplicatedSubmits = %d, want 2", rep.DeduplicatedSubmits)
	}
	if rep.ReclaimedLeases < 1 {
		t.Fatalf("ReclaimedLeases = %d, want >= 1", rep.ReclaimedLeases)
	}
	if rep.DuplicateDeliveriesIgnored < 1 {
		t.Fatalf("DuplicateDeliveriesIgnored = %d, want >= 1", rep.DuplicateDeliveriesIgnored)
	}
	if rep.VerifiedProved != 5 {
		t.Fatalf("VerifiedProved = %d, want 5", rep.VerifiedProved)
	}
	if rep.VerifiedRefuted != 1 {
		t.Fatalf("VerifiedRefuted = %d, want 1", rep.VerifiedRefuted)
	}
	if rep.FailedJobs != 0 {
		t.Fatalf("FailedJobs = %d, want 0", rep.FailedJobs)
	}
	if rep.IndependentKernelAudits != 6 {
		t.Fatalf("IndependentKernelAudits = %d, want 6", rep.IndependentKernelAudits)
	}
	if !rep.QueueChainValid {
		t.Fatalf("QueueChainValid = false, want true")
	}

	events, valid, err := VerifyDistQueueChain(rep.QueueFile)
	if err != nil || !valid || len(events) == 0 {
		t.Fatalf("VerifyDistQueueChain(%q): valid=%v len=%d err=%v", rep.QueueFile, valid, len(events), err)
	}

	reclaimedSeen := false
	for _, j := range rep.Jobs {
		if j.State != DistJobStateVerified || j.Result == nil {
			t.Fatalf("job %s not VERIFIED: state=%q result=%+v err=%q", j.GoalName, j.State, j.Result, j.LastError)
		}
		if !j.Result.VerifiedByLean || !j.Result.SoundnessPassed || strings.TrimSpace(j.Result.Axioms) == "" {
			t.Fatalf("job %s failed kernel/soundness audit invariants: %+v", j.GoalName, j.Result)
		}
		if gotHash := ComputeDistArtifactHash(*j.Result); j.Result.ArtifactHash != gotHash {
			t.Fatalf("job %s artifact hash mismatch: got %q want %q", j.GoalName, j.Result.ArtifactHash, gotHash)
		}
		if j.AttemptCount >= 2 {
			reclaimedSeen = true
		}
	}
	if !reclaimedSeen {
		t.Fatalf("expected at least one job with AttemptCount >= 2 after simulated worker crash")
	}

	raw, err := os.ReadFile(rep.ReportPath)
	if err != nil {
		t.Fatalf("read report %q: %v", rep.ReportPath, err)
	}
	var decoded DistRunReport
	if err := json.Unmarshal(raw, &decoded); err != nil {
		t.Fatalf("unmarshal report JSON: %v", err)
	}
	if decoded.VerifiedProved != 5 || decoded.VerifiedRefuted != 1 || !decoded.QueueChainValid {
		t.Fatalf("decoded report mismatch: %+v", decoded)
	}
}

func TestDistRunnerWithBloodComputeMock(t *testing.T) {
	leanBin := findLeanBinary(t)
	outDir := t.TempDir()

	var submitHits atomic.Int32
	var pollHits atomic.Int32
	srv := httptest.NewServer(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		w.Header().Set("Content-Type", "application/json")
		switch r.URL.Path {
		case "/api/command":
			submitHits.Add(1)
			_ = json.NewEncoder(w).Encode(map[string]any{
				"commandId": "cmd-mock-math-01",
				"status":    "queued",
			})
		case "/api/result":
			n := pollHits.Add(1)
			if n == 1 {
				_ = json.NewEncoder(w).Encode(map[string]any{
					"commandId": "cmd-mock-math-01",
					"status":    "running",
				})
				return
			}
			_ = json.NewEncoder(w).Encode(map[string]any{
				"commandId": "cmd-mock-math-01",
				"status":    "completed",
				"primes":    168,
			})
		default:
			http.NotFound(w, r)
		}
	}))
	defer srv.Close()

	client := NewBloodComputeClient(srv.URL, "room-demo", "key-demo")
	goals := []ExpertGoal{
		{
			Name:      "dist_blood_true_add",
			Domain:    "linear_arithmetic",
			Statement: "∀ x y : Nat, x + y = y + x",
		},
		{
			Name:      "dist_blood_false_trap",
			Domain:    "algebra",
			Statement: "∀ n : Nat, n + 2 = n",
		},
	}

	rep, err := RunDistributedSearch(context.Background(), NewLemmaLibrary(), DistRunConfig{
		OutDir:             outDir,
		LeanBin:            leanBin,
		Workers:            2,
		LeaseTTL:           15 * time.Second,
		MaxRetries:         2,
		MaxLeanCallsPerJob: 4,
		MaxNodesPerJob:     8,
		Seed:               7,
		Goals:              goals,
		BloodClient:        client,
		BloodMathLimit:     1000,
		BloodMathSwarms:    1,
	})
	if err != nil {
		t.Fatalf("RunDistributedSearch with BloodCompute mock: %v", err)
	}

	if submitHits.Load() < 1 || pollHits.Load() < 2 {
		t.Fatalf("expected BloodCompute submit+poll traffic, got submit=%d poll=%d", submitHits.Load(), pollHits.Load())
	}
	if !rep.BloodScreenApplied {
		t.Fatalf("BloodScreenApplied = false, want true (status=%q)", rep.BloodScreenStatus)
	}
	if !strings.HasPrefix(rep.BloodScreenStatus, PruningHeuristic+":") {
		t.Fatalf("BloodScreenStatus = %q, want prefix %q", rep.BloodScreenStatus, PruningHeuristic+":")
	}
	if rep.VerifiedProved != 1 || rep.VerifiedRefuted != 1 || rep.FailedJobs != 0 {
		t.Fatalf("unexpected counts: proved=%d refuted=%d failed=%d", rep.VerifiedProved, rep.VerifiedRefuted, rep.FailedJobs)
	}
	if rep.IndependentKernelAudits != 2 {
		t.Fatalf("IndependentKernelAudits = %d, want 2", rep.IndependentKernelAudits)
	}
	if !rep.QueueChainValid {
		t.Fatalf("QueueChainValid = false, want true")
	}
	for _, j := range rep.Jobs {
		if j.Result == nil || !j.Result.VerifiedByLean || !j.Result.SoundnessPassed {
			t.Fatalf("job %s was not independently Lean-kernel verified: %+v", j.GoalName, j.Result)
		}
		if !strings.Contains(j.Result.BloodScreenNote, PruningHeuristic) {
			t.Fatalf("job %s BloodScreenNote = %q, want heuristic tag %q", j.GoalName, j.Result.BloodScreenNote, PruningHeuristic)
		}
	}
}
