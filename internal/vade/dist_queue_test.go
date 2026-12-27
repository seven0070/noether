package vade

import (
	"bytes"
	"fmt"
	"os"
	"path/filepath"
	"strings"
	"sync"
	"testing"
	"time"
)

func TestDistQueueContentAddressedDedup(t *testing.T) {
	q, err := OpenDistJobQueue(filepath.Join(t.TempDir(), "queue.jsonl"))
	if err != nil {
		t.Fatalf("OpenDistJobQueue: %v", err)
	}

	job1 := DistJob{
		GoalName:     "add_comm_example",
		Statement:    "theorem add_comm_example (a b : Nat) : a + b = b + a",
		Domain:       "nat_arith",
		ToolchainID:  "lean-4.37.1",
		MaxLeanCalls: 6,
		MaxNodes:     12,
		Seed:         42,
	}
	id1, dup1, err := q.Enqueue(job1)
	if err != nil {
		t.Fatalf("Enqueue 1: %v", err)
	}
	if dup1 {
		t.Fatalf("expected first enqueue not to be duplicate")
	}
	if id1 == "" {
		t.Fatalf("expected non-empty job ID")
	}

	// Same job with whitespace variation in statement must deduplicate.
	job1Whitespace := job1
	job1Whitespace.Statement = "  theorem   add_comm_example (a b : Nat) :\n  a + b = b + a  "
	id2, dup2, err := q.Enqueue(job1Whitespace)
	if err != nil {
		t.Fatalf("Enqueue 2: %v", err)
	}
	if !dup2 {
		t.Fatalf("expected duplicate enqueue for canonicalized statement")
	}
	if id2 != id1 {
		t.Fatalf("expected identical JobID %q, got %q", id1, id2)
	}

	// Different seed produces distinct JobID.
	job2 := job1
	job2.Seed = 99
	id3, dup3, err := q.Enqueue(job2)
	if err != nil {
		t.Fatalf("Enqueue 3: %v", err)
	}
	if dup3 || id3 == id1 {
		t.Fatalf("expected distinct non-duplicate job for different seed")
	}

	st := q.Stats()
	if st.TotalJobs != 2 || st.Queued != 2 || st.DuplicateSubmits != 1 {
		t.Fatalf("unexpected stats: %+v", st)
	}
	if !q.ChainValid() {
		t.Fatalf("expected valid hash chain")
	}
}

func TestDistQueueExpiredLeaseReclamationAndWorkerCrashRecovery(t *testing.T) {
	q, err := OpenDistJobQueue(filepath.Join(t.TempDir(), "queue.jsonl"))
	if err != nil {
		t.Fatalf("OpenDistJobQueue: %v", err)
	}

	id1, _, err := q.Enqueue(DistJob{
		GoalName:     "crash_recover_goal",
		Statement:    "theorem crash_recover_goal : 2 + 2 = 4",
		ToolchainID:  "lean-4.37.1",
		MaxLeanCalls: 4,
		MaxNodes:     8,
		Seed:         1,
		MaxRetries:   2,
	})
	if err != nil {
		t.Fatalf("Enqueue: %v", err)
	}

	t0 := time.Date(2026, 12, 27, 10, 0, 0, 0, time.UTC)
	j1, reclaimed, ok, err := q.ClaimNext("worker-1", 50*time.Millisecond, t0)
	if err != nil || !ok || reclaimed {
		t.Fatalf("initial ClaimNext: job=%v reclaimed=%v ok=%v err=%v", j1, reclaimed, ok, err)
	}
	if j1.JobID != id1 || j1.AttemptCount != 1 || j1.LeaseOwner != "worker-1" {
		t.Fatalf("unexpected leased job: %+v", j1)
	}

	// Before lease expiry, another worker cannot claim it.
	if _, _, ok2, err := q.ClaimNext("worker-2", 50*time.Millisecond, t0.Add(20*time.Millisecond)); err != nil || ok2 {
		t.Fatalf("expected no claim before lease expiry, got ok=%v err=%v", ok2, err)
	}

	// Simulate worker-1 crash: after lease expires, worker-2 reclaims it.
	j2, reclaimed2, ok2, err := q.ClaimNext("worker-2", 50*time.Millisecond, t0.Add(60*time.Millisecond))
	if err != nil || !ok2 || !reclaimed2 {
		t.Fatalf("expected reclaimed claim, got job=%v reclaimed=%v ok=%v err=%v", j2, reclaimed2, ok2, err)
	}
	if j2.JobID != id1 || j2.AttemptCount != 2 || j2.LeaseOwner != "worker-2" {
		t.Fatalf("unexpected reclaimed job: %+v", j2)
	}

	// Stale worker-1 cannot complete the reclaimed job while worker-2 holds the lease.
	validArt := DistJobArtifact{
		EpistemicStatus: "PROVED",
		VerifiedByLean:  true,
		SoundnessPassed: true,
		Axioms:          "propext, Classical.choice, Quot.sound",
		ProofBody:       "by decide",
		ElapsedMs:       12,
	}
	if _, err := q.Complete(id1, "worker-1", validArt); err == nil {
		t.Fatalf("expected stale worker-1 completion to be rejected while worker-2 holds lease")
	}

	// Worker-2 completes cleanly.
	dup, err := q.Complete(id1, "worker-2", validArt)
	if err != nil || dup {
		t.Fatalf("worker-2 Complete: dup=%v err=%v", dup, err)
	}

	// Enqueue a second job with MaxRetries=2 and let both leases expire to verify lease_exhausted.
	id2, _, err := q.Enqueue(DistJob{
		GoalName:     "exhaust_goal",
		Statement:    "theorem exhaust_goal : 3 + 3 = 6",
		ToolchainID:  "lean-4.37.1",
		MaxLeanCalls: 4,
		MaxNodes:     8,
		Seed:         2,
		MaxRetries:   2,
	})
	if err != nil {
		t.Fatalf("Enqueue exhaust_goal: %v", err)
	}
	if _, _, ok, err := q.ClaimNext("w-a", 50*time.Millisecond, t0.Add(100*time.Millisecond)); err != nil || !ok {
		t.Fatalf("claim 1 for exhaust_goal failed: ok=%v err=%v", ok, err)
	}
	if _, reclaimed, ok, err := q.ClaimNext("w-b", 50*time.Millisecond, t0.Add(200*time.Millisecond)); err != nil || !ok || !reclaimed {
		t.Fatalf("reclaim 2 for exhaust_goal failed: reclaimed=%v ok=%v err=%v", reclaimed, ok, err)
	}
	// Third expiry hits MaxRetries (2) -> marked FAILED (lease_exhausted).
	if _, _, ok, err := q.ClaimNext("w-c", 50*time.Millisecond, t0.Add(300*time.Millisecond)); err != nil || ok {
		t.Fatalf("expected exhausted job not to be claimed, got ok=%v err=%v", ok, err)
	}

	st := q.Stats()
	if st.Verified != 1 || st.Failed != 1 || st.ReclaimedLeases != 2 {
		t.Fatalf("unexpected stats after recovery and exhaustion: %+v", st)
	}
	var foundExhausted bool
	for _, j := range q.Jobs() {
		if j.JobID == id2 {
			foundExhausted = j.State == DistJobStateFailed && j.LastError == "lease_exhausted"
		}
	}
	if !foundExhausted {
		t.Fatalf("expected job %q to be FAILED with lease_exhausted", id2)
	}
	if !q.ChainValid() {
		t.Fatalf("expected valid hash chain")
	}
}

func TestDistQueueDuplicateDeliveryAndConflictingStaleWrite(t *testing.T) {
	path := filepath.Join(t.TempDir(), "queue.jsonl")
	q, err := OpenDistJobQueue(path)
	if err != nil {
		t.Fatalf("OpenDistJobQueue: %v", err)
	}

	id, _, err := q.Enqueue(DistJob{
		GoalName:     "dup_delivery_goal",
		Statement:    "theorem dup_delivery_goal : 1 + 1 = 2",
		ToolchainID:  "lean-4.37.1",
		MaxLeanCalls: 4,
		MaxNodes:     8,
		Seed:         7,
	})
	if err != nil {
		t.Fatalf("Enqueue: %v", err)
	}
	if _, _, ok, err := q.ClaimNext("worker-1", time.Second, time.Now().UTC()); err != nil || !ok {
		t.Fatalf("ClaimNext: ok=%v err=%v", ok, err)
	}

	art := DistJobArtifact{
		EpistemicStatus: "PROVED",
		VerifiedByLean:  true,
		SoundnessPassed: true,
		Axioms:          "standard",
		ProofBody:       "by rfl",
		ElapsedMs:       15,
	}
	dup, err := q.Complete(id, "worker-1", art)
	if err != nil || dup {
		t.Fatalf("first Complete: dup=%v err=%v", dup, err)
	}

	eventsBefore, validBefore, err := VerifyDistQueueChain(path)
	if err != nil || !validBefore {
		t.Fatalf("VerifyDistQueueChain before dup: valid=%v err=%v", validBefore, err)
	}

	// Identical duplicate delivery must be idempotent and not append to log.
	dup2, err := q.Complete(id, "worker-1", art)
	if err != nil || !dup2 {
		t.Fatalf("duplicate Complete: dup=%v err=%v", dup2, err)
	}
	eventsAfter, validAfter, err := VerifyDistQueueChain(path)
	if err != nil || !validAfter {
		t.Fatalf("VerifyDistQueueChain after dup: valid=%v err=%v", validAfter, err)
	}
	if len(eventsAfter) != len(eventsBefore) {
		t.Fatalf("duplicate delivery mutated log length: before=%d after=%d", len(eventsBefore), len(eventsAfter))
	}

	// Conflicting stale write (different proof body) must return an error without mutating state.
	conflicting := art
	conflicting.ProofBody = "by omega"
	if dup3, err := q.Complete(id, "worker-2", conflicting); err == nil || dup3 {
		t.Fatalf("expected conflicting stale write to fail, got dup=%v err=%v", dup3, err)
	}

	st := q.Stats()
	if st.DuplicateCompletes != 1 || st.Verified != 1 {
		t.Fatalf("unexpected stats: %+v", st)
	}
	jobs := q.Jobs()
	if len(jobs) != 1 || jobs[0].Result == nil || jobs[0].Result.ProofBody != "by rfl" {
		t.Fatalf("stored result was unexpectedly mutated: %+v", jobs)
	}
}

func TestDistQueueRejectsUnverifiedArtifacts(t *testing.T) {
	q, err := OpenDistJobQueue(filepath.Join(t.TempDir(), "queue.jsonl"))
	if err != nil {
		t.Fatalf("OpenDistJobQueue: %v", err)
	}

	id, _, err := q.Enqueue(DistJob{
		GoalName:     "soundness_gate_goal",
		Statement:    "theorem soundness_gate_goal : True",
		ToolchainID:  "lean-4.37.1",
		MaxLeanCalls: 4,
		MaxNodes:     8,
		Seed:         11,
	})
	if err != nil {
		t.Fatalf("Enqueue: %v", err)
	}
	if _, _, ok, err := q.ClaimNext("worker-1", time.Second, time.Now().UTC()); err != nil || !ok {
		t.Fatalf("ClaimNext: ok=%v err=%v", ok, err)
	}

	cases := []struct {
		name string
		art  DistJobArtifact
	}{
		{
			name: "proved_without_lean",
			art: DistJobArtifact{
				EpistemicStatus: "PROVED",
				VerifiedByLean:  false,
				SoundnessPassed: true,
				Axioms:          "standard",
			},
		},
		{
			name: "proved_without_soundness",
			art: DistJobArtifact{
				EpistemicStatus: "PROVED",
				VerifiedByLean:  true,
				SoundnessPassed: false,
				Axioms:          "standard",
			},
		},
		{
			name: "proved_without_axioms",
			art: DistJobArtifact{
				EpistemicStatus: "PROVED",
				VerifiedByLean:  true,
				SoundnessPassed: true,
				Axioms:          "",
			},
		},
		{
			name: "refuted_without_lean",
			art: DistJobArtifact{
				EpistemicStatus: "REFUTED",
				VerifiedByLean:  false,
				Axioms:          "standard",
			},
		},
		{
			name: "refuted_without_axioms",
			art: DistJobArtifact{
				EpistemicStatus: "REFUTED",
				VerifiedByLean:  true,
				Axioms:          "   ",
			},
		},
		{
			name: "invalid_status",
			art: DistJobArtifact{
				EpistemicStatus: "MAYBE",
				VerifiedByLean:  true,
				SoundnessPassed: true,
				Axioms:          "standard",
			},
		},
	}

	for _, tc := range cases {
		if _, err := q.Complete(id, "worker-1", tc.art); err == nil {
			t.Fatalf("case %s: expected error, got nil", tc.name)
		}
	}

	// Job must still be LEASED after all rejected attempts.
	if st := q.Stats(); st.Leased != 1 || st.Verified != 0 {
		t.Fatalf("expected job to remain LEASED, got stats %+v", st)
	}

	// Valid REFUTED artifact (VerifiedByLean && Axioms != "") must succeed.
	refutedArt := DistJobArtifact{
		EpistemicStatus: "REFUTED",
		VerifiedByLean:  true,
		Axioms:          "standard",
		Counterexample:  "n = 0",
		ElapsedMs:       9,
	}
	if dup, err := q.Complete(id, "worker-1", refutedArt); err != nil || dup {
		t.Fatalf("valid REFUTED Complete failed: dup=%v err=%v", dup, err)
	}
}

func TestDistQueueCrashReloadAndTamperRejection(t *testing.T) {
	path := filepath.Join(t.TempDir(), "queue.jsonl")
	q, err := OpenDistJobQueue(path)
	if err != nil {
		t.Fatalf("OpenDistJobQueue: %v", err)
	}

	t0 := time.Date(2026, 12, 27, 11, 0, 0, 0, time.UTC)
	id1, _, err := q.Enqueue(DistJob{
		GoalName:     "persist_proved",
		Statement:    "theorem persist_proved : 0 + 1 = 1",
		ToolchainID:  "lean-4.37.1",
		MaxLeanCalls: 4,
		MaxNodes:     8,
		Seed:         1,
	})
	if err != nil {
		t.Fatalf("Enqueue 1: %v", err)
	}
	id2, _, err := q.Enqueue(DistJob{
		GoalName:     "persist_failed",
		Statement:    "theorem persist_failed : 1 = 2",
		ToolchainID:  "lean-4.37.1",
		MaxLeanCalls: 4,
		MaxNodes:     8,
		Seed:         2,
	})
	if err != nil {
		t.Fatalf("Enqueue 2: %v", err)
	}

	// Claim id1, let expire, reclaim, and complete.
	if _, _, ok, err := q.ClaimNext("w1", 20*time.Millisecond, t0); err != nil || !ok {
		t.Fatalf("ClaimNext 1: ok=%v err=%v", ok, err)
	}
	if _, reclaimed, ok, err := q.ClaimNext("w2", 20*time.Millisecond, t0.Add(50*time.Millisecond)); err != nil || !ok || !reclaimed {
		t.Fatalf("ClaimNext reclaim: reclaimed=%v ok=%v err=%v", reclaimed, ok, err)
	}
	if _, err := q.Complete(id1, "w2", DistJobArtifact{
		EpistemicStatus: "PROVED",
		VerifiedByLean:  true,
		SoundnessPassed: true,
		Axioms:          "standard",
		ProofBody:       "by rfl",
	}); err != nil {
		t.Fatalf("Complete id1: %v", err)
	}

	// Claim and fail id2.
	if _, _, ok, err := q.ClaimNext("w2", 20*time.Millisecond, t0.Add(60*time.Millisecond)); err != nil || !ok {
		t.Fatalf("ClaimNext id2: ok=%v err=%v", ok, err)
	}
	if err := q.Fail(id2, "w2", "budget_exceeded"); err != nil {
		t.Fatalf("Fail id2: %v", err)
	}

	// Simulate process restart / crash-reload from disk.
	reloaded, err := OpenDistJobQueue(path)
	if err != nil {
		t.Fatalf("OpenDistJobQueue reload: %v", err)
	}
	if !reloaded.ChainValid() {
		t.Fatalf("expected reloaded queue chain to be valid")
	}
	st := reloaded.Stats()
	if st.TotalJobs != 2 || st.Verified != 1 || st.Failed != 1 || st.ReclaimedLeases != 1 {
		t.Fatalf("unexpected reloaded stats: %+v", st)
	}

	// 1-byte tamper in persisted JSONL must be rejected by VerifyDistQueueChain and OpenDistJobQueue.
	raw, err := os.ReadFile(path)
	if err != nil {
		t.Fatalf("ReadFile: %v", err)
	}
	idx := bytes.Index(raw, []byte("budget_exceeded"))
	if idx < 0 {
		t.Fatalf("expected budget_exceeded in queue file")
	}
	tampered := make([]byte, len(raw))
	copy(tampered, raw)
	tampered[idx] = 'B' // 1-byte tamper: "budget_exceeded" -> "Budget_exceeded"
	if err := os.WriteFile(path, tampered, 0o644); err != nil {
		t.Fatalf("WriteFile tampered: %v", err)
	}

	_, valid, err := VerifyDistQueueChain(path)
	if err != nil {
		t.Fatalf("VerifyDistQueueChain returned unexpected parse error: %v", err)
	}
	if valid {
		t.Fatalf("expected VerifyDistQueueChain to reject 1-byte tampered log")
	}
	if _, err := OpenDistJobQueue(path); err == nil || !strings.Contains(err.Error(), "hash-chain") {
		t.Fatalf("expected OpenDistJobQueue to reject tampered log, got: %v", err)
	}
}

func TestDistQueueConcurrentWorkersRace(t *testing.T) {
	q, err := OpenDistJobQueue(filepath.Join(t.TempDir(), "race_queue.jsonl"))
	if err != nil {
		t.Fatalf("OpenDistJobQueue: %v", err)
	}

	const numJobs = 16
	for i := 0; i < numJobs; i++ {
		if _, _, err := q.Enqueue(DistJob{
			GoalName:     fmt.Sprintf("goal_%d", i),
			Statement:    fmt.Sprintf("theorem goal_%d : %d = %d", i, i, i),
			ToolchainID:  "lean-4.37.1",
			MaxLeanCalls: 4,
			MaxNodes:     8,
			Seed:         int64(i + 1),
		}); err != nil {
			t.Fatalf("Enqueue %d: %v", i, err)
		}
	}

	var wg sync.WaitGroup
	errCh := make(chan error, 64)
	for w := 0; w < 4; w++ {
		wg.Add(1)
		workerID := fmt.Sprintf("worker-%d", w)
		go func() {
			defer wg.Done()
			for {
				job, _, ok, err := q.ClaimNext(workerID, 5*time.Second, time.Now().UTC())
				if err != nil {
					errCh <- err
					return
				}
				if !ok {
					return
				}
				if _, err := q.Complete(job.JobID, workerID, DistJobArtifact{
					EpistemicStatus: "PROVED",
					VerifiedByLean:  true,
					SoundnessPassed: true,
					Axioms:          "standard",
					ProofBody:       "by rfl",
				}); err != nil {
					errCh <- err
					return
				}
			}
		}()
	}
	wg.Wait()
	close(errCh)
	for err := range errCh {
		t.Fatalf("concurrent worker error: %v", err)
	}

	st := q.Stats()
	if st.TotalJobs != numJobs || st.Verified != numJobs || st.Failed != 0 {
		t.Fatalf("unexpected concurrent stats: %+v", st)
	}
	if !q.ChainValid() {
		t.Fatalf("expected valid hash chain after concurrent execution")
	}
}
