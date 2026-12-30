package vade

import (
	"bytes"
	"context"
	"encoding/json"
	"net/http"
	"path/filepath"
	"testing"
	"time"
)

func TestSwarmNetHeartbeatExpireAndRequeue(t *testing.T) {
	q, err := OpenDistJobQueue(filepath.Join(t.TempDir(), "q.jsonl"))
	if err != nil {
		t.Fatalf("OpenDistJobQueue: %v", err)
	}
	id, _, err := q.Enqueue(DistJob{GoalName: "g", Statement: "True", ToolchainID: "t", MaxRetries: 3})
	if err != nil {
		t.Fatalf("Enqueue: %v", err)
	}
	now := time.Now().UTC()
	job, _, ok, err := q.ClaimNext("worker-a", 80*time.Millisecond, now)
	if err != nil || !ok || job.JobID != id {
		t.Fatalf("ClaimNext: ok=%v err=%v job=%+v", ok, err, job)
	}
	until, err := q.Heartbeat(id, "worker-a", 200*time.Millisecond, now.Add(20*time.Millisecond))
	if err != nil {
		t.Fatalf("Heartbeat: %v", err)
	}
	if until == "" {
		t.Fatal("expected extended lease_until")
	}
	n, err := q.ExpireAndRequeue(now.Add(50 * time.Millisecond))
	if err != nil {
		t.Fatalf("ExpireAndRequeue early: %v", err)
	}
	if n != 0 {
		t.Fatalf("heartbeat should have kept lease alive, requeued=%d", n)
	}
	n, err = q.ExpireAndRequeue(now.Add(400 * time.Millisecond))
	if err != nil {
		t.Fatalf("ExpireAndRequeue: %v", err)
	}
	if n != 1 {
		t.Fatalf("expected 1 requeued lease, got %d", n)
	}
	jobs := q.Jobs()
	if len(jobs) != 1 || jobs[0].State != DistJobStateQueued {
		t.Fatalf("expected job requeued, got %+v", jobs)
	}
}

func TestSwarmNetCoordinatorWorkersCompleteBatchIncludingDeath(t *testing.T) {
	home := t.TempDir()
	queuePath := filepath.Join(home, "swarm-net", "dist_queue.jsonl")
	works := []SwarmNetWork{
		{GoalName: "n1", Statement: "True", ModuleName: "NetA", Source: "theorem n1 : True := trivial\n"},
		{GoalName: "n2", Statement: "True", ModuleName: "NetB", Source: "theorem n2 : True := trivial\n"},
		{GoalName: "n3", Statement: "True", ModuleName: "NetC", Source: "theorem n3 : True := trivial\n"},
		{GoalName: "n4", Statement: "True", ModuleName: "NetD", Source: "theorem n4 : True := trivial\n"},
	}
	exec := func(ctx context.Context, work SwarmNetWork, job DistJob) (DistJobArtifact, error) {
		art := DistJobArtifact{
			EpistemicStatus: "UNKNOWN",
			ProofBody:       work.Source,
			ElapsedMs:       1,
		}
		art.ArtifactHash = ComputeDistArtifactHash(art)
		return art, nil
	}
	ctx, cancel := context.WithTimeout(context.Background(), 15*time.Second)
	defer cancel()
	st, err := RunSwarmNetBatch(ctx, SwarmNetCoordinatorConfig{
		Home:      home,
		QueuePath: queuePath,
		Addr:      "127.0.0.1:0",
		LeaseTTL:  250 * time.Millisecond,
		Works:     works,
	}, 3, exec, "worker-00")
	if err != nil {
		t.Fatalf("RunSwarmNetBatch: %v", err)
	}
	if st.Stats.Verified != 4 {
		t.Fatalf("expected 4 verified jobs, got %+v", st.Stats)
	}
	if st.Stats.Failed != 0 {
		t.Fatalf("expected 0 failed jobs, got %+v", st.Stats)
	}
	if st.RequeuedExpired < 1 && st.Stats.ReclaimedLeases < 1 {
		t.Fatalf("expected at least one expired/reclaimed lease after worker death, status=%+v", st)
	}
	if !st.Merged {
		t.Fatal("expected merge back onto main")
	}
	if !st.OpenHonesty {
		t.Fatal("expected 12/12 OPEN_UNSOLVED honesty")
	}
	if st.MainBranchHead == "" {
		t.Fatal("expected main branch head after merge")
	}
}

func TestSwarmNetRejectsTamperedWorkerSignature(t *testing.T) {
	home := t.TempDir()
	ctx, cancel := context.WithTimeout(context.Background(), 8*time.Second)
	defer cancel()
	coord, err := StartSwarmNetCoordinator(ctx, SwarmNetCoordinatorConfig{
		Home:      home,
		QueuePath: filepath.Join(home, "q.jsonl"),
		Addr:      "127.0.0.1:0",
		LeaseTTL:  2 * time.Second,
		Works: []SwarmNetWork{
			{GoalName: "n1", Statement: "True", ModuleName: "NetA", Source: "theorem n1 : True := trivial\n"},
		},
	})
	if err != nil {
		t.Fatalf("StartSwarmNetCoordinator: %v", err)
	}
	defer coord.Close()

	key, err := GenerateIdentityKey("worker-x")
	if err != nil {
		t.Fatalf("GenerateIdentityKey: %v", err)
	}
	client := &http.Client{Timeout: 3 * time.Second}
	if err := swarmNetPostJSON(ctx, client, coord.URL()+"/v1/register", SwarmNetRegister{
		WorkerID:  "worker-x",
		PublicKey: key.PublicKey,
		KeyID:     key.KeyID,
	}, nil); err != nil {
		t.Fatalf("register: %v", err)
	}
	var lease SwarmNetLease
	if err := swarmNetPostJSON(ctx, client, coord.URL()+"/v1/lease", map[string]string{"worker_id": "worker-x"}, &lease); err != nil {
		t.Fatalf("lease: %v", err)
	}
	art := DistJobArtifact{EpistemicStatus: "UNKNOWN", ProofBody: "True"}
	art.ArtifactHash = ComputeDistArtifactHash(art)
	att, err := SignWorkerResultAttestation(key, "worker-x", lease.Job.JobID, art.ArtifactHash, lease.Job.JobID+"|"+art.ArtifactHash)
	if err != nil {
		t.Fatalf("sign: %v", err)
	}
	att.Signature = att.Signature[:len(att.Signature)-2] + "11"
	raw, _ := json.Marshal(SwarmNetSubmit{
		WorkerID:    "worker-x",
		JobID:       lease.Job.JobID,
		Artifact:    art,
		Attestation: att,
		PublicKey:   key.PublicKey,
		KeyID:       key.KeyID,
	})
	req, err := http.NewRequestWithContext(ctx, http.MethodPost, coord.URL()+"/v1/submit", bytes.NewReader(raw))
	if err != nil {
		t.Fatalf("new request: %v", err)
	}
	req.Header.Set("Content-Type", "application/json")
	resp, err := client.Do(req)
	if err != nil {
		t.Fatalf("submit: %v", err)
	}
	defer resp.Body.Close()
	if resp.StatusCode != http.StatusUnauthorized {
		t.Fatalf("expected 401 for tampered signature, got %d", resp.StatusCode)
	}
	st := coord.Status()
	if st.RejectedSigs < 1 {
		t.Fatalf("expected rejected signature counter, got %+v", st)
	}
	if st.Stats.Verified != 0 {
		t.Fatalf("tampered submit must not complete job, stats=%+v", st.Stats)
	}
}
