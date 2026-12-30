package vade

import (
	"bytes"
	"context"
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"net"
	"net/http"
	"os"
	"path/filepath"
	"strings"
	"sync"
	"time"
)

const (
	swarmNetSchema          = "noether.swarm-net/v1"
	swarmNetMaxBodyBytes    = 1 << 20
	swarmNetReadHeaderTO    = 10 * time.Second
	swarmNetDefaultLeaseTTL = 15 * time.Second
	swarmNetExpireEvery     = 50 * time.Millisecond
)

// SwarmNetWork is one Lean verification job fanned out to a remote worker.
type SwarmNetWork struct {
	JobID      string `json:"job_id"`
	GoalName   string `json:"goal_name"`
	Statement  string `json:"statement"`
	Domain     string `json:"domain,omitempty"`
	ModuleName string `json:"module_name,omitempty"`
	Source     string `json:"source,omitempty"`
	MaxRetries int    `json:"max_retries,omitempty"`
}

// SwarmNetLease is returned to a worker that successfully leased a job.
type SwarmNetLease struct {
	Job        DistJob      `json:"job"`
	Work       SwarmNetWork `json:"work"`
	LeaseUntil string       `json:"lease_until"`
	WorkerID   string       `json:"worker_id"`
}

// SwarmNetSubmit is a signed worker result.
type SwarmNetSubmit struct {
	WorkerID    string             `json:"worker_id"`
	JobID       string             `json:"job_id"`
	Artifact    DistJobArtifact    `json:"artifact"`
	Attestation *SignedAttestation `json:"attestation"`
	PublicKey   string             `json:"public_key"`
	KeyID       string             `json:"key_id"`
}

// SwarmNetHeartbeat extends an active lease.
type SwarmNetHeartbeat struct {
	WorkerID string `json:"worker_id"`
	JobID    string `json:"job_id"`
}

// SwarmNetRegister binds a worker identity to the coordinator.
type SwarmNetRegister struct {
	WorkerID  string `json:"worker_id"`
	PublicKey string `json:"public_key"`
	KeyID     string `json:"key_id"`
}

// SwarmNetStatus is a coordinator snapshot.
type SwarmNetStatus struct {
	Schema          string         `json:"schema"`
	Stats           DistQueueStats `json:"stats"`
	Registered      int            `json:"registered_workers"`
	RequeuedExpired int            `json:"requeued_expired"`
	RejectedSigs    int            `json:"rejected_signatures"`
	Merged          bool           `json:"merged"`
	MainBranchHead  string         `json:"main_branch_head,omitempty"`
	OpenHonesty     bool           `json:"open_conjecture_honesty"`
}

// SwarmNetExecutor runs one leased job on a worker. Tests inject a deterministic stub.
type SwarmNetExecutor func(ctx context.Context, work SwarmNetWork, job DistJob) (DistJobArtifact, error)

// SwarmNetCoordinatorConfig configures the HTTP lease coordinator.
type SwarmNetCoordinatorConfig struct {
	Home       string
	QueuePath  string
	Addr       string
	LeaseTTL   time.Duration
	LakeDir    string
	LeanBin    string
	VerifyLean bool
	Works      []SwarmNetWork
}

// SwarmNetCoordinator leases Lean verification jobs over net/http.
type SwarmNetCoordinator struct {
	cfg        SwarmNetCoordinatorConfig
	queue      *DistJobQueue
	works      map[string]SwarmNetWork
	workers    map[string]SwarmNetRegister
	mu         sync.Mutex
	requeued   int
	rejected   int
	merged     bool
	mainHead   string
	httpServer *http.Server
	listener   net.Listener
	cancel     context.CancelFunc
	wg         sync.WaitGroup
}

// SwarmNetWorkerConfig configures a remote (or loopback) worker process/goroutine.
type SwarmNetWorkerConfig struct {
	CoordURL      string
	WorkerID      string
	Identity      *IdentityKey
	LeaseTTL      time.Duration
	Heartbeat     time.Duration
	Executor      SwarmNetExecutor
	DieAfterLease bool
	Client        *http.Client
}

// Heartbeat extends LeaseUntil for a job owned by workerID.
func (q *DistJobQueue) Heartbeat(jobID, workerID string, leaseTTL time.Duration, now time.Time) (string, error) {
	if q == nil {
		return "", errors.New("vade: nil DistJobQueue")
	}
	workerID = strings.TrimSpace(workerID)
	jobID = strings.TrimSpace(jobID)
	if workerID == "" || jobID == "" {
		return "", errors.New("vade: heartbeat requires worker_id and job_id")
	}
	if leaseTTL <= 0 {
		leaseTTL = swarmNetDefaultLeaseTTL
	}
	if now.IsZero() {
		now = time.Now().UTC()
	} else {
		now = now.UTC()
	}

	q.mu.Lock()
	defer q.mu.Unlock()

	j, ok := q.jobs[jobID]
	if !ok || j == nil {
		return "", fmt.Errorf("vade: unknown job %q", jobID)
	}
	if j.State != DistJobStateLeased {
		return "", fmt.Errorf("vade: cannot heartbeat job %q in state %q", jobID, j.State)
	}
	if j.LeaseOwner != workerID {
		return "", fmt.Errorf("vade: heartbeat lease owner mismatch for job %q (owner=%q caller=%q)", jobID, j.LeaseOwner, workerID)
	}
	until, ok := dqParseTimestamp(j.LeaseUntil)
	if ok && now.After(until) {
		return "", fmt.Errorf("vade: cannot heartbeat expired lease for job %q", jobID)
	}

	next := dqCloneJob(j)
	next.LeaseUntil = now.Add(leaseTTL).Format(time.RFC3339Nano)
	ev := DistQueueEvent{
		EventType: DistEventLeased,
		JobID:     jobID,
		WorkerID:  workerID,
		Job:       dqCloneJob(next),
		Timestamp: now.Format(time.RFC3339Nano),
	}
	if err := q.dqAppendEventLocked(ev); err != nil {
		return "", err
	}
	q.jobs[jobID] = next
	return next.LeaseUntil, nil
}

// ExpireAndRequeue returns expired leases to QUEUED so another worker can claim them.
func (q *DistJobQueue) ExpireAndRequeue(now time.Time) (int, error) {
	if q == nil {
		return 0, errors.New("vade: nil DistJobQueue")
	}
	if now.IsZero() {
		now = time.Now().UTC()
	} else {
		now = now.UTC()
	}

	q.mu.Lock()
	defer q.mu.Unlock()

	n := 0
	for _, id := range q.order {
		j := q.jobs[id]
		if j == nil || j.State != DistJobStateLeased {
			continue
		}
		until, ok := dqParseTimestamp(j.LeaseUntil)
		if !ok || !now.After(until) {
			continue
		}
		if j.AttemptCount >= j.MaxRetries {
			next := dqCloneJob(j)
			next.State = DistJobStateFailed
			next.LeaseOwner = ""
			next.LeaseUntil = ""
			next.LastError = "lease_exhausted"
			ev := DistQueueEvent{
				EventType: DistEventFailed,
				JobID:     next.JobID,
				WorkerID:  j.LeaseOwner,
				Job:       dqCloneJob(next),
				ErrorMsg:  "lease_exhausted",
				Timestamp: now.Format(time.RFC3339Nano),
			}
			if err := q.dqAppendEventLocked(ev); err != nil {
				return n, err
			}
			q.jobs[id] = next
			continue
		}
		next := dqCloneJob(j)
		next.State = DistJobStateQueued
		owner := j.LeaseOwner
		next.LeaseOwner = ""
		next.LeaseUntil = ""
		ev := DistQueueEvent{
			EventType: DistEventReclaimed,
			JobID:     next.JobID,
			WorkerID:  owner,
			Job:       dqCloneJob(next),
			Timestamp: now.Format(time.RFC3339Nano),
		}
		if err := q.dqAppendEventLocked(ev); err != nil {
			return n, err
		}
		q.jobs[id] = next
		q.reclaimedLeases++
		n++
	}
	return n, nil
}

// StartSwarmNetCoordinator opens the queue, enqueues works, and serves the lease protocol.
func StartSwarmNetCoordinator(ctx context.Context, cfg SwarmNetCoordinatorConfig) (*SwarmNetCoordinator, error) {
	if ctx == nil {
		ctx = context.Background()
	}
	if strings.TrimSpace(cfg.QueuePath) == "" {
		return nil, errors.New("vade: swarm-net queue path is required")
	}
	if cfg.LeaseTTL <= 0 {
		cfg.LeaseTTL = swarmNetDefaultLeaseTTL
	}
	if strings.TrimSpace(cfg.Addr) == "" {
		cfg.Addr = "127.0.0.1:0"
	}
	queue, err := OpenDistJobQueue(cfg.QueuePath)
	if err != nil {
		return nil, err
	}
	c := &SwarmNetCoordinator{
		cfg:     cfg,
		queue:   queue,
		works:   make(map[string]SwarmNetWork, len(cfg.Works)),
		workers: make(map[string]SwarmNetRegister),
	}
	for _, w := range cfg.Works {
		if err := c.enqueueWork(w); err != nil {
			return nil, err
		}
	}

	ln, err := net.Listen("tcp", cfg.Addr)
	if err != nil {
		return nil, fmt.Errorf("vade: swarm-net listen %s: %w", cfg.Addr, err)
	}
	mux := http.NewServeMux()
	mux.HandleFunc("/v1/register", c.handleRegister)
	mux.HandleFunc("/v1/lease", c.handleLease)
	mux.HandleFunc("/v1/heartbeat", c.handleHeartbeat)
	mux.HandleFunc("/v1/submit", c.handleSubmit)
	mux.HandleFunc("/v1/status", c.handleStatus)
	mux.HandleFunc("/v1/merge", c.handleMerge)

	runCtx, cancel := context.WithCancel(ctx)
	c.cancel = cancel
	c.listener = ln
	c.httpServer = &http.Server{
		Handler:           mux,
		ReadHeaderTimeout: swarmNetReadHeaderTO,
	}
	c.wg.Add(2)
	go func() {
		defer c.wg.Done()
		_ = c.httpServer.Serve(ln)
	}()
	go func() {
		defer c.wg.Done()
		c.expireLoop(runCtx)
	}()
	return c, nil
}

func (c *SwarmNetCoordinator) enqueueWork(w SwarmNetWork) error {
	if strings.TrimSpace(w.GoalName) == "" {
		w.GoalName = w.ModuleName
	}
	if strings.TrimSpace(w.Statement) == "" {
		w.Statement = w.Source
	}
	if strings.TrimSpace(w.GoalName) == "" || strings.TrimSpace(w.Statement) == "" {
		return errors.New("vade: swarm-net work requires goal_name/statement or module_name/source")
	}
	job := DistJob{
		GoalName:     w.GoalName,
		Statement:    w.Statement,
		Domain:       w.Domain,
		ToolchainID:  "swarm-net",
		MaxLeanCalls: 1,
		MaxNodes:     1,
		MaxRetries:   w.MaxRetries,
	}
	id, _, err := c.queue.Enqueue(job)
	if err != nil {
		return err
	}
	w.JobID = id
	c.works[id] = w
	return nil
}

// Addr returns the bound listen address.
func (c *SwarmNetCoordinator) Addr() string {
	if c == nil || c.listener == nil {
		return ""
	}
	return c.listener.Addr().String()
}

// URL returns the coordinator base URL.
func (c *SwarmNetCoordinator) URL() string {
	return "http://" + c.Addr()
}

// Queue exposes the underlying job queue.
func (c *SwarmNetCoordinator) Queue() *DistJobQueue {
	if c == nil {
		return nil
	}
	return c.queue
}

// Close shuts down the HTTP server and expire loop.
func (c *SwarmNetCoordinator) Close() error {
	if c == nil {
		return nil
	}
	if c.cancel != nil {
		c.cancel()
	}
	var err error
	if c.httpServer != nil {
		ctx, cancel := context.WithTimeout(context.Background(), 3*time.Second)
		defer cancel()
		err = c.httpServer.Shutdown(ctx)
	}
	c.wg.Wait()
	return err
}

func (c *SwarmNetCoordinator) expireLoop(ctx context.Context) {
	t := time.NewTicker(swarmNetExpireEvery)
	defer t.Stop()
	for {
		select {
		case <-ctx.Done():
			return
		case now := <-t.C:
			n, err := c.queue.ExpireAndRequeue(now.UTC())
			if err != nil {
				continue
			}
			if n > 0 {
				c.mu.Lock()
				c.requeued += n
				c.mu.Unlock()
			}
		}
	}
}

func (c *SwarmNetCoordinator) handleRegister(w http.ResponseWriter, r *http.Request) {
	if r.Method != http.MethodPost {
		http.Error(w, "method not allowed", http.StatusMethodNotAllowed)
		return
	}
	var req SwarmNetRegister
	if err := decodeSwarmNetJSON(r, &req); err != nil {
		http.Error(w, err.Error(), http.StatusBadRequest)
		return
	}
	req.WorkerID = strings.TrimSpace(req.WorkerID)
	if req.WorkerID == "" {
		http.Error(w, "worker_id required", http.StatusBadRequest)
		return
	}
	pub, err := decodeFixedHex(req.PublicKey, identityPublicKeyBytes)
	if err != nil {
		http.Error(w, "invalid public_key", http.StatusBadRequest)
		return
	}
	wantID := ComputeIdentityKeyID(pub)
	if req.KeyID != "" && req.KeyID != wantID {
		http.Error(w, "key_id mismatch", http.StatusBadRequest)
		return
	}
	req.KeyID = wantID
	c.mu.Lock()
	c.workers[req.WorkerID] = req
	c.mu.Unlock()
	writeSwarmNetJSON(w, http.StatusOK, req)
}

func (c *SwarmNetCoordinator) handleLease(w http.ResponseWriter, r *http.Request) {
	if r.Method != http.MethodPost {
		http.Error(w, "method not allowed", http.StatusMethodNotAllowed)
		return
	}
	var req struct {
		WorkerID string `json:"worker_id"`
	}
	if err := decodeSwarmNetJSON(r, &req); err != nil {
		http.Error(w, err.Error(), http.StatusBadRequest)
		return
	}
	req.WorkerID = strings.TrimSpace(req.WorkerID)
	if req.WorkerID == "" {
		http.Error(w, "worker_id required", http.StatusBadRequest)
		return
	}
	if _, err := c.queue.ExpireAndRequeue(time.Now().UTC()); err != nil {
		http.Error(w, err.Error(), http.StatusInternalServerError)
		return
	}
	job, _, ok, err := c.queue.ClaimNext(req.WorkerID, c.cfg.LeaseTTL, time.Now().UTC())
	if err != nil {
		http.Error(w, err.Error(), http.StatusInternalServerError)
		return
	}
	if !ok {
		w.WriteHeader(http.StatusNoContent)
		return
	}
	c.mu.Lock()
	work := c.works[job.JobID]
	c.mu.Unlock()
	writeSwarmNetJSON(w, http.StatusOK, SwarmNetLease{
		Job:        *job,
		Work:       work,
		LeaseUntil: job.LeaseUntil,
		WorkerID:   req.WorkerID,
	})
}

func (c *SwarmNetCoordinator) handleHeartbeat(w http.ResponseWriter, r *http.Request) {
	if r.Method != http.MethodPost {
		http.Error(w, "method not allowed", http.StatusMethodNotAllowed)
		return
	}
	var req SwarmNetHeartbeat
	if err := decodeSwarmNetJSON(r, &req); err != nil {
		http.Error(w, err.Error(), http.StatusBadRequest)
		return
	}
	until, err := c.queue.Heartbeat(req.JobID, req.WorkerID, c.cfg.LeaseTTL, time.Now().UTC())
	if err != nil {
		http.Error(w, err.Error(), http.StatusConflict)
		return
	}
	writeSwarmNetJSON(w, http.StatusOK, map[string]string{"lease_until": until})
}

func (c *SwarmNetCoordinator) handleSubmit(w http.ResponseWriter, r *http.Request) {
	if r.Method != http.MethodPost {
		http.Error(w, "method not allowed", http.StatusMethodNotAllowed)
		return
	}
	var req SwarmNetSubmit
	if err := decodeSwarmNetJSON(r, &req); err != nil {
		http.Error(w, err.Error(), http.StatusBadRequest)
		return
	}
	if err := c.verifySubmit(req); err != nil {
		c.mu.Lock()
		c.rejected++
		c.mu.Unlock()
		http.Error(w, err.Error(), http.StatusUnauthorized)
		return
	}
	dup, err := c.queue.Complete(req.JobID, req.WorkerID, req.Artifact)
	if err != nil {
		http.Error(w, err.Error(), http.StatusConflict)
		return
	}
	writeSwarmNetJSON(w, http.StatusOK, map[string]any{"ok": true, "duplicate": dup})
}

func (c *SwarmNetCoordinator) verifySubmit(req SwarmNetSubmit) error {
	if strings.TrimSpace(req.WorkerID) == "" || strings.TrimSpace(req.JobID) == "" {
		return errors.New("vade: submit requires worker_id and job_id")
	}
	if req.Attestation == nil {
		return errors.New("vade: worker result missing attestation")
	}
	if err := VerifyAttestation(*req.Attestation); err != nil {
		return err
	}
	if req.Attestation.Kind != AttestKindWorkerResult {
		return fmt.Errorf("vade: unexpected attestation kind %q", req.Attestation.Kind)
	}
	if req.Attestation.WorkerID != req.WorkerID {
		return errors.New("vade: attestation worker_id mismatch")
	}
	art := req.Artifact
	computed := ComputeDistArtifactHash(art)
	if art.ArtifactHash != "" && art.ArtifactHash != computed {
		return errors.New("vade: artifact_hash mismatch")
	}
	if req.Attestation.SubjectHash != computed {
		return errors.New("vade: attestation subject_hash does not match artifact")
	}
	c.mu.Lock()
	reg, ok := c.workers[req.WorkerID]
	c.mu.Unlock()
	if ok {
		if req.Attestation.PublicKey != reg.PublicKey {
			return errors.New("vade: worker public_key does not match registration")
		}
		if req.PublicKey != "" && req.PublicKey != reg.PublicKey {
			return errors.New("vade: submit public_key does not match registration")
		}
	} else if req.PublicKey != "" && req.PublicKey != req.Attestation.PublicKey {
		return errors.New("vade: submit public_key does not match attestation")
	}
	return nil
}

func (c *SwarmNetCoordinator) handleStatus(w http.ResponseWriter, r *http.Request) {
	if r.Method != http.MethodGet {
		http.Error(w, "method not allowed", http.StatusMethodNotAllowed)
		return
	}
	writeSwarmNetJSON(w, http.StatusOK, c.Status())
}

func (c *SwarmNetCoordinator) handleMerge(w http.ResponseWriter, r *http.Request) {
	if r.Method != http.MethodPost {
		http.Error(w, "method not allowed", http.StatusMethodNotAllowed)
		return
	}
	if err := c.MergeCompleted(r.Context()); err != nil {
		http.Error(w, err.Error(), http.StatusConflict)
		return
	}
	writeSwarmNetJSON(w, http.StatusOK, c.Status())
}

// Status returns coordinator counters and honesty flags.
func (c *SwarmNetCoordinator) Status() SwarmNetStatus {
	reg := NewConjectureRegistry()
	c.mu.Lock()
	defer c.mu.Unlock()
	return SwarmNetStatus{
		Schema:          swarmNetSchema,
		Stats:           c.queue.Stats(),
		Registered:      len(c.workers),
		RequeuedExpired: c.requeued,
		RejectedSigs:    c.rejected,
		Merged:          c.merged,
		MainBranchHead:  c.mainHead,
		OpenHonesty:     reg.AllOpenUnsolved(),
	}
}

// MergeCompleted merges verified worker modules back through KernelGatedThreeWayMerge
// (when VerifyLean) or ThreeWayMerge (offline).
func (c *SwarmNetCoordinator) MergeCompleted(ctx context.Context) error {
	if c == nil {
		return errors.New("vade: nil coordinator")
	}
	if ctx == nil {
		ctx = context.Background()
	}
	home := ResolveNoetherHome(c.cfg.Home)
	dag, err := InitBranchDAG(home)
	if err != nil {
		return err
	}
	if dag.Head("main") == "" {
		if _, cErr := dag.CommitBranchSnapshot(map[string]string{}, nil, "main", "swarm-net genesis"); cErr != nil {
			return cErr
		}
	}

	jobs := c.queue.Jobs()
	snap, err := dag.GetSnapshot(dag.Head("main"))
	if err != nil {
		return err
	}
	mergedSnap := make(map[string]string, len(snap)+len(jobs))
	for k, v := range snap {
		mergedSnap[k] = v
	}
	added := 0
	c.mu.Lock()
	works := c.works
	c.mu.Unlock()
	for _, j := range jobs {
		if j.State != DistJobStateVerified || j.Result == nil {
			continue
		}
		work := works[j.JobID]
		if strings.TrimSpace(work.ModuleName) == "" || strings.TrimSpace(work.Source) == "" {
			continue
		}
		mergedSnap[work.ModuleName] = work.Source
		added++
	}
	if added == 0 {
		c.mu.Lock()
		c.merged = true
		c.mainHead = dag.Head("main")
		c.mu.Unlock()
		return nil
	}

	workerHead, err := dag.CommitBranchSnapshot(mergedSnap, []string{dag.Head("main")}, "swarm-net/workers", "swarm-net worker merge candidate")
	if err != nil {
		return err
	}
	promoteOpts := LibraryPromoteOptions{
		LeanBin: c.cfg.LeanBin,
		LakeDir: c.cfg.LakeDir,
		Timeout: 90 * time.Second,
	}
	if c.cfg.VerifyLean {
		if _, err := KernelGatedThreeWayMerge(ctx, home, dag, dag.Head("main"), workerHead, "main", nil, promoteOpts); err != nil {
			return err
		}
	} else {
		dm, dErr := dag.ThreeWayMerge(dag.Head("main"), workerHead, "main", nil)
		if dErr != nil {
			return dErr
		}
		if dm == nil || !dm.Merged {
			return errors.New("vade: swarm-net offline 3-way merge conflict")
		}
	}
	c.mu.Lock()
	c.merged = true
	c.mainHead = dag.Head("main")
	c.mu.Unlock()
	return nil
}

// WaitUntilIdle waits until no queued or leased jobs remain, or ctx is done.
func (c *SwarmNetCoordinator) WaitUntilIdle(ctx context.Context) error {
	if ctx == nil {
		ctx = context.Background()
	}
	for {
		st := c.queue.Stats()
		if st.Queued == 0 && st.Leased == 0 {
			return nil
		}
		select {
		case <-ctx.Done():
			return ctx.Err()
		case <-time.After(20 * time.Millisecond):
		}
	}
}

// RunSwarmNetWorker registers, leases, heartbeats, executes, signs, and submits until idle or ctx ends.
func RunSwarmNetWorker(ctx context.Context, cfg SwarmNetWorkerConfig) error {
	if ctx == nil {
		ctx = context.Background()
	}
	if strings.TrimSpace(cfg.CoordURL) == "" {
		return errors.New("vade: swarm-net worker coord URL is required")
	}
	if strings.TrimSpace(cfg.WorkerID) == "" {
		return errors.New("vade: swarm-net worker_id is required")
	}
	if cfg.Identity == nil {
		return errors.New("vade: swarm-net worker identity is required")
	}
	if cfg.Executor == nil {
		cfg.Executor = DefaultSwarmNetExecutor("", "", false)
	}
	if cfg.Heartbeat <= 0 {
		cfg.Heartbeat = 40 * time.Millisecond
	}
	client := cfg.Client
	if client == nil {
		client = &http.Client{Timeout: 10 * time.Second}
	}
	base := strings.TrimRight(cfg.CoordURL, "/")
	if err := swarmNetPostJSON(ctx, client, base+"/v1/register", SwarmNetRegister{
		WorkerID:  cfg.WorkerID,
		PublicKey: cfg.Identity.PublicKey,
		KeyID:     cfg.Identity.KeyID,
	}, nil); err != nil {
		return err
	}

	died := false
	for {
		if ctx.Err() != nil {
			return ctx.Err()
		}
		var lease SwarmNetLease
		code, err := swarmNetPostJSONStatus(ctx, client, base+"/v1/lease", map[string]string{"worker_id": cfg.WorkerID}, &lease)
		if err != nil {
			return err
		}
		if code == http.StatusNoContent {
			st, sErr := swarmNetGetStatus(ctx, client, base+"/v1/status")
			if sErr != nil {
				return sErr
			}
			if st.Stats.Queued == 0 && st.Stats.Leased == 0 {
				return nil
			}
			select {
			case <-ctx.Done():
				return ctx.Err()
			case <-time.After(25 * time.Millisecond):
			}
			continue
		}
		if cfg.DieAfterLease && !died {
			// Simulate abrupt worker death: lease is held, no heartbeat, no submit.
			return nil
		}

		hbCtx, hbCancel := context.WithCancel(ctx)
		var hbWG sync.WaitGroup
		hbWG.Add(1)
		go func(jobID string) {
			defer hbWG.Done()
			t := time.NewTicker(cfg.Heartbeat)
			defer t.Stop()
			for {
				select {
				case <-hbCtx.Done():
					return
				case <-t.C:
					_ = swarmNetPostJSON(hbCtx, client, base+"/v1/heartbeat", SwarmNetHeartbeat{
						WorkerID: cfg.WorkerID,
						JobID:    jobID,
					}, nil)
				}
			}
		}(lease.Job.JobID)

		art, execErr := cfg.Executor(ctx, lease.Work, lease.Job)
		hbCancel()
		hbWG.Wait()
		if execErr != nil {
			return execErr
		}
		if art.ArtifactHash == "" {
			art.ArtifactHash = ComputeDistArtifactHash(art)
		}
		att, err := SignWorkerResultAttestation(cfg.Identity, cfg.WorkerID, lease.Job.JobID, art.ArtifactHash, lease.Job.JobID+"|"+art.ArtifactHash)
		if err != nil {
			return err
		}
		if err := swarmNetPostJSON(ctx, client, base+"/v1/submit", SwarmNetSubmit{
			WorkerID:    cfg.WorkerID,
			JobID:       lease.Job.JobID,
			Artifact:    art,
			Attestation: att,
			PublicKey:   cfg.Identity.PublicKey,
			KeyID:       cfg.Identity.KeyID,
		}, nil); err != nil {
			return err
		}
	}
}

// DefaultSwarmNetExecutor verifies Lean source when enabled; otherwise returns an honest UNKNOWN
// artifact that still carries a content hash. Tests typically inject their own executor.
func DefaultSwarmNetExecutor(leanBin, lakeDir string, verifyLean bool) SwarmNetExecutor {
	return func(ctx context.Context, work SwarmNetWork, job DistJob) (DistJobArtifact, error) {
		start := time.Now()
		src := strings.TrimSpace(work.Source)
		if src == "" {
			src = strings.TrimSpace(job.Statement)
		}
		art := DistJobArtifact{
			EpistemicStatus: "UNKNOWN",
			VerifiedByLean:  false,
			SoundnessPassed: false,
			ProofBody:       src,
			ElapsedMs:       time.Since(start).Milliseconds(),
		}
		if !verifyLean {
			art.ArtifactHash = ComputeDistArtifactHash(art)
			return art, nil
		}
		if src == "" {
			return art, errors.New("vade: empty Lean source for swarm-net job")
		}
		bin := strings.TrimSpace(leanBin)
		if bin == "" {
			bin = "lean"
		}
		dir, err := os.MkdirTemp("", "noether-swarm-net-*")
		if err != nil {
			return art, err
		}
		defer os.RemoveAll(dir)
		mod := work.ModuleName
		if mod == "" {
			mod = "SwarmNetJob"
		}
		path := filepath.Join(dir, mod+".lean")
		if err := os.WriteFile(path, []byte(src), 0o644); err != nil {
			return art, err
		}
		out, rerr := RunLeanCheckWithLeanPathContext(ctx, bin, path, mod, lakeDir)
		if rerr != nil {
			art.ElapsedMs = time.Since(start).Milliseconds()
			art.ArtifactHash = ComputeDistArtifactHash(art)
			return art, nil
		}
		axioms, axErr := VerifyLeanAxiomOutput(out, mod)
		if axErr != nil {
			art.ElapsedMs = time.Since(start).Milliseconds()
			art.ArtifactHash = ComputeDistArtifactHash(art)
			return art, nil
		}
		art.EpistemicStatus = "PROVED"
		art.VerifiedByLean = true
		art.SoundnessPassed = true
		art.Axioms = axioms
		art.LeanPath = path
		art.ElapsedMs = time.Since(start).Milliseconds()
		art.ArtifactHash = ComputeDistArtifactHash(art)
		return art, nil
	}
}

// RunSwarmNetBatch starts a loopback coordinator and N workers, waits for completion,
// merges results, and returns the final status. Used by tests and the CLI demo.
func RunSwarmNetBatch(ctx context.Context, cfg SwarmNetCoordinatorConfig, workers int, executor SwarmNetExecutor, dieWorkerID string) (*SwarmNetStatus, error) {
	if workers <= 0 {
		workers = 3
	}
	coord, err := StartSwarmNetCoordinator(ctx, cfg)
	if err != nil {
		return nil, err
	}
	defer coord.Close()

	if executor == nil {
		executor = DefaultSwarmNetExecutor(cfg.LeanBin, cfg.LakeDir, cfg.VerifyLean)
	}

	errCh := make(chan error, workers)
	var wg sync.WaitGroup
	startWorker := func(idx int, die bool) {
		wg.Add(1)
		go func() {
			defer wg.Done()
			id := fmt.Sprintf("worker-%02d", idx)
			key, kErr := GenerateIdentityKey(id)
			if kErr != nil {
				errCh <- kErr
				return
			}
			wcfg := SwarmNetWorkerConfig{
				CoordURL:      coord.URL(),
				WorkerID:      id,
				Identity:      key,
				Executor:      executor,
				DieAfterLease: die,
			}
			if err := RunSwarmNetWorker(ctx, wcfg); err != nil {
				errCh <- err
			}
		}()
	}

	started := make(map[int]bool, workers)
	if dieWorkerID != "" {
		for i := 0; i < workers; i++ {
			id := fmt.Sprintf("worker-%02d", i)
			if id != dieWorkerID {
				continue
			}
			startWorker(i, true)
			started[i] = true
			deadline := time.Now().Add(2 * time.Second)
			for time.Now().Before(deadline) {
				if coord.queue.Stats().Leased >= 1 {
					break
				}
				time.Sleep(10 * time.Millisecond)
			}
			break
		}
	}
	for i := 0; i < workers; i++ {
		if started[i] {
			continue
		}
		startWorker(i, dieWorkerID != "" && fmt.Sprintf("worker-%02d", i) == dieWorkerID)
	}

	done := make(chan struct{})
	go func() {
		wg.Wait()
		close(done)
	}()

	waitCtx := ctx
	if waitCtx == nil {
		waitCtx = context.Background()
	}
	if err := coord.WaitUntilIdle(waitCtx); err != nil {
		return nil, err
	}
	select {
	case <-done:
	case <-waitCtx.Done():
		return nil, waitCtx.Err()
	case <-time.After(5 * time.Second):
	}
	select {
	case err := <-errCh:
		if err != nil {
			return nil, err
		}
	default:
	}
	if err := coord.MergeCompleted(waitCtx); err != nil {
		return nil, err
	}
	st := coord.Status()
	return &st, nil
}

func decodeSwarmNetJSON(r *http.Request, dst any) error {
	defer r.Body.Close()
	limited := io.LimitReader(r.Body, swarmNetMaxBodyBytes+1)
	raw, err := io.ReadAll(limited)
	if err != nil {
		return err
	}
	if len(raw) > swarmNetMaxBodyBytes {
		return errors.New("request body too large")
	}
	if err := json.Unmarshal(raw, dst); err != nil {
		return fmt.Errorf("invalid JSON: %w", err)
	}
	return nil
}

func writeSwarmNetJSON(w http.ResponseWriter, code int, v any) {
	w.Header().Set("Content-Type", "application/json")
	w.WriteHeader(code)
	enc := json.NewEncoder(w)
	_ = enc.Encode(v)
}

func swarmNetPostJSON(ctx context.Context, client *http.Client, url string, body any, dst any) error {
	_, err := swarmNetPostJSONStatus(ctx, client, url, body, dst)
	return err
}

func swarmNetPostJSONStatus(ctx context.Context, client *http.Client, url string, body any, dst any) (int, error) {
	raw, err := json.Marshal(body)
	if err != nil {
		return 0, err
	}
	req, err := http.NewRequestWithContext(ctx, http.MethodPost, url, bytes.NewReader(raw))
	if err != nil {
		return 0, err
	}
	req.Header.Set("Content-Type", "application/json")
	resp, err := client.Do(req)
	if err != nil {
		return 0, err
	}
	defer resp.Body.Close()
	data, err := io.ReadAll(io.LimitReader(resp.Body, swarmNetMaxBodyBytes))
	if err != nil {
		return resp.StatusCode, err
	}
	if resp.StatusCode == http.StatusNoContent {
		return resp.StatusCode, nil
	}
	if resp.StatusCode < 200 || resp.StatusCode >= 300 {
		return resp.StatusCode, fmt.Errorf("vade: swarm-net %s: HTTP %d: %s", url, resp.StatusCode, strings.TrimSpace(string(data)))
	}
	if dst != nil && len(bytes.TrimSpace(data)) > 0 {
		if err := json.Unmarshal(data, dst); err != nil {
			return resp.StatusCode, err
		}
	}
	return resp.StatusCode, nil
}

func swarmNetGetStatus(ctx context.Context, client *http.Client, url string) (*SwarmNetStatus, error) {
	req, err := http.NewRequestWithContext(ctx, http.MethodGet, url, nil)
	if err != nil {
		return nil, err
	}
	resp, err := client.Do(req)
	if err != nil {
		return nil, err
	}
	defer resp.Body.Close()
	data, err := io.ReadAll(io.LimitReader(resp.Body, swarmNetMaxBodyBytes))
	if err != nil {
		return nil, err
	}
	if resp.StatusCode != http.StatusOK {
		return nil, fmt.Errorf("vade: swarm-net status HTTP %d: %s", resp.StatusCode, strings.TrimSpace(string(data)))
	}
	var st SwarmNetStatus
	if err := json.Unmarshal(data, &st); err != nil {
		return nil, err
	}
	return &st, nil
}
