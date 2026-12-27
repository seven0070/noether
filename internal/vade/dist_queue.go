package vade

import (
	"bufio"
	"crypto/sha256"
	"encoding/hex"
	"encoding/json"
	"errors"
	"fmt"
	"os"
	"path/filepath"
	"strings"
	"sync"
	"time"
)

const (
	DistJobStateQueued   = "QUEUED"
	DistJobStateLeased   = "LEASED"
	DistJobStateVerified = "VERIFIED"
	DistJobStateFailed   = "FAILED"

	DistEventEnqueued  = "job_enqueued"
	DistEventLeased    = "job_leased"
	DistEventReclaimed = "job_reclaimed"
	DistEventCompleted = "job_completed"
	DistEventFailed    = "job_failed"
)

// DistJobArtifact holds the verified outcome of a distributed proof search job.
type DistJobArtifact struct {
	EpistemicStatus string `json:"epistemic_status"` // "PROVED" | "REFUTED" | "UNKNOWN"
	VerifiedByLean  bool   `json:"verified_by_lean"`
	SoundnessPassed bool   `json:"soundness_passed"`
	Axioms          string `json:"axioms,omitempty"`
	ProofBody       string `json:"proof_body,omitempty"`
	Counterexample  string `json:"counterexample,omitempty"`
	LeanPath        string `json:"lean_path,omitempty"`
	BloodScreenNote string `json:"blood_screen_note,omitempty"`
	ElapsedMs       int64  `json:"elapsed_ms"`
	ArtifactHash    string `json:"artifact_hash"` // SHA-256 over canonical artifact payload
}

// DistJob represents a content-addressed distributed proof search job.
type DistJob struct {
	JobID        string           `json:"job_id"` // content-addressed SHA-256(goalName, canonicalStmt, toolchainID, maxCalls, maxNodes, seed)
	GoalName     string           `json:"goal_name"`
	Statement    string           `json:"statement"`
	Domain       string           `json:"domain,omitempty"`
	ToolchainID  string           `json:"toolchain_id"`
	MaxLeanCalls int              `json:"max_lean_calls"`
	MaxNodes     int              `json:"max_nodes"`
	Seed         int64            `json:"seed"`
	State        string           `json:"state"`
	LeaseOwner   string           `json:"lease_owner,omitempty"`
	LeaseUntil   string           `json:"lease_until,omitempty"` // RFC3339Nano
	AttemptCount int              `json:"attempt_count"`
	MaxRetries   int              `json:"max_retries"`
	LastError    string           `json:"last_error,omitempty"`
	Result       *DistJobArtifact `json:"result,omitempty"`
}

// DistQueueEvent is a single tamper-evident, SHA-256 hash-chained record in
// the distributed job queue JSONL log.
type DistQueueEvent struct {
	Seq       int              `json:"seq"`
	EventType string           `json:"event_type"`
	JobID     string           `json:"job_id"`
	WorkerID  string           `json:"worker_id,omitempty"`
	Job       *DistJob         `json:"job,omitempty"`
	Artifact  *DistJobArtifact `json:"artifact,omitempty"`
	ErrorMsg  string           `json:"error_msg,omitempty"`
	Timestamp string           `json:"timestamp"`
	PrevHash  string           `json:"prev_hash"`
	EntryHash string           `json:"entry_hash"`
}

// DistQueueStats summarizes the current state and fault-tolerance counters of
// a DistJobQueue.
type DistQueueStats struct {
	TotalJobs          int `json:"total_jobs"`
	Queued             int `json:"queued"`
	Leased             int `json:"leased"`
	Verified           int `json:"verified"`
	Failed             int `json:"failed"`
	ReclaimedLeases    int `json:"reclaimed_leases"`
	DuplicateSubmits   int `json:"duplicate_submits"`
	DuplicateCompletes int `json:"duplicate_completes"`
}

// DistJobQueue is a mutex-protected, append-only SHA-256 hash-chained
// persistent job queue with content-addressed deduplication, lease expiration,
// and idempotent completion.
type DistJobQueue struct {
	mu                 sync.RWMutex
	path               string
	seq                int
	lastHash           string
	events             []DistQueueEvent
	jobs               map[string]*DistJob
	order              []string
	reclaimedLeases    int
	duplicateSubmits   int
	duplicateCompletes int
}

// ComputeDistJobID computes a deterministic, collision-free SHA-256 job ID
// over (goalName, canonicalStmt, toolchainID, maxCalls, maxNodes, seed).
func ComputeDistJobID(goalName, statement, toolchainID string, maxCalls, maxNodes int, seed int64) string {
	g := dqNormalizeText(goalName)
	s := dqCanonicalStatement(statement)
	tc := dqNormalizeText(toolchainID)
	payload := fmt.Sprintf(
		"v1|goal:%d:%s|stmt:%d:%s|tc:%d:%s|calls:%d|nodes:%d|seed:%d",
		len(g), g, len(s), s, len(tc), tc, maxCalls, maxNodes, seed,
	)
	sum := sha256.Sum256([]byte(payload))
	return hex.EncodeToString(sum[:])
}

// ComputeDistArtifactHash computes a deterministic SHA-256 hash over the
// canonical verification payload of a DistJobArtifact.
func ComputeDistArtifactHash(art DistJobArtifact) string {
	status := strings.ToUpper(dqNormalizeText(art.EpistemicStatus))
	axioms := dqNormalizeText(art.Axioms)
	body := dqNormalizeText(art.ProofBody)
	cex := dqNormalizeText(art.Counterexample)
	leanPath := dqNormalizeText(art.LeanPath)
	note := dqNormalizeText(art.BloodScreenNote)
	payload := fmt.Sprintf(
		"v1|status:%d:%s|lean:%t|sound:%t|axioms:%d:%s|body:%d:%s|cex:%d:%s|path:%d:%s|note:%d:%s",
		len(status), status,
		art.VerifiedByLean,
		art.SoundnessPassed,
		len(axioms), axioms,
		len(body), body,
		len(cex), cex,
		len(leanPath), leanPath,
		len(note), note,
	)
	sum := sha256.Sum256([]byte(payload))
	return hex.EncodeToString(sum[:])
}

// OpenDistJobQueue opens an existing hash-chained distributed job queue
// (rejecting any tampered log) or initializes a new append-only queue at path.
func OpenDistJobQueue(path string) (*DistJobQueue, error) {
	if strings.TrimSpace(path) == "" {
		return nil, errors.New("vade: dist job queue path is empty")
	}
	if err := os.MkdirAll(filepath.Dir(path), 0o755); err != nil {
		return nil, fmt.Errorf("vade: mkdir dist queue dir: %w", err)
	}
	q := &DistJobQueue{
		path:     path,
		lastHash: genesisHash,
		jobs:     make(map[string]*DistJob),
	}
	if _, err := os.Stat(path); os.IsNotExist(err) {
		return q, nil
	}
	events, valid, err := VerifyDistQueueChain(path)
	if err != nil {
		return nil, err
	}
	if !valid {
		return nil, fmt.Errorf("vade: existing dist job queue %q failed hash-chain verification", path)
	}
	q.events = make([]DistQueueEvent, len(events))
	for i, ev := range events {
		q.events[i] = dqCloneEvent(ev)
		dqReplayEvent(q, ev)
	}
	if len(events) > 0 {
		last := events[len(events)-1]
		q.seq = last.Seq
		q.lastHash = last.EntryHash
	}
	return q, nil
}

// VerifyDistQueueChain reads all JSONL events from path and verifies the
// SHA-256 hash chain. Returns (events, chainValid, err).
func VerifyDistQueueChain(path string) ([]DistQueueEvent, bool, error) {
	f, err := os.Open(path)
	if err != nil {
		return nil, false, fmt.Errorf("vade: open dist job queue %q: %w", path, err)
	}
	defer f.Close()

	var events []DistQueueEvent
	sc := bufio.NewScanner(f)
	sc.Buffer(make([]byte, 64*1024), 16*1024*1024)
	lineNo := 0
	for sc.Scan() {
		lineNo++
		txt := strings.TrimSpace(sc.Text())
		if txt == "" {
			continue
		}
		var ev DistQueueEvent
		if err := json.Unmarshal([]byte(txt), &ev); err != nil {
			return nil, false, fmt.Errorf("vade: dist queue line %d invalid JSON: %w", lineNo, err)
		}
		events = append(events, ev)
	}
	if err := sc.Err(); err != nil {
		return nil, false, fmt.Errorf("vade: scan dist job queue: %w", err)
	}
	return events, dqVerifyChain(events), nil
}

// Path returns the queue JSONL file path.
func (q *DistJobQueue) Path() string {
	if q == nil {
		return ""
	}
	return q.path
}

// Enqueue adds a content-addressed job to the queue. Duplicate submissions
// (same canonical JobID) increment DuplicateSubmits and return (jobID, true, nil)
// without mutating state or appending to the log.
func (q *DistJobQueue) Enqueue(job DistJob) (string, bool, error) {
	if q == nil {
		return "", false, errors.New("vade: nil DistJobQueue")
	}
	if strings.TrimSpace(job.GoalName) == "" {
		return "", false, errors.New("vade: dist job goal_name is empty")
	}
	if strings.TrimSpace(job.Statement) == "" {
		return "", false, errors.New("vade: dist job statement is empty")
	}

	q.mu.Lock()
	defer q.mu.Unlock()

	id := ComputeDistJobID(job.GoalName, job.Statement, job.ToolchainID, job.MaxLeanCalls, job.MaxNodes, job.Seed)
	if _, exists := q.jobs[id]; exists {
		q.duplicateSubmits++
		return id, true, nil
	}

	if job.MaxRetries <= 0 {
		job.MaxRetries = 3
	}
	job.JobID = id
	job.State = DistJobStateQueued
	job.LeaseOwner = ""
	job.LeaseUntil = ""
	job.AttemptCount = 0
	job.LastError = ""
	job.Result = nil

	ev := DistQueueEvent{
		EventType: DistEventEnqueued,
		JobID:     id,
		Job:       dqCloneJob(&job),
		Timestamp: time.Now().UTC().Format(time.RFC3339Nano),
	}
	if err := q.dqAppendEventLocked(ev); err != nil {
		return "", false, err
	}
	q.jobs[id] = dqCloneJob(&job)
	q.order = append(q.order, id)
	return id, false, nil
}

// ClaimNext claims the next eligible job for workerID with the given leaseTTL.
// Expired leases (State == LEASED && now > LeaseUntil) are checked first:
// if AttemptCount < MaxRetries, the job is reclaimed (DistEventReclaimed);
// otherwise it is marked FAILED (lease_exhausted).
func (q *DistJobQueue) ClaimNext(workerID string, leaseTTL time.Duration, now time.Time) (*DistJob, bool, bool, error) {
	if q == nil {
		return nil, false, false, errors.New("vade: nil DistJobQueue")
	}
	workerID = strings.TrimSpace(workerID)
	if workerID == "" {
		return nil, false, false, errors.New("vade: worker_id is empty")
	}
	if leaseTTL <= 0 {
		leaseTTL = 30 * time.Second
	}
	if now.IsZero() {
		now = time.Now().UTC()
	} else {
		now = now.UTC()
	}

	q.mu.Lock()
	defer q.mu.Unlock()

	// Pass 1: inspect expired leases for reclamation or exhaustion.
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
				return nil, false, false, err
			}
			q.jobs[id] = next
			continue
		}

		next := dqCloneJob(j)
		next.State = DistJobStateLeased
		next.LeaseOwner = workerID
		next.LeaseUntil = now.Add(leaseTTL).Format(time.RFC3339Nano)
		next.AttemptCount++
		ev := DistQueueEvent{
			EventType: DistEventReclaimed,
			JobID:     next.JobID,
			WorkerID:  workerID,
			Job:       dqCloneJob(next),
			Timestamp: now.Format(time.RFC3339Nano),
		}
		if err := q.dqAppendEventLocked(ev); err != nil {
			return nil, false, false, err
		}
		q.jobs[id] = next
		q.reclaimedLeases++
		return dqCloneJob(next), true, true, nil
	}

	// Pass 2: claim the next queued job in deterministic insertion order.
	for _, id := range q.order {
		j := q.jobs[id]
		if j == nil || j.State != DistJobStateQueued {
			continue
		}
		next := dqCloneJob(j)
		next.State = DistJobStateLeased
		next.LeaseOwner = workerID
		next.LeaseUntil = now.Add(leaseTTL).Format(time.RFC3339Nano)
		next.AttemptCount++
		ev := DistQueueEvent{
			EventType: DistEventLeased,
			JobID:     next.JobID,
			WorkerID:  workerID,
			Job:       dqCloneJob(next),
			Timestamp: now.Format(time.RFC3339Nano),
		}
		if err := q.dqAppendEventLocked(ev); err != nil {
			return nil, false, false, err
		}
		q.jobs[id] = next
		return dqCloneJob(next), false, true, nil
	}

	return nil, false, false, nil
}

// Complete marks a leased job as VERIFIED after validating Lean soundness
// invariants. Duplicate deliveries with an identical artifact hash on an
// already-VERIFIED job increment DuplicateCompletes and return (true, nil)
// without mutating state or appending to the log. Conflicting stale writes are
// rejected with an error.
func (q *DistJobQueue) Complete(jobID, workerID string, art DistJobArtifact) (bool, error) {
	if q == nil {
		return false, errors.New("vade: nil DistJobQueue")
	}
	workerID = strings.TrimSpace(workerID)

	art.EpistemicStatus = strings.ToUpper(strings.TrimSpace(art.EpistemicStatus))
	switch art.EpistemicStatus {
	case "PROVED":
		if !art.VerifiedByLean || !art.SoundnessPassed || strings.TrimSpace(art.Axioms) == "" {
			return false, fmt.Errorf(
				"vade: rejected unverified PROVED artifact for job %q (verified_by_lean=%v soundness_passed=%v axioms_present=%v)",
				jobID, art.VerifiedByLean, art.SoundnessPassed, strings.TrimSpace(art.Axioms) != "",
			)
		}
	case "REFUTED":
		if !art.VerifiedByLean || strings.TrimSpace(art.Axioms) == "" {
			return false, fmt.Errorf(
				"vade: rejected unverified REFUTED artifact for job %q (verified_by_lean=%v axioms_present=%v)",
				jobID, art.VerifiedByLean, strings.TrimSpace(art.Axioms) != "",
			)
		}
	case "UNKNOWN":
		// Allowed as an honest non-proof completion.
	default:
		return false, fmt.Errorf("vade: invalid epistemic_status %q for job %q", art.EpistemicStatus, jobID)
	}

	computedHash := ComputeDistArtifactHash(art)
	if art.ArtifactHash != "" && art.ArtifactHash != computedHash {
		return false, fmt.Errorf("vade: artifact_hash mismatch for job %q", jobID)
	}
	art.ArtifactHash = computedHash

	q.mu.Lock()
	defer q.mu.Unlock()

	j, ok := q.jobs[jobID]
	if !ok || j == nil {
		return false, fmt.Errorf("vade: unknown job %q", jobID)
	}

	if j.State == DistJobStateVerified {
		if j.Result != nil && computedHash == j.Result.ArtifactHash {
			q.duplicateCompletes++
			return true, nil
		}
		return false, fmt.Errorf("vade: conflicting stale completion for already-verified job %q", jobID)
	}

	if j.State == DistJobStateFailed {
		return false, fmt.Errorf("vade: cannot complete already-failed job %q", jobID)
	}
	if j.State != DistJobStateLeased {
		return false, fmt.Errorf("vade: cannot complete job %q in state %q", jobID, j.State)
	}
	if workerID == "" || j.LeaseOwner != workerID {
		return false, fmt.Errorf("vade: lease owner mismatch for job %q (owner=%q caller=%q)", jobID, j.LeaseOwner, workerID)
	}

	next := dqCloneJob(j)
	next.State = DistJobStateVerified
	next.LeaseOwner = workerID
	next.LeaseUntil = ""
	next.LastError = ""
	artCopy := art
	next.Result = &artCopy

	ev := DistQueueEvent{
		EventType: DistEventCompleted,
		JobID:     jobID,
		WorkerID:  workerID,
		Job:       dqCloneJob(next),
		Artifact:  dqCloneArtifact(&artCopy),
		Timestamp: time.Now().UTC().Format(time.RFC3339Nano),
	}
	if err := q.dqAppendEventLocked(ev); err != nil {
		return false, err
	}
	q.jobs[jobID] = next
	return false, nil
}

// Fail marks a job as FAILED with the given reason and appends a hash-chained
// failure event to the log.
func (q *DistJobQueue) Fail(jobID, workerID, reason string) error {
	if q == nil {
		return errors.New("vade: nil DistJobQueue")
	}
	workerID = strings.TrimSpace(workerID)
	reason = strings.TrimSpace(reason)

	q.mu.Lock()
	defer q.mu.Unlock()

	j, ok := q.jobs[jobID]
	if !ok || j == nil {
		return fmt.Errorf("vade: unknown job %q", jobID)
	}
	if j.State == DistJobStateVerified {
		return fmt.Errorf("vade: cannot fail already-verified job %q", jobID)
	}
	if j.State == DistJobStateFailed {
		return fmt.Errorf("vade: job %q is already failed", jobID)
	}
	if j.State == DistJobStateLeased && j.LeaseOwner != "" && workerID != "" && j.LeaseOwner != workerID {
		return fmt.Errorf("vade: lease owner mismatch for fail on job %q (owner=%q caller=%q)", jobID, j.LeaseOwner, workerID)
	}

	next := dqCloneJob(j)
	next.State = DistJobStateFailed
	next.LeaseOwner = ""
	next.LeaseUntil = ""
	next.LastError = reason

	ev := DistQueueEvent{
		EventType: DistEventFailed,
		JobID:     jobID,
		WorkerID:  workerID,
		Job:       dqCloneJob(next),
		ErrorMsg:  reason,
		Timestamp: time.Now().UTC().Format(time.RFC3339Nano),
	}
	if err := q.dqAppendEventLocked(ev); err != nil {
		return err
	}
	q.jobs[jobID] = next
	return nil
}

// Jobs returns deep copies of all jobs in deterministic insertion order.
func (q *DistJobQueue) Jobs() []DistJob {
	if q == nil {
		return nil
	}
	q.mu.RLock()
	defer q.mu.RUnlock()
	out := make([]DistJob, 0, len(q.order))
	for _, id := range q.order {
		if j := q.jobs[id]; j != nil {
			out = append(out, *dqCloneJob(j))
		}
	}
	return out
}

// Stats returns a snapshot of queue job counts and fault-tolerance counters.
func (q *DistJobQueue) Stats() DistQueueStats {
	if q == nil {
		return DistQueueStats{}
	}
	q.mu.RLock()
	defer q.mu.RUnlock()
	st := DistQueueStats{
		TotalJobs:          len(q.jobs),
		ReclaimedLeases:    q.reclaimedLeases,
		DuplicateSubmits:   q.duplicateSubmits,
		DuplicateCompletes: q.duplicateCompletes,
	}
	for _, j := range q.jobs {
		if j == nil {
			continue
		}
		switch j.State {
		case DistJobStateQueued:
			st.Queued++
		case DistJobStateLeased:
			st.Leased++
		case DistJobStateVerified:
			st.Verified++
		case DistJobStateFailed:
			st.Failed++
		}
	}
	return st
}

// ChainValid reports whether the queue's in-memory hash chain is intact.
func (q *DistJobQueue) ChainValid() bool {
	if q == nil {
		return false
	}
	q.mu.RLock()
	defer q.mu.RUnlock()
	return dqVerifyChain(q.events)
}

func (q *DistJobQueue) dqAppendEventLocked(ev DistQueueEvent) error {
	nextSeq := q.seq + 1
	ev.Seq = nextSeq
	ev.PrevHash = q.lastHash
	ev.EntryHash = ""
	if ev.Timestamp == "" {
		ev.Timestamp = time.Now().UTC().Format(time.RFC3339Nano)
	}
	h, err := dqComputeEventHash(ev)
	if err != nil {
		return err
	}
	ev.EntryHash = h

	line, err := json.Marshal(ev)
	if err != nil {
		return fmt.Errorf("vade: marshal dist queue event: %w", err)
	}
	f, err := os.OpenFile(q.path, os.O_CREATE|os.O_WRONLY|os.O_APPEND, 0o644)
	if err != nil {
		return fmt.Errorf("vade: open dist queue file: %w", err)
	}
	_, werr := f.Write(append(line, '\n'))
	cerr := f.Close()
	if werr != nil {
		return fmt.Errorf("vade: write dist queue event: %w", werr)
	}
	if cerr != nil {
		return fmt.Errorf("vade: close dist queue file: %w", cerr)
	}

	q.seq = nextSeq
	q.lastHash = ev.EntryHash
	q.events = append(q.events, dqCloneEvent(ev))
	return nil
}

func dqReplayEvent(q *DistJobQueue, ev DistQueueEvent) {
	if ev.Job != nil {
		if _, exists := q.jobs[ev.JobID]; !exists {
			q.order = append(q.order, ev.JobID)
		}
		q.jobs[ev.JobID] = dqCloneJob(ev.Job)
	}
	if ev.EventType == DistEventReclaimed {
		q.reclaimedLeases++
	}
	if ev.EventType == DistEventCompleted && ev.Artifact != nil {
		if j := q.jobs[ev.JobID]; j != nil {
			j.State = DistJobStateVerified
			j.Result = dqCloneArtifact(ev.Artifact)
		}
	}
	if ev.EventType == DistEventFailed {
		if j := q.jobs[ev.JobID]; j != nil {
			j.State = DistJobStateFailed
			if ev.ErrorMsg != "" {
				j.LastError = ev.ErrorMsg
			}
		}
	}
}

func dqComputeEventHash(ev DistQueueEvent) (string, error) {
	ev.EntryHash = ""
	raw, err := json.Marshal(ev)
	if err != nil {
		return "", fmt.Errorf("vade: marshal dist queue event for hash: %w", err)
	}
	sum := sha256.Sum256(raw)
	return hex.EncodeToString(sum[:]), nil
}

func dqVerifyChain(events []DistQueueEvent) bool {
	prev := genesisHash
	for i, ev := range events {
		if ev.Seq != i+1 {
			return false
		}
		if ev.PrevHash != prev {
			return false
		}
		if ev.EntryHash == "" {
			return false
		}
		want, err := dqComputeEventHash(ev)
		if err != nil || ev.EntryHash != want {
			return false
		}
		prev = ev.EntryHash
	}
	return true
}

func dqNormalizeText(s string) string {
	return strings.TrimSpace(strings.ReplaceAll(s, "\r\n", "\n"))
}

func dqCanonicalStatement(s string) string {
	return strings.Join(strings.Fields(dqNormalizeText(s)), " ")
}

func dqParseTimestamp(s string) (time.Time, bool) {
	s = strings.TrimSpace(s)
	if s == "" {
		return time.Time{}, false
	}
	if t, err := time.Parse(time.RFC3339Nano, s); err == nil {
		return t.UTC(), true
	}
	if t, err := time.Parse(time.RFC3339, s); err == nil {
		return t.UTC(), true
	}
	return time.Time{}, false
}

func dqCloneArtifact(a *DistJobArtifact) *DistJobArtifact {
	if a == nil {
		return nil
	}
	cp := *a
	return &cp
}

func dqCloneJob(j *DistJob) *DistJob {
	if j == nil {
		return nil
	}
	cp := *j
	cp.Result = dqCloneArtifact(j.Result)
	return &cp
}

func dqCloneEvent(ev DistQueueEvent) DistQueueEvent {
	ev.Job = dqCloneJob(ev.Job)
	ev.Artifact = dqCloneArtifact(ev.Artifact)
	return ev
}
