package vade

import (
	"context"
	"encoding/json"
	"errors"
	"fmt"
	"os"
	"path/filepath"
	"sort"
	"strings"
	"sync"
	"sync/atomic"
	"time"
)

// DistRunConfig configures RunDistributedSearch for fault-tolerant distributed
// Lean 4 proof execution backed by a persistent, content-addressed DistJobQueue.
type DistRunConfig struct {
	OutDir                    string              `json:"out_dir"`
	LeanBin                   string              `json:"lean_bin"`
	LakeDir                   string              `json:"lake_dir,omitempty"`
	Workers                   int                 `json:"workers"`        // default 4
	LeaseTTL                  time.Duration       `json:"lease_ttl"`      // default 30s
	MaxRetries                int                 `json:"max_retries"`    // default 3
	MaxLeanCallsPerJob        int                 `json:"max_lean_calls"` // default 6
	MaxNodesPerJob            int                 `json:"max_nodes"`      // default 12
	Seed                      int64               `json:"seed"`
	Goals                     []ExpertGoal        `json:"goals,omitempty"`
	BloodClient               *BloodComputeClient `json:"-"` // optional remote Blood/Wasm heuristic screen
	BloodMathLimit            int                 `json:"blood_math_limit,omitempty"`
	BloodMathSwarms           int                 `json:"blood_math_swarms,omitempty"`
	SimulateWorkerCrashOnce   bool                `json:"simulate_worker_crash_once,omitempty"`  // fault-injection test hook
	SimulateDuplicateDelivery bool                `json:"simulate_duplicate_delivery,omitempty"` // fault-injection test hook
}

// DistRunReport summarizes a distributed Lean 4 execution cluster run.
type DistRunReport struct {
	ToolchainID                string    `json:"toolchain_id"`
	Workers                    int       `json:"workers"`
	TotalJobs                  int       `json:"total_jobs"`
	DeduplicatedSubmits        int       `json:"deduplicated_submits"`
	VerifiedProved             int       `json:"verified_proved"`
	VerifiedRefuted            int       `json:"verified_refuted"`
	FailedJobs                 int       `json:"failed_jobs"`
	ReclaimedLeases            int       `json:"reclaimed_leases"`
	DuplicateDeliveriesIgnored int       `json:"duplicate_deliveries_ignored"`
	IndependentKernelAudits    int       `json:"independent_kernel_audits"`
	BloodScreenApplied         bool      `json:"blood_screen_applied,omitempty"`
	BloodScreenStatus          string    `json:"blood_screen_status,omitempty"`
	QueueFile                  string    `json:"queue_file"`
	QueueChainValid            bool      `json:"queue_chain_valid"`
	ReportPath                 string    `json:"report_path"`
	Jobs                       []DistJob `json:"jobs"`
	ElapsedMs                  int64     `json:"elapsed_ms"`
}

// DefaultDistClusterFixture returns 6 diverse goals (5 true theorems across
// linear arithmetic, inequalities, modular arithmetic, ring identities, and
// finite decidable arithmetic + 1 false trap) plus 2 intentional duplicate
// submissions to exercise content-addressed deduplication.
func DefaultDistClusterFixture() []ExpertGoal {
	g1 := ExpertGoal{
		Name:      "dist_lin_add_comm_shift",
		Domain:    "linear_arithmetic",
		FamilyKey: "dist_lin_add_comm_shift",
		Statement: "∀ x y : Nat, x + y + 2 = y + x + 2",
	}
	g2 := ExpertGoal{
		Name:      "dist_ineq_mono_add",
		Domain:    "inequalities",
		FamilyKey: "dist_ineq_mono_add",
		Statement: "∀ a b : Nat, a ≤ b → a + 5 ≤ b + 5",
	}
	g3 := ExpertGoal{
		Name:      "dist_mod_even_plus",
		Domain:    "modular_arithmetic",
		FamilyKey: "dist_mod_even_plus",
		Statement: "∀ n : Nat, (2 * n + 6) % 2 = 0",
	}
	g4 := ExpertGoal{
		Name:      "dist_ring_distrib",
		Domain:    "ring_identities",
		FamilyKey: "dist_ring_distrib",
		Statement: "∀ a b c : Nat, a * (b + c) = a * b + a * c",
	}
	g5 := ExpertGoal{
		Name:      "dist_finite_arith_conj",
		Domain:    "finite_decidable",
		FamilyKey: "dist_finite_arith_conj",
		Statement: "9 * 7 = 63 ∧ 63 % 9 = 0",
	}
	g6 := ExpertGoal{
		Name:      "dist_false_succ_trap",
		Domain:    "algebra",
		FamilyKey: "dist_false_succ_trap",
		Statement: "∀ n : Nat, n + 1 = n",
	}
	// 6 unique goals + 2 intentional duplicate submissions = 8 submitted entries.
	return []ExpertGoal{
		g1,
		g2,
		g3,
		g4,
		g5,
		g6,
		g1, // duplicate #1
		g6, // duplicate #2
	}
}

// RunDistributedSearch executes goals across isolated per-worker sandboxes using
// a persistent SHA-256 hash-chained DistJobQueue. Every accepted PROVED or REFUTED
// artifact is independently kernel-verified in Lean 4 before queue.Complete(...).
func RunDistributedSearch(ctx context.Context, lib *LemmaLibrary, cfg DistRunConfig) (*DistRunReport, error) {
	runStart := time.Now()
	if ctx == nil {
		ctx = context.Background()
	}
	cfg, err := drNormalizeConfig(cfg)
	if err != nil {
		return nil, err
	}

	if err := os.MkdirAll(cfg.OutDir, 0o755); err != nil {
		return nil, fmt.Errorf("vade: mkdir dist out dir %q: %w", cfg.OutDir, err)
	}

	leanBin, err := aoResolveLeanBin(cfg.LeanBin)
	if err != nil {
		return nil, err
	}
	substrate, err := ProbeLeanSubstrate(ctx, leanBin, cfg.LakeDir)
	if err != nil {
		return nil, fmt.Errorf("vade: probe lean substrate for dist run: %w", err)
	}
	if strings.TrimSpace(substrate.LeanBin) != "" {
		leanBin = substrate.LeanBin
	}
	toolchainID := strings.TrimSpace(substrate.ToolchainID)
	if toolchainID == "" {
		toolchainID = strings.TrimSpace(substrate.LeanVersion)
	}
	if toolchainID == "" {
		return nil, errors.New("vade: unable to determine pinned Lean toolchain ID")
	}
	extraLeanPath := strings.TrimSpace(substrate.Pin.LeanPath)

	// Optional Blood Compute heuristic pre-screen.
	// Strictly PruningHeuristic: NEVER prunes or proves without independent Lean 4 verification.
	bloodApplied := false
	bloodStatus := ""
	bloodNote := ""
	if cfg.BloodClient != nil {
		summary, berr := cfg.BloodClient.RunMathScreen(ctx, cfg.BloodMathLimit, cfg.BloodMathSwarms)
		if berr != nil {
			bloodApplied = false
			bloodStatus = fmt.Sprintf("heuristic_unavailable: %v", berr)
			bloodNote = fmt.Sprintf("blood_screen(%s): unavailable (%v)", PruningHeuristic, berr)
		} else if summary != nil {
			pruningClass := summary.PruningClass
			if pruningClass != PruningHeuristic {
				pruningClass = PruningHeuristic
			}
			bloodApplied = true
			bloodStatus = fmt.Sprintf("%s:%s", pruningClass, summary.Status)
			bloodNote = fmt.Sprintf("blood_screen(%s): cmd=%s id=%s status=%s completed=%t elapsed_ms=%d",
				pruningClass, summary.Command, summary.CommandID, summary.Status, summary.Completed, summary.ElapsedMs)
		}
	}

	queuePath := filepath.Join(cfg.OutDir, "dist_queue.jsonl")
	queue, err := OpenDistJobQueue(queuePath)
	if err != nil {
		return nil, fmt.Errorf("vade: open dist job queue %q: %w", queuePath, err)
	}

	for _, g := range cfg.Goals {
		if err := ValidateLeanIdent(g.Name); err != nil {
			return nil, fmt.Errorf("vade: invalid dist goal name %q: %w", g.Name, err)
		}
		if err := ValidateLeanStatement(g.Statement); err != nil {
			return nil, fmt.Errorf("vade: invalid dist goal statement for %q: %w", g.Name, err)
		}
		job := DistJob{
			JobID:        ComputeDistJobID(g.Name, g.Statement, toolchainID, cfg.MaxLeanCallsPerJob, cfg.MaxNodesPerJob, cfg.Seed),
			GoalName:     g.Name,
			Statement:    g.Statement,
			Domain:       g.Domain,
			ToolchainID:  toolchainID,
			MaxLeanCalls: cfg.MaxLeanCallsPerJob,
			MaxNodes:     cfg.MaxNodesPerJob,
			Seed:         cfg.Seed,
			MaxRetries:   cfg.MaxRetries,
		}
		if _, _, err := queue.Enqueue(job); err != nil {
			return nil, fmt.Errorf("vade: enqueue dist job %q: %w", g.Name, err)
		}
	}

	// Snapshot base lemmas once so concurrent workers never race on lib.
	var baseLemmas []VerifiedLemma
	if lib != nil {
		baseLemmas = lib.All()
	}

	// Fault-injection hook: SimulateWorkerCrashOnce claims the first job under the
	// configured short LeaseTTL and simulates an abrupt worker crash (returns without
	// completing or failing) so a healthy worker reclaims it after lease expiry.
	if cfg.SimulateWorkerCrashOnce {
		if _, _, _, cerr := queue.ClaimNext("worker-crash-sim", cfg.LeaseTTL, time.Now().UTC()); cerr != nil {
			return nil, fmt.Errorf("vade: simulate worker crash claim: %w", cerr)
		}
	}

	// Healthy worker lease TTL: keep at least 30s so active Lean 4 kernel executions
	// do not expire mid-proof when a test uses a short LeaseTTL (e.g. 120ms) for fast
	// crash-reclaim testing.
	workLeaseTTL := cfg.LeaseTTL
	if workLeaseTTL < 30*time.Second {
		workLeaseTTL = 30 * time.Second
	}
	pollInterval := cfg.LeaseTTL / 4
	if pollInterval < 10*time.Millisecond {
		pollInterval = 10 * time.Millisecond
	}
	if pollInterval > 100*time.Millisecond {
		pollInterval = 100 * time.Millisecond
	}

	var independentAudits atomic.Int64
	var dupDeliveryInjected atomic.Bool
	var workerErrMu sync.Mutex
	var firstWorkerErr error
	recordWorkerErr := func(werr error) {
		if werr == nil {
			return
		}
		workerErrMu.Lock()
		if firstWorkerErr == nil {
			firstWorkerErr = werr
		}
		workerErrMu.Unlock()
	}

	var wg sync.WaitGroup
	for w := 0; w < cfg.Workers; w++ {
		wg.Add(1)
		go func(workerIdx int) {
			defer wg.Done()
			workerID := fmt.Sprintf("worker-%02d", workerIdx)
			workerSandboxDir := filepath.Join(cfg.OutDir, fmt.Sprintf("worker_%d", workerIdx))
			if mkErr := os.MkdirAll(workerSandboxDir, 0o755); mkErr != nil {
				recordWorkerErr(fmt.Errorf("vade: mkdir sandbox %q: %w", workerSandboxDir, mkErr))
				return
			}

			for {
				if ctx.Err() != nil {
					recordWorkerErr(ctx.Err())
					return
				}

				job, _, ok, cerr := queue.ClaimNext(workerID, workLeaseTTL, time.Now().UTC())
				if cerr != nil {
					recordWorkerErr(fmt.Errorf("vade: %s claim next: %w", workerID, cerr))
					return
				}
				if !ok {
					st := queue.Stats()
					if st.Queued == 0 && st.Leased == 0 {
						return
					}
					drSleepWithContext(ctx, pollInterval)
					continue
				}

				art, auditPassed, failReason := drExecuteAndAuditJob(
					ctx,
					job,
					baseLemmas,
					leanBin,
					cfg.LakeDir,
					extraLeanPath,
					toolchainID,
					workerSandboxDir,
					bloodNote,
				)
				if !auditPassed {
					if ferr := queue.Fail(job.JobID, workerID, failReason); ferr != nil {
						recordWorkerErr(fmt.Errorf("vade: %s fail job %s: %w", workerID, job.JobID, ferr))
					}
					continue
				}

				independentAudits.Add(1)
				dup, compErr := queue.Complete(job.JobID, workerID, art)
				if compErr != nil {
					recordWorkerErr(fmt.Errorf("vade: %s complete job %s: %w", workerID, job.JobID, compErr))
					continue
				}

				// Fault-injection hook: SimulateDuplicateDelivery sends a second identical
				// Complete(...) delivery to verify idempotent deduplication without corruption.
				if cfg.SimulateDuplicateDelivery && !dup && dupDeliveryInjected.CompareAndSwap(false, true) {
					dup2, compErr2 := queue.Complete(job.JobID, workerID, art)
					if compErr2 != nil {
						recordWorkerErr(fmt.Errorf("vade: %s duplicate delivery check for %s failed: %w", workerID, job.JobID, compErr2))
						continue
					}
					if !dup2 {
						recordWorkerErr(fmt.Errorf("vade: %s duplicate delivery for %s was not flagged as duplicate", workerID, job.JobID))
						continue
					}
				}
			}
		}(w)
	}
	wg.Wait()

	if firstWorkerErr != nil {
		return nil, firstWorkerErr
	}

	_, chainValid, verr := VerifyDistQueueChain(queuePath)
	if verr != nil {
		return nil, fmt.Errorf("vade: verify dist queue chain %q: %w", queuePath, verr)
	}
	chainValid = chainValid && queue.ChainValid()

	stats := queue.Stats()
	jobs := queue.Jobs()
	sort.Slice(jobs, func(i, j int) bool {
		if jobs[i].GoalName != jobs[j].GoalName {
			return jobs[i].GoalName < jobs[j].GoalName
		}
		return jobs[i].JobID < jobs[j].JobID
	})

	verifiedProved := 0
	verifiedRefuted := 0
	for _, j := range jobs {
		if j.State != DistJobStateVerified || j.Result == nil {
			continue
		}
		switch j.Result.EpistemicStatus {
		case "PROVED":
			verifiedProved++
		case "REFUTED":
			verifiedRefuted++
		}
	}

	reportPath := filepath.Join(cfg.OutDir, "dist_run_report.json")
	report := &DistRunReport{
		ToolchainID:                toolchainID,
		Workers:                    cfg.Workers,
		TotalJobs:                  stats.TotalJobs,
		DeduplicatedSubmits:        stats.DuplicateSubmits,
		VerifiedProved:             verifiedProved,
		VerifiedRefuted:            verifiedRefuted,
		FailedJobs:                 stats.Failed,
		ReclaimedLeases:            stats.ReclaimedLeases,
		DuplicateDeliveriesIgnored: stats.DuplicateCompletes,
		IndependentKernelAudits:    int(independentAudits.Load()),
		BloodScreenApplied:         bloodApplied,
		BloodScreenStatus:          bloodStatus,
		QueueFile:                  queuePath,
		QueueChainValid:            chainValid,
		ReportPath:                 reportPath,
		Jobs:                       jobs,
		ElapsedMs:                  time.Since(runStart).Milliseconds(),
	}

	repBytes, err := json.MarshalIndent(report, "", "  ")
	if err != nil {
		return nil, fmt.Errorf("vade: marshal dist run report: %w", err)
	}
	if err := os.WriteFile(reportPath, append(repBytes, '\n'), 0o644); err != nil {
		return nil, fmt.Errorf("vade: write dist run report %q: %w", reportPath, err)
	}

	return report, nil
}

func drNormalizeConfig(cfg DistRunConfig) (DistRunConfig, error) {
	if strings.TrimSpace(cfg.OutDir) == "" {
		return cfg, errors.New("vade: DistRunConfig.OutDir is required")
	}
	if cfg.Workers <= 0 {
		cfg.Workers = 4
	}
	if cfg.Workers > 16 {
		cfg.Workers = 16
	}
	if cfg.LeaseTTL <= 0 {
		cfg.LeaseTTL = 30 * time.Second
	}
	if cfg.MaxRetries <= 0 {
		cfg.MaxRetries = 3
	}
	if cfg.MaxLeanCallsPerJob <= 0 {
		cfg.MaxLeanCallsPerJob = 6
	}
	if cfg.MaxNodesPerJob <= 0 {
		cfg.MaxNodesPerJob = 12
	}
	if len(cfg.Goals) == 0 {
		cfg.Goals = DefaultDistClusterFixture()
	}
	if cfg.BloodMathLimit <= 0 {
		cfg.BloodMathLimit = 1000
	}
	if cfg.BloodMathSwarms <= 0 {
		cfg.BloodMathSwarms = 1
	}
	return cfg, nil
}

func drCloneLibraryFromSlice(lemmas []VerifiedLemma, excludeName string) *LemmaLibrary {
	clone := NewLemmaLibrary()
	for _, l := range lemmas {
		if l.Name == excludeName {
			continue
		}
		_ = clone.Add(l)
	}
	return clone
}

func drExtractVerifiedProofBody(store *TrajectoryStore, goalName string) string {
	if store == nil {
		return ""
	}
	entries := store.Entries()
	for i := len(entries) - 1; i >= 0; i-- {
		e := entries[i]
		if e.GoalName != goalName {
			continue
		}
		if (e.RecordType == TrajRecordLemmaVerified || e.RecordType == TrajRecordTacticAttempt) &&
			e.VerifiedByLean && strings.TrimSpace(e.ProofBody) != "" {
			return strings.TrimSpace(e.ProofBody)
		}
	}
	return ""
}

func drSleepWithContext(ctx context.Context, d time.Duration) {
	t := time.NewTimer(d)
	defer t.Stop()
	select {
	case <-ctx.Done():
	case <-t.C:
	}
}

func drExecuteAndAuditJob(
	ctx context.Context,
	job *DistJob,
	baseLemmas []VerifiedLemma,
	leanBin, lakeDir, extraLeanPath, toolchainID, workerSandboxDir, bloodNote string,
) (DistJobArtifact, bool, string) {
	jobStart := time.Now()
	if job == nil {
		return DistJobArtifact{}, false, "nil job"
	}

	shortID := job.JobID
	if len(shortID) > 12 {
		shortID = shortID[:12]
	}
	jobDir := filepath.Join(workerSandboxDir, fmt.Sprintf("%s_%s_try%d", job.GoalName, shortID, job.AttemptCount))
	if err := os.MkdirAll(jobDir, 0o755); err != nil {
		return DistJobArtifact{}, false, fmt.Sprintf("mkdir job sandbox: %v", err)
	}

	jobLib := drCloneLibraryFromSlice(baseLemmas, job.GoalName)
	conj := LeanConjecture{
		Name:        job.GoalName,
		Statement:   job.Statement,
		Domain:      job.Domain,
		MaxAttempts: job.MaxLeanCalls,
	}
	opts := ANDORSearchOptions{
		Workers:      1, // outer cluster workers run in parallel without oversubscribing
		MaxNodes:     job.MaxNodes,
		MaxLeanCalls: job.MaxLeanCalls,
		MaxWallTime:  60 * time.Second,
		Seed:         job.Seed,
		LakeDir:      lakeDir,
	}

	res, err := RunParallelBestFirstSearch(
		ctx,
		conj,
		jobLib,
		OfflineTacticProposer{},
		OfflinePatternDecomposer{},
		leanBin,
		jobDir,
		opts,
	)
	if err != nil {
		return DistJobArtifact{}, false, fmt.Sprintf("search error: %v", err)
	}
	if res == nil || res.Outcome == nil {
		return DistJobArtifact{}, false, "search returned empty outcome"
	}

	out := res.Outcome
	switch out.EpistemicStatus {
	case "PROVED":
		if !out.VerifiedByLean {
			return DistJobArtifact{}, false, "PROVED outcome missing VerifiedByLean=true"
		}
		store, serr := OpenTrajectoryStore(res.TrajectoryFile)
		if serr != nil {
			return DistJobArtifact{}, false, fmt.Sprintf("open trajectory store for soundness gate: %v", serr)
		}
		proofBody := drExtractVerifiedProofBody(store, job.GoalName)
		gate := ValidateSoundnessGate(out, proofBody, toolchainID, store)
		if !gate.Passed {
			return DistJobArtifact{}, false, fmt.Sprintf("soundness gate rejected PROVED: %s", strings.Join(gate.FailureReasons, "; "))
		}
		// Independent Lean 4 kernel re-verification in isolated sandbox.
		auditOut, rerr := RunLeanCheckWithLeanPathContext(ctx, leanBin, out.LeanPath, job.GoalName, extraLeanPath)
		if rerr != nil {
			return DistJobArtifact{}, false, fmt.Sprintf("independent Lean kernel re-check failed: %v", rerr)
		}
		verifiedAx, axErr := VerifyLeanAxiomOutput(auditOut, job.GoalName)
		if axErr != nil {
			return DistJobArtifact{}, false, fmt.Sprintf("independent axiom audit failed: %v", axErr)
		}
		art := DistJobArtifact{
			EpistemicStatus: "PROVED",
			VerifiedByLean:  true,
			SoundnessPassed: true,
			Axioms:          verifiedAx,
			ProofBody:       proofBody,
			LeanPath:        out.LeanPath,
			BloodScreenNote: bloodNote,
			ElapsedMs:       time.Since(jobStart).Milliseconds(),
		}
		art.ArtifactHash = ComputeDistArtifactHash(art)
		return art, true, ""

	case "REFUTED":
		if !out.VerifiedByLean {
			return DistJobArtifact{}, false, "REFUTED outcome missing VerifiedByLean=true"
		}
		if strings.TrimSpace(out.LeanPath) == "" {
			return DistJobArtifact{}, false, "REFUTED outcome missing standalone LeanPath"
		}
		refSymbol := job.GoalName + "_refuted"
		// Independent Lean 4 kernel re-verification of the negated theorem in isolated sandbox.
		auditOut, rerr := RunLeanCheckWithLeanPathContext(ctx, leanBin, out.LeanPath, refSymbol, extraLeanPath)
		if rerr != nil {
			return DistJobArtifact{}, false, fmt.Sprintf("independent Lean refutation re-check failed: %v", rerr)
		}
		verifiedAx, axErr := VerifyLeanAxiomOutput(auditOut, refSymbol)
		if axErr != nil {
			return DistJobArtifact{}, false, fmt.Sprintf("independent refutation axiom audit failed: %v", axErr)
		}
		art := DistJobArtifact{
			EpistemicStatus: "REFUTED",
			VerifiedByLean:  true,
			SoundnessPassed: true,
			Axioms:          verifiedAx,
			Counterexample:  out.Counterexample,
			LeanPath:        out.LeanPath,
			BloodScreenNote: bloodNote,
			ElapsedMs:       time.Since(jobStart).Milliseconds(),
		}
		art.ArtifactHash = ComputeDistArtifactHash(art)
		return art, true, ""

	default:
		reason := strings.TrimSpace(out.LastError)
		if reason == "" {
			reason = fmt.Sprintf("unproved epistemic status %q", out.EpistemicStatus)
		}
		return DistJobArtifact{}, false, reason
	}
}
