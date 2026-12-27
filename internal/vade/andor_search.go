package vade

import (
	"container/heap"
	"context"
	"crypto/sha256"
	"encoding/binary"
	"encoding/hex"
	"errors"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"sync"
	"time"
)

// ANDORSearchOptions configures RunParallelBestFirstSearch.
type ANDORSearchOptions struct {
	Workers          int           // parallel Lean 4 verification goroutines (default 4)
	MaxNodes         int           // max graph nodes expanded (default 24)
	MaxLeanCalls     int           // max Lean kernel invocations (default 32)
	MaxWallTime      time.Duration // hard wall-clock budget (default 90s)
	Seed             int64         // deterministic tie-breaking seed
	Hints            []string      // strategy angles for OR expansion
	LakeDir          string        // optional pinned Lake/Mathlib workspace
	Resume           bool          // resume from existing trajectories.jsonl in outDir
	ExportRLVRPath   string        // optional path to export RLVR expert-iteration JSONL
	HeuristicPenalty float64       // priority penalty for heuristic signals (default 0.35; NEVER drops node)
}

// ANDORSearchResult summarizes a parallel best-first AND/OR proof search run.
type ANDORSearchResult struct {
	SearchID           string                `json:"search_id"`
	Outcome            *LeanProofOutcome     `json:"outcome"`
	SoundnessGate      SoundnessGateResult   `json:"soundness_gate"`
	Substrate          *SubstrateAuditReport `json:"substrate"`
	NodesCreated       int                   `json:"nodes_created"`
	NodesExpanded      int                   `json:"nodes_expanded"`
	ANDDecompositions  int                   `json:"and_decompositions"`
	LeanCalls          int                   `json:"lean_calls"`
	CacheHits          int                   `json:"cache_hits"`
	CertifiedPrunes    int                   `json:"certified_prunes"`
	HeuristicPenalties int                   `json:"heuristic_penalties"`
	ResumedEntries     int                   `json:"resumed_entries"`
	TrajectoryFile     string                `json:"trajectory_file"`
	TrajectoryValid    bool                  `json:"trajectory_valid"`
	RLVRExportedRows   int                   `json:"rlvr_exported_rows,omitempty"`
	ElapsedMs          int64                 `json:"elapsed_ms"`
}

type aoSearchNode struct {
	id        string
	parentID  string
	kind      string // "OR" | "AND"
	conj      LeanConjecture
	hint      string
	branchIdx int
	attempt   int
	depth     int
	prevErr   string
	priority  float64
	tieBreak  uint64
	seqOrder  int
}

type aoNodeHeap []*aoSearchNode

func (h aoNodeHeap) Len() int { return len(h) }
func (h aoNodeHeap) Less(i, j int) bool {
	if h[i].priority != h[j].priority {
		return h[i].priority > h[j].priority // max-heap on priority
	}
	if h[i].tieBreak != h[j].tieBreak {
		return h[i].tieBreak < h[j].tieBreak
	}
	return h[i].seqOrder < h[j].seqOrder
}
func (h aoNodeHeap) Swap(i, j int) { h[i], h[j] = h[j], h[i] }
func (h *aoNodeHeap) Push(x any)   { *h = append(*h, x.(*aoSearchNode)) }
func (h *aoNodeHeap) Pop() any {
	old := *h
	n := len(old)
	item := old[n-1]
	*h = old[:n-1]
	return item
}

type aoEvalOutcome struct {
	node            *aoSearchNode
	workerID        int
	body            string
	cacheKey        string
	cacheHit        bool
	leanCalled      bool
	budgetExhausted bool
	proved          bool
	axioms          string
	usedLemmas      []string
	neededPrior     []VerifiedLemma
	errMsg          string
	isAntiCheat     bool
	elapsedMs       int64
}

type aoBudgetAndDedup struct {
	mu           sync.Mutex
	maxLeanCalls int
	leanCalls    int
	inFlightKeys map[string]chan struct{}
}

func aoNewBudgetAndDedup(maxLeanCalls int) *aoBudgetAndDedup {
	return &aoBudgetAndDedup{
		maxLeanCalls: maxLeanCalls,
		inFlightKeys: make(map[string]chan struct{}),
	}
}

func (b *aoBudgetAndDedup) tryReserveLeanCall() bool {
	b.mu.Lock()
	defer b.mu.Unlock()
	if b.leanCalls >= b.maxLeanCalls {
		return false
	}
	b.leanCalls++
	return true
}

func (b *aoBudgetAndDedup) usedLeanCalls() int {
	b.mu.Lock()
	defer b.mu.Unlock()
	return b.leanCalls
}

func (b *aoBudgetAndDedup) addExternalLeanCall() {
	b.mu.Lock()
	defer b.mu.Unlock()
	b.leanCalls++
}

func (b *aoBudgetAndDedup) acquireInFlight(key string) (waitCh chan struct{}, release func()) {
	b.mu.Lock()
	if ch, busy := b.inFlightKeys[key]; busy {
		b.mu.Unlock()
		return ch, nil
	}
	ch := make(chan struct{})
	b.inFlightKeys[key] = ch
	b.mu.Unlock()
	return nil, func() {
		b.mu.Lock()
		delete(b.inFlightKeys, key)
		close(ch)
		b.mu.Unlock()
	}
}

func aoSHA256Hex(s string) string {
	sum := sha256.Sum256([]byte(s))
	return hex.EncodeToString(sum[:])
}

func aoTieBreak(seed int64, nodeID string) uint64 {
	var buf [8]byte
	binary.LittleEndian.PutUint64(buf[:], uint64(seed))
	h := sha256.New()
	_, _ = h.Write(buf[:])
	_, _ = h.Write([]byte(nodeID))
	sum := h.Sum(nil)
	return binary.LittleEndian.Uint64(sum[:8])
}

func aoNormalizeOptions(opts ANDORSearchOptions) ANDORSearchOptions {
	if opts.Workers <= 0 {
		opts.Workers = 4
	}
	if opts.Workers > 16 {
		opts.Workers = 16
	}
	if opts.MaxNodes <= 0 {
		opts.MaxNodes = 24
	}
	if opts.MaxLeanCalls <= 0 {
		opts.MaxLeanCalls = 32
	}
	if opts.MaxWallTime <= 0 {
		opts.MaxWallTime = 90 * time.Second
	}
	if opts.HeuristicPenalty <= 0 {
		opts.HeuristicPenalty = 0.35
	}
	if len(opts.Hints) == 0 {
		opts.Hints = append([]string(nil), defaultTreeHints...)
	}
	return opts
}

func aoResolveLeanBin(explicit string) (string, error) {
	trimmed := strings.TrimSpace(explicit)
	if trimmed != "" && trimmed != "lean" {
		if _, err := os.Stat(trimmed); err == nil {
			return trimmed, nil
		}
		if p, err := exec.LookPath(trimmed); err == nil {
			return p, nil
		}
		return "", fmt.Errorf("vade: lean binary %q not accessible", trimmed)
	}
	if p, err := exec.LookPath("lean"); err == nil {
		return p, nil
	}
	if home, err := os.UserHomeDir(); err == nil {
		cand := filepath.Join(home, ".elan", "bin", "lean")
		if info, serr := os.Stat(cand); serr == nil && !info.IsDir() {
			return cand, nil
		}
	}
	return "", errors.New("vade: lean binary not found on PATH or $HOME/.elan/bin/lean")
}

func aoCombineLeanPath(a, b string) string {
	a = strings.TrimSpace(a)
	b = strings.TrimSpace(b)
	if a == "" {
		return b
	}
	if b == "" {
		return a
	}
	return a + string(os.PathListSeparator) + b
}

func aoMakeSearchID(name, stmt string, seed int64, started time.Time) string {
	raw := fmt.Sprintf("%s|%s|%d|%d", name, stmt, seed, started.UnixNano())
	return "andor-" + aoSHA256Hex(raw)[:12]
}

// RunParallelBestFirstSearch executes Noether's parallel best-first AND/OR proof search
// with certified counterexample pruning, non-discarding heuristic priority penalties,
// content-addressed Lean proof caching, SHA-256 hash-chained trajectory logging,
// interrupt/resume support, and 6-check soundness gating.
func RunParallelBestFirstSearch(
	ctx context.Context,
	conj LeanConjecture,
	lib *LemmaLibrary,
	proposer LeanProposer,
	decomposer LeanDecomposer,
	leanBin, outDir string,
	opts ANDORSearchOptions,
) (*ANDORSearchResult, error) {
	start := time.Now()
	if err := ValidateLeanIdent(conj.Name); err != nil {
		return nil, err
	}
	if err := ValidateLeanStatement(conj.Statement); err != nil {
		return nil, err
	}
	if lib != nil && lib.Has(conj.Name) {
		return nil, fmt.Errorf("lemma %q already exists in library", conj.Name)
	}
	if proposer == nil {
		return nil, errors.New("vade: proposer is nil")
	}
	if strings.TrimSpace(outDir) == "" {
		return nil, errors.New("vade: outDir is required")
	}
	if err := os.MkdirAll(outDir, 0o755); err != nil {
		return nil, fmt.Errorf("vade: mkdir %q: %w", outDir, err)
	}

	resolvedLean, err := aoResolveLeanBin(leanBin)
	if err != nil {
		return nil, err
	}
	leanBin = resolvedLean
	opts = aoNormalizeOptions(opts)

	searchCtx, searchCancel := context.WithTimeout(ctx, opts.MaxWallTime)
	defer searchCancel()

	// 1. Substrate Probe & Coverage Audit.
	substrate, err := ProbeLeanSubstrate(searchCtx, leanBin, opts.LakeDir)
	if err != nil {
		return nil, fmt.Errorf("vade: probe lean substrate: %w", err)
	}
	substrate.DomainCoverage = AuditLibraryCoverage(substrate, lib)
	if strings.TrimSpace(substrate.LeanBin) != "" {
		leanBin = substrate.LeanBin
	}
	toolchainID := substrate.ToolchainID
	extraLeanPath := strings.TrimSpace(substrate.Pin.LeanPath)

	// Open append-only hash-chained trajectory store.
	trajPath := filepath.Join(outDir, "trajectories.jsonl")
	store, err := OpenTrajectoryStore(trajPath)
	if err != nil {
		return nil, fmt.Errorf("vade: open trajectory store: %w", err)
	}

	searchID := aoMakeSearchID(conj.Name, conj.Statement, opts.Seed, start)
	stmtHash := aoSHA256Hex(strings.TrimSpace(conj.Statement))

	res := &ANDORSearchResult{
		SearchID:       searchID,
		Substrate:      substrate,
		TrajectoryFile: store.Path(),
	}

	var prior []VerifiedLemma
	if lib != nil {
		prior = SelectRelevantLemmas(conj, lib.All(), conj.MaxContextLemmas)
	}

	// Resume fast-path: inspect existing trajectory entries if Resume is enabled.
	if opts.Resume {
		existing := store.Entries()
		res.ResumedEntries = len(existing)
		if resumed, ok := aoTryResumeVerified(existing, conj, lib, prior, outDir, toolchainID, stmtHash, searchID, store, start); ok {
			res.CacheHits = resumed.cacheHits
			res.CertifiedPrunes = resumed.certifiedPrunes
			res.Outcome = resumed.outcome
			res.SoundnessGate = resumed.gate
			res.TrajectoryValid = store.ChainValid()
			if opts.ExportRLVRPath != "" {
				if rows, eerr := store.ExportRLVRTrajectories(opts.ExportRLVRPath); eerr == nil {
					res.RLVRExportedRows = rows
				} else {
					return res, fmt.Errorf("vade: export RLVR trajectories: %w", eerr)
				}
			}
			res.ElapsedMs = time.Since(start).Milliseconds()
			return res, nil
		}
	}

	// Record search_start.
	if _, err := store.Append(TrajectoryEntry{
		RecordType:      TrajRecordSearchStart,
		SearchID:        searchID,
		NodeID:          "root",
		NodeKind:        "OR",
		GoalName:        conj.Name,
		Statement:       conj.Statement,
		StatementHash:   stmtHash,
		EpistemicStatus: "UNKNOWN",
		ToolchainID:     toolchainID,
	}); err != nil {
		return nil, fmt.Errorf("vade: log search_start: %w", err)
	}

	budget := aoNewBudgetAndDedup(opts.MaxLeanCalls)

	// 2. Phase 1 — Certified Counterexample Gate (PruningCertified).
	if !conj.SkipCounterexample {
		if cex := HuntCounterexample(conj.Statement); cex.Found {
			cexStart := time.Now()
			refPath, axLine, rerr := VerifyCounterexampleInLean(leanBin, outDir, conj.Name, conj.Statement, cex)
			cexMs := time.Since(cexStart).Milliseconds()
			budget.addExternalLeanCall()
			if rerr == nil {
				if verifiedAx, axErr := VerifyLeanAxiomOutput(axLine, conj.Name+"_refuted"); axErr == nil {
					axLine = verifiedAx
					res.CertifiedPrunes++
					res.LeanCalls = budget.usedLeanCalls()
					_, _ = store.Append(TrajectoryEntry{
						RecordType:      TrajRecordCertifiedRefutation,
						SearchID:        searchID,
						NodeID:          "root",
						NodeKind:        "OR",
						GoalName:        conj.Name,
						Statement:       conj.Statement,
						StatementHash:   stmtHash,
						ProofBody:       cex.Summary,
						VerifiedByLean:  true,
						EpistemicStatus: "REFUTED",
						PruningClass:    PruningCertified,
						Axioms:          axLine,
						ElapsedMs:       cexMs,
						ToolchainID:     toolchainID,
					})
					_, _ = store.Append(TrajectoryEntry{
						RecordType:      TrajRecordSearchComplete,
						SearchID:        searchID,
						NodeID:          "root",
						NodeKind:        "OR",
						GoalName:        conj.Name,
						Statement:       conj.Statement,
						StatementHash:   stmtHash,
						VerifiedByLean:  true,
						EpistemicStatus: "REFUTED",
						PruningClass:    PruningCertified,
						Axioms:          axLine,
						ElapsedMs:       time.Since(start).Milliseconds(),
						ToolchainID:     toolchainID,
					})
					res.Outcome = &LeanProofOutcome{
						Name:            conj.Name,
						Statement:       conj.Statement,
						Domain:          conj.Domain,
						EpistemicStatus: "REFUTED",
						VerifiedByLean:  true,
						Axioms:          axLine,
						Counterexample:  cex.Summary,
						LeanPath:        refPath,
						Attempts:        0,
						ElapsedMs:       time.Since(start).Milliseconds(),
					}
					res.TrajectoryValid = store.ChainValid()
					if opts.ExportRLVRPath != "" {
						rows, eerr := store.ExportRLVRTrajectories(opts.ExportRLVRPath)
						if eerr != nil {
							return res, fmt.Errorf("vade: export RLVR trajectories: %w", eerr)
						}
						res.RLVRExportedRows = rows
					}
					res.ElapsedMs = time.Since(start).Milliseconds()
					return res, nil
				}
			}
			// Counterexample candidate failed Lean certification: log as heuristic signal and continue!
			res.HeuristicPenalties++
			_, _ = store.Append(TrajectoryEntry{
				RecordType:      TrajRecordHeuristicRepriorit,
				SearchID:        searchID,
				NodeID:          "root",
				NodeKind:        "OR",
				GoalName:        conj.Name,
				Statement:       conj.Statement,
				StatementHash:   stmtHash,
				VerifiedByLean:  false,
				EpistemicStatus: "UNKNOWN",
				PruningClass:    PruningHeuristic,
				ErrorMsg:        fmt.Sprintf("unverified counterexample candidate ignored: %v", rerr),
				ElapsedMs:       cexMs,
				ToolchainID:     toolchainID,
			})
		}
	}

	// 3. Phase 2 — Parallel Best-First OR Expansion + Content-Addressed Caching.
	win, phaseStats := aoRunORSearch(
		searchCtx, conj, prior, proposer, leanBin, outDir, extraLeanPath,
		toolchainID, stmtHash, searchID, "root", opts, store, budget,
	)
	res.NodesCreated += phaseStats.nodesCreated
	res.NodesExpanded += phaseStats.nodesExpanded
	res.CacheHits += phaseStats.cacheHits
	res.HeuristicPenalties += phaseStats.heuristicPenalties
	res.LeanCalls = budget.usedLeanCalls()

	if win != nil {
		return aoFinalizeProved(
			res, conj, lib, win, false, nil, nil,
			phaseStats.attempts, outDir, toolchainID, stmtHash, searchID, store, opts, start,
		)
	}

	// 4. Phase 3 — AND-Node Decomposition if direct OR nodes exhausted or stalled.
	var verifiedSubs []string
	var refutedSubs []string
	lastErr := phaseStats.lastErr

	if decomposer != nil && searchCtx.Err() == nil && budget.usedLeanCalls() < opts.MaxLeanCalls {
		subConjs, derr := decomposer.Decompose(searchCtx, conj, prior, lastErr)
		if derr == nil && len(subConjs) > 0 {
			if len(subConjs) > 5 {
				subConjs = subConjs[:5]
			}
			res.ANDDecompositions++
			andNodeID := fmt.Sprintf("and-%d", res.ANDDecompositions)
			res.NodesCreated++ // AND node itself

			subNames := make([]string, 0, len(subConjs))
			for _, sc := range subConjs {
				subNames = append(subNames, sc.Name)
			}
			_, _ = store.Append(TrajectoryEntry{
				RecordType:      TrajRecordANDDecomposition,
				SearchID:        searchID,
				NodeID:          andNodeID,
				ParentID:        "root",
				NodeKind:        "AND",
				GoalName:        conj.Name,
				Statement:       conj.Statement,
				StatementHash:   stmtHash,
				EpistemicStatus: "UNKNOWN",
				AuxLemmas:       subNames,
				ToolchainID:     toolchainID,
			})

			localVerified := make([]VerifiedLemma, 0, len(subConjs))
			allSubsOK := true

			for idx, sub := range subConjs {
				if searchCtx.Err() != nil || budget.usedLeanCalls() >= opts.MaxLeanCalls {
					allSubsOK = false
					break
				}
				if strings.TrimSpace(sub.Name) == "" {
					sub.Name = fmt.Sprintf("%s_sub_%d", conj.Name, idx+1)
				}
				if err := ValidateLeanIdent(sub.Name); err != nil {
					allSubsOK = false
					continue
				}
				if err := ValidateLeanStatement(sub.Statement); err != nil {
					allSubsOK = false
					continue
				}
				if lib != nil && lib.Has(sub.Name) {
					verifiedSubs = append(verifiedSubs, sub.Name)
					continue
				}

				subHash := aoSHA256Hex(strings.TrimSpace(sub.Statement))

				// Check certified counterexample on sub-lemma before attempting proof.
				if !sub.SkipCounterexample {
					if cex := HuntCounterexample(sub.Statement); cex.Found {
						if _, axLine, rerr := VerifyCounterexampleInLean(leanBin, outDir, sub.Name, sub.Statement, cex); rerr == nil {
							budget.addExternalLeanCall()
							res.CertifiedPrunes++
							refutedSubs = append(refutedSubs, sub.Name)
							_, _ = store.Append(TrajectoryEntry{
								RecordType:      TrajRecordCertifiedRefutation,
								SearchID:        searchID,
								NodeID:          fmt.Sprintf("%s-sub-%d", andNodeID, idx+1),
								ParentID:        andNodeID,
								NodeKind:        "OR",
								GoalName:        sub.Name,
								Statement:       sub.Statement,
								StatementHash:   subHash,
								ProofBody:       cex.Summary,
								VerifiedByLean:  true,
								EpistemicStatus: "REFUTED",
								PruningClass:    PruningCertified,
								Axioms:          axLine,
								ToolchainID:     toolchainID,
							})
							allSubsOK = false
							break
						}
					}
				}

				subPrior := prior
				if lib != nil {
					subPrior = SelectRelevantLemmas(sub, lib.All(), conj.MaxContextLemmas)
				} else if len(localVerified) > 0 {
					subPrior = append(append([]VerifiedLemma(nil), prior...), localVerified...)
				}

				subOpts := opts
				subOpts.MaxNodes = max(4, opts.MaxNodes/3)
				subWin, subStats := aoRunORSearch(
					searchCtx, sub, subPrior, proposer, leanBin, outDir, extraLeanPath,
					toolchainID, subHash, searchID, fmt.Sprintf("%s-sub-%d", andNodeID, idx+1),
					subOpts, store, budget,
				)
				res.NodesCreated += subStats.nodesCreated
				res.NodesExpanded += subStats.nodesExpanded
				res.CacheHits += subStats.cacheHits
				res.HeuristicPenalties += subStats.heuristicPenalties
				res.LeanCalls = budget.usedLeanCalls()

				if subWin == nil {
					allSubsOK = false
					continue
				}

				// Persist verified sub-lemma standalone .lean file and add to library.
				subLeanPath := filepath.Join(outDir, sub.Name+".lean")
				subStandalone := EnsureCoreDefsFor(PreambleFor(subWin.neededPrior), sub.Statement) +
					RenderTheoremWithHoistedDecls(sub.Name, sub.Statement, subWin.body, false)
				_ = os.WriteFile(subLeanPath, []byte(subStandalone), 0o644)

				vl := VerifiedLemma{
					Name:       sub.Name,
					Statement:  sub.Statement,
					Domain:     sub.Domain,
					ProofBody:  strings.ReplaceAll(subWin.body, "\r\n", "\n"),
					Axioms:     subWin.axioms,
					LeanPath:   subLeanPath,
					VerifiedAt: time.Now().UTC().Format(time.RFC3339),
					ElapsedMs:  subWin.elapsedMs,
				}
				if lib != nil {
					_ = lib.Add(vl)
				}
				localVerified = append(localVerified, vl)
				verifiedSubs = append(verifiedSubs, sub.Name)

				_, _ = store.Append(TrajectoryEntry{
					RecordType:      TrajRecordLemmaVerified,
					SearchID:        searchID,
					NodeID:          subWin.node.id,
					ParentID:        andNodeID,
					NodeKind:        "OR",
					GoalName:        sub.Name,
					Statement:       sub.Statement,
					StatementHash:   subHash,
					ProofBody:       subWin.body,
					CacheKey:        subWin.cacheKey,
					CacheHit:        subWin.cacheHit,
					VerifiedByLean:  true,
					EpistemicStatus: "PROVED",
					Axioms:          subWin.axioms,
					AuxLemmas:       subWin.usedLemmas,
					ElapsedMs:       subWin.elapsedMs,
					WorkerID:        subWin.workerID,
					ToolchainID:     toolchainID,
				})
			}

			// Attempt to close the parent goal using the newly verified sub-lemmas.
			if len(verifiedSubs) > 0 && (allSubsOK || len(refutedSubs) == 0) && searchCtx.Err() == nil && budget.usedLeanCalls() < opts.MaxLeanCalls {
				var updatedPrior []VerifiedLemma
				if lib != nil {
					updatedPrior = SelectRelevantLemmas(conj, lib.All(), conj.MaxContextLemmas)
				} else {
					updatedPrior = append(append([]VerifiedLemma(nil), prior...), localVerified...)
				}
				synthOpts := opts
				synthOpts.MaxNodes = max(6, opts.MaxNodes/2)
				synthWin, synthStats := aoRunORSearch(
					searchCtx, conj, updatedPrior, proposer, leanBin, outDir, extraLeanPath,
					toolchainID, stmtHash, searchID, andNodeID+"-close",
					synthOpts, store, budget,
				)
				res.NodesCreated += synthStats.nodesCreated
				res.NodesExpanded += synthStats.nodesExpanded
				res.CacheHits += synthStats.cacheHits
				res.HeuristicPenalties += synthStats.heuristicPenalties
				res.LeanCalls = budget.usedLeanCalls()
				if synthStats.lastErr != "" {
					lastErr = synthStats.lastErr
				}
				if synthWin != nil {
					return aoFinalizeProved(
						res, conj, lib, synthWin, true, verifiedSubs, refutedSubs,
						phaseStats.attempts+synthStats.attempts, outDir, toolchainID, stmtHash, searchID, store, opts, start,
					)
				}
			}
		}
	}

	// Exhausted without proof: finalize as UNKNOWN.
	res.LeanCalls = budget.usedLeanCalls()
	outcome := &LeanProofOutcome{
		Name:              conj.Name,
		Statement:         conj.Statement,
		Domain:            conj.Domain,
		EpistemicStatus:   "UNKNOWN",
		VerifiedByLean:    false,
		Decomposed:        res.ANDDecompositions > 0,
		SubLemmas:         verifiedSubs,
		RefutedSubLemmas:  refutedSubs,
		TreeBranchesTried: res.NodesExpanded,
		Attempts:          phaseStats.attempts,
		LastError:         lastErr,
		ElapsedMs:         time.Since(start).Milliseconds(),
	}
	_, _ = store.Append(TrajectoryEntry{
		RecordType:      TrajRecordSearchComplete,
		SearchID:        searchID,
		NodeID:          "root",
		NodeKind:        "OR",
		GoalName:        conj.Name,
		Statement:       conj.Statement,
		StatementHash:   stmtHash,
		VerifiedByLean:  false,
		EpistemicStatus: "UNKNOWN",
		ErrorMsg:        lastErr,
		ElapsedMs:       time.Since(start).Milliseconds(),
		ToolchainID:     toolchainID,
	})
	res.Outcome = outcome
	res.SoundnessGate = ValidateSoundnessGate(outcome, "", toolchainID, store)
	res.TrajectoryValid = store.ChainValid()
	if opts.ExportRLVRPath != "" {
		rows, eerr := store.ExportRLVRTrajectories(opts.ExportRLVRPath)
		if eerr != nil {
			return res, fmt.Errorf("vade: export RLVR trajectories: %w", eerr)
		}
		res.RLVRExportedRows = rows
	}
	res.ElapsedMs = time.Since(start).Milliseconds()
	return res, nil
}

type aoORPhaseStats struct {
	nodesCreated       int
	nodesExpanded      int
	cacheHits          int
	heuristicPenalties int
	attempts           int
	lastErr            string
}

func aoRunORSearch(
	ctx context.Context,
	conj LeanConjecture,
	prior []VerifiedLemma,
	proposer LeanProposer,
	leanBin, outDir, extraLeanPath string,
	toolchainID, stmtHash, searchID, parentPrefix string,
	opts ANDORSearchOptions,
	store *TrajectoryStore,
	budget *aoBudgetAndDedup,
) (*aoEvalOutcome, aoORPhaseStats) {
	var stats aoORPhaseStats
	pq := &aoNodeHeap{}
	heap.Init(pq)

	nextSeq := 0
	pushNode := func(parentID, id, hint string, branchIdx, attempt, depth int, prevErr string, prio float64) {
		nextSeq++
		n := &aoSearchNode{
			id:        id,
			parentID:  parentID,
			kind:      "OR",
			conj:      conj,
			hint:      hint,
			branchIdx: branchIdx,
			attempt:   attempt,
			depth:     depth,
			prevErr:   prevErr,
			priority:  prio,
			tieBreak:  aoTieBreak(opts.Seed, id),
			seqOrder:  nextSeq,
		}
		heap.Push(pq, n)
		stats.nodesCreated++
	}

	// Seed root direct branch 0 (clean attempt-1) + distinct strategy hint branches.
	pushNode(parentPrefix, parentPrefix+"-or0", "", 0, 1, 0, "", 1.0)
	for i, hint := range opts.Hints {
		h := strings.TrimSpace(hint)
		if h == "" {
			continue
		}
		prio := 0.90 - 0.05*float64(i)
		pushNode(parentPrefix, fmt.Sprintf("%s-h%d", parentPrefix, i+1), h, i+1, 1, 0, "", prio)
	}

	maxAttemptsPerBranch := conj.MaxAttempts
	if maxAttemptsPerBranch <= 0 {
		maxAttemptsPerBranch = 3
	}

	phaseCtx, phaseCancel := context.WithCancel(ctx)
	defer phaseCancel()

	doneCh := make(chan aoEvalOutcome, opts.Workers*2)
	errCounts := make(map[string]int)
	bodyCounts := make(map[string]int)

	inFlight := 0
	var winner *aoEvalOutcome

	for {
		for inFlight < opts.Workers && pq.Len() > 0 && stats.nodesExpanded < opts.MaxNodes && phaseCtx.Err() == nil {
			// Avoid launching unbounded speculative workers when Lean budget is already zero
			// (still allow cached nodes if inFlight == 0, bounded by 1 at a time when budget exhausted).
			if budget.usedLeanCalls() >= opts.MaxLeanCalls && inFlight > 0 {
				break
			}
			node := heap.Pop(pq).(*aoSearchNode)
			stats.nodesExpanded++
			inFlight++
			workerID := ((stats.nodesExpanded - 1) % opts.Workers) + 1

			_, _ = store.Append(TrajectoryEntry{
				RecordType:    TrajRecordNodeExpanded,
				SearchID:      searchID,
				NodeID:        node.id,
				ParentID:      node.parentID,
				NodeKind:      node.kind,
				GoalName:      conj.Name,
				Statement:     conj.Statement,
				StatementHash: stmtHash,
				Priority:      node.priority,
				Depth:         node.depth,
				WorkerID:      workerID,
				ToolchainID:   toolchainID,
			})

			go func(n *aoSearchNode, wid int) {
				ev := aoEvalORNode(
					phaseCtx, n, wid, prior, proposer, leanBin, outDir, extraLeanPath,
					toolchainID, stmtHash, searchID, store, budget,
				)
				doneCh <- ev
			}(node, workerID)
		}

		if inFlight == 0 {
			break
		}

		ev := <-doneCh
		inFlight--
		stats.attempts++
		if ev.cacheHit {
			stats.cacheHits++
		}

		if ev.proved {
			winner = &ev
			phaseCancel()
			for inFlight > 0 {
				<-doneCh
				inFlight--
			}
			break
		}

		if ev.budgetExhausted {
			if ev.errMsg != "" {
				stats.lastErr = ev.errMsg
			}
			// Drain remaining in-flight workers and stop expanding.
			phaseCancel()
			for inFlight > 0 {
				<-doneCh
				inFlight--
			}
			break
		}

		if ev.errMsg != "" {
			stats.lastErr = ev.errMsg
		}

		// Heuristic signal detection: repeat error signature, repeat body, or anti-cheat failure.
		// CRITICAL INVARIANT: Heuristic signals ONLY lower priority — NEVER discard/delete a branch!
		errFP := NormalizeLeanErrorFingerprint(ev.errMsg)
		errCounts[errFP]++
		bodyDigest, _ := CanonicalBodyDigest(ev.body)
		if bodyDigest != "" {
			bodyCounts[bodyDigest]++
		}

		heuristicTriggered := ev.isAntiCheat || errCounts[errFP] >= 2 || (bodyDigest != "" && bodyCounts[bodyDigest] >= 2)
		nextPrio := ev.node.priority - 0.15
		if heuristicTriggered {
			nextPrio = ev.node.priority - opts.HeuristicPenalty
			stats.heuristicPenalties++
		}

		if ev.node.attempt < maxAttemptsPerBranch && stats.nodesCreated < opts.MaxNodes*3 && phaseCtx.Err() == nil {
			childID := fmt.Sprintf("%s-r%d", ev.node.id, ev.node.attempt+1)
			if heuristicTriggered {
				_, _ = store.Append(TrajectoryEntry{
					RecordType:      TrajRecordHeuristicRepriorit,
					SearchID:        searchID,
					NodeID:          childID,
					ParentID:        ev.node.id,
					NodeKind:        "OR",
					GoalName:        conj.Name,
					Statement:       conj.Statement,
					StatementHash:   stmtHash,
					ProofBody:       ev.body,
					VerifiedByLean:  false,
					EpistemicStatus: "UNKNOWN",
					PruningClass:    PruningHeuristic,
					ErrorMsg:        ev.errMsg,
					Priority:        nextPrio,
					Depth:           ev.node.depth + 1,
					WorkerID:        ev.workerID,
					ToolchainID:     toolchainID,
				})
			}
			pushNode(ev.node.id, childID, ev.node.hint, ev.node.branchIdx, ev.node.attempt+1, ev.node.depth+1, ev.errMsg, nextPrio)
		} else if heuristicTriggered {
			_, _ = store.Append(TrajectoryEntry{
				RecordType:      TrajRecordHeuristicRepriorit,
				SearchID:        searchID,
				NodeID:          ev.node.id,
				ParentID:        ev.node.parentID,
				NodeKind:        "OR",
				GoalName:        conj.Name,
				Statement:       conj.Statement,
				StatementHash:   stmtHash,
				ProofBody:       ev.body,
				VerifiedByLean:  false,
				EpistemicStatus: "UNKNOWN",
				PruningClass:    PruningHeuristic,
				ErrorMsg:        ev.errMsg,
				Priority:        nextPrio,
				Depth:           ev.node.depth,
				WorkerID:        ev.workerID,
				ToolchainID:     toolchainID,
			})
		}
	}

	return winner, stats
}

func aoEvalORNode(
	ctx context.Context,
	node *aoSearchNode,
	workerID int,
	prior []VerifiedLemma,
	proposer LeanProposer,
	leanBin, outDir, extraLeanPath string,
	toolchainID, stmtHash, searchID string,
	store *TrajectoryStore,
	budget *aoBudgetAndDedup,
) aoEvalOutcome {
	t0 := time.Now()
	ev := aoEvalOutcome{
		node:     node,
		workerID: workerID,
	}

	if err := ctx.Err(); err != nil {
		ev.errMsg = err.Error()
		ev.elapsedMs = time.Since(t0).Milliseconds()
		return ev
	}

	// Format strategy hint + previous error for proposer.
	prevFeedback := node.prevErr
	if node.hint != "" {
		if prevFeedback == "" {
			prevFeedback = fmt.Sprintf("Strategy angle for this branch: %s", node.hint)
		} else {
			prevFeedback = fmt.Sprintf("Strategy angle: %s\nPrevious error: %s", node.hint, prevFeedback)
		}
	}

	body, err := proposer.Propose(ctx, node.conj, prior, node.attempt, prevFeedback)
	if err != nil {
		ev.errMsg = fmt.Sprintf("proposer error: %v", err)
		ev.elapsedMs = time.Since(t0).Milliseconds()
		return ev
	}
	ev.body = body

	// Anti-cheat guard before touching Lean 4.
	if err := VerifyCandidateProofBody(body); err != nil {
		ev.isAntiCheat = true
		ev.errMsg = fmt.Sprintf("anti-cheat guard rejected proof body: %v", err)
		ev.elapsedMs = time.Since(t0).Milliseconds()
		if obs, ok := proposer.(LeanAttemptObserver); ok {
			obs.OnAttemptResult(node.conj, body, false, ev.errMsg)
		}
		_, _ = store.Append(TrajectoryEntry{
			RecordType:      TrajRecordTacticAttempt,
			SearchID:        searchID,
			NodeID:          node.id,
			ParentID:        node.parentID,
			NodeKind:        "OR",
			GoalName:        node.conj.Name,
			Statement:       node.conj.Statement,
			StatementHash:   stmtHash,
			ProofBody:       body,
			VerifiedByLean:  false,
			EpistemicStatus: "UNKNOWN",
			ErrorMsg:        ev.errMsg,
			Priority:        node.priority,
			Depth:           node.depth,
			ElapsedMs:       ev.elapsedMs,
			WorkerID:        workerID,
			ToolchainID:     toolchainID,
		})
		return ev
	}

	neededPrior := extractReferencedPrior(node.conj.Statement, body, prior)
	ev.neededPrior = neededPrior
	ev.usedLemmas = extractUsedLemmas(body, prior)

	preambleSrc := EnsureCoreDefsFor(PreambleFor(neededPrior), node.conj.Statement)
	preambleHash := aoSHA256Hex(preambleSrc + "\x00" + toolchainID)
	cacheKey := ComputeProofCacheKey(node.conj.Statement, preambleHash, body)
	ev.cacheKey = cacheKey

	// 1. Check content-addressed cache BEFORE invoking Lean 4.
	if verdict, hit := store.LookupCache(cacheKey); hit {
		return aoApplyCachedVerdict(ev, verdict, proposer, stmtHash, searchID, toolchainID, store, t0)
	}

	// 2. In-flight deduplication across parallel workers.
	for {
		waitCh, release := budget.acquireInFlight(cacheKey)
		if waitCh != nil {
			select {
			case <-waitCh:
				if verdict, hit := store.LookupCache(cacheKey); hit {
					return aoApplyCachedVerdict(ev, verdict, proposer, stmtHash, searchID, toolchainID, store, t0)
				}
				continue
			case <-ctx.Done():
				ev.errMsg = ctx.Err().Error()
				ev.elapsedMs = time.Since(t0).Milliseconds()
				return ev
			}
		}
		defer release()
		break
	}

	// Re-check cache after acquiring in-flight lock.
	if verdict, hit := store.LookupCache(cacheKey); hit {
		return aoApplyCachedVerdict(ev, verdict, proposer, stmtHash, searchID, toolchainID, store, t0)
	}

	// Reserve a Lean 4 kernel call from the global budget.
	if !budget.tryReserveLeanCall() {
		ev.budgetExhausted = true
		ev.errMsg = "max Lean kernel call budget reached"
		ev.elapsedMs = time.Since(t0).Milliseconds()
		return ev
	}
	ev.leanCalled = true

	// Render candidate Lean source with hoisted declarations.
	thmSrc := RenderTheoremWithHoistedDecls(node.conj.Name, node.conj.Statement, body, false)
	cachedMod, cachedDir, inlinePrefix, _, cerr := defaultLeanPreambleCache.ResolvePreambleContext(ctx, leanBin, neededPrior, node.conj.Statement)
	if cerr != nil {
		cachedMod, cachedDir = "", ""
		inlinePrefix = preambleSrc
	}
	checkSrc := inlinePrefix + thmSrc
	if cachedMod != "" {
		checkSrc = "import " + cachedMod + "\n\n" + inlinePrefix + thmSrc
	}

	// Unique per-worker temp file so parallel workers never clobber each other.
	safeID := strings.NewReplacer("/", "_", "\\", "_", " ", "_", ":", "_").Replace(node.id)
	tmpLeanPath := filepath.Join(outDir, fmt.Sprintf(".ao_%s_w%d_%s.lean", node.conj.Name, workerID, safeID))
	if err := os.WriteFile(tmpLeanPath, []byte(checkSrc), 0o644); err != nil {
		ev.errMsg = fmt.Sprintf("write temp lean file: %v", err)
		ev.elapsedMs = time.Since(t0).Milliseconds()
		return ev
	}
	defer func() { _ = os.Remove(tmpLeanPath) }()

	leanPathArg := aoCombineLeanPath(cachedDir, extraLeanPath)
	out, runErr := RunLeanCheckWithLeanPathContext(ctx, leanBin, tmpLeanPath, node.conj.Name, leanPathArg)
	ev.elapsedMs = time.Since(t0).Milliseconds()

	if runErr != nil {
		ev.errMsg = runErr.Error()
		if obs, ok := proposer.(LeanAttemptObserver); ok {
			obs.OnAttemptResult(node.conj, body, false, ev.errMsg)
		}
		_, _ = store.Append(TrajectoryEntry{
			RecordType:      TrajRecordTacticAttempt,
			SearchID:        searchID,
			NodeID:          node.id,
			ParentID:        node.parentID,
			NodeKind:        "OR",
			GoalName:        node.conj.Name,
			Statement:       node.conj.Statement,
			StatementHash:   stmtHash,
			ProofBody:       body,
			CacheKey:        cacheKey,
			CacheHit:        false,
			VerifiedByLean:  false,
			EpistemicStatus: "UNKNOWN",
			ErrorMsg:        ev.errMsg,
			Priority:        node.priority,
			Depth:           node.depth,
			ElapsedMs:       ev.elapsedMs,
			WorkerID:        workerID,
			ToolchainID:     toolchainID,
		})
		return ev
	}

	axiomLine, axErr := VerifyLeanAxiomOutput(out, node.conj.Name)
	if axErr != nil {
		ev.errMsg = fmt.Sprintf("axiom audit failed: %v", axErr)
		if obs, ok := proposer.(LeanAttemptObserver); ok {
			obs.OnAttemptResult(node.conj, body, false, ev.errMsg)
		}
		_, _ = store.Append(TrajectoryEntry{
			RecordType:      TrajRecordTacticAttempt,
			SearchID:        searchID,
			NodeID:          node.id,
			ParentID:        node.parentID,
			NodeKind:        "OR",
			GoalName:        node.conj.Name,
			Statement:       node.conj.Statement,
			StatementHash:   stmtHash,
			ProofBody:       body,
			CacheKey:        cacheKey,
			CacheHit:        false,
			VerifiedByLean:  false,
			EpistemicStatus: "UNKNOWN",
			ErrorMsg:        ev.errMsg,
			Priority:        node.priority,
			Depth:           node.depth,
			ElapsedMs:       ev.elapsedMs,
			WorkerID:        workerID,
			ToolchainID:     toolchainID,
		})
		return ev
	}

	ev.proved = true
	ev.axioms = axiomLine
	if obs, ok := proposer.(LeanAttemptObserver); ok {
		obs.OnAttemptResult(node.conj, body, true, "")
	}
	_, _ = store.Append(TrajectoryEntry{
		RecordType:      TrajRecordTacticAttempt,
		SearchID:        searchID,
		NodeID:          node.id,
		ParentID:        node.parentID,
		NodeKind:        "OR",
		GoalName:        node.conj.Name,
		Statement:       node.conj.Statement,
		StatementHash:   stmtHash,
		ProofBody:       body,
		CacheKey:        cacheKey,
		CacheHit:        false,
		VerifiedByLean:  true,
		EpistemicStatus: "PROVED",
		Axioms:          axiomLine,
		Priority:        node.priority,
		Depth:           node.depth,
		ElapsedMs:       ev.elapsedMs,
		WorkerID:        workerID,
		ToolchainID:     toolchainID,
		AuxLemmas:       ev.usedLemmas,
	})
	return ev
}

func aoApplyCachedVerdict(
	ev aoEvalOutcome,
	verdict CachedProofVerdict,
	proposer LeanProposer,
	stmtHash, searchID, toolchainID string,
	store *TrajectoryStore,
	t0 time.Time,
) aoEvalOutcome {
	ev.cacheHit = true
	ev.elapsedMs = time.Since(t0).Milliseconds()
	if verdict.VerifiedByLean {
		ev.proved = true
		ev.axioms = verdict.Axioms
		if obs, ok := proposer.(LeanAttemptObserver); ok {
			obs.OnAttemptResult(ev.node.conj, ev.body, true, "")
		}
		_, _ = store.Append(TrajectoryEntry{
			RecordType:      TrajRecordTacticAttempt,
			SearchID:        searchID,
			NodeID:          ev.node.id,
			ParentID:        ev.node.parentID,
			NodeKind:        "OR",
			GoalName:        ev.node.conj.Name,
			Statement:       ev.node.conj.Statement,
			StatementHash:   stmtHash,
			ProofBody:       ev.body,
			CacheKey:        ev.cacheKey,
			CacheHit:        true,
			VerifiedByLean:  true,
			EpistemicStatus: "PROVED",
			Axioms:          verdict.Axioms,
			Priority:        ev.node.priority,
			Depth:           ev.node.depth,
			ElapsedMs:       ev.elapsedMs,
			WorkerID:        ev.workerID,
			ToolchainID:     toolchainID,
			AuxLemmas:       ev.usedLemmas,
		})
		return ev
	}
	ev.errMsg = verdict.ErrorMsg
	if ev.errMsg == "" {
		ev.errMsg = "cached failure"
	}
	if obs, ok := proposer.(LeanAttemptObserver); ok {
		obs.OnAttemptResult(ev.node.conj, ev.body, false, ev.errMsg)
	}
	_, _ = store.Append(TrajectoryEntry{
		RecordType:      TrajRecordTacticAttempt,
		SearchID:        searchID,
		NodeID:          ev.node.id,
		ParentID:        ev.node.parentID,
		NodeKind:        "OR",
		GoalName:        ev.node.conj.Name,
		Statement:       ev.node.conj.Statement,
		StatementHash:   stmtHash,
		ProofBody:       ev.body,
		CacheKey:        ev.cacheKey,
		CacheHit:        true,
		VerifiedByLean:  false,
		EpistemicStatus: "UNKNOWN",
		ErrorMsg:        ev.errMsg,
		Priority:        ev.node.priority,
		Depth:           ev.node.depth,
		ElapsedMs:       ev.elapsedMs,
		WorkerID:        ev.workerID,
		ToolchainID:     toolchainID,
	})
	return ev
}

func aoFinalizeProved(
	res *ANDORSearchResult,
	conj LeanConjecture,
	lib *LemmaLibrary,
	win *aoEvalOutcome,
	decomposed bool,
	subLemmas, refutedSubs []string,
	attempts int,
	outDir, toolchainID, stmtHash, searchID string,
	store *TrajectoryStore,
	opts ANDORSearchOptions,
	start time.Time,
) (*ANDORSearchResult, error) {
	leanPath := filepath.Join(outDir, conj.Name+".lean")
	standalone := EnsureCoreDefsFor(PreambleFor(win.neededPrior), conj.Statement) +
		RenderTheoremWithHoistedDecls(conj.Name, conj.Statement, win.body, false)
	if err := os.WriteFile(leanPath, []byte(standalone), 0o644); err != nil {
		return nil, fmt.Errorf("vade: write standalone proof %q: %w", leanPath, err)
	}

	elapsed := time.Since(start).Milliseconds()
	if lib != nil && !lib.Has(conj.Name) {
		_ = lib.Add(VerifiedLemma{
			Name:       conj.Name,
			Statement:  conj.Statement,
			Domain:     conj.Domain,
			ProofBody:  strings.ReplaceAll(win.body, "\r\n", "\n"),
			Axioms:     win.axioms,
			LeanPath:   leanPath,
			VerifiedAt: time.Now().UTC().Format(time.RFC3339),
			ElapsedMs:  elapsed,
		})
	}

	_, _ = store.Append(TrajectoryEntry{
		RecordType:      TrajRecordLemmaVerified,
		SearchID:        searchID,
		NodeID:          win.node.id,
		ParentID:        win.node.parentID,
		NodeKind:        "OR",
		GoalName:        conj.Name,
		Statement:       conj.Statement,
		StatementHash:   stmtHash,
		ProofBody:       win.body,
		CacheKey:        win.cacheKey,
		CacheHit:        win.cacheHit,
		VerifiedByLean:  true,
		EpistemicStatus: "PROVED",
		Axioms:          win.axioms,
		AuxLemmas:       win.usedLemmas,
		ElapsedMs:       win.elapsedMs,
		WorkerID:        win.workerID,
		ToolchainID:     toolchainID,
	})
	_, _ = store.Append(TrajectoryEntry{
		RecordType:      TrajRecordSearchComplete,
		SearchID:        searchID,
		NodeID:          win.node.id,
		ParentID:        win.node.parentID,
		NodeKind:        "OR",
		GoalName:        conj.Name,
		Statement:       conj.Statement,
		StatementHash:   stmtHash,
		CacheKey:        win.cacheKey,
		CacheHit:        win.cacheHit,
		VerifiedByLean:  true,
		EpistemicStatus: "PROVED",
		Axioms:          win.axioms,
		AuxLemmas:       win.usedLemmas,
		ElapsedMs:       elapsed,
		ToolchainID:     toolchainID,
	})

	outcome := &LeanProofOutcome{
		Name:              conj.Name,
		Statement:         conj.Statement,
		Domain:            conj.Domain,
		EpistemicStatus:   "PROVED",
		VerifiedByLean:    true,
		Axioms:            win.axioms,
		Decomposed:        decomposed,
		SubLemmas:         subLemmas,
		RefutedSubLemmas:  refutedSubs,
		TreeBranchesTried: res.NodesExpanded,
		Attempts:          attempts,
		UsedLemmas:        win.usedLemmas,
		LeanPath:          leanPath,
		ElapsedMs:         elapsed,
	}

	res.Outcome = outcome
	res.SoundnessGate = ValidateSoundnessGate(outcome, win.body, toolchainID, store)
	res.TrajectoryValid = store.ChainValid()
	if opts.ExportRLVRPath != "" {
		rows, eerr := store.ExportRLVRTrajectories(opts.ExportRLVRPath)
		if eerr != nil {
			return res, fmt.Errorf("vade: export RLVR trajectories: %w", eerr)
		}
		res.RLVRExportedRows = rows
	}
	res.ElapsedMs = time.Since(start).Milliseconds()
	return res, nil
}

type aoResumedResult struct {
	outcome         *LeanProofOutcome
	gate            SoundnessGateResult
	cacheHits       int
	certifiedPrunes int
}

func aoTryResumeVerified(
	entries []TrajectoryEntry,
	conj LeanConjecture,
	lib *LemmaLibrary,
	prior []VerifiedLemma,
	outDir, toolchainID, stmtHash, searchID string,
	store *TrajectoryStore,
	start time.Time,
) (aoResumedResult, bool) {
	for i := len(entries) - 1; i >= 0; i-- {
		e := entries[i]
		if e.StatementHash != stmtHash || e.ToolchainID != toolchainID {
			continue
		}
		if e.RecordType == TrajRecordLemmaVerified && e.VerifiedByLean && e.EpistemicStatus == "PROVED" && e.GoalName == conj.Name {
			leanPath := filepath.Join(outDir, conj.Name+".lean")
			if _, err := os.Stat(leanPath); err != nil && strings.TrimSpace(e.ProofBody) != "" {
				neededPrior := extractReferencedPrior(conj.Statement, e.ProofBody, prior)
				standalone := EnsureCoreDefsFor(PreambleFor(neededPrior), conj.Statement) +
					RenderTheoremWithHoistedDecls(conj.Name, conj.Statement, e.ProofBody, false)
				_ = os.WriteFile(leanPath, []byte(standalone), 0o644)
			}
			if _, err := os.Stat(leanPath); err != nil {
				continue
			}
			if lib != nil && !lib.Has(conj.Name) {
				_ = lib.Add(VerifiedLemma{
					Name:       conj.Name,
					Statement:  conj.Statement,
					Domain:     conj.Domain,
					ProofBody:  strings.ReplaceAll(e.ProofBody, "\r\n", "\n"),
					Axioms:     e.Axioms,
					LeanPath:   leanPath,
					VerifiedAt: time.Now().UTC().Format(time.RFC3339),
					ElapsedMs:  0,
				})
			}
			_, _ = store.Append(TrajectoryEntry{
				RecordType:      TrajRecordSearchStart,
				SearchID:        searchID,
				NodeID:          "root",
				NodeKind:        "OR",
				GoalName:        conj.Name,
				Statement:       conj.Statement,
				StatementHash:   stmtHash,
				CacheKey:        e.CacheKey,
				CacheHit:        true,
				EpistemicStatus: "UNKNOWN",
				ToolchainID:     toolchainID,
			})
			_, _ = store.Append(TrajectoryEntry{
				RecordType:      TrajRecordSearchComplete,
				SearchID:        searchID,
				NodeID:          "root",
				NodeKind:        "OR",
				GoalName:        conj.Name,
				Statement:       conj.Statement,
				StatementHash:   stmtHash,
				CacheKey:        e.CacheKey,
				CacheHit:        true,
				VerifiedByLean:  true,
				EpistemicStatus: "PROVED",
				Axioms:          e.Axioms,
				AuxLemmas:       e.AuxLemmas,
				ElapsedMs:       time.Since(start).Milliseconds(),
				ToolchainID:     toolchainID,
			})
			out := &LeanProofOutcome{
				Name:            conj.Name,
				Statement:       conj.Statement,
				Domain:          conj.Domain,
				EpistemicStatus: "PROVED",
				VerifiedByLean:  true,
				Axioms:          e.Axioms,
				UsedLemmas:      e.AuxLemmas,
				LeanPath:        leanPath,
				Attempts:        0,
				ElapsedMs:       time.Since(start).Milliseconds(),
			}
			gate := ValidateSoundnessGate(out, e.ProofBody, toolchainID, store)
			return aoResumedResult{
				outcome:   out,
				gate:      gate,
				cacheHits: 1,
			}, true
		}

		if e.RecordType == TrajRecordCertifiedRefutation && e.VerifiedByLean && e.EpistemicStatus == "REFUTED" && e.GoalName == conj.Name {
			refPath := filepath.Join(outDir, conj.Name+"_refuted.lean")
			if _, err := os.Stat(refPath); err != nil {
				continue
			}
			_, _ = store.Append(TrajectoryEntry{
				RecordType:      TrajRecordSearchStart,
				SearchID:        searchID,
				NodeID:          "root",
				NodeKind:        "OR",
				GoalName:        conj.Name,
				Statement:       conj.Statement,
				StatementHash:   stmtHash,
				CacheHit:        true,
				EpistemicStatus: "UNKNOWN",
				ToolchainID:     toolchainID,
			})
			_, _ = store.Append(TrajectoryEntry{
				RecordType:      TrajRecordSearchComplete,
				SearchID:        searchID,
				NodeID:          "root",
				NodeKind:        "OR",
				GoalName:        conj.Name,
				Statement:       conj.Statement,
				StatementHash:   stmtHash,
				CacheHit:        true,
				VerifiedByLean:  true,
				EpistemicStatus: "REFUTED",
				PruningClass:    PruningCertified,
				Axioms:          e.Axioms,
				ElapsedMs:       time.Since(start).Milliseconds(),
				ToolchainID:     toolchainID,
			})
			out := &LeanProofOutcome{
				Name:            conj.Name,
				Statement:       conj.Statement,
				Domain:          conj.Domain,
				EpistemicStatus: "REFUTED",
				VerifiedByLean:  true,
				Axioms:          e.Axioms,
				Counterexample:  e.ProofBody,
				LeanPath:        refPath,
				Attempts:        0,
				ElapsedMs:       time.Since(start).Milliseconds(),
			}
			return aoResumedResult{
				outcome:         out,
				cacheHits:       1,
				certifiedPrunes: 1,
			}, true
		}
	}
	return aoResumedResult{}, false
}
