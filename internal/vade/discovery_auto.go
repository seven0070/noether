package vade

import (
	"context"
	"encoding/json"
	"errors"
	"fmt"
	"math"
	"math/rand"
	"os"
	"path/filepath"
	"sort"
	"strconv"
	"strings"
	"time"
)

const (
	// DiscoveryAutonomousConfigSchema is the canonical schema identifier for
	// autonomous discovery session configuration files.
	DiscoveryAutonomousConfigSchema = "noether.autonomous-config/v1"
)

// AutonomousDiscoveryConfig configures a bounded, checkpointed autonomous
// discovery session compatible with Noether Discovery's autonomous-config.json.
type AutonomousDiscoveryConfig struct {
	Schema             string         `json:"schema,omitempty"`
	Seed               int64          `json:"seed"`
	Families           []string       `json:"families,omitempty"`
	InboxDir           string         `json:"inbox_dir,omitempty"`
	PerRunBudget       map[string]any `json:"per_run_budget,omitempty"`
	MaxRuns            int            `json:"max_runs"`
	MaxWallSeconds     float64        `json:"max_wall_seconds"`
	CheckpointInterval int            `json:"checkpoint_interval,omitempty"`
	StateDir           string         `json:"state_dir,omitempty"`
	StoreDir           string         `json:"store_dir,omitempty"`
	StopFile           string         `json:"stop_file,omitempty"`
	SessionID          string         `json:"session_id,omitempty"`
	LeanBin            string         `json:"lean_bin,omitempty"`
}

// FamilyBanditStats tracks UCB1 bandit pulls, verified yield, and verdicts for
// a single problem family.
type FamilyBanditStats struct {
	Family   string         `json:"family"`
	Pulls    int            `json:"pulls"`
	Yield    float64        `json:"yield"`
	Rate     float64        `json:"rate"`
	Verdicts map[string]int `json:"verdicts"`
}

// AutonomousSessionReport summarizes a completed or stopped autonomous
// discovery session.
type AutonomousSessionReport struct {
	SessionID                     string                       `json:"session_id"`
	State                         string                       `json:"state"`
	StopReason                    string                       `json:"stop_reason"`
	Seed                          int64                        `json:"seed"`
	Runs                          int                          `json:"runs"`
	Verdicts                      map[string]int               `json:"verdicts"`
	FalsePromotions               int                          `json:"false_promotions"`
	DedupSkips                    int                          `json:"dedup_skips"`
	WallTotalSec                  float64                      `json:"wall_total_sec"`
	FamilyStats                   map[string]FamilyBanditStats `json:"family_stats"`
	LedgerMerkleRoot              string                       `json:"ledger_merkle_root"`
	CorruptCheckpointsQuarantined int                          `json:"corrupt_checkpoints_quarantined"`
	ReportPath                    string                       `json:"report_path"`
	SummaryPath                   string                       `json:"summary_path"`
	StoreDir                      string                       `json:"store_dir"`
	LastRunID                     string                       `json:"last_run_id,omitempty"`
	ProvedRunIDs                  []string                     `json:"proved_run_ids,omitempty"`
}

type daCheckpointState struct {
	Schema        string                       `json:"schema"`
	SessionID     string                       `json:"session_id"`
	Seed          int64                        `json:"seed"`
	Cycle         int                          `json:"cycle"`
	Runs          int                          `json:"runs"`
	DedupSkips    int                          `json:"dedup_skips"`
	InboxConsumed bool                         `json:"inbox_consumed"`
	Verdicts      map[string]int               `json:"verdicts"`
	FamilyStats   map[string]FamilyBanditStats `json:"family_stats"`
	FamilyGenIdx  map[string]int               `json:"family_gen_idx"`
	LastRunID     string                       `json:"last_run_id,omitempty"`
	ProvedRunIDs  []string                     `json:"proved_run_ids,omitempty"`
	UpdatedAt     string                       `json:"updated_at"`
}

// DefaultAutonomousDiscoveryConfig returns a bounded, deterministic default
// configuration for RunAutonomousDiscovery.
func DefaultAutonomousDiscoveryConfig(outDir string) AutonomousDiscoveryConfig {
	outDir = strings.TrimSpace(outDir)
	if outDir == "" {
		outDir = "discoveries/discover_auto"
	}
	return AutonomousDiscoveryConfig{
		Schema: DiscoveryAutonomousConfigSchema,
		Seed:   42,
		Families: []string{
			"identity_polynomial",
			"bounded_forall_exists",
			"counterexample_hunt",
			"sat_random",
			"sat_pigeonhole",
			"lean_nat_templates",
		},
		PerRunBudget: map[string]any{
			"wall_seconds": 15,
			"tactic_steps": 20000,
		},
		MaxRuns:            16,
		MaxWallSeconds:     120,
		CheckpointInterval: 1,
		StateDir:           outDir,
		StoreDir:           filepath.Join(outDir, "store"),
		SessionID:          "auto-session-1",
		LeanBin:            "lean",
	}
}

// LoadAutonomousDiscoveryConfig loads and validates an autonomous-config.json file.
func LoadAutonomousDiscoveryConfig(path string) (AutonomousDiscoveryConfig, error) {
	raw, err := os.ReadFile(path)
	if err != nil {
		return AutonomousDiscoveryConfig{}, fmt.Errorf("discovery_auto: read config %q: %w", path, err)
	}
	var cfg AutonomousDiscoveryConfig
	if err := json.Unmarshal(raw, &cfg); err != nil {
		return AutonomousDiscoveryConfig{}, fmt.Errorf("discovery_auto: parse config %q: %w", path, err)
	}
	if cfg.Schema != "" && cfg.Schema != DiscoveryAutonomousConfigSchema {
		return AutonomousDiscoveryConfig{}, fmt.Errorf("discovery_auto: unsupported schema %q (want %q)", cfg.Schema, DiscoveryAutonomousConfigSchema)
	}
	if cfg.Schema == "" {
		cfg.Schema = DiscoveryAutonomousConfigSchema
	}
	if len(cfg.Families) == 0 {
		cfg.Families = DefaultAutonomousDiscoveryConfig("").Families
	}
	if cfg.CheckpointInterval <= 0 {
		cfg.CheckpointInterval = 1
	}
	if strings.TrimSpace(cfg.StateDir) == "" {
		cfg.StateDir = "discoveries/discover_auto"
	}
	if strings.TrimSpace(cfg.StoreDir) == "" {
		cfg.StoreDir = filepath.Join(cfg.StateDir, "store")
	}
	if strings.TrimSpace(cfg.SessionID) == "" {
		cfg.SessionID = "auto-session-1"
	}
	if strings.TrimSpace(cfg.LeanBin) == "" {
		cfg.LeanBin = "lean"
	}
	return cfg, nil
}

// NormalizeDiscoveryProblemKind maps compatible Noether Discovery example kind
// aliases onto canonical Acceptance Gate kinds.
func NormalizeDiscoveryProblemKind(kind string) string {
	switch strings.TrimSpace(kind) {
	case "identity_search":
		return "identity_polynomial"
	case "counterexample_search":
		return "counterexample_hunt"
	case "finite_sat_claim":
		return "sat_cnf"
	default:
		return strings.TrimSpace(kind)
	}
}

// EvaluateDiscoveryProblem freezes a DiscoveryProblemSpec, runs the untrusted
// worker for its kind, and submits the unverified CandidateEnvelope to
// EvaluateCandidateAtGate (the sole promoter).
func EvaluateDiscoveryProblem(
	ctx context.Context,
	spec DiscoveryProblemSpec,
	storeDir string,
	leanBin string,
) (VerificationReceipt, error) {
	if ctx == nil {
		ctx = context.Background()
	}
	spec = daNormalizeProblemSpec(spec)
	frozen, err := FreezeProblemSpec(spec)
	if err != nil {
		return VerificationReceipt{}, err
	}
	store, err := OpenDiscoveryStore(storeDir)
	if err != nil {
		return VerificationReceipt{}, err
	}
	runID := strings.TrimSpace(spec.ID)
	if runID == "" {
		runID = fmt.Sprintf("gate-%s-%d", frozen.Spec.Kind, time.Now().UTC().UnixNano())
	}
	cand := daRunUntrustedWorker(ctx, runID, frozen, leanBin)
	return EvaluateCandidateAtGate(ctx, frozen, cand, store, leanBin)
}

func daNormalizeProblemSpec(spec DiscoveryProblemSpec) DiscoveryProblemSpec {
	spec.Kind = NormalizeDiscoveryProblemKind(spec.Kind)
	if strings.TrimSpace(spec.Lane) == "" {
		spec.Lane = "core"
	}
	// Normalize Python-style "**" exponentiation in polynomial statements/parameters
	// so example specs like identity-certified.json work seamlessly with dgParsePolynomial.
	if spec.Kind == "identity_polynomial" && spec.Parameters != nil {
		lhs, lok := spec.Parameters["lhs"].(string)
		rhs, rok := spec.Parameters["rhs"].(string)
		if lok && rok && strings.TrimSpace(lhs) != "" && strings.TrimSpace(rhs) != "" {
			norm := strings.ReplaceAll(lhs, "**", "^") + " = " + strings.ReplaceAll(rhs, "**", "^")
			if b, err := json.Marshal(norm); err == nil {
				spec.Statement = b
			}
		}
	}
	return spec
}

// RunAutonomousDiscovery executes a bounded, checkpointed, deterministic
// autonomous discovery session with UCB1 family selection, ProblemHash
// idempotency deduplication, STOP-file halting, corrupt checkpoint quarantine,
// and Acceptance Gate enforcement on every single candidate.
func RunAutonomousDiscovery(ctx context.Context, cfg AutonomousDiscoveryConfig) (*AutonomousSessionReport, error) {
	if ctx == nil {
		ctx = context.Background()
	}
	start := time.Now()

	// Guardrail: refuse uncapped sessions unless a STOP file is explicitly configured.
	if cfg.MaxRuns <= 0 && cfg.MaxWallSeconds <= 0 && strings.TrimSpace(cfg.StopFile) == "" {
		return nil, errors.New("discovery_auto: refusing uncapped autonomous session (set max_runs > 0, max_wall_seconds > 0, or stop_file)")
	}

	if cfg.Schema == "" {
		cfg.Schema = DiscoveryAutonomousConfigSchema
	}
	if len(cfg.Families) == 0 {
		cfg.Families = DefaultAutonomousDiscoveryConfig("").Families
	}
	if cfg.CheckpointInterval <= 0 {
		cfg.CheckpointInterval = 1
	}
	if strings.TrimSpace(cfg.StateDir) == "" {
		cfg.StateDir = "discoveries/discover_auto"
	}
	if strings.TrimSpace(cfg.StoreDir) == "" {
		cfg.StoreDir = filepath.Join(cfg.StateDir, "store")
	}
	if strings.TrimSpace(cfg.SessionID) == "" {
		cfg.SessionID = "auto-session-1"
	}
	if strings.TrimSpace(cfg.LeanBin) == "" {
		cfg.LeanBin = "lean"
	}

	if err := os.MkdirAll(cfg.StateDir, 0o755); err != nil {
		return nil, fmt.Errorf("discovery_auto: mkdir state_dir: %w", err)
	}
	store, err := OpenDiscoveryStore(cfg.StoreDir)
	if err != nil {
		return nil, fmt.Errorf("discovery_auto: open store: %w", err)
	}

	// Initialize session state and load/quarantine checkpoint if present.
	state, corruptQuarantined, err := daLoadOrRebuildState(cfg, store)
	if err != nil {
		return nil, err
	}

	// Build ProblemHash idempotency set from committed store receipts.
	committedReceipts, err := store.LoadReceipts()
	if err != nil {
		return nil, fmt.Errorf("discovery_auto: load committed receipts: %w", err)
	}
	seenHashes := make(map[string]VerificationReceipt, len(committedReceipts))
	for _, r := range committedReceipts {
		if r.ProblemHash != "" {
			seenHashes[r.ProblemHash] = r
		}
	}

	// Load optional inbox problems once before generation.
	var inboxQueue []DiscoveryProblemSpec
	if !state.InboxConsumed && strings.TrimSpace(cfg.InboxDir) != "" {
		inboxQueue, err = daLoadInboxSpecs(cfg.InboxDir)
		if err != nil {
			return nil, err
		}
	}

	falsePromotions := 0
	sessionState := "completed"
	stopReason := "completed"
	runsSinceCheckpoint := 0

	checkStopFile := func() bool {
		if strings.TrimSpace(cfg.StopFile) == "" {
			return false
		}
		_, statErr := os.Stat(cfg.StopFile)
		return statErr == nil
	}

	// Main bounded autonomous loop.
	for {
		// 1. Check STOP file at the start of every cycle.
		if checkStopFile() {
			sessionState = "stopped"
			stopReason = "stop_file"
			break
		}
		// 2. Check context cancellation.
		if ctx.Err() != nil {
			sessionState = "stopped"
			stopReason = "context_canceled"
			break
		}
		// 3. Check MaxRuns cap.
		if cfg.MaxRuns > 0 && state.Runs >= cfg.MaxRuns {
			sessionState = "completed"
			stopReason = "max_runs cap reached"
			break
		}
		// 4. Check MaxWallSeconds cap.
		if cfg.MaxWallSeconds > 0 && time.Since(start).Seconds() >= cfg.MaxWallSeconds {
			sessionState = "stopped"
			stopReason = "max_wall_seconds cap reached"
			break
		}

		var family string
		var frozen FrozenProblem
		var gotProblem bool

		// Drain inbox specs first if available.
		for len(inboxQueue) > 0 {
			spec := daNormalizeProblemSpec(inboxQueue[0])
			inboxQueue = inboxQueue[1:]
			if len(inboxQueue) == 0 {
				state.InboxConsumed = true
			}
			f, ferr := FreezeProblemSpec(spec)
			if ferr != nil {
				continue
			}
			if _, exists := seenHashes[f.ProblemHash]; exists {
				state.DedupSkips++
				continue
			}
			family = daInferFamilyFromSpec(spec)
			frozen = f
			gotProblem = true
			break
		}

		// Otherwise select a family via UCB1 and generate a deterministic problem.
		if !gotProblem {
			family = daSelectFamilyUCB(cfg.Families, state.FamilyStats)
			for attempt := 0; attempt < 16; attempt++ {
				genIdx := state.FamilyGenIdx[family]
				state.FamilyGenIdx[family] = genIdx + 1
				spec := daGenerateProblemForFamily(cfg.Seed, family, genIdx)
				f, ferr := FreezeProblemSpec(spec)
				if ferr != nil {
					return nil, fmt.Errorf("discovery_auto: freeze generated %s #%d: %w", family, genIdx, ferr)
				}
				if _, exists := seenHashes[f.ProblemHash]; exists {
					state.DedupSkips++
					continue
				}
				frozen = f
				gotProblem = true
				break
			}
			if !gotProblem {
				sessionState = "completed"
				stopReason = "generator_exhausted"
				break
			}
		}

		state.Cycle++
		runID := fmt.Sprintf("%s-%04d", cfg.SessionID, state.Runs+1)

		// Untrusted worker proposes an unverified CandidateEnvelope.
		cand := daRunUntrustedWorker(ctx, runID, frozen, cfg.LeanBin)

		// THE ONLY PROMOTER: Acceptance Gate.
		rec, err := EvaluateCandidateAtGate(ctx, frozen, cand, store, cfg.LeanBin)
		if err != nil {
			return nil, fmt.Errorf("discovery_auto: gate evaluation failed for %s: %w", runID, err)
		}

		// Soundness invariant check: only PROVED/REFUTED/CERTIFIED may ever be promoted.
		if rec.Promoted && !daIsYieldVerdict(rec.Verdict) {
			falsePromotions++
		}

		seenHashes[frozen.ProblemHash] = rec
		state.Runs++
		state.LastRunID = rec.RunID
		state.Verdicts[string(rec.Verdict)]++
		if rec.Verdict == DiscoveryVerdictProved && rec.Promoted {
			state.ProvedRunIDs = append(state.ProvedRunIDs, rec.RunID)
		}

		// Update UCB1 family bandit ONLY from gate-verified outcomes.
		if _, knownFamily := state.FamilyStats[family]; knownFamily {
			fs := state.FamilyStats[family]
			if fs.Verdicts == nil {
				fs.Verdicts = make(map[string]int)
			}
			fs.Pulls++
			fs.Verdicts[string(rec.Verdict)]++
			if rec.Promoted && daIsYieldVerdict(rec.Verdict) {
				fs.Yield += 1.0
			}
			if fs.Pulls > 0 {
				fs.Rate = fs.Yield / float64(fs.Pulls)
			}
			state.FamilyStats[family] = fs
		}

		runsSinceCheckpoint++
		if runsSinceCheckpoint >= cfg.CheckpointInterval {
			state.UpdatedAt = time.Now().UTC().Format(time.RFC3339)
			if err := daWriteCheckpointAtomic(filepath.Join(cfg.StateDir, "checkpoint.json"), state); err != nil {
				return nil, fmt.Errorf("discovery_auto: write checkpoint: %w", err)
			}
			runsSinceCheckpoint = 0
		}
	}

	// Final atomic checkpoint save.
	state.UpdatedAt = time.Now().UTC().Format(time.RFC3339)
	if err := daWriteCheckpointAtomic(filepath.Join(cfg.StateDir, "checkpoint.json"), state); err != nil {
		return nil, fmt.Errorf("discovery_auto: write final checkpoint: %w", err)
	}

	// Recompute ledger Merkle root from committed store receipts.
	allReceipts, err := store.LoadReceipts()
	if err != nil {
		return nil, fmt.Errorf("discovery_auto: reload receipts for merkle root: %w", err)
	}
	merkleRoot := ComputeDiscoveryMerkleRoot(allReceipts)

	reportPath := filepath.Join(cfg.StateDir, "session-report.json")
	summaryPath := filepath.Join(cfg.StateDir, "session-summary.txt")

	report := &AutonomousSessionReport{
		SessionID:                     cfg.SessionID,
		State:                         sessionState,
		StopReason:                    stopReason,
		Seed:                          cfg.Seed,
		Runs:                          state.Runs,
		Verdicts:                      daCopyIntMap(state.Verdicts),
		FalsePromotions:               falsePromotions,
		DedupSkips:                    state.DedupSkips,
		WallTotalSec:                  math.Round(time.Since(start).Seconds()*1000) / 1000,
		FamilyStats:                   daCopyFamilyStats(state.FamilyStats),
		LedgerMerkleRoot:              merkleRoot,
		CorruptCheckpointsQuarantined: corruptQuarantined,
		ReportPath:                    reportPath,
		SummaryPath:                   summaryPath,
		StoreDir:                      cfg.StoreDir,
		LastRunID:                     state.LastRunID,
		ProvedRunIDs:                  append([]string(nil), state.ProvedRunIDs...),
	}

	// Write session-report.json atomically.
	repBytes, err := json.MarshalIndent(report, "", "  ")
	if err != nil {
		return nil, fmt.Errorf("discovery_auto: marshal report: %w", err)
	}
	if err := daAtomicWriteFile(reportPath, append(repBytes, '\n')); err != nil {
		return nil, fmt.Errorf("discovery_auto: write session-report.json: %w", err)
	}

	// Write human-readable session-summary.txt atomically.
	summaryText := daFormatSessionSummary(report, cfg)
	if err := daAtomicWriteFile(summaryPath, []byte(summaryText)); err != nil {
		return nil, fmt.Errorf("discovery_auto: write session-summary.txt: %w", err)
	}

	return report, nil
}

func daIsYieldVerdict(v DiscoveryVerdict) bool {
	return v == DiscoveryVerdictProved || v == DiscoveryVerdictRefuted || v == DiscoveryVerdictCertified
}

// daSelectFamilyUCB selects the next problem family using UCB1 over verified
// yield rates. Every family is explored once before exploitation; ties are
// broken deterministically by lexicographic family name.
func daSelectFamilyUCB(families []string, stats map[string]FamilyBanditStats) string {
	ordered := append([]string(nil), families...)
	sort.Strings(ordered)

	totalPulls := 0
	for _, fam := range ordered {
		st := stats[fam]
		if st.Pulls == 0 {
			return fam
		}
		totalPulls += st.Pulls
	}
	if totalPulls <= 0 {
		return ordered[0]
	}

	bestFam := ordered[0]
	bestScore := -1.0
	logTotal := math.Log(float64(totalPulls))
	for _, fam := range ordered {
		st := stats[fam]
		score := st.Rate + math.Sqrt(2.0*logTotal/float64(st.Pulls))
		if bestScore < 0 || score > bestScore+1e-12 {
			bestScore = score
			bestFam = fam
		}
	}
	return bestFam
}

func daNewEmptyState(cfg AutonomousDiscoveryConfig) daCheckpointState {
	fstats := make(map[string]FamilyBanditStats, len(cfg.Families))
	fgen := make(map[string]int, len(cfg.Families))
	for _, fam := range cfg.Families {
		fstats[fam] = FamilyBanditStats{
			Family:   fam,
			Verdicts: make(map[string]int),
		}
		fgen[fam] = 0
	}
	return daCheckpointState{
		Schema:       "noether.autonomous-checkpoint/v1",
		SessionID:    cfg.SessionID,
		Seed:         cfg.Seed,
		Verdicts:     make(map[string]int),
		FamilyStats:  fstats,
		FamilyGenIdx: fgen,
	}
}

func daLoadOrRebuildState(cfg AutonomousDiscoveryConfig, store *DiscoveryArtifactStore) (daCheckpointState, int, error) {
	cpPath := filepath.Join(cfg.StateDir, "checkpoint.json")
	raw, err := os.ReadFile(cpPath)
	if err != nil {
		if os.IsNotExist(err) {
			st := daNewEmptyState(cfg)
			// Adopt any already-committed runs from store if present.
			if rebuildErr := daAdoptStoreReceipts(&st, cfg, store); rebuildErr != nil {
				return st, 0, rebuildErr
			}
			return st, 0, nil
		}
		return daCheckpointState{}, 0, fmt.Errorf("discovery_auto: read checkpoint: %w", err)
	}

	var st daCheckpointState
	if jerr := json.Unmarshal(raw, &st); jerr != nil || st.Schema == "" || st.FamilyStats == nil {
		// Quarantine corrupt checkpoint and rebuild cleanly from committed store receipts.
		quarantinePath := filepath.Join(cfg.StateDir, fmt.Sprintf("checkpoint.corrupt.%d.json", time.Now().UTC().UnixNano()))
		if rerr := os.Rename(cpPath, quarantinePath); rerr != nil {
			return daCheckpointState{}, 0, fmt.Errorf("discovery_auto: quarantine corrupt checkpoint: %w", rerr)
		}
		rebuilt := daNewEmptyState(cfg)
		if rebuildErr := daAdoptStoreReceipts(&rebuilt, cfg, store); rebuildErr != nil {
			return rebuilt, 1, rebuildErr
		}
		return rebuilt, 1, nil
	}

	// Ensure all configured families exist in loaded maps.
	if st.Verdicts == nil {
		st.Verdicts = make(map[string]int)
	}
	if st.FamilyGenIdx == nil {
		st.FamilyGenIdx = make(map[string]int)
	}
	for _, fam := range cfg.Families {
		if _, ok := st.FamilyStats[fam]; !ok {
			st.FamilyStats[fam] = FamilyBanditStats{
				Family:   fam,
				Verdicts: make(map[string]int),
			}
		} else if st.FamilyStats[fam].Verdicts == nil {
			fs := st.FamilyStats[fam]
			fs.Verdicts = make(map[string]int)
			st.FamilyStats[fam] = fs
		}
	}
	return st, 0, nil
}

func daAdoptStoreReceipts(st *daCheckpointState, cfg AutonomousDiscoveryConfig, store *DiscoveryArtifactStore) error {
	receipts, err := store.LoadReceipts()
	if err != nil {
		return fmt.Errorf("discovery_auto: load receipts for rebuild: %w", err)
	}
	if len(receipts) == 0 {
		return nil
	}
	seen := make(map[string]bool, len(receipts))
	for _, r := range receipts {
		if r.ProblemHash != "" && seen[r.ProblemHash] {
			continue
		}
		if r.ProblemHash != "" {
			seen[r.ProblemHash] = true
		}
		st.Runs++
		st.Cycle++
		st.LastRunID = r.RunID
		st.Verdicts[string(r.Verdict)]++
		if r.Verdict == DiscoveryVerdictProved && r.Promoted {
			st.ProvedRunIDs = append(st.ProvedRunIDs, r.RunID)
		}

		fam := ""
		if frozen, ferr := store.LoadFrozenProblem(r.RunID); ferr == nil {
			fam = daInferFamilyFromSpec(frozen.Spec)
		}
		if fam == "" {
			fam = daInferFamilyFromKind(r.Kind)
		}
		if fs, ok := st.FamilyStats[fam]; ok {
			if fs.Verdicts == nil {
				fs.Verdicts = make(map[string]int)
			}
			fs.Pulls++
			fs.Verdicts[string(r.Verdict)]++
			if r.Promoted && daIsYieldVerdict(r.Verdict) {
				fs.Yield += 1.0
			}
			if fs.Pulls > 0 {
				fs.Rate = fs.Yield / float64(fs.Pulls)
			}
			st.FamilyStats[fam] = fs
			st.FamilyGenIdx[fam]++
		}
	}
	return nil
}

func daInferFamilyFromSpec(spec DiscoveryProblemSpec) string {
	if spec.Provenance != nil {
		if f, ok := spec.Provenance["autonomous_family"].(string); ok && strings.TrimSpace(f) != "" {
			return strings.TrimSpace(f)
		}
	}
	return daInferFamilyFromKind(spec.Kind)
}

func daInferFamilyFromKind(kind string) string {
	switch NormalizeDiscoveryProblemKind(kind) {
	case "bounded_exhaustive_search":
		return "bounded_forall_exists"
	case "identity_polynomial":
		return "identity_polynomial"
	case "counterexample_hunt":
		return "counterexample_hunt"
	case "sat_cnf":
		return "sat_random"
	case "lean_theorem":
		return "lean_nat_templates"
	default:
		return kind
	}
}

func daLoadInboxSpecs(dir string) ([]DiscoveryProblemSpec, error) {
	entries, err := os.ReadDir(dir)
	if err != nil {
		if os.IsNotExist(err) {
			return nil, nil
		}
		return nil, fmt.Errorf("discovery_auto: read inbox_dir %q: %w", dir, err)
	}
	var names []string
	for _, e := range entries {
		if !e.IsDir() && strings.HasSuffix(strings.ToLower(e.Name()), ".json") {
			names = append(names, e.Name())
		}
	}
	sort.Strings(names)
	var specs []DiscoveryProblemSpec
	for _, name := range names {
		spec, err := LoadDiscoveryProblemSpec(filepath.Join(dir, name))
		if err != nil {
			return nil, err
		}
		specs = append(specs, spec)
	}
	return specs, nil
}

func daWriteCheckpointAtomic(path string, st daCheckpointState) error {
	b, err := json.MarshalIndent(st, "", "  ")
	if err != nil {
		return err
	}
	return daAtomicWriteFile(path, append(b, '\n'))
}

func daAtomicWriteFile(path string, data []byte) error {
	dir := filepath.Dir(path)
	if err := os.MkdirAll(dir, 0o755); err != nil {
		return err
	}
	tmp := fmt.Sprintf("%s.tmp.%d.%d", path, os.Getpid(), time.Now().UTC().UnixNano())
	if err := os.WriteFile(tmp, data, 0o644); err != nil {
		return err
	}
	if err := os.Rename(tmp, path); err != nil {
		_ = os.Remove(tmp)
		return err
	}
	return nil
}

func daCopyIntMap(src map[string]int) map[string]int {
	dst := make(map[string]int, len(src))
	for k, v := range src {
		dst[k] = v
	}
	return dst
}

func daCopyFamilyStats(src map[string]FamilyBanditStats) map[string]FamilyBanditStats {
	dst := make(map[string]FamilyBanditStats, len(src))
	for k, v := range src {
		cp := v
		cp.Verdicts = daCopyIntMap(v.Verdicts)
		dst[k] = cp
	}
	return dst
}

func daFormatSessionSummary(rep *AutonomousSessionReport, cfg AutonomousDiscoveryConfig) string {
	var sb strings.Builder
	fmt.Fprintf(&sb, "Noether Discovery autonomous session %s\n", rep.SessionID)
	fmt.Fprintf(&sb, "state=%s stop_reason=%s seed=%d\n", rep.State, rep.StopReason, rep.Seed)
	fmt.Fprintf(&sb, "runs=%d verdicts=%s false_promotions=%d dedup_skips=%d\n",
		rep.Runs, daFormatIntMap(rep.Verdicts), rep.FalsePromotions, rep.DedupSkips)
	fmt.Fprintf(&sb, "wall_total=%.3fs caps={max_runs:%d, max_wall_seconds:%.1f}\n",
		rep.WallTotalSec, cfg.MaxRuns, cfg.MaxWallSeconds)
	sb.WriteString("per-family yield (verified outcomes only):\n")
	fams := make([]string, 0, len(rep.FamilyStats))
	for f := range rep.FamilyStats {
		fams = append(fams, f)
	}
	sort.Strings(fams)
	for _, f := range fams {
		st := rep.FamilyStats[f]
		fmt.Fprintf(&sb, "  %s: pulls=%d yield=%.0f rate=%.2f verdicts=%s\n",
			f, st.Pulls, st.Yield, st.Rate, daFormatIntMap(st.Verdicts))
	}
	fmt.Fprintf(&sb, "ledger_merkle_root=%s\n", rep.LedgerMerkleRoot)
	if rep.LastRunID != "" {
		fmt.Fprintf(&sb, "replay example: noether vade discover-gate --replay=%s --store=%s --json\n",
			rep.LastRunID, rep.StoreDir)
	}
	return sb.String()
}

func daFormatIntMap(m map[string]int) string {
	if len(m) == 0 {
		return "{}"
	}
	keys := make([]string, 0, len(m))
	for k := range m {
		keys = append(keys, k)
	}
	sort.Strings(keys)
	parts := make([]string, 0, len(keys))
	for _, k := range keys {
		parts = append(parts, fmt.Sprintf("%s:%d", k, m[k]))
	}
	return "{" + strings.Join(parts, ", ") + "}"
}

// -----------------------------------------------------------------------------
// Deterministic per-cycle seeded problem generators for all 6 families
// -----------------------------------------------------------------------------

func daFamilyRNG(seed int64, family string, genIdx int) *rand.Rand {
	h := int64(1469598103934665603)
	for i := 0; i < len(family); i++ {
		h ^= int64(family[i])
		h *= 1099511628211
	}
	mixed := seed*6364136223846793005 ^ h ^ (int64(genIdx+1) * 1442695040888963407)
	return rand.New(rand.NewSource(mixed))
}

func daRawString(s string) json.RawMessage {
	b, _ := json.Marshal(s)
	return b
}

func daRawLeanStmt(text string) json.RawMessage {
	b, _ := json.Marshal(map[string]string{"format": "lean", "text": text})
	return b
}

func daGenerateProblemForFamily(seed int64, family string, genIdx int) DiscoveryProblemSpec {
	rng := daFamilyRNG(seed, family, genIdx)
	prov := map[string]any{
		"source":            "generated",
		"autonomous_family": family,
		"gen_index":         genIdx,
	}
	switch family {
	case "bounded_forall_exists":
		return daGenBounded(rng, genIdx, prov)
	case "identity_polynomial":
		return daGenIdentityPolynomial(rng, genIdx, prov)
	case "counterexample_hunt":
		return daGenCounterexampleHunt(rng, genIdx, prov)
	case "sat_random":
		return daGenSATRandom(rng, genIdx, prov)
	case "sat_pigeonhole":
		return daGenSATPigeonhole(rng, genIdx, prov)
	case "lean_nat_templates":
		return daGenLeanNatTemplate(rng, genIdx, prov)
	default:
		return daGenBounded(rng, genIdx, prov)
	}
}

func daGenBounded(rng *rand.Rand, genIdx int, prov map[string]any) DiscoveryProblemSpec {
	n := 6 + (genIdx % 10)
	form := (genIdx + rng.Intn(4)) % 4
	var stmt string
	switch form {
	case 0:
		stmt = fmt.Sprintf("forall x, y in 0..%d: x + y == y + x", n)
	case 1:
		stmt = fmt.Sprintf("forall x in 0..%d: x * x >= x", n+4)
	case 2:
		k := 2 + (genIdx % (n - 1))
		stmt = fmt.Sprintf("exists x in 0..%d: x * x == %d", n, k*k)
	default:
		stmt = fmt.Sprintf("forall x, y in 0..%d: (x + y) + %d == x + (y + %d)", n, genIdx+1, genIdx+1)
	}
	return DiscoveryProblemSpec{
		Kind:       "bounded_exhaustive_search",
		Lane:       "core",
		Statement:  daRawString(stmt),
		Provenance: prov,
	}
}

func daGenIdentityPolynomial(rng *rand.Rand, genIdx int, prov map[string]any) DiscoveryProblemSpec {
	a := 1 + (genIdx % 7)
	b := 2 + ((genIdx * 3) % 7)
	// Guarantee a balanced mix of true identities (CERTIFIED) and false identities (REFUTED):
	// odd genIdx -> false identity, even genIdx -> true identity.
	makeFalse := (genIdx % 2) == 1
	var stmt string
	if !makeFalse {
		switch genIdx % 6 {
		case 0:
			stmt = fmt.Sprintf("(x + y)^2 + %d = x^2 + 2*x*y + y^2 + %d", a, a)
		case 2:
			stmt = fmt.Sprintf("(x + %d)^2 = x^2 + %d*x + %d", a, 2*a, a*a)
		default:
			stmt = fmt.Sprintf("(x + %d)*(x + %d) = x^2 + %d*x + %d", a, b, a+b, a*b)
		}
	} else {
		delta := 1 + rng.Intn(3)
		switch genIdx % 6 {
		case 1:
			stmt = fmt.Sprintf("(x + y)^2 + %d = x^2 + y^2 + %d", a, a+delta)
		case 3:
			stmt = fmt.Sprintf("(x + %d)^2 = x^2 + %d", a, a*a+delta)
		default:
			stmt = fmt.Sprintf("(x + %d)*(x + %d) = x^2 + %d*x + %d", a, b, a+b, a*b+delta)
		}
	}
	return DiscoveryProblemSpec{
		Kind:       "identity_polynomial",
		Lane:       "core",
		Statement:  daRawString(stmt),
		Provenance: prov,
	}
}

func daGenCounterexampleHunt(rng *rand.Rand, genIdx int, prov map[string]any) DiscoveryProblemSpec {
	// Hard/unknown counterexample hunt tasks yield honest UNKNOWN at the gate,
	// exercising UCB1 deprioritization without treating UNKNOWN as falsity.
	bound := 100000 + genIdx*1000 + rng.Intn(500)
	stmt := fmt.Sprintf("forall x in 0..%d: x * x >= x", bound)
	return DiscoveryProblemSpec{
		Kind:      "counterexample_hunt",
		Lane:      "core",
		Statement: daRawString(stmt),
		Parameters: map[string]any{
			"hard_unknown": true,
			"search_bound": bound,
		},
		Provenance: prov,
	}
}

func daGenSATRandom(rng *rand.Rand, genIdx int, prov map[string]any) DiscoveryProblemSpec {
	// Mix of small satisfiable 3-SAT CNFs (with planted assignment) and small
	// unsatisfiable 3-SAT CNFs (with exact DRAT RUP proof via DPLL).
	if genIdx%3 == 2 {
		// Construct a small UNSAT 3-SAT core over 3-4 variables with unique salt clause.
		nVars := 4
		clauses := [][]int{
			{1, 2, 3},
			{1, 2, -3},
			{1, -2, 3},
			{1, -2, -3},
			{-1, 2, 3},
			{-1, 2, -3},
			{-1, -2, 3},
			{-1, -2, -3},
		}
		// Add a deterministic extra redundant clause parameterized by genIdx so each
		// cycle produces a distinct ProblemHash.
		lit4 := 4
		if genIdx%2 == 1 {
			lit4 = -4
		}
		clauses = append(clauses, []int{1, 2, lit4})
		for k := 0; k < (genIdx/3)%3; k++ {
			v := 1 + (k % 3)
			clauses = append(clauses, []int{-v, lit4, 3})
		}
		dimacs := daFormatDIMACS(nVars, clauses)
		return DiscoveryProblemSpec{
			Kind:       "sat_cnf",
			Lane:       "core",
			Statement:  daRawString(fmt.Sprintf("random 3-SAT UNSAT instance #%d (%d vars, %d clauses)", genIdx, nVars, len(clauses))),
			Parameters: map[string]any{"dimacs": dimacs},
			Provenance: prov,
		}
	}

	// Satisfiable random 3-SAT instance with a planted satisfying assignment.
	nVars := 5 + (genIdx % 4)
	nClauses := nVars*2 + 2
	planted := make([]bool, nVars+1)
	for v := 1; v <= nVars; v++ {
		planted[v] = rng.Intn(2) == 1
	}
	clauses := make([][]int, 0, nClauses)
	for c := 0; c < nClauses; c++ {
		perm := rng.Perm(nVars)
		v1, v2, v3 := perm[0]+1, perm[1]+1, perm[2]+1
		// Guarantee at least one literal matches the planted assignment.
		l1 := v1
		if !planted[v1] {
			l1 = -v1
		}
		l2 := v2
		if rng.Intn(2) == 0 {
			l2 = -v2
		}
		l3 := v3
		if rng.Intn(2) == 0 {
			l3 = -v3
		}
		clauses = append(clauses, []int{l1, l2, l3})
	}
	dimacs := daFormatDIMACS(nVars, clauses)
	return DiscoveryProblemSpec{
		Kind:       "sat_cnf",
		Lane:       "core",
		Statement:  daRawString(fmt.Sprintf("random 3-SAT SAT instance #%d (%d vars, %d clauses)", genIdx, nVars, len(clauses))),
		Parameters: map[string]any{"dimacs": dimacs},
		Provenance: prov,
	}
}

func daGenSATPigeonhole(_ *rand.Rand, genIdx int, prov map[string]any) DiscoveryProblemSpec {
	// Alternate between PHP(3,2) and PHP(4,3) UNSAT, with deterministic symmetry
	// clause variations for unique ProblemHashes across pulls.
	pigeons, holes := 3, 2
	if genIdx%2 == 1 {
		pigeons, holes = 4, 3
	}
	varID := func(p, h int) int {
		return p*holes + h + 1
	}
	var clauses [][]int
	for p := 0; p < pigeons; p++ {
		cl := make([]int, 0, holes)
		for h := 0; h < holes; h++ {
			cl = append(cl, varID(p, h))
		}
		clauses = append(clauses, cl)
	}
	for h := 0; h < holes; h++ {
		for p1 := 0; p1 < pigeons; p1++ {
			for p2 := p1 + 1; p2 < pigeons; p2++ {
				clauses = append(clauses, []int{-varID(p1, h), -varID(p2, h)})
			}
		}
	}
	// Add harmless tautology-free redundant weakening clause on later rounds so
	// repeated pulls of PHP(3,2)/PHP(4,3) have distinct ProblemHashes while
	// remaining strictly UNSAT with valid DRAT RUP proofs.
	if genIdx >= 2 {
		extraVar := pigeons*holes + 1
		clauses = append(clauses, []int{extraVar, varID(0, 0), varID(0, 1)})
		return DiscoveryProblemSpec{
			Kind:       "sat_cnf",
			Lane:       "core",
			Statement:  daRawString(fmt.Sprintf("pigeonhole PHP(%d,%d) variant #%d UNSAT", pigeons, holes, genIdx)),
			Parameters: map[string]any{"dimacs": daFormatDIMACS(extraVar, clauses)},
			Provenance: prov,
		}
	}
	return DiscoveryProblemSpec{
		Kind:       "sat_cnf",
		Lane:       "core",
		Statement:  daRawString(fmt.Sprintf("pigeonhole PHP(%d,%d) UNSAT", pigeons, holes)),
		Parameters: map[string]any{"dimacs": daFormatDIMACS(pigeons*holes, clauses)},
		Provenance: prov,
	}
}

func daGenLeanNatTemplate(rng *rand.Rand, genIdx int, prov map[string]any) DiscoveryProblemSpec {
	k := 1 + genIdx
	var text string
	switch genIdx % 4 {
	case 0:
		text = fmt.Sprintf("theorem auto_add_comm_%d : ∀ n : Nat, n + %d = %d + n", k, k, k)
	case 1:
		text = fmt.Sprintf("theorem auto_le_add_%d : ∀ n : Nat, n ≤ n + %d", k, k)
	case 2:
		a := 2 + (genIdx*3)%25 + rng.Intn(5)
		b := 3 + (genIdx*5)%25
		text = fmt.Sprintf("theorem auto_concrete_%d_%d_%d : %d + %d = %d", genIdx, a, b, a, b, a+b)
	default:
		// False statement: search must fail honestly and gate must return UNKNOWN.
		text = fmt.Sprintf("theorem auto_false_%d : ∀ n : Nat, n + %d = n", k, k)
	}
	return DiscoveryProblemSpec{
		Kind:       "lean_theorem",
		Lane:       "core",
		Statement:  daRawLeanStmt(text),
		Parameters: map[string]any{"max_probes": 12},
		Provenance: prov,
	}
}

func daFormatDIMACS(numVars int, clauses [][]int) string {
	var sb strings.Builder
	fmt.Fprintf(&sb, "p cnf %d %d\n", numVars, len(clauses))
	for _, cl := range clauses {
		for i, lit := range cl {
			if i > 0 {
				sb.WriteByte(' ')
			}
			sb.WriteString(strconv.Itoa(lit))
		}
		sb.WriteString(" 0\n")
	}
	return sb.String()
}

// -----------------------------------------------------------------------------
// Untrusted Search Workers (ALWAYS emit VerificationStatus: "unverified")
// -----------------------------------------------------------------------------

func daRunUntrustedWorker(ctx context.Context, runID string, frozen FrozenProblem, leanBin string) CandidateEnvelope {
	switch frozen.Spec.Kind {
	case "lean_theorem":
		return daWorkerLean(ctx, runID, frozen, leanBin)
	case "bounded_exhaustive_search", "counterexample_hunt":
		return daWorkerBounded(runID, frozen)
	case "identity_polynomial":
		return daWorkerPolynomial(runID, frozen)
	case "sat_cnf":
		return daWorkerSAT(runID, frozen)
	default:
		payload := `{"claim":"unknown"}`
		return CandidateEnvelope{
			RunID:              runID,
			ProblemHash:        frozen.ProblemHash,
			WorkerName:         "fallback-worker",
			ClaimedKind:        frozen.Spec.Kind,
			VerificationStatus: "unverified",
			ArtifactType:       "json",
			ArtifactPayload:    payload,
			ArtifactHash:       DiscoverySHA256Prefixed([]byte(payload)),
		}
	}
}

func daWorkerLean(ctx context.Context, runID string, frozen FrozenProblem, leanBin string) CandidateEnvelope {
	maxProbes := 12
	if frozen.Spec.Parameters != nil {
		if mp, ok := dgToInt64(frozen.Spec.Parameters["max_probes"]); ok && mp > 0 && mp <= 64 {
			maxProbes = int(mp)
		}
	}
	sr, err := RunLeanSearchD(ctx, frozen, maxProbes, leanBin)
	if err == nil && sr != nil && sr.Found {
		cand := sr.Candidate
		cand.RunID = runID
		cand.VerificationStatus = "unverified"
		return cand
	}
	// Honest unproved candidate: submit frozen header with trivial failing tactic
	// so EvaluateCandidateAtGate records an honest UNKNOWN receipt.
	fallbackSrc := strings.TrimSpace(frozen.StatementText) + " := by\n  rfl\n"
	return CandidateEnvelope{
		RunID:              runID,
		ProblemHash:        frozen.ProblemHash,
		WorkerName:         "lean-searchd",
		ClaimedKind:        "lean_theorem",
		VerificationStatus: "unverified",
		ArtifactType:       "lean_source",
		ArtifactPayload:    fallbackSrc,
		ArtifactHash:       DiscoverySHA256Prefixed([]byte(fallbackSrc)),
	}
}

func daWorkerBounded(runID string, frozen FrozenProblem) CandidateEnvelope {
	// Untrusted worker inspects the statement and emits a neutral envelope;
	// EvaluateCandidateAtGate performs the authoritative independent check.
	payload := `{"worker":"bounded-search"}`
	return CandidateEnvelope{
		RunID:              runID,
		ProblemHash:        frozen.ProblemHash,
		WorkerName:         "bounded-worker",
		ClaimedKind:        frozen.Spec.Kind,
		VerificationStatus: "unverified",
		ArtifactType:       "json",
		ArtifactPayload:    payload,
		ArtifactHash:       DiscoverySHA256Prefixed([]byte(payload)),
	}
}

func daWorkerPolynomial(runID string, frozen FrozenProblem) CandidateEnvelope {
	// Untrusted worker submits a neutral envelope so EvaluateCandidateAtGate
	// independently decides CERTIFIED vs REFUTED in Z[x1,...,xn].
	payload := `{"worker":"poly-search"}`
	return CandidateEnvelope{
		RunID:              runID,
		ProblemHash:        frozen.ProblemHash,
		WorkerName:         "poly-worker",
		ClaimedKind:        "identity_polynomial",
		VerificationStatus: "unverified",
		ArtifactType:       "json",
		ArtifactPayload:    payload,
		ArtifactHash:       DiscoverySHA256Prefixed([]byte(payload)),
	}
}

func daWorkerSAT(runID string, frozen FrozenProblem) CandidateEnvelope {
	cnf, err := dgParseCNF(frozen)
	if err != nil {
		payload := `{"error":"cnf_parse_failed"}`
		return CandidateEnvelope{
			RunID:              runID,
			ProblemHash:        frozen.ProblemHash,
			WorkerName:         "sat-dpll-worker",
			ClaimedKind:        "sat_cnf",
			VerificationStatus: "unverified",
			ArtifactType:       "json",
			ArtifactPayload:    payload,
			ArtifactHash:       DiscoverySHA256Prefixed([]byte(payload)),
		}
	}

	sat, assign, drat := daSolveSATWithRUP(cnf)
	if sat {
		lits := make([]int, 0, cnf.NumVars)
		for v := 1; v <= cnf.NumVars; v++ {
			if assign[v] {
				lits = append(lits, v)
			} else {
				lits = append(lits, -v)
			}
		}
		b, _ := json.Marshal(map[string]any{"assignment": lits})
		payload := string(b)
		return CandidateEnvelope{
			RunID:              runID,
			ProblemHash:        frozen.ProblemHash,
			WorkerName:         "sat-dpll-worker",
			ClaimedKind:        "sat_cnf",
			VerificationStatus: "unverified",
			ArtifactType:       "json",
			ArtifactPayload:    payload,
			ArtifactHash:       DiscoverySHA256Prefixed([]byte(payload)),
		}
	}

	return CandidateEnvelope{
		RunID:              runID,
		ProblemHash:        frozen.ProblemHash,
		WorkerName:         "sat-dpll-worker",
		ClaimedKind:        "sat_cnf",
		VerificationStatus: "unverified",
		ArtifactType:       "drat",
		ArtifactPayload:    drat,
		ArtifactHash:       DiscoverySHA256Prefixed([]byte(drat)),
	}
}

// -----------------------------------------------------------------------------
// Pure-Go DPLL SAT solver with exact DRAT RUP proof emission for UNSAT
// -----------------------------------------------------------------------------

func daSolveSATWithRUP(cnf dgCNF) (bool, map[int]bool, string) {
	clauses := make([][]int, 0, len(cnf.Clauses)+32)
	maxVar := cnf.NumVars
	for _, cl := range cnf.Clauses {
		cp := make([]int, len(cl))
		for i, lit := range cl {
			cp[i] = lit
			v := lit
			if v < 0 {
				v = -v
			}
			if v > maxVar {
				maxVar = v
			}
		}
		clauses = append(clauses, cp)
	}

	var proofLines []string
	var dpll func(decisions []int) (bool, map[int]bool)

	dpll = func(decisions []int) (bool, map[int]bool) {
		for {
			assign, conflict := daUnitPropagate(clauses, decisions)
			if conflict {
				// Under current decisions, UP derived a conflict: the negation of
				// decisions is immediately a valid RUP clause!
				learned := make([]int, len(decisions))
				for i, d := range decisions {
					learned[i] = -d
				}
				clauses = append(clauses, learned)
				proofLines = append(proofLines, daFormatDRATClause(learned))
				return false, nil
			}

			// Pick first unassigned variable in [1..maxVar].
			pick := 0
			for v := 1; v <= maxVar; v++ {
				if _, ok := assign[v]; !ok {
					pick = v
					break
				}
			}
			if pick == 0 {
				return true, assign
			}

			// Branch on +pick.
			nextDec := append(append([]int(nil), decisions...), pick)
			if sat, model := dpll(nextDec); sat {
				return true, model
			}
			// Returning UNSAT from +pick learned (-decisions v -pick), so looping
			// immediately propagates -pick under decisions via UP!
		}
	}

	sat, model := dpll(nil)
	if sat {
		return true, model, ""
	}
	return false, nil, strings.Join(proofLines, "\n") + "\n"
}

func daUnitPropagate(clauses [][]int, decisions []int) (map[int]bool, bool) {
	assign := make(map[int]bool, len(decisions)+8)
	for _, lit := range decisions {
		v := lit
		val := true
		if lit < 0 {
			v = -lit
			val = false
		}
		if prev, ok := assign[v]; ok && prev != val {
			return assign, true
		}
		assign[v] = val
	}

	changed := true
	for changed {
		changed = false
		for _, cl := range clauses {
			sat := false
			unassignedCount := 0
			lastUnassigned := 0
			for _, lit := range cl {
				v := lit
				want := true
				if lit < 0 {
					v = -lit
					want = false
				}
				val, ok := assign[v]
				if ok {
					if val == want {
						sat = true
						break
					}
				} else {
					unassignedCount++
					lastUnassigned = lit
				}
			}
			if sat {
				continue
			}
			if unassignedCount == 0 {
				return assign, true
			}
			if unassignedCount == 1 {
				v := lastUnassigned
				val := true
				if lastUnassigned < 0 {
					v = -lastUnassigned
					val = false
				}
				if prev, ok := assign[v]; ok && prev != val {
					return assign, true
				}
				assign[v] = val
				changed = true
			}
		}
	}
	return assign, false
}

func daFormatDRATClause(cl []int) string {
	if len(cl) == 0 {
		return "0"
	}
	parts := make([]string, 0, len(cl)+1)
	for _, lit := range cl {
		parts = append(parts, strconv.Itoa(lit))
	}
	parts = append(parts, "0")
	return strings.Join(parts, " ")
}
