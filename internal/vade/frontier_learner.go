package vade

import (
	"bufio"
	"bytes"
	"context"
	"crypto/sha256"
	"encoding/hex"
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"math"
	"math/bits"
	"os"
	"os/exec"
	"path/filepath"
	"sort"
	"strings"
	"sync"
	"time"
)

const (
	// FrontierRecordLearnedTheorem marks a Lean-4-verified stepping-stone theorem.
	FrontierRecordLearnedTheorem = "learned_theorem"
	// FrontierRecordRefutedHypothesis marks a Lean-4-verified refuted sub-conjecture dead-end.
	FrontierRecordRefutedHypothesis = "refuted_hypothesis"
	// FrontierRecordRoundSnapshot marks a completed learning round checkpoint.
	FrontierRecordRoundSnapshot = "round_snapshot"

	// FrontierStatusOpenUnsolved is the honest epistemic status for any open problem
	// whose full statement has not itself been proved or refuted in Lean 4.
	FrontierStatusOpenUnsolved = "OPEN_UNSOLVED"

	flMemoryFilename     = "frontier_memory.jsonl"
	flReportFilename     = "frontier_report.json"
	flMaxScannerTokenLen = 4 * 1024 * 1024
	flMaxDensityModulus  = uint64(1) << 20
	flMaxSampleObstruct  = 16
)

// FrontierCongruenceClass represents a residue class r (mod M) proven to descend.
type FrontierCongruenceClass struct {
	Modulus uint64 `json:"modulus"`
	Residue uint64 `json:"residue"`
}

// FrontierMemoryEntry is a single hash-chained JSONL record in frontier_memory.jsonl.
type FrontierMemoryEntry struct {
	RecordType     string  `json:"record_type"`
	TargetID       string  `json:"target_id"`
	Name           string  `json:"name"`
	Kind           string  `json:"kind"`
	Round          int     `json:"round"`
	Statement      string  `json:"statement"`
	ProofBody      string  `json:"proof_body,omitempty"`
	Axioms         string  `json:"axioms,omitempty"`
	Modulus        uint64  `json:"modulus,omitempty"`
	Residue        uint64  `json:"residue,omitempty"`
	Steps          int     `json:"steps,omitempty"`
	ElapsedMs      int64   `json:"elapsed_ms,omitempty"`
	DensityGainPct float64 `json:"density_gain_pct,omitempty"`
	VerifiedByLean bool    `json:"verified_by_lean"`
	Timestamp      string  `json:"timestamp"`
	PrevHash       string  `json:"prev_hash"`
	EntryHash      string  `json:"entry_hash"`
}

// FrontierMemory holds the verified, rehydrated state of a frontier_memory.jsonl store.
type FrontierMemory struct {
	Path            string
	Entries         []FrontierMemoryEntry
	LearnedByName   map[string]FrontierMemoryEntry
	RefutedByName   map[string]FrontierMemoryEntry
	CoveredClasses  []FrontierCongruenceClass
	CompletedRounds int
	LastHash        string
	ChainValid      bool
}

// LearnedSet returns a fresh set of all verified learned theorem names in memory.
func (m *FrontierMemory) LearnedSet() map[string]bool {
	out := make(map[string]bool, len(m.LearnedByName))
	for name := range m.LearnedByName {
		out[name] = true
	}
	return out
}

// RefutedSet returns a fresh set of all verified refuted hypothesis names in memory.
func (m *FrontierMemory) RefutedSet() map[string]bool {
	out := make(map[string]bool, len(m.RefutedByName))
	for name := range m.RefutedByName {
		out[name] = true
	}
	return out
}

// CoveredCongruenceClasses returns a copy of all Lean-verified congruence_descent classes.
func (m *FrontierMemory) CoveredCongruenceClasses() []FrontierCongruenceClass {
	out := make([]FrontierCongruenceClass, len(m.CoveredClasses))
	copy(out, m.CoveredClasses)
	return out
}

// FrontierMemoryStore manages append-only, hash-chained persistence for frontier learning.
type FrontierMemoryStore struct {
	mu   sync.Mutex
	path string
	mem  *FrontierMemory
}

// FrontierLearnConfig configures a multi-round persistent frontier learning run.
type FrontierLearnConfig struct {
	TargetID           string              `json:"target_id"`
	Rounds             int                 `json:"rounds"`
	MaxModBits         int                 `json:"max_mod_bits"`
	OutDir             string              `json:"out_dir"`
	LeanBin            string              `json:"lean_bin"`
	Workers            int                 `json:"workers"`
	AttemptTargetFirst bool                `json:"attempt_target_first"`
	MetaPriors         []StrategyPathStats `json:"meta_priors,omitempty"`
}

// DefaultFrontierLearnConfig returns a safe, honest default configuration for a learning run.
func DefaultFrontierLearnConfig(targetID, outDir string) FrontierLearnConfig {
	return FrontierLearnConfig{
		TargetID:           targetID,
		Rounds:             1,
		MaxModBits:         6,
		OutDir:             outDir,
		Workers:            2,
		AttemptTargetFirst: true,
	}
}

// RoundSummary records per-round verified progress and remaining open obstructions.
type RoundSummary struct {
	Round                 int     `json:"round"`
	SubGoalsAttempted     int     `json:"subgoals_attempted"`
	NewLearned            int     `json:"new_learned"`
	NewRefuted            int     `json:"new_refuted"`
	FailedOrUnverified    int     `json:"failed_or_unverified"`
	CumulativeLearned     int     `json:"cumulative_learned"`
	CumulativeRefuted     int     `json:"cumulative_refuted"`
	DensityNum            uint64  `json:"density_num"`
	DensityDen            uint64  `json:"density_den"`
	DensityPct            float64 `json:"density_pct"`
	OpenObstructionsCount int     `json:"open_obstructions_count"`
	ElapsedMs             int64   `json:"elapsed_ms"`
}

// StrategyPathStats aggregates empirical Lean-4 verification telemetry for a
// single frontier proof strategy kind ("congruence_descent", "invariant",
// "bounded_check", or "false_probe").
type StrategyPathStats struct {
	Kind           string  `json:"kind"`
	Attempted      int     `json:"attempted"`
	Verified       int     `json:"verified"`
	Failed         int     `json:"failed"`
	SuccessRate    float64 `json:"success_rate"`
	DensityGainPct float64 `json:"density_gain_pct"`
	TotalElapsedMs int64   `json:"total_elapsed_ms"`
	YieldScore     float64 `json:"yield_score"`
}

// FrontierLearnReport is the structured summary written to frontier_report.json.
type FrontierLearnReport struct {
	TargetID               string                `json:"target_id"`
	TargetName             string                `json:"target_name"`
	TargetStatus           string                `json:"target_status"`
	RoundsCompleted        int                   `json:"rounds_completed"`
	TotalLearnedTheorems   int                   `json:"total_learned_theorems"`
	TotalRefutedHypotheses int                   `json:"total_refuted_hypotheses"`
	InvariantCount         int                   `json:"invariant_count"`
	CongruenceDescentCount int                   `json:"congruence_descent_count"`
	BoundedCheckCount      int                   `json:"bounded_check_count"`
	ReusedFromMemoryCount  int                   `json:"reused_from_memory_count"`
	TotalVerifiedArtifacts int                   `json:"total_verified_artifacts"`
	DensityNum             uint64                `json:"density_num"`
	DensityDen             uint64                `json:"density_den"`
	DensityPct             float64               `json:"density_pct"`
	OpenObstructionsCount  int                   `json:"open_obstructions_count"`
	SampleOpenObstructions []FrontierObstruction `json:"sample_open_obstructions"`
	PathStats              []StrategyPathStats   `json:"path_stats"`
	RecommendedNextPath    string                `json:"recommended_next_path"`
	PathSelectionReason    string                `json:"path_selection_reason"`
	CrossProblemPriorPath  string                `json:"cross_problem_prior_path,omitempty"`
	CrossProblemSources    int                   `json:"cross_problem_sources,omitempty"`
	MetaInsight            string                `json:"meta_insight,omitempty"`
	RoundHistory           []RoundSummary        `json:"round_history"`
	MemoryFile             string                `json:"memory_file"`
	MemoryChainValid       bool                  `json:"memory_chain_valid"`
}

type flSubGoalOutcome struct {
	subGoal   FrontierSubGoal
	verified  bool
	isRefuted bool
	proofBody string
	axioms    string
	errMsg    string
	elapsedMs int64
}

func flNewEmptyMemory(path string) *FrontierMemory {
	return &FrontierMemory{
		Path:          path,
		LearnedByName: make(map[string]FrontierMemoryEntry),
		RefutedByName: make(map[string]FrontierMemoryEntry),
		ChainValid:    true,
	}
}

func flComputeEntryHash(e FrontierMemoryEntry) (string, error) {
	canonical := e
	canonical.EntryHash = ""
	raw, err := json.Marshal(canonical)
	if err != nil {
		return "", fmt.Errorf("marshal frontier memory entry for hashing: %w", err)
	}
	sum := sha256.Sum256(raw)
	return hex.EncodeToString(sum[:]), nil
}

func flValidRecordType(rt string) bool {
	switch rt {
	case FrontierRecordLearnedTheorem, FrontierRecordRefutedHypothesis, FrontierRecordRoundSnapshot:
		return true
	default:
		return false
	}
}

func flApplyEntry(mem *FrontierMemory, e FrontierMemoryEntry) {
	mem.Entries = append(mem.Entries, e)
	mem.LastHash = e.EntryHash
	switch e.RecordType {
	case FrontierRecordLearnedTheorem:
		if e.VerifiedByLean && e.Name != "" {
			mem.LearnedByName[e.Name] = e
			if e.Kind == "congruence_descent" && e.Modulus > 0 {
				mem.CoveredClasses = append(mem.CoveredClasses, FrontierCongruenceClass{
					Modulus: e.Modulus,
					Residue: e.Residue % e.Modulus,
				})
			}
		}
	case FrontierRecordRefutedHypothesis:
		if e.VerifiedByLean && e.Name != "" {
			mem.RefutedByName[e.Name] = e
		}
	case FrontierRecordRoundSnapshot:
		if e.Round > mem.CompletedRounds {
			mem.CompletedRounds = e.Round
		}
	}
	if e.Round > mem.CompletedRounds {
		mem.CompletedRounds = e.Round
	}
}

// LoadFrontierMemory loads and verifies an append-only frontier_memory.jsonl file.
// It rejects any malformed JSON line, unknown field, invalid record type, broken
// PrevHash link, or SHA-256 EntryHash mismatch.
func LoadFrontierMemory(path string) (*FrontierMemory, error) {
	f, err := os.Open(path)
	if err != nil {
		return nil, err
	}
	defer f.Close()

	mem := flNewEmptyMemory(path)
	scanner := bufio.NewScanner(f)
	scanner.Buffer(make([]byte, 0, 64*1024), flMaxScannerTokenLen)

	lineNum := 0
	expectedPrev := ""
	for scanner.Scan() {
		lineNum++
		line := scanner.Bytes()
		if len(bytes.TrimSpace(line)) == 0 {
			return nil, fmt.Errorf("frontier memory %s line %d: empty/corrupted line", path, lineNum)
		}

		var entry FrontierMemoryEntry
		dec := json.NewDecoder(bytes.NewReader(line))
		dec.DisallowUnknownFields()
		if err := dec.Decode(&entry); err != nil {
			return nil, fmt.Errorf("frontier memory %s line %d: invalid json: %w", path, lineNum, err)
		}
		if err := dec.Decode(&struct{}{}); err != io.EOF {
			return nil, fmt.Errorf("frontier memory %s line %d: trailing data after json object", path, lineNum)
		}
		if !flValidRecordType(entry.RecordType) {
			return nil, fmt.Errorf("frontier memory %s line %d: unknown record_type %q", path, lineNum, entry.RecordType)
		}
		if entry.PrevHash != expectedPrev {
			return nil, fmt.Errorf("frontier memory %s line %d: hash chain break (prev_hash=%q, want %q)", path, lineNum, entry.PrevHash, expectedPrev)
		}
		if entry.EntryHash == "" {
			return nil, fmt.Errorf("frontier memory %s line %d: missing entry_hash", path, lineNum)
		}
		wantHash, err := flComputeEntryHash(entry)
		if err != nil {
			return nil, err
		}
		if entry.EntryHash != wantHash {
			return nil, fmt.Errorf("frontier memory %s line %d: sha256 mismatch (got %s, want %s)", path, lineNum, entry.EntryHash, wantHash)
		}

		flApplyEntry(mem, entry)
		expectedPrev = entry.EntryHash
	}
	if err := scanner.Err(); err != nil {
		return nil, fmt.Errorf("scan frontier memory %s: %w", path, err)
	}
	mem.ChainValid = true
	return mem, nil
}

// OpenFrontierMemoryStore opens or initializes a hash-chained frontier_memory.jsonl store.
func OpenFrontierMemoryStore(path string) (*FrontierMemoryStore, error) {
	if err := os.MkdirAll(filepath.Dir(path), 0o755); err != nil {
		return nil, fmt.Errorf("create frontier memory directory: %w", err)
	}
	mem, err := LoadFrontierMemory(path)
	if err != nil {
		if errors.Is(err, os.ErrNotExist) {
			mem = flNewEmptyMemory(path)
		} else {
			return nil, err
		}
	}
	return &FrontierMemoryStore{
		path: path,
		mem:  mem,
	}, nil
}

// Memory returns the live in-memory view of the store.
func (s *FrontierMemoryStore) Memory() *FrontierMemory {
	s.mu.Lock()
	defer s.mu.Unlock()
	return s.mem
}

// Append stamps PrevHash, Timestamp, and EntryHash on entry, appends it atomically
// to the JSONL file, and updates the in-memory index.
func (s *FrontierMemoryStore) Append(entry FrontierMemoryEntry) (FrontierMemoryEntry, error) {
	s.mu.Lock()
	defer s.mu.Unlock()

	if !flValidRecordType(entry.RecordType) {
		return FrontierMemoryEntry{}, fmt.Errorf("invalid frontier record_type %q", entry.RecordType)
	}
	if entry.Timestamp == "" {
		entry.Timestamp = time.Now().UTC().Format(time.RFC3339Nano)
	}
	entry.PrevHash = s.mem.LastHash
	hash, err := flComputeEntryHash(entry)
	if err != nil {
		return FrontierMemoryEntry{}, err
	}
	entry.EntryHash = hash

	raw, err := json.Marshal(entry)
	if err != nil {
		return FrontierMemoryEntry{}, fmt.Errorf("marshal frontier memory entry: %w", err)
	}
	raw = append(raw, '\n')

	f, err := os.OpenFile(s.path, os.O_CREATE|os.O_WRONLY|os.O_APPEND, 0o644)
	if err != nil {
		return FrontierMemoryEntry{}, fmt.Errorf("open frontier memory for append: %w", err)
	}
	if _, err := f.Write(raw); err != nil {
		_ = f.Close()
		return FrontierMemoryEntry{}, fmt.Errorf("write frontier memory entry: %w", err)
	}
	if err := f.Close(); err != nil {
		return FrontierMemoryEntry{}, fmt.Errorf("close frontier memory file: %w", err)
	}

	flApplyEntry(s.mem, entry)
	return entry, nil
}

func flGCD(a, b uint64) uint64 {
	for b != 0 {
		a, b = b, a%b
	}
	return a
}

func flLCM(a, b uint64) (uint64, bool) {
	if a == 0 || b == 0 {
		return 0, false
	}
	g := flGCD(a, b)
	q := a / g
	if b > flMaxDensityModulus/q {
		return 0, false
	}
	return q * b, true
}

// ComputeProvedDensity computes the exact irreducible fraction (num / den) and
// percentage of positive integers covered by the supplied congruence_descent
// residue classes (Modulus = 2^m or general positive modulus, Residue = r).
// Overlapping residue classes are unioned in a common-modulus bitset so they are
// never double-counted.
func ComputeProvedDensity(classes []FrontierCongruenceClass) (num uint64, den uint64, pct float64) {
	if len(classes) == 0 {
		return 0, 1, 0.0
	}

	commonMod := uint64(1)
	valid := make([]FrontierCongruenceClass, 0, len(classes))
	for _, c := range classes {
		if c.Modulus == 0 || c.Modulus > flMaxDensityModulus {
			continue
		}
		lcm, ok := flLCM(commonMod, c.Modulus)
		if !ok {
			continue
		}
		commonMod = lcm
		valid = append(valid, FrontierCongruenceClass{
			Modulus: c.Modulus,
			Residue: c.Residue % c.Modulus,
		})
	}
	if len(valid) == 0 {
		return 0, 1, 0.0
	}

	words := make([]uint64, (commonMod+63)/64)
	for _, c := range valid {
		for x := c.Residue; x < commonMod; x += c.Modulus {
			words[x>>6] |= 1 << (x & 63)
		}
	}

	var covered uint64
	for _, w := range words {
		covered += uint64(bits.OnesCount64(w))
	}
	if covered == 0 {
		return 0, 1, 0.0
	}

	g := flGCD(covered, commonMod)
	num = covered / g
	den = commonMod / g
	pct = (float64(num) / float64(den)) * 100.0
	return num, den, pct
}

func flStrategyBaseWeight(kind string) float64 {
	switch kind {
	case "congruence_descent":
		return 3.0
	case "invariant":
		return 2.5
	case "false_probe":
		return 1.5
	case "bounded_check":
		return 1.0
	default:
		return 1.0
	}
}

func flPopulateStrategyMetrics(s StrategyPathStats) StrategyPathStats {
	if s.Attempted == 0 && (s.Verified > 0 || s.Failed > 0) {
		s.Attempted = s.Verified + s.Failed
	}
	if s.Attempted <= 0 {
		return s
	}

	rate := float64(s.Verified) / float64(s.Attempted)
	if rate < 0 {
		rate = 0
	}
	if rate > 1 {
		rate = 1
	}
	s.SuccessRate = rate

	baseCredit := float64(s.Verified) * flStrategyBaseWeight(s.Kind)
	if s.Kind == "congruence_descent" && s.DensityGainPct > 0 {
		baseCredit += 0.5 * s.DensityGainPct
	}

	avgSeconds := 0.0
	if s.TotalElapsedMs > 0 {
		avgSeconds = (float64(s.TotalElapsedMs) / float64(s.Attempted)) / 1000.0
	}
	speedBonus := 1.0 / (1.0 + avgSeconds/10.0)
	s.YieldScore = baseCredit * s.SuccessRate * speedBonus
	return s
}

// RankFrontierPaths deterministically ranks frontier strategy paths by
// empirical YieldScore (descending), tie-broken by DensityGainPct (descending),
// Verified count (descending), and Kind (ascending). The input slice is not mutated.
func RankFrontierPaths(stats []StrategyPathStats) []StrategyPathStats {
	if len(stats) == 0 {
		return []StrategyPathStats{}
	}
	ranked := make([]StrategyPathStats, len(stats))
	for i, s := range stats {
		ranked[i] = flPopulateStrategyMetrics(s)
	}
	sort.Slice(ranked, func(i, j int) bool {
		if ranked[i].YieldScore != ranked[j].YieldScore {
			return ranked[i].YieldScore > ranked[j].YieldScore
		}
		if ranked[i].DensityGainPct != ranked[j].DensityGainPct {
			return ranked[i].DensityGainPct > ranked[j].DensityGainPct
		}
		if ranked[i].Verified != ranked[j].Verified {
			return ranked[i].Verified > ranked[j].Verified
		}
		return ranked[i].Kind < ranked[j].Kind
	})
	return ranked
}

func flBuildPathStats(mem *FrontierMemory, failedByKind map[string]int, failedElapsedByKind map[string]int64) []StrategyPathStats {
	byKind := make(map[string]*StrategyPathStats)
	getOrCreate := func(kind string) *StrategyPathStats {
		st, ok := byKind[kind]
		if !ok {
			st = &StrategyPathStats{Kind: kind}
			byKind[kind] = st
		}
		return st
	}

	if mem != nil {
		for _, e := range mem.Entries {
			if !e.VerifiedByLean {
				continue
			}
			if e.RecordType != FrontierRecordLearnedTheorem && e.RecordType != FrontierRecordRefutedHypothesis {
				continue
			}
			kind := strings.TrimSpace(e.Kind)
			if kind == "" {
				if e.RecordType == FrontierRecordRefutedHypothesis {
					kind = "false_probe"
				} else {
					kind = "bounded_check"
				}
			}
			st := getOrCreate(kind)
			st.Attempted++
			st.Verified++
			if e.ElapsedMs > 0 {
				st.TotalElapsedMs += e.ElapsedMs
			}
			if e.DensityGainPct > 0 {
				st.DensityGainPct += e.DensityGainPct
			}
		}

		// Legacy memory compatibility: if congruence_descent entries predate
		// persisted DensityGainPct, recover total density from CoveredClasses.
		if st, ok := byKind["congruence_descent"]; ok && st.DensityGainPct == 0 && len(mem.CoveredClasses) > 0 {
			_, _, totalPct := ComputeProvedDensity(mem.CoveredClasses)
			st.DensityGainPct = totalPct
		}
	}

	for kind, failCount := range failedByKind {
		if failCount <= 0 {
			continue
		}
		k := strings.TrimSpace(kind)
		if k == "" {
			k = "bounded_check"
		}
		st := getOrCreate(k)
		st.Attempted += failCount
		st.Failed += failCount
		if ms := failedElapsedByKind[kind]; ms > 0 {
			st.TotalElapsedMs += ms
		}
	}

	if len(byKind) == 0 {
		return []StrategyPathStats{}
	}
	raw := make([]StrategyPathStats, 0, len(byKind))
	for _, st := range byKind {
		if st.DensityGainPct > 0 {
			st.DensityGainPct = math.Round(st.DensityGainPct*1e6) / 1e6
		}
		raw = append(raw, *st)
	}
	return RankFrontierPaths(raw)
}

func flReorderSubGoalsByPathRank(subGoals []FrontierSubGoal, ranked []StrategyPathStats) {
	if len(subGoals) <= 1 || len(ranked) == 0 {
		return
	}
	rankByKind := make(map[string]int, len(ranked))
	for i, st := range ranked {
		rankByKind[st.Kind] = i
	}
	fallbackRank := len(ranked)
	sort.SliceStable(subGoals, func(i, j int) bool {
		ri, ok := rankByKind[subGoals[i].Kind]
		if !ok {
			ri = fallbackRank
		}
		rj, ok := rankByKind[subGoals[j].Kind]
		if !ok {
			rj = fallbackRank
		}
		return ri < rj
	})
}

func flFormatPathSelectionReason(ranked []StrategyPathStats) (string, string) {
	if len(ranked) == 0 {
		return "", "no verified strategy paths recorded yet"
	}
	top := ranked[0]
	if top.DensityGainPct > 0 {
		return top.Kind, fmt.Sprintf(
			"%s ranked #1 (yield=%.2f, verified=%d/%d, success=%.0f%%, density_gain=+%.2f%%)",
			top.Kind, top.YieldScore, top.Verified, top.Attempted, top.SuccessRate*100.0, top.DensityGainPct,
		)
	}
	return top.Kind, fmt.Sprintf(
		"%s ranked #1 (yield=%.2f, verified=%d/%d, success=%.0f%%)",
		top.Kind, top.YieldScore, top.Verified, top.Attempted, top.SuccessRate*100.0,
	)
}

// LoadSiblingMetaPriors scans sibling subdirectories in parentDir for
// hash-chain-verified frontier_memory.jsonl files belonging to other open
// problems (excluding excludeTargetID). Invalid, tampered, missing, or empty
// sibling directories are silently skipped. It returns the aggregated
// RankFrontierPaths ranking across all verified contributing sibling problems
// and the count of distinct verified sibling problems contributing.
func LoadSiblingMetaPriors(parentDir, excludeTargetID string) ([]StrategyPathStats, int, error) {
	if strings.TrimSpace(parentDir) == "" {
		return []StrategyPathStats{}, 0, nil
	}
	entries, err := os.ReadDir(parentDir)
	if err != nil {
		if errors.Is(err, os.ErrNotExist) {
			return []StrategyPathStats{}, 0, nil
		}
		return nil, 0, fmt.Errorf("read sibling meta-prior dir %q: %w", parentDir, err)
	}

	excludeID := strings.TrimSpace(strings.ToLower(excludeTargetID))
	if excludeID != "" {
		if p, rErr := ResolveOpenProblem(excludeTargetID); rErr == nil {
			excludeID = strings.ToLower(p.ID)
		}
	}

	byKind := make(map[string]*StrategyPathStats)
	seenTargets := make(map[string]bool)
	sources := 0

	for _, de := range entries {
		if !de.IsDir() {
			continue
		}
		memPath := filepath.Join(parentDir, de.Name(), flMemoryFilename)
		mem, lErr := LoadFrontierMemory(memPath)
		if lErr != nil || !mem.ChainValid {
			continue
		}

		sibTargetID := ""
		mixedTargets := false
		for _, e := range mem.Entries {
			tid := strings.TrimSpace(e.TargetID)
			if tid == "" {
				continue
			}
			if sibTargetID == "" {
				sibTargetID = tid
			} else if !strings.EqualFold(sibTargetID, tid) {
				mixedTargets = true
				break
			}
		}
		if mixedTargets || sibTargetID == "" {
			continue
		}

		sibKey := strings.ToLower(sibTargetID)
		if excludeID != "" && sibKey == excludeID {
			continue
		}
		if seenTargets[sibKey] {
			continue
		}

		sibStats := flBuildPathStats(mem, nil, nil)
		if len(sibStats) == 0 {
			continue
		}

		seenTargets[sibKey] = true
		sources++
		for _, ss := range sibStats {
			agg, ok := byKind[ss.Kind]
			if !ok {
				agg = &StrategyPathStats{Kind: ss.Kind}
				byKind[ss.Kind] = agg
			}
			agg.Attempted += ss.Attempted
			agg.Verified += ss.Verified
			agg.Failed += ss.Failed
			if ss.DensityGainPct > 0 {
				agg.DensityGainPct += ss.DensityGainPct
			}
			if ss.TotalElapsedMs > 0 {
				agg.TotalElapsedMs += ss.TotalElapsedMs
			}
		}
	}

	if len(byKind) == 0 || sources == 0 {
		return []StrategyPathStats{}, 0, nil
	}
	raw := make([]StrategyPathStats, 0, len(byKind))
	for _, st := range byKind {
		if st.DensityGainPct > 0 {
			st.DensityGainPct = math.Round(st.DensityGainPct*1e6) / 1e6
		}
		raw = append(raw, *st)
	}
	return RankFrontierPaths(raw), sources, nil
}

// flReorderSubGoalsWithPriors orders sub-goals for the current round. When
// hasLocalVerified is false (cold start) and metaPriors are available, it uses
// metaPriors to order sub-goals and returns true. Once local verified telemetry
// exists, localRanked strictly governs ordering while metaPriors break ties
// only among locally unseen strategy kinds.
func flReorderSubGoalsWithPriors(subGoals []FrontierSubGoal, hasLocalVerified bool, localRanked, metaPriors []StrategyPathStats) bool {
	if len(subGoals) <= 1 {
		return !hasLocalVerified && len(metaPriors) > 0
	}
	if !hasLocalVerified {
		if len(metaPriors) == 0 {
			return false
		}
		flReorderSubGoalsByPathRank(subGoals, metaPriors)
		return true
	}
	if len(localRanked) == 0 {
		return false
	}
	if len(metaPriors) == 0 {
		flReorderSubGoalsByPathRank(subGoals, localRanked)
		return false
	}

	localRank := make(map[string]int, len(localRanked))
	for i, st := range localRanked {
		localRank[st.Kind] = i
	}
	metaRank := make(map[string]int, len(metaPriors))
	for i, st := range metaPriors {
		metaRank[st.Kind] = i
	}
	localFallback := len(localRanked)
	metaFallback := len(metaPriors)

	sort.SliceStable(subGoals, func(i, j int) bool {
		li, lok := localRank[subGoals[i].Kind]
		if !lok {
			li = localFallback
		}
		lj, ljk := localRank[subGoals[j].Kind]
		if !ljk {
			lj = localFallback
		}
		if li != lj {
			return li < lj
		}
		mi, mok := metaRank[subGoals[i].Kind]
		if !mok {
			mi = metaFallback
		}
		mj, mjk := metaRank[subGoals[j].Kind]
		if !mjk {
			mj = metaFallback
		}
		return mi < mj
	})
	return false
}

func flFormatMetaInsight(priorPath string, sources int, warmStarted bool, warmStartRound int, localTop string) string {
	if priorPath == "" || sources <= 0 {
		return ""
	}
	noun := "problems"
	if sources == 1 {
		noun = "problem"
	}
	if warmStarted {
		if localTop != "" && localTop != priorPath {
			return fmt.Sprintf(
				"Warm-started Round %d from %d sibling %s (prior=%s); local Lean evidence shifted priority to %s.",
				warmStartRound, sources, noun, priorPath, localTop,
			)
		}
		if localTop != "" {
			return fmt.Sprintf(
				"Warm-started Round %d from %d sibling %s (prior=%s); local Lean evidence confirmed %s.",
				warmStartRound, sources, noun, priorPath, localTop,
			)
		}
		return fmt.Sprintf(
			"Warm-started Round %d from %d sibling %s (prior=%s).",
			warmStartRound, sources, noun, priorPath,
		)
	}
	if localTop != "" {
		return fmt.Sprintf(
			"Local Lean evidence governed ordering (%s); %d sibling %s supplied fallback prior %s for unseen kinds.",
			localTop, sources, noun, priorPath,
		)
	}
	return fmt.Sprintf("Loaded meta-prior %s from %d sibling %s.", priorPath, sources, noun)
}

func flResolveLeanBin(leanBin string) (string, error) {
	if trimmed := strings.TrimSpace(leanBin); trimmed != "" {
		if p, err := exec.LookPath(trimmed); err == nil {
			return p, nil
		}
		if _, err := os.Stat(trimmed); err == nil {
			return trimmed, nil
		}
		return "", fmt.Errorf("configured lean binary %q not found", trimmed)
	}
	if p, err := exec.LookPath("lean"); err == nil {
		return p, nil
	}
	if home, err := os.UserHomeDir(); err == nil && home != "" {
		cand := filepath.Join(home, ".elan", "bin", "lean")
		if _, statErr := os.Stat(cand); statErr == nil {
			return cand, nil
		}
	}
	return "", errors.New("lean binary not found in PATH or $HOME/.elan/bin/lean")
}

func flVerifyLeanSource(ctx context.Context, leanBin, workDir, name, statement, proofBody string, negated bool) (string, error) {
	if err := ValidateLeanIdent(name); err != nil {
		return "", fmt.Errorf("invalid theorem identifier %q: %w", name, err)
	}
	if err := ValidateLeanStatement(statement); err != nil {
		return "", fmt.Errorf("invalid Lean statement for %s: %w", name, err)
	}
	if err := VerifyCandidateProofBody(proofBody); err != nil {
		return "", fmt.Errorf("rejected proof body for %s: %w", name, err)
	}

	src := RenderTheoremWithHoistedDecls(name, statement, proofBody, negated)
	tmpFile, err := os.CreateTemp(workDir, name+"_*.lean")
	if err != nil {
		return "", fmt.Errorf("create temp lean file for %s: %w", name, err)
	}
	leanPath := tmpFile.Name()
	defer os.Remove(leanPath)

	if _, err := tmpFile.WriteString(src); err != nil {
		_ = tmpFile.Close()
		return "", fmt.Errorf("write temp lean file for %s: %w", name, err)
	}
	if err := tmpFile.Close(); err != nil {
		return "", fmt.Errorf("close temp lean file for %s: %w", name, err)
	}

	axOut, err := RunLeanCheckContext(ctx, leanBin, leanPath, name)
	if err != nil {
		return "", err
	}
	axLine, err := VerifyLeanAxiomOutput(axOut, name)
	if err != nil {
		return "", err
	}
	return axLine, nil
}

func flAttemptMainTarget(ctx context.Context, leanBin, workDir string, prob OpenProblem) string {
	if err := ValidateLeanStatement(prob.Statement); err != nil {
		return FrontierStatusOpenUnsolved
	}
	// Try offline symbolic synthesis; only promote to PROVED if the full target
	// statement itself passes live Lean 4 kernel verification + axiom audit.
	if hit, ok := SynthesizeSymbolicProofForTheorem(prob.Name, prob.Statement); ok && strings.TrimSpace(hit.Tactic) != "" {
		if _, err := flVerifyLeanSource(ctx, leanBin, workDir, prob.Name, prob.Statement, hit.Tactic, false); err == nil {
			return "PROVED"
		}
	}
	// Try offline counterexample hunter; only promote to REFUTED if Lean 4
	// independently verifies the negation with clean axioms.
	if cex := HuntCounterexample(prob.Statement); cex.Found {
		if _, _, err := VerifyCounterexampleInLean(leanBin, workDir, prob.Name, prob.Statement, cex); err == nil {
			return "REFUTED"
		}
	}
	return FrontierStatusOpenUnsolved
}

func flVerifySubGoal(ctx context.Context, leanBin, workDir string, sg FrontierSubGoal) (out flSubGoalOutcome) {
	start := time.Now()
	out.subGoal = sg
	defer func() {
		out.elapsedMs = time.Since(start).Milliseconds()
	}()
	if err := ctx.Err(); err != nil {
		out.errMsg = err.Error()
		return out
	}

	if !sg.ExpectRefuted {
		proofBody := strings.TrimSpace(sg.ProofBody)
		if proofBody == "" {
			if hit, ok := SynthesizeSymbolicProofForTheorem(sg.Name, sg.Statement); ok {
				proofBody = strings.TrimSpace(hit.Tactic)
			}
		}
		if proofBody == "" {
			out.errMsg = "no candidate proof body available"
			return out
		}
		axLine, err := flVerifyLeanSource(ctx, leanBin, workDir, sg.Name, sg.Statement, proofBody, false)
		if err != nil {
			out.errMsg = err.Error()
			return out
		}
		out.verified = true
		out.isRefuted = false
		out.proofBody = proofBody
		out.axioms = axLine
		return out
	}

	// False sub-conjecture probe: verify via explicit RefutationTactic or HuntCounterexample.
	out.isRefuted = true
	if refTac := strings.TrimSpace(sg.RefutationTactic); refTac != "" {
		if axLine, err := flVerifyLeanSource(ctx, leanBin, workDir, sg.Name, sg.Statement, refTac, true); err == nil {
			out.verified = true
			out.proofBody = refTac
			out.axioms = axLine
			return out
		}
	}

	if err := ValidateLeanStatement(sg.Statement); err != nil {
		out.errMsg = err.Error()
		return out
	}
	if cex := HuntCounterexample(sg.Statement); cex.Found {
		subDir, err := os.MkdirTemp(workDir, "cex-*")
		if err != nil {
			out.errMsg = err.Error()
			return out
		}
		defer os.RemoveAll(subDir)

		_, axLine, err := VerifyCounterexampleInLean(leanBin, subDir, sg.Name, sg.Statement, cex)
		if err == nil {
			out.verified = true
			out.proofBody = cex.Summary
			out.axioms = axLine
			return out
		}
		out.errMsg = err.Error()
		return out
	}

	out.errMsg = "false probe could not be independently refuted in Lean 4"
	return out
}

func flRunSubGoalBatch(ctx context.Context, leanBin, workDir string, subGoals []FrontierSubGoal, workers int) []flSubGoalOutcome {
	results := make([]flSubGoalOutcome, len(subGoals))
	if len(subGoals) == 0 {
		return results
	}
	if workers < 1 {
		workers = 1
	}
	if workers > len(subGoals) {
		workers = len(subGoals)
	}
	if workers == 1 {
		for i, sg := range subGoals {
			results[i] = flVerifySubGoal(ctx, leanBin, workDir, sg)
		}
		return results
	}

	jobs := make(chan int, len(subGoals))
	for i := range subGoals {
		jobs <- i
	}
	close(jobs)

	var wg sync.WaitGroup
	wg.Add(workers)
	for w := 0; w < workers; w++ {
		go func() {
			defer wg.Done()
			for idx := range jobs {
				results[idx] = flVerifySubGoal(ctx, leanBin, workDir, subGoals[idx])
			}
		}()
	}
	wg.Wait()
	return results
}

// RunFrontierLearning executes a multi-round, Lean-4-verified partial-progress
// learning loop on a registered open problem, persisting verified stepping-stone
// theorems and refuted dead-ends to <OutDir>/frontier_memory.jsonl and writing a
// structured summary to <OutDir>/frontier_report.json.
func RunFrontierLearning(ctx context.Context, cfg FrontierLearnConfig) (*FrontierLearnReport, error) {
	if ctx == nil {
		ctx = context.Background()
	}
	if strings.TrimSpace(cfg.TargetID) == "" {
		return nil, errors.New("frontier learning requires a non-empty TargetID")
	}
	if strings.TrimSpace(cfg.OutDir) == "" {
		return nil, errors.New("frontier learning requires a non-empty OutDir")
	}
	prob, err := ResolveOpenProblem(cfg.TargetID)
	if err != nil {
		return nil, err
	}

	leanBin, err := flResolveLeanBin(cfg.LeanBin)
	if err != nil {
		return nil, err
	}

	rounds := cfg.Rounds
	if rounds <= 0 {
		rounds = 1
	}
	maxModBits := cfg.MaxModBits
	if maxModBits <= 0 {
		maxModBits = 6
	}
	workers := cfg.Workers
	if workers <= 0 {
		workers = 2
	}

	if err := os.MkdirAll(cfg.OutDir, 0o755); err != nil {
		return nil, fmt.Errorf("create OutDir %q: %w", cfg.OutDir, err)
	}

	memPath := filepath.Join(cfg.OutDir, flMemoryFilename)
	store, err := OpenFrontierMemoryStore(memPath)
	if err != nil {
		return nil, fmt.Errorf("open frontier memory store: %w", err)
	}

	mem := store.Memory()
	if len(mem.Entries) > 0 && mem.Entries[0].TargetID != "" && mem.Entries[0].TargetID != prob.ID {
		return nil, fmt.Errorf("frontier memory %q belongs to target %q, not %q", memPath, mem.Entries[0].TargetID, prob.ID)
	}
	reusedFromMemory := len(mem.LearnedByName) + len(mem.RefutedByName)

	workDir, err := os.MkdirTemp(cfg.OutDir, ".lean-work-*")
	if err != nil {
		return nil, fmt.Errorf("create temp Lean work dir: %w", err)
	}
	defer os.RemoveAll(workDir)

	targetStatus := FrontierStatusOpenUnsolved
	if cfg.AttemptTargetFirst {
		targetStatus = flAttemptMainTarget(ctx, leanBin, workDir, prob)
	}

	var metaPriors []StrategyPathStats
	crossProblemPriorPath := ""
	crossProblemSources := 0
	if len(cfg.MetaPriors) > 0 {
		metaPriors = RankFrontierPaths(cfg.MetaPriors)
		if len(metaPriors) > 0 {
			crossProblemPriorPath = metaPriors[0].Kind
			if _, sibCount, sibErr := LoadSiblingMetaPriors(filepath.Dir(cfg.OutDir), prob.ID); sibErr == nil && sibCount > 0 {
				crossProblemSources = sibCount
			} else {
				crossProblemSources = 1
			}
		}
	}
	warmStartedFromMeta := false
	warmStartRound := 0

	roundHistory := make([]RoundSummary, 0, rounds)
	var latestObstructions []FrontierObstruction
	failedByKind := make(map[string]int)
	failedElapsedByKind := make(map[string]int64)

	for iter := 0; iter < rounds; iter++ {
		if err := ctx.Err(); err != nil {
			return nil, err
		}
		roundStart := time.Now()
		effectiveRound := mem.CompletedRounds + 1

		rawSubGoals, obstructions := GenerateFrontierRoundSubGoals(
			prob,
			effectiveRound,
			maxModBits,
			mem.LearnedSet(),
			mem.RefutedSet(),
		)
		latestObstructions = obstructions

		// Defensive deduplication: never re-prove or re-refute items already in memory.
		subGoals := make([]FrontierSubGoal, 0, len(rawSubGoals))
		seenInRound := make(map[string]bool, len(rawSubGoals))
		for _, sg := range rawSubGoals {
			if sg.Name == "" || seenInRound[sg.Name] {
				continue
			}
			if _, ok := mem.LearnedByName[sg.Name]; ok {
				continue
			}
			if _, ok := mem.RefutedByName[sg.Name]; ok {
				continue
			}
			seenInRound[sg.Name] = true
			subGoals = append(subGoals, sg)
		}

		// Adaptive path selection: on cold start (0 verified local entries),
		// warm-start Round 1 ordering from cross-problem meta-priors if supplied.
		// Once this problem has its own Lean-verified telemetry, strictly trust
		// local PathStats and use meta-priors only to tie-break unseen kinds.
		hasLocalVerified := len(mem.LearnedByName)+len(mem.RefutedByName) > 0
		priorRanked := flBuildPathStats(mem, failedByKind, failedElapsedByKind)
		if flReorderSubGoalsWithPriors(subGoals, hasLocalVerified, priorRanked, metaPriors) && !warmStartedFromMeta {
			warmStartedFromMeta = true
			warmStartRound = effectiveRound
		}

		outcomes := flRunSubGoalBatch(ctx, leanBin, workDir, subGoals, workers)

		newLearned := 0
		newRefuted := 0
		failed := 0

		for _, outcome := range outcomes {
			sg := outcome.subGoal
			if !outcome.verified {
				failed++
				failedByKind[sg.Kind]++
				if outcome.elapsedMs > 0 {
					failedElapsedByKind[sg.Kind] += outcome.elapsedMs
				}
				continue
			}
			recType := FrontierRecordLearnedTheorem
			if outcome.isRefuted {
				recType = FrontierRecordRefutedHypothesis
			}
			var densityGainPct float64
			if !outcome.isRefuted && sg.Kind == "congruence_descent" && sg.Modulus > 0 {
				beforeClasses := mem.CoveredCongruenceClasses()
				_, _, beforePct := ComputeProvedDensity(beforeClasses)
				afterClasses := append(beforeClasses, FrontierCongruenceClass{
					Modulus: sg.Modulus,
					Residue: sg.Residue % sg.Modulus,
				})
				_, _, afterPct := ComputeProvedDensity(afterClasses)
				if delta := afterPct - beforePct; delta > 0 {
					densityGainPct = math.Round(delta*1e6) / 1e6
				}
			}
			entry := FrontierMemoryEntry{
				RecordType:     recType,
				TargetID:       prob.ID,
				Name:           sg.Name,
				Kind:           sg.Kind,
				Round:          effectiveRound,
				Statement:      sg.Statement,
				ProofBody:      outcome.proofBody,
				Axioms:         outcome.axioms,
				Modulus:        sg.Modulus,
				Residue:        sg.Residue,
				Steps:          sg.Steps,
				ElapsedMs:      outcome.elapsedMs,
				DensityGainPct: densityGainPct,
				VerifiedByLean: true,
			}
			if _, err := store.Append(entry); err != nil {
				return nil, fmt.Errorf("persist %s %q: %w", recType, sg.Name, err)
			}
			if outcome.isRefuted {
				newRefuted++
			} else {
				newLearned++
			}
		}

		densityNum, densityDen, densityPct := ComputeProvedDensity(mem.CoveredCongruenceClasses())

		snap := FrontierMemoryEntry{
			RecordType:     FrontierRecordRoundSnapshot,
			TargetID:       prob.ID,
			Name:           fmt.Sprintf("%s_round_%d_snapshot", prob.ID, effectiveRound),
			Kind:           FrontierRecordRoundSnapshot,
			Round:          effectiveRound,
			Statement:      fmt.Sprintf("density=%d/%d (%.4f%%) learned=%d refuted=%d obstructions=%d", densityNum, densityDen, densityPct, len(mem.LearnedByName), len(mem.RefutedByName), len(obstructions)),
			VerifiedByLean: true,
		}
		if _, err := store.Append(snap); err != nil {
			return nil, fmt.Errorf("persist round %d snapshot: %w", effectiveRound, err)
		}

		roundHistory = append(roundHistory, RoundSummary{
			Round:                 effectiveRound,
			SubGoalsAttempted:     len(subGoals),
			NewLearned:            newLearned,
			NewRefuted:            newRefuted,
			FailedOrUnverified:    failed,
			CumulativeLearned:     len(mem.LearnedByName),
			CumulativeRefuted:     len(mem.RefutedByName),
			DensityNum:            densityNum,
			DensityDen:            densityDen,
			DensityPct:            densityPct,
			OpenObstructionsCount: len(obstructions),
			ElapsedMs:             time.Since(roundStart).Milliseconds(),
		})
	}

	// Independently reload and verify the hash chain from disk.
	reloaded, err := LoadFrontierMemory(memPath)
	if err != nil {
		return nil, fmt.Errorf("re-verify frontier memory chain: %w", err)
	}
	densityNum, densityDen, densityPct := ComputeProvedDensity(reloaded.CoveredCongruenceClasses())

	invariantCount := 0
	congruenceDescentCount := 0
	boundedCheckCount := 0
	for _, entry := range reloaded.LearnedByName {
		switch entry.Kind {
		case "invariant":
			invariantCount++
		case "congruence_descent":
			congruenceDescentCount++
		case "bounded_check":
			boundedCheckCount++
		}
	}
	totalLearned := len(reloaded.LearnedByName)
	totalRefuted := len(reloaded.RefutedByName)

	pathStats := flBuildPathStats(reloaded, failedByKind, failedElapsedByKind)
	recommendedPath, pathReason := flFormatPathSelectionReason(pathStats)
	metaInsight := flFormatMetaInsight(crossProblemPriorPath, crossProblemSources, warmStartedFromMeta, warmStartRound, recommendedPath)

	sampleObs := latestObstructions
	if len(sampleObs) > flMaxSampleObstruct {
		sampleObs = sampleObs[:flMaxSampleObstruct]
	}
	if sampleObs == nil {
		sampleObs = []FrontierObstruction{}
	}

	report := &FrontierLearnReport{
		TargetID:               prob.ID,
		TargetName:             prob.Name,
		TargetStatus:           targetStatus,
		RoundsCompleted:        reloaded.CompletedRounds,
		TotalLearnedTheorems:   totalLearned,
		TotalRefutedHypotheses: totalRefuted,
		InvariantCount:         invariantCount,
		CongruenceDescentCount: congruenceDescentCount,
		BoundedCheckCount:      boundedCheckCount,
		ReusedFromMemoryCount:  reusedFromMemory,
		TotalVerifiedArtifacts: totalLearned + totalRefuted,
		DensityNum:             densityNum,
		DensityDen:             densityDen,
		DensityPct:             densityPct,
		OpenObstructionsCount:  len(latestObstructions),
		SampleOpenObstructions: sampleObs,
		PathStats:              pathStats,
		RecommendedNextPath:    recommendedPath,
		PathSelectionReason:    pathReason,
		CrossProblemPriorPath:  crossProblemPriorPath,
		CrossProblemSources:    crossProblemSources,
		MetaInsight:            metaInsight,
		RoundHistory:           roundHistory,
		MemoryFile:             memPath,
		MemoryChainValid:       reloaded.ChainValid,
	}

	reportPath := filepath.Join(cfg.OutDir, flReportFilename)
	reportBytes, err := json.MarshalIndent(report, "", "  ")
	if err != nil {
		return nil, fmt.Errorf("marshal frontier report: %w", err)
	}
	reportBytes = append(reportBytes, '\n')
	if err := os.WriteFile(reportPath, reportBytes, 0o644); err != nil {
		return nil, fmt.Errorf("write frontier report %q: %w", reportPath, err)
	}

	return report, nil
}

// RunAllFrontierLearning executes RunFrontierLearning cleanly for every open
// problem in OpenFrontierRegistry, isolating each problem's hash-chained
// frontier_memory.jsonl and frontier_report.json inside <baseCfg.OutDir>/<prob.ID>.
// As each problem completes, later problems automatically warm-start from the
// verified empirical strategy yields of earlier siblings via LoadSiblingMetaPriors.
func RunAllFrontierLearning(ctx context.Context, baseCfg FrontierLearnConfig) ([]*FrontierLearnReport, error) {
	if ctx == nil {
		ctx = context.Background()
	}
	if strings.TrimSpace(baseCfg.OutDir) == "" {
		return nil, errors.New("multi-frontier learning requires a non-empty OutDir")
	}
	probs := OpenFrontierRegistry()
	reports := make([]*FrontierLearnReport, 0, len(probs))
	for _, prob := range probs {
		if err := ctx.Err(); err != nil {
			return nil, err
		}
		cfg := baseCfg
		cfg.TargetID = prob.ID
		cfg.OutDir = filepath.Join(baseCfg.OutDir, prob.ID)
		if len(cfg.MetaPriors) == 0 {
			if priors, _, pErr := LoadSiblingMetaPriors(baseCfg.OutDir, prob.ID); pErr == nil && len(priors) > 0 {
				cfg.MetaPriors = priors
			}
		}
		rep, err := RunFrontierLearning(ctx, cfg)
		if err != nil {
			return nil, fmt.Errorf("frontier learning %s: %w", prob.ID, err)
		}
		reports = append(reports, rep)
	}
	return reports, nil
}
