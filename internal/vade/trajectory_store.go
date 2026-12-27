package vade

import (
	"bufio"
	"bytes"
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
	TrajRecordSearchStart         = "search_start"
	TrajRecordNodeExpanded        = "node_expanded"
	TrajRecordTacticAttempt       = "tactic_attempt"
	TrajRecordCertifiedRefutation = "certified_refutation"
	TrajRecordHeuristicRepriorit  = "heuristic_reprioritize"
	TrajRecordLemmaVerified       = "lemma_verified"
	TrajRecordANDDecomposition    = "and_decomposition"
	TrajRecordSearchComplete      = "search_complete"

	PruningCertified = "certified"
	PruningHeuristic = "heuristic"
)

// TrajectoryEntry is a single tamper-evident, hash-chained record in a proof
// search trajectory JSONL log.
type TrajectoryEntry struct {
	Seq             int      `json:"seq"`
	RecordType      string   `json:"record_type"`
	SearchID        string   `json:"search_id"`
	NodeID          string   `json:"node_id,omitempty"`
	ParentID        string   `json:"parent_id,omitempty"`
	NodeKind        string   `json:"node_kind,omitempty"` // "OR" | "AND"
	GoalName        string   `json:"goal_name,omitempty"`
	Statement       string   `json:"statement,omitempty"`
	StatementHash   string   `json:"statement_hash,omitempty"`
	ProofBody       string   `json:"proof_body,omitempty"`
	CacheKey        string   `json:"cache_key,omitempty"`
	CacheHit        bool     `json:"cache_hit,omitempty"`
	VerifiedByLean  bool     `json:"verified_by_lean,omitempty"`
	EpistemicStatus string   `json:"epistemic_status,omitempty"`
	PruningClass    string   `json:"pruning_class,omitempty"` // "certified" | "heuristic" | ""
	Axioms          string   `json:"axioms,omitempty"`
	ErrorMsg        string   `json:"error_msg,omitempty"`
	Priority        float64  `json:"priority,omitempty"`
	Depth           int      `json:"depth,omitempty"`
	ElapsedMs       int64    `json:"elapsed_ms,omitempty"`
	WorkerID        int      `json:"worker_id,omitempty"`
	ToolchainID     string   `json:"toolchain_id,omitempty"`
	AuxLemmas       []string `json:"aux_lemmas,omitempty"`
	Timestamp       string   `json:"timestamp"`
	PrevHash        string   `json:"prev_hash"`
	EntryHash       string   `json:"entry_hash"`
}

// CachedProofVerdict stores a content-addressed Lean verification outcome
// keyed by ComputeProofCacheKey.
type CachedProofVerdict struct {
	CacheKey       string `json:"cache_key"`
	VerifiedByLean bool   `json:"verified_by_lean"`
	Axioms         string `json:"axioms,omitempty"`
	ErrorMsg       string `json:"error_msg,omitempty"`
	ElapsedMs      int64  `json:"elapsed_ms,omitempty"`
}

// SoundnessGateResult reports the outcome of all 6 mandatory soundness checks
// on a claimed PROVED theorem.
type SoundnessGateResult struct {
	Passed            bool     `json:"passed"`
	KernelVerified    bool     `json:"kernel_verified"`
	AntiCheatClean    bool     `json:"anti_cheat_clean"`
	AxiomsAudited     bool     `json:"axioms_audited"`
	ToolchainPinned   bool     `json:"toolchain_pinned"`
	StandaloneRebuild bool     `json:"standalone_rebuild"`
	TrajectoryLogged  bool     `json:"trajectory_logged"`
	FailureReasons    []string `json:"failure_reasons,omitempty"`
}

// RLVRTrajectoryRow is a single reinforcement-learning-with-verifiable-rewards
// training row exported from a TrajectoryStore.
type RLVRTrajectoryRow struct {
	SearchID       string   `json:"search_id"`
	GoalName       string   `json:"goal_name"`
	Statement      string   `json:"statement"`
	CandidateProof string   `json:"candidate_proof"`
	Verdict        string   `json:"verdict"` // "PROVED" | "REFUTED" | "FAILED"
	Reward         float64  `json:"reward"`  // +1.0 proved, +0.5 certified refutation, 0.0 failed
	Axioms         string   `json:"axioms,omitempty"`
	AuxLemmas      []string `json:"aux_lemmas,omitempty"`
	ElapsedMs      int64    `json:"elapsed_ms"`
	ToolchainID    string   `json:"toolchain_id"`
}

// TrajectoryStore is a mutex-protected, append-only SHA-256 hash-chained JSONL
// trajectory store with an in-memory content-addressed proof verdict cache.
type TrajectoryStore struct {
	mu       sync.RWMutex
	path     string
	seq      int
	lastHash string
	entries  []TrajectoryEntry
	cache    map[string]CachedProofVerdict
}

// ComputeProofCacheKey computes a deterministic, collision-free SHA-256 cache
// key over (statement, preambleHash, proofBody).
func ComputeProofCacheKey(statement, preambleHash, proofBody string) string {
	s := strings.TrimSpace(strings.ReplaceAll(statement, "\r\n", "\n"))
	p := strings.TrimSpace(strings.ReplaceAll(preambleHash, "\r\n", "\n"))
	b := strings.TrimSpace(strings.ReplaceAll(proofBody, "\r\n", "\n"))
	payload := fmt.Sprintf("v1|stmt:%d:%s|pre:%d:%s|body:%d:%s", len(s), s, len(p), p, len(b), b)
	sum := sha256.Sum256([]byte(payload))
	return hex.EncodeToString(sum[:])
}

// OpenTrajectoryStore opens an existing hash-chained trajectory store (rejecting
// any tampered log) or initializes a new append-only store at path.
func OpenTrajectoryStore(path string) (*TrajectoryStore, error) {
	if strings.TrimSpace(path) == "" {
		return nil, errors.New("vade: trajectory store path is empty")
	}
	if err := os.MkdirAll(filepath.Dir(path), 0o755); err != nil {
		return nil, fmt.Errorf("vade: mkdir trajectory dir: %w", err)
	}
	s := &TrajectoryStore{
		path:     path,
		lastHash: genesisHash,
		cache:    make(map[string]CachedProofVerdict),
	}
	if _, err := os.Stat(path); os.IsNotExist(err) {
		return s, nil
	}
	entries, chainValid, err := LoadTrajectoryEntries(path)
	if err != nil {
		return nil, err
	}
	if !chainValid {
		return nil, fmt.Errorf("vade: existing trajectory store %q failed hash-chain verification", path)
	}
	s.entries = entries
	if len(entries) > 0 {
		last := entries[len(entries)-1]
		s.seq = last.Seq
		s.lastHash = last.EntryHash
	}
	for _, e := range entries {
		tsIndexCache(s.cache, e)
	}
	return s, nil
}

// LoadTrajectoryEntries reads all JSONL entries from path and verifies the
// SHA-256 hash chain. Returns (entries, chainValid, err).
func LoadTrajectoryEntries(path string) ([]TrajectoryEntry, bool, error) {
	f, err := os.Open(path)
	if err != nil {
		return nil, false, fmt.Errorf("vade: open trajectory store %q: %w", path, err)
	}
	defer f.Close()

	var entries []TrajectoryEntry
	sc := bufio.NewScanner(f)
	sc.Buffer(make([]byte, 64*1024), 16*1024*1024)
	lineNo := 0
	for sc.Scan() {
		lineNo++
		txt := strings.TrimSpace(sc.Text())
		if txt == "" {
			continue
		}
		var e TrajectoryEntry
		if err := json.Unmarshal([]byte(txt), &e); err != nil {
			return nil, false, fmt.Errorf("vade: trajectory line %d invalid JSON: %w", lineNo, err)
		}
		entries = append(entries, e)
	}
	if err := sc.Err(); err != nil {
		return nil, false, fmt.Errorf("vade: scan trajectory store: %w", err)
	}
	return entries, tsVerifyChain(entries), nil
}

// Path returns the trajectory store JSONL file path.
func (s *TrajectoryStore) Path() string {
	if s == nil {
		return ""
	}
	return s.path
}

// Append stamps sequence number, timestamp, PrevHash, and EntryHash, persists
// the record to disk, and updates the content-addressed proof verdict cache.
func (s *TrajectoryStore) Append(e TrajectoryEntry) (TrajectoryEntry, error) {
	if s == nil {
		return TrajectoryEntry{}, errors.New("vade: nil TrajectoryStore")
	}
	s.mu.Lock()
	defer s.mu.Unlock()

	if len(e.AuxLemmas) > 0 {
		cp := make([]string, len(e.AuxLemmas))
		copy(cp, e.AuxLemmas)
		e.AuxLemmas = cp
	}
	if e.StatementHash == "" && strings.TrimSpace(e.Statement) != "" {
		sum := sha256.Sum256([]byte(strings.TrimSpace(e.Statement)))
		e.StatementHash = hex.EncodeToString(sum[:])
	}
	if e.Timestamp == "" {
		e.Timestamp = time.Now().UTC().Format(time.RFC3339)
	}

	nextSeq := s.seq + 1
	e.Seq = nextSeq
	e.PrevHash = s.lastHash
	e.EntryHash = ""
	h, err := tsComputeEntryHash(e)
	if err != nil {
		return TrajectoryEntry{}, err
	}
	e.EntryHash = h

	line, err := json.Marshal(e)
	if err != nil {
		return TrajectoryEntry{}, fmt.Errorf("vade: marshal trajectory entry: %w", err)
	}
	f, err := os.OpenFile(s.path, os.O_CREATE|os.O_WRONLY|os.O_APPEND, 0o644)
	if err != nil {
		return TrajectoryEntry{}, fmt.Errorf("vade: open trajectory store: %w", err)
	}
	_, werr := f.Write(append(line, '\n'))
	cerr := f.Close()
	if werr != nil {
		return TrajectoryEntry{}, fmt.Errorf("vade: write trajectory entry: %w", werr)
	}
	if cerr != nil {
		return TrajectoryEntry{}, fmt.Errorf("vade: close trajectory store: %w", cerr)
	}

	s.seq = nextSeq
	s.lastHash = e.EntryHash
	s.entries = append(s.entries, tsCloneEntry(e))
	tsIndexCache(s.cache, e)
	return tsCloneEntry(e), nil
}

// Entries returns a deep copy of all recorded trajectory entries.
func (s *TrajectoryStore) Entries() []TrajectoryEntry {
	if s == nil {
		return nil
	}
	s.mu.RLock()
	defer s.mu.RUnlock()
	out := make([]TrajectoryEntry, len(s.entries))
	for i, e := range s.entries {
		out[i] = tsCloneEntry(e)
	}
	return out
}

// LookupCache retrieves a previously recorded proof verdict by content-addressed cache key.
func (s *TrajectoryStore) LookupCache(cacheKey string) (CachedProofVerdict, bool) {
	if s == nil || strings.TrimSpace(cacheKey) == "" {
		return CachedProofVerdict{}, false
	}
	s.mu.RLock()
	defer s.mu.RUnlock()
	v, ok := s.cache[cacheKey]
	return v, ok
}

// ChainValid reports whether the store's recorded entry chain is intact.
func (s *TrajectoryStore) ChainValid() bool {
	if s == nil {
		return false
	}
	s.mu.RLock()
	defer s.mu.RUnlock()
	return tsVerifyChain(s.entries)
}

// ExportRLVRTrajectories exports verifiable RLVR training rows to outPath as JSONL.
// Reward mapping: +1.0 for PROVED, +0.5 for certified REFUTED, 0.0 for FAILED.
func (s *TrajectoryStore) ExportRLVRTrajectories(outPath string) (int, error) {
	if s == nil {
		return 0, errors.New("vade: nil TrajectoryStore")
	}
	if strings.TrimSpace(outPath) == "" {
		return 0, errors.New("vade: RLVR export path is empty")
	}
	if err := os.MkdirAll(filepath.Dir(outPath), 0o755); err != nil {
		return 0, fmt.Errorf("vade: mkdir RLVR export dir: %w", err)
	}

	entries := s.Entries()
	var buf bytes.Buffer
	count := 0
	for _, e := range entries {
		row, ok := tsEntryToRLVRRow(e)
		if !ok {
			continue
		}
		b, err := json.Marshal(row)
		if err != nil {
			return count, fmt.Errorf("vade: marshal RLVR row seq=%d: %w", e.Seq, err)
		}
		buf.Write(b)
		buf.WriteByte('\n')
		count++
	}
	if err := os.WriteFile(outPath, buf.Bytes(), 0o644); err != nil {
		return 0, fmt.Errorf("vade: write RLVR export %q: %w", outPath, err)
	}
	return count, nil
}

// ValidateSoundnessGate enforces all 6 soundness gate requirements on a claimed PROVED outcome:
// pinned toolchain, Lean kernel verification, anti-cheat body check, explicit axiom audit,
// standalone clean-checkout .lean rebuild check (file exists & passes VerifyLeanPurity),
// and non-empty hash-chained trajectory log.
func ValidateSoundnessGate(out *LeanProofOutcome, proofBody, toolchainID string, store *TrajectoryStore) SoundnessGateResult {
	res := SoundnessGateResult{}

	// 1. Pinned toolchain
	if strings.TrimSpace(toolchainID) != "" {
		res.ToolchainPinned = true
	} else {
		res.FailureReasons = append(res.FailureReasons, "toolchain_id is empty (unpinned Lean toolchain)")
	}

	// 2. Lean kernel verification
	if out == nil {
		res.FailureReasons = append(res.FailureReasons, "LeanProofOutcome is nil")
	} else if !out.VerifiedByLean || !strings.EqualFold(strings.TrimSpace(out.EpistemicStatus), "PROVED") {
		res.FailureReasons = append(res.FailureReasons, fmt.Sprintf("outcome not kernel-verified PROVED (verified_by_lean=%t, epistemic_status=%q)", out.VerifiedByLean, out.EpistemicStatus))
	} else {
		res.KernelVerified = true
	}

	// 3. Anti-cheat proof body check
	if strings.TrimSpace(proofBody) == "" {
		res.FailureReasons = append(res.FailureReasons, "proof body is empty")
	} else if err := VerifyCandidateProofBody(proofBody); err != nil {
		res.FailureReasons = append(res.FailureReasons, fmt.Sprintf("anti-cheat proof body check failed: %v", err))
	} else {
		res.AntiCheatClean = true
	}

	// 4. Explicit axiom audit
	if out == nil {
		res.FailureReasons = append(res.FailureReasons, "missing axiom audit (nil outcome)")
	} else if err := tsValidateAxioms(out.Axioms, out.Name); err != nil {
		res.FailureReasons = append(res.FailureReasons, fmt.Sprintf("axiom audit failed: %v", err))
	} else {
		res.AxiomsAudited = true
	}

	// 5. Standalone clean-checkout .lean rebuild check
	if out == nil || strings.TrimSpace(out.LeanPath) == "" {
		res.FailureReasons = append(res.FailureReasons, "standalone .lean artifact path is empty")
	} else {
		info, err := os.Stat(out.LeanPath)
		if err != nil {
			res.FailureReasons = append(res.FailureReasons, fmt.Sprintf("standalone .lean file missing: %v", err))
		} else if info.IsDir() || info.Size() == 0 {
			res.FailureReasons = append(res.FailureReasons, fmt.Sprintf("standalone .lean file %q is empty or a directory", out.LeanPath))
		} else if err := VerifyLeanPurity(out.LeanPath); err != nil {
			res.FailureReasons = append(res.FailureReasons, fmt.Sprintf("standalone .lean purity check failed: %v", err))
		} else {
			res.StandaloneRebuild = true
		}
	}

	// 6. Non-empty hash-chained trajectory log
	if store == nil {
		res.FailureReasons = append(res.FailureReasons, "trajectory store is nil")
	} else if len(store.Entries()) == 0 {
		res.FailureReasons = append(res.FailureReasons, "trajectory store is empty")
	} else if !store.ChainValid() {
		res.FailureReasons = append(res.FailureReasons, "trajectory store hash chain is invalid")
	} else {
		res.TrajectoryLogged = true
	}

	res.Passed = res.ToolchainPinned &&
		res.KernelVerified &&
		res.AntiCheatClean &&
		res.AxiomsAudited &&
		res.StandaloneRebuild &&
		res.TrajectoryLogged
	return res
}

func tsComputeEntryHash(e TrajectoryEntry) (string, error) {
	e.EntryHash = ""
	b, err := json.Marshal(e)
	if err != nil {
		return "", fmt.Errorf("vade: trajectory hash marshal: %w", err)
	}
	sum := sha256.Sum256(b)
	return hex.EncodeToString(sum[:]), nil
}

func tsVerifyChain(entries []TrajectoryEntry) bool {
	prev := genesisHash
	for i, e := range entries {
		if e.Seq != i+1 {
			return false
		}
		if e.PrevHash != prev {
			return false
		}
		want, err := tsComputeEntryHash(e)
		if err != nil || e.EntryHash != want {
			return false
		}
		prev = e.EntryHash
	}
	return true
}

func tsIndexCache(cache map[string]CachedProofVerdict, e TrajectoryEntry) {
	key := strings.TrimSpace(e.CacheKey)
	if key == "" {
		return
	}
	if e.CacheHit {
		if _, exists := cache[key]; exists {
			return
		}
	}
	cache[key] = CachedProofVerdict{
		CacheKey:       key,
		VerifiedByLean: e.VerifiedByLean,
		Axioms:         e.Axioms,
		ErrorMsg:       e.ErrorMsg,
		ElapsedMs:      e.ElapsedMs,
	}
}

func tsCloneEntry(e TrajectoryEntry) TrajectoryEntry {
	if len(e.AuxLemmas) > 0 {
		cp := make([]string, len(e.AuxLemmas))
		copy(cp, e.AuxLemmas)
		e.AuxLemmas = cp
	}
	return e
}

func tsEntryToRLVRRow(e TrajectoryEntry) (RLVRTrajectoryRow, bool) {
	var verdict string
	var reward float64
	switch e.RecordType {
	case TrajRecordLemmaVerified:
		verdict = "PROVED"
		reward = 1.0
	case TrajRecordCertifiedRefutation:
		verdict = "REFUTED"
		reward = 0.5
	case TrajRecordTacticAttempt:
		if e.VerifiedByLean || strings.EqualFold(strings.TrimSpace(e.EpistemicStatus), "PROVED") {
			verdict = "PROVED"
			reward = 1.0
		} else if e.PruningClass == PruningCertified || strings.EqualFold(strings.TrimSpace(e.EpistemicStatus), "REFUTED") {
			verdict = "REFUTED"
			reward = 0.5
		} else {
			verdict = "FAILED"
			reward = 0.0
		}
	default:
		return RLVRTrajectoryRow{}, false
	}

	var aux []string
	if len(e.AuxLemmas) > 0 {
		aux = make([]string, len(e.AuxLemmas))
		copy(aux, e.AuxLemmas)
	}
	return RLVRTrajectoryRow{
		SearchID:       e.SearchID,
		GoalName:       e.GoalName,
		Statement:      e.Statement,
		CandidateProof: e.ProofBody,
		Verdict:        verdict,
		Reward:         reward,
		Axioms:         e.Axioms,
		AuxLemmas:      aux,
		ElapsedMs:      e.ElapsedMs,
		ToolchainID:    e.ToolchainID,
	}, true
}

func tsValidateAxioms(axiomsOut, symName string) error {
	trimmed := strings.TrimSpace(axiomsOut)
	if trimmed == "" {
		return errors.New("axioms output is empty")
	}
	for _, bad := range []string{"sorryAx", "Lean.ofReduceBool", "Lean.trustCompiler"} {
		if strings.Contains(trimmed, bad) {
			return fmt.Errorf("forbidden axiom %q in %q", bad, trimmed)
		}
	}
	sym := strings.TrimSpace(symName)
	if sym != "" {
		if _, err := VerifyLeanAxiomOutput(trimmed, sym); err == nil {
			return nil
		}
	}
	// Allow qualified symbol printed in quotes (e.g. 'Noether.thm_name' ...),
	// but when symName is provided it MUST match exact or namespace-qualified suffix.
	if strings.HasPrefix(trimmed, "'") {
		if end := strings.Index(trimmed[1:], "'"); end > 0 {
			quotedSym := trimmed[1 : 1+end]
			if sym == "" || quotedSym == sym || strings.HasSuffix(quotedSym, "."+sym) {
				if _, err := VerifyLeanAxiomOutput(trimmed, quotedSym); err == nil {
					return nil
				}
			}
		}
	}
	return fmt.Errorf("unrecognized or non-standard axiom audit %q", trimmed)
}
