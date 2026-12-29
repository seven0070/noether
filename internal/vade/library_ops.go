package vade

import (
	"context"
	"crypto/sha256"
	"encoding/hex"
	"encoding/json"
	"errors"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"sort"
	"strings"
	"sync"
	"time"
)

const (
	// FiniteEvidenceOnlyLabel marks every finite screen appended to ConjectureRegistry.
	FiniteEvidenceOnlyLabel = "FINITE_EVIDENCE_ONLY_NOT_A_PROOF"
)

// BranchSnapshotMeta stores DAG metadata for a content-addressed snapshot.
type BranchSnapshotMeta struct {
	Parents []string `json:"parents"`
	Message string   `json:"message,omitempty"`
	Seq     int      `json:"seq"`
	Pinned  bool     `json:"pinned"`
}

// MergeConflict describes a true 3-way conflict on a single lemma key.
type MergeConflict struct {
	Lemma  string `json:"lemma"`
	Base   string `json:"base,omitempty"`
	Ours   string `json:"ours,omitempty"`
	Theirs string `json:"theirs,omitempty"`
}

// ThreeWayMergeResult reports the outcome of a 3-way merge.
type ThreeWayMergeResult struct {
	Merged    bool            `json:"merged"`
	Hash      string          `json:"hash,omitempty"`
	Base      string          `json:"base,omitempty"`
	Conflicts []MergeConflict `json:"conflicts,omitempty"`
	Lemmas    []string        `json:"lemmas,omitempty"`
}

// BranchGCPlan describes which snapshots are kept and which are deletable.
type BranchGCPlan struct {
	Keep      []string `json:"keep"`
	Deletable []string `json:"deletable"`
	Deleted   []string `json:"deleted,omitempty"`
	DryRun    bool     `json:"dry_run"`
	Policy    string   `json:"policy"`
}

// BranchDAGVerifyReport reports content-hash and parent/head integrity.
type BranchDAGVerifyReport struct {
	OK             bool              `json:"ok"`
	Versions       int               `json:"versions"`
	BadHash        []string          `json:"bad_hash,omitempty"`
	MissingParents []string          `json:"missing_parents,omitempty"`
	MissingHeads   map[string]string `json:"missing_heads,omitempty"`
}

// AutoGitResult reports the result of OptionalAutoGitCommit.
type AutoGitResult struct {
	Status    string `json:"status"` // disabled | no_change | committed | failed
	Committed bool   `json:"committed"`
	SHA       string `json:"sha,omitempty"`
	Stderr    string `json:"stderr,omitempty"`
}

// BranchDAGStore implements a content-addressed library branch DAG under
// $NOETHER_HOME/library/dag/, preserving all existing v38.0/v39.0 library APIs.
type BranchDAGStore struct {
	mu           sync.Mutex
	root         string
	indexPath    string
	branchesPath string
	index        map[string]*BranchSnapshotMeta
	branches     map[string]string
	seq          int
}

// ComputeSnapshotSHA256 computes the canonical SHA-256 of a lemma map snapshot.
// Go's encoding/json sorts map keys alphabetically and produces compact output.
func ComputeSnapshotSHA256(snapshot map[string]string) string {
	if snapshot == nil {
		snapshot = map[string]string{}
	}
	raw, _ := json.Marshal(snapshot)
	sum := sha256.Sum256(raw)
	return hex.EncodeToString(sum[:])
}

// InitBranchDAG opens or initializes a content-addressed branch DAG store under home.
func InitBranchDAG(home string) (*BranchDAGStore, error) {
	resolved := ResolveNoetherHome(home)
	root := filepath.Join(resolved, "library", "dag")
	if err := os.MkdirAll(filepath.Join(root, "snapshots"), 0o755); err != nil {
		return nil, err
	}
	s := &BranchDAGStore{
		root:         root,
		indexPath:    filepath.Join(root, "index.json"),
		branchesPath: filepath.Join(root, "branches.json"),
		index:        make(map[string]*BranchSnapshotMeta),
		branches:     make(map[string]string),
	}
	if raw, err := os.ReadFile(s.indexPath); err == nil && len(raw) > 0 {
		if err := json.Unmarshal(raw, &s.index); err != nil {
			return nil, fmt.Errorf("vade: decode dag index: %w", err)
		}
		for _, m := range s.index {
			if m.Seq > s.seq {
				s.seq = m.Seq
			}
		}
	}
	if raw, err := os.ReadFile(s.branchesPath); err == nil && len(raw) > 0 {
		if err := json.Unmarshal(raw, &s.branches); err != nil {
			return nil, fmt.Errorf("vade: decode dag branches: %w", err)
		}
	}
	return s, nil
}

// Root returns the DAG directory path.
func (s *BranchDAGStore) Root() string { return s.root }

func (s *BranchDAGStore) saveLocked() error {
	idxBytes, err := json.MarshalIndent(s.index, "", "  ")
	if err != nil {
		return err
	}
	if err := grWriteFileAtomic(s.indexPath, append(idxBytes, '\n')); err != nil {
		return err
	}
	brBytes, err := json.MarshalIndent(s.branches, "", "  ")
	if err != nil {
		return err
	}
	return grWriteFileAtomic(s.branchesPath, append(brBytes, '\n'))
}

func (s *BranchDAGStore) snapshotFile(h string) string {
	return filepath.Join(s.root, "snapshots", h, "snapshot.json")
}

// CommitBranchSnapshot writes a content-addressed snapshot and optionally advances branch.
func (s *BranchDAGStore) CommitBranchSnapshot(snapshot map[string]string, parents []string, branch, message string) (string, error) {
	s.mu.Lock()
	defer s.mu.Unlock()
	return s.commitLocked(snapshot, parents, branch, message)
}

func (s *BranchDAGStore) commitLocked(snapshot map[string]string, parents []string, branch, message string) (string, error) {
	if snapshot == nil {
		snapshot = map[string]string{}
	}
	h := ComputeSnapshotSHA256(snapshot)
	sdir := filepath.Join(s.root, "snapshots", h)
	if err := os.MkdirAll(sdir, 0o755); err != nil {
		return "", err
	}
	raw, err := json.MarshalIndent(snapshot, "", "  ")
	if err != nil {
		return "", err
	}
	if err := grWriteFileAtomic(filepath.Join(sdir, "snapshot.json"), append(raw, '\n')); err != nil {
		return "", err
	}
	if _, exists := s.index[h]; !exists {
		s.seq++
		ps := make([]string, len(parents))
		copy(ps, parents)
		s.index[h] = &BranchSnapshotMeta{
			Parents: ps,
			Message: message,
			Seq:     s.seq,
			Pinned:  false,
		}
	}
	if branch != "" {
		s.branches[branch] = h
	}
	if err := s.saveLocked(); err != nil {
		return "", err
	}
	return h, nil
}

// GetSnapshot reads a snapshot by content hash.
func (s *BranchDAGStore) GetSnapshot(h string) (map[string]string, error) {
	s.mu.Lock()
	defer s.mu.Unlock()
	return s.getLocked(h)
}

func (s *BranchDAGStore) getLocked(h string) (map[string]string, error) {
	raw, err := os.ReadFile(s.snapshotFile(h))
	if err != nil {
		return nil, fmt.Errorf("vade: unknown snapshot %q: %w", h, err)
	}
	var snap map[string]string
	if err := json.Unmarshal(raw, &snap); err != nil {
		return nil, err
	}
	return snap, nil
}

// Head returns the head hash of branch (empty if unknown).
func (s *BranchDAGStore) Head(branch string) string {
	s.mu.Lock()
	defer s.mu.Unlock()
	return s.branches[branch]
}

// SetCurrent atomically updates the active DAG snapshot pointer.
func (s *BranchDAGStore) SetCurrent(h string) error {
	s.mu.Lock()
	defer s.mu.Unlock()
	if _, ok := s.index[h]; !ok {
		return fmt.Errorf("vade: unknown snapshot %q", h)
	}
	return grWriteFileAtomic(filepath.Join(s.root, "current.txt"), []byte(h+"\n"))
}

// Current returns the currently active snapshot hash (empty if unset).
func (s *BranchDAGStore) Current() string {
	raw, err := os.ReadFile(filepath.Join(s.root, "current.txt"))
	if err != nil {
		return ""
	}
	return strings.TrimSpace(string(raw))
}

// PinVersion marks or unmarks a snapshot as pinned against GC.
func (s *BranchDAGStore) PinVersion(h string, pinned bool) error {
	s.mu.Lock()
	defer s.mu.Unlock()
	meta, ok := s.index[h]
	if !ok {
		return fmt.Errorf("vade: unknown snapshot %q", h)
	}
	meta.Pinned = pinned
	return s.saveLocked()
}

// ForkBranch creates newBranch pointing at fromHash (or head of fromBranch).
func (s *BranchDAGStore) ForkBranch(newBranch, fromHash, fromBranch string) (string, error) {
	s.mu.Lock()
	defer s.mu.Unlock()
	base := fromHash
	if base == "" {
		base = s.branches[fromBranch]
	}
	if base == "" {
		return "", errors.New("vade: fork source not found")
	}
	if _, ok := s.index[base]; !ok {
		return "", fmt.Errorf("vade: fork source snapshot %q not in index", base)
	}
	s.branches[newBranch] = base
	if err := s.saveLocked(); err != nil {
		return "", err
	}
	return base, nil
}

func (s *BranchDAGStore) ancestorsLocked(h string) map[string]bool {
	seen := make(map[string]bool)
	queue := []string{h}
	for len(queue) > 0 {
		cur := queue[0]
		queue = queue[1:]
		if seen[cur] {
			continue
		}
		meta, ok := s.index[cur]
		if !ok {
			continue
		}
		seen[cur] = true
		queue = append(queue, meta.Parents...)
	}
	return seen
}

// FindMergeBase finds a nearest common ancestor of snapshots a and b via BFS.
func (s *BranchDAGStore) FindMergeBase(a, b string) string {
	s.mu.Lock()
	defer s.mu.Unlock()
	return s.mergeBaseLocked(a, b)
}

func (s *BranchDAGStore) mergeBaseLocked(a, b string) string {
	ancA := s.ancestorsLocked(a)
	seen := make(map[string]bool)
	queue := []string{b}
	for len(queue) > 0 {
		cur := queue[0]
		queue = queue[1:]
		if seen[cur] {
			continue
		}
		seen[cur] = true
		if ancA[cur] {
			return cur
		}
		if meta, ok := s.index[cur]; ok {
			queue = append(queue, meta.Parents...)
		}
	}
	return ""
}

// ThreeWayMerge performs a mutex-serialized 3-way merge of oursHash and theirsHash.
// Conflicting edits to the same lemma are reported explicitly and NEVER silently overwritten.
func (s *BranchDAGStore) ThreeWayMerge(oursHash, theirsHash, targetBranch string, resolutions map[string]string) (*ThreeWayMergeResult, error) {
	s.mu.Lock()
	defer s.mu.Unlock()
	return s.mergeLocked(oursHash, theirsHash, targetBranch, resolutions)
}

func (s *BranchDAGStore) mergeLocked(oursHash, theirsHash, targetBranch string, resolutions map[string]string) (*ThreeWayMergeResult, error) {
	baseHash := s.mergeBaseLocked(oursHash, theirsHash)
	base := map[string]string{}
	if baseHash != "" {
		b, err := s.getLocked(baseHash)
		if err != nil {
			return nil, err
		}
		base = b
	}
	ours, err := s.getLocked(oursHash)
	if err != nil {
		return nil, err
	}
	theirs, err := s.getLocked(theirsHash)
	if err != nil {
		return nil, err
	}

	keysSet := make(map[string]struct{}, len(base)+len(ours)+len(theirs))
	for k := range base {
		keysSet[k] = struct{}{}
	}
	for k := range ours {
		keysSet[k] = struct{}{}
	}
	for k := range theirs {
		keysSet[k] = struct{}{}
	}
	keys := make([]string, 0, len(keysSet))
	for k := range keysSet {
		keys = append(keys, k)
	}
	sort.Strings(keys)

	merged := make(map[string]string)
	conflicts := make([]MergeConflict, 0)
	for _, k := range keys {
		bv, bOK := base[k]
		ov, oOK := ours[k]
		tv, tOK := theirs[k]
		if oOK == tOK && ov == tv {
			if oOK {
				merged[k] = ov
			}
		} else if bOK == oOK && bv == ov {
			if tOK {
				merged[k] = tv
			}
		} else if bOK == tOK && bv == tv {
			if oOK {
				merged[k] = ov
			}
		} else if resolutions != nil {
			if rv, has := resolutions[k]; has {
				if rv != "" {
					merged[k] = rv
				}
			} else {
				conflicts = append(conflicts, MergeConflict{Lemma: k, Base: bv, Ours: ov, Theirs: tv})
			}
		} else {
			conflicts = append(conflicts, MergeConflict{Lemma: k, Base: bv, Ours: ov, Theirs: tv})
		}
	}
	if len(conflicts) > 0 {
		return &ThreeWayMergeResult{
			Merged:    false,
			Base:      baseHash,
			Conflicts: conflicts,
		}, nil
	}
	h, err := s.commitLocked(merged, []string{oursHash, theirsHash}, targetBranch, "merge")
	if err != nil {
		return nil, err
	}
	lemmas := make([]string, 0, len(merged))
	for k := range merged {
		lemmas = append(lemmas, k)
	}
	sort.Strings(lemmas)
	return &ThreeWayMergeResult{
		Merged: true,
		Hash:   h,
		Base:   baseHash,
		Lemmas: lemmas,
	}, nil
}

// PlanBranchGC computes a dry-run retention plan preserving current, branch heads,
// last keepLastN versions, and pinned snapshots.
func (s *BranchDAGStore) PlanBranchGC(keepLastN int) BranchGCPlan {
	s.mu.Lock()
	defer s.mu.Unlock()
	return s.gcPlanLocked(keepLastN)
}

func (s *BranchDAGStore) gcPlanLocked(keepLastN int) BranchGCPlan {
	keepSet := make(map[string]bool)
	for _, h := range s.branches {
		keepSet[h] = true
	}
	if cur := s.Current(); cur != "" {
		keepSet[cur] = true
	}
	type pair struct {
		h   string
		seq int
	}
	all := make([]pair, 0, len(s.index))
	for h, m := range s.index {
		if m.Pinned {
			keepSet[h] = true
		}
		all = append(all, pair{h: h, seq: m.Seq})
	}
	sort.Slice(all, func(i, j int) bool { return all[i].seq > all[j].seq })
	for i := 0; i < keepLastN && i < len(all); i++ {
		keepSet[all[i].h] = true
	}
	keep := make([]string, 0, len(keepSet))
	deletable := make([]string, 0)
	for h := range s.index {
		if keepSet[h] {
			keep = append(keep, h)
		} else {
			deletable = append(deletable, h)
		}
	}
	sort.Strings(keep)
	sort.Strings(deletable)
	return BranchGCPlan{
		Keep:      keep,
		Deletable: deletable,
		DryRun:    true,
		Policy:    fmt.Sprintf("current+branch_heads+last_%d+pinned", keepLastN),
	}
}

// ApplyBranchGC deletes only unreferenced snapshots selected by PlanBranchGC.
func (s *BranchDAGStore) ApplyBranchGC(keepLastN int) (BranchGCPlan, error) {
	s.mu.Lock()
	defer s.mu.Unlock()
	plan := s.gcPlanLocked(keepLastN)
	plan.DryRun = false
	plan.Deleted = make([]string, 0, len(plan.Deletable))
	for _, h := range plan.Deletable {
		_ = os.RemoveAll(filepath.Join(s.root, "snapshots", h))
		delete(s.index, h)
		plan.Deleted = append(plan.Deleted, h)
	}
	if err := s.saveLocked(); err != nil {
		return plan, err
	}
	return plan, nil
}

// VerifyBranchDAG checks every snapshot's content hash, branch heads, and optionally parent links.
func (s *BranchDAGStore) VerifyBranchDAG(requireParents bool) BranchDAGVerifyReport {
	s.mu.Lock()
	defer s.mu.Unlock()
	rep := BranchDAGVerifyReport{
		Versions:     len(s.index),
		MissingHeads: make(map[string]string),
	}
	for h, m := range s.index {
		snap, err := s.getLocked(h)
		if err != nil || ComputeSnapshotSHA256(snap) != h {
			rep.BadHash = append(rep.BadHash, h)
		}
		for _, p := range m.Parents {
			if _, ok := s.index[p]; !ok {
				rep.MissingParents = append(rep.MissingParents, h+"->"+p)
			}
		}
	}
	for b, h := range s.branches {
		if _, ok := s.index[h]; !ok {
			rep.MissingHeads[b] = h
		}
	}
	sort.Strings(rep.BadHash)
	sort.Strings(rep.MissingParents)
	rep.OK = len(rep.BadHash) == 0 && len(rep.MissingHeads) == 0 && (!requireParents || len(rep.MissingParents) == 0)
	return rep
}

// SearchSnapshotLemmas performs a case-insensitive substring search over lemma names and statements.
func SearchSnapshotLemmas(snapshot map[string]string, query string) []string {
	q := strings.ToLower(query)
	hits := make([]string, 0)
	for k, v := range snapshot {
		if strings.Contains(strings.ToLower(k), q) || strings.Contains(strings.ToLower(v), q) {
			hits = append(hits, k)
		}
	}
	sort.Strings(hits)
	return hits
}

// Lockfile exports a deterministic branch/version lock summary.
func (s *BranchDAGStore) Lockfile() map[string]any {
	s.mu.Lock()
	defer s.mu.Unlock()
	br := make(map[string]string, len(s.branches))
	for k, v := range s.branches {
		br[k] = v
	}
	vers := make(map[string]any, len(s.index))
	for h, m := range s.index {
		vers[h] = map[string]any{"parents": m.Parents, "seq": m.Seq, "pinned": m.Pinned}
	}
	return map[string]any{
		"branches": br,
		"versions": vers,
	}
}

// OptionalAutoGitCommit commits library.lock.json inside repoPath ONLY when enabled == true.
// Default behavior is OFF (enabled=false -> status="disabled", committed=false).
func OptionalAutoGitCommit(repoPath string, lockfile map[string]any, enabled bool, message string) AutoGitResult {
	if !enabled {
		return AutoGitResult{Status: "disabled", Committed: false}
	}
	if strings.TrimSpace(message) == "" {
		message = "library.lock.json update"
	}
	lockPath := filepath.Join(repoPath, "library.lock.json")
	raw, err := json.MarshalIndent(lockfile, "", "  ")
	if err != nil {
		return AutoGitResult{Status: "failed", Committed: false, Stderr: err.Error()}
	}
	if err := grWriteFileAtomic(lockPath, append(raw, '\n')); err != nil {
		return AutoGitResult{Status: "failed", Committed: false, Stderr: err.Error()}
	}
	runGit := func(args ...string) (string, error) {
		cmd := exec.Command("git", append([]string{"-C", repoPath}, args...)...)
		out, err := cmd.CombinedOutput()
		return strings.TrimSpace(string(out)), err
	}
	if out, err := runGit("add", "library.lock.json"); err != nil {
		return AutoGitResult{Status: "failed", Committed: false, Stderr: out}
	}
	if _, err := runGit("diff", "--cached", "--quiet"); err == nil {
		return AutoGitResult{Status: "no_change", Committed: false}
	}
	if out, err := runGit("commit", "-m", message); err != nil {
		return AutoGitResult{Status: "failed", Committed: false, Stderr: out}
	}
	sha, err := runGit("rev-parse", "HEAD")
	if err != nil {
		return AutoGitResult{Status: "failed", Committed: false, Stderr: sha}
	}
	return AutoGitResult{Status: "committed", Committed: true, SHA: sha}
}

// ---------------------------------------------------------------- ConjectureRegistry (strictly OPEN_UNSOLVED)

// FiniteScreenRecord records bounded empirical checks without ever changing conjecture status.
type FiniteScreenRecord struct {
	Bound      int64  `json:"bound"`
	Passed     bool   `json:"passed"`
	Note       string `json:"note,omitempty"`
	Label      string `json:"label"`
	RecordedAt string `json:"recorded_at"`
}

// ConjectureEntry tracks one of the 12 registered open conjectures.
type ConjectureEntry struct {
	ID            string               `json:"id"`
	Status        string               `json:"status"` // always OPEN_UNSOLVED
	FiniteScreens []FiniteScreenRecord `json:"finite_screens"`
}

// ConjectureRegistry enforces that all 12 registered open conjectures remain
// strictly OPEN_UNSOLVED. There is deliberately NO method to mark one solved.
type ConjectureRegistry struct {
	mu      sync.Mutex
	entries map[string]*ConjectureEntry
}

// NewConjectureRegistry creates a registry preloaded with Noether's 12 open conjectures.
func NewConjectureRegistry() *ConjectureRegistry {
	entries := make(map[string]*ConjectureEntry, len(guOpenConjectureOrder))
	for _, id := range guOpenConjectureOrder {
		entries[id] = &ConjectureEntry{
			ID:            id,
			Status:        "OPEN_UNSOLVED",
			FiniteScreens: make([]FiniteScreenRecord, 0),
		}
	}
	return &ConjectureRegistry{entries: entries}
}

// RecordFiniteScreen appends a FINITE_EVIDENCE_ONLY_NOT_A_PROOF record without
// ever altering Status (which remains OPEN_UNSOLVED).
func (r *ConjectureRegistry) RecordFiniteScreen(id string, bound int64, passed bool, note string) (FiniteScreenRecord, string, error) {
	r.mu.Lock()
	defer r.mu.Unlock()
	entry, ok := r.entries[id]
	if !ok {
		return FiniteScreenRecord{}, "", fmt.Errorf("vade: unknown open conjecture %q", id)
	}
	rec := FiniteScreenRecord{
		Bound:      bound,
		Passed:     passed,
		Note:       note,
		Label:      FiniteEvidenceOnlyLabel,
		RecordedAt: time.Now().UTC().Format(time.RFC3339),
	}
	entry.FiniteScreens = append(entry.FiniteScreens, rec)
	// Status is intentionally never modified.
	return rec, entry.Status, nil
}

// StatusMap returns a copy of all 12 conjecture statuses.
func (r *ConjectureRegistry) StatusMap() map[string]string {
	r.mu.Lock()
	defer r.mu.Unlock()
	out := make(map[string]string, len(r.entries))
	for k, v := range r.entries {
		out[k] = v.Status
	}
	return out
}

// AllOpenUnsolved returns true iff all 12 canonical conjectures remain OPEN_UNSOLVED.
func (r *ConjectureRegistry) AllOpenUnsolved() bool {
	statuses := r.StatusMap()
	if len(statuses) != len(guOpenConjectureOrder) {
		return false
	}
	for _, id := range guOpenConjectureOrder {
		if statuses[id] != "OPEN_UNSOLVED" {
			return false
		}
	}
	return true
}

// KernelGatedMergeResult reports the outcome of a cold-Lean-gated 3-way branch merge.
type KernelGatedMergeResult struct {
	DAGMerge          *ThreeWayMergeResult `json:"dag_merge"`
	PromotedModules   []string             `json:"promoted_modules,omitempty"`
	ActiveLibraryHash string               `json:"active_library_hash,omitempty"`
	LockPath          string               `json:"lock_path,omitempty"`
	Error             string               `json:"error,omitempty"`
}

// SyncVerifiedLibraryToDAG reads all verified .lean modules from
// $NOETHER_HOME/library/current and commits them as a snapshot on branch in dag.
func SyncVerifiedLibraryToDAG(home string, dag *BranchDAGStore, branch, message string) (string, error) {
	if dag == nil {
		return "", errors.New("vade: dag store required")
	}
	status := InspectVerifiedLibrary(home)
	snap := make(map[string]string)
	if status != nil && status.Initialized && status.ActiveLibraryHash != "" {
		modDir := filepath.Join(VerifiedLibraryRoot(home), "versions", status.ActiveLibraryHash, "NoetherLib")
		entries, err := os.ReadDir(modDir)
		if err != nil {
			return "", fmt.Errorf("vade: read active library modules: %w", err)
		}
		for _, e := range entries {
			if e.IsDir() || !strings.HasSuffix(e.Name(), ".lean") {
				continue
			}
			modName := strings.TrimSuffix(e.Name(), ".lean")
			raw, err := os.ReadFile(filepath.Join(modDir, e.Name()))
			if err != nil {
				return "", err
			}
			snap[modName] = string(raw)
		}
	}
	var parents []string
	if prev := dag.Head(branch); prev != "" {
		parents = []string{prev}
	}
	if strings.TrimSpace(message) == "" {
		message = "sync verified library"
	}
	h, err := dag.CommitBranchSnapshot(snap, parents, branch, message)
	if err != nil {
		return "", err
	}
	_ = dag.SetCurrent(h)
	return h, nil
}

// KernelGatedThreeWayMerge unifies BranchDAGStore and the cold-verified Lean 4 library.
// It checks 3-way conflicts without advancing targetBranch, promotes every merged
// Lean module in topological import order through cold Lean 4.37.1 + axiom audit,
// rolls back the active library on ANY failure (never advancing targetBranch), and
// only commits the merge onto targetBranch once every module passes verification.
func KernelGatedThreeWayMerge(
	ctx context.Context,
	home string,
	dag *BranchDAGStore,
	oursHash, theirsHash, targetBranch string,
	resolutions map[string]string,
	opts LibraryPromoteOptions,
) (*KernelGatedMergeResult, error) {
	if dag == nil {
		return nil, errors.New("vade: dag store required")
	}
	// Stage merge WITHOUT advancing targetBranch yet.
	dagMerge, err := dag.ThreeWayMerge(oursHash, theirsHash, "", resolutions)
	if err != nil {
		return nil, err
	}
	out := &KernelGatedMergeResult{DAGMerge: dagMerge}
	if !dagMerge.Merged {
		out.Error = "3-way merge has unresolved conflicts"
		return out, fmt.Errorf("vade: %s (%d conflicts)", out.Error, len(dagMerge.Conflicts))
	}
	snap, err := dag.GetSnapshot(dagMerge.Hash)
	if err != nil {
		return out, err
	}

	// Parse dependencies for topological ordering across NoetherLib.<Dep> imports.
	deps := make(map[string][]string, len(snap))
	for mod, src := range snap {
		if err := vlValidateModuleName(mod); err != nil {
			out.Error = fmt.Sprintf("invalid module name %q: %v", mod, err)
			return out, errors.New("vade: " + out.Error)
		}
		_, modDeps, err := vlValidateModuleSource(src)
		if err != nil {
			out.Error = fmt.Sprintf("module %s rejected before build: %v", mod, err)
			return out, errors.New("vade: " + out.Error)
		}
		filtered := make([]string, 0, len(modDeps))
		for _, d := range modDeps {
			if _, inSnap := snap[d]; inSnap {
				filtered = append(filtered, d)
			}
		}
		deps[mod] = filtered
	}
	order, err := vlTopoSortModules(deps)
	if err != nil {
		out.Error = err.Error()
		return out, err
	}

	preStatus := InspectVerifiedLibrary(home)
	preHash := ""
	if preStatus != nil && preStatus.Initialized {
		preHash = preStatus.ActiveLibraryHash
	}

	promoted := make([]string, 0, len(order))
	latestHash := preHash
	for _, mod := range order {
		res, pErr := PromoteLibraryModule(ctx, home, LibraryModuleSpec{
			Name:   mod,
			Source: snap[mod],
			Domain: "branch_merge",
		}, opts)
		if pErr != nil || res == nil || !res.Promoted {
			// Fail closed: restore pre-merge active version if one existed.
			if preHash != "" {
				_, _ = RollbackVerifiedLibrary(home, preHash)
			}
			msg := "cold Lean verification failed"
			if pErr != nil {
				msg = pErr.Error()
			} else if res != nil && res.Error != "" {
				msg = res.Error
			}
			out.Error = fmt.Sprintf("merge blocked on %s: %s", mod, msg)
			out.ActiveLibraryHash = preHash
			return out, errors.New("vade: " + out.Error)
		}
		promoted = append(promoted, mod)
		latestHash = res.LibraryHash
	}

	// Only now advance targetBranch and current pointer in the DAG.
	if targetBranch != "" {
		if _, err := dag.CommitBranchSnapshot(snap, []string{oursHash, theirsHash}, targetBranch, "kernel-gated merge"); err != nil {
			return out, err
		}
		_ = dag.SetCurrent(dagMerge.Hash)
	}
	out.PromotedModules = promoted
	out.ActiveLibraryHash = latestHash
	return out, nil
}

