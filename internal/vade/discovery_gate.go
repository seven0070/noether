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
	"math/big"
	"os"
	"os/exec"
	"path/filepath"
	"sort"
	"strconv"
	"strings"
	"sync"
	"time"
	"unicode"
)

// DiscoveryVerdict is the closed, gate-enforced epistemic verdict vocabulary
// for the Noether Discovery Engine.
type DiscoveryVerdict string

const (
	DiscoveryVerdictProved    DiscoveryVerdict = "PROVED"
	DiscoveryVerdictRefuted   DiscoveryVerdict = "REFUTED"
	DiscoveryVerdictCertified DiscoveryVerdict = "CERTIFIED"
	DiscoveryVerdictUnknown   DiscoveryVerdict = "UNKNOWN"
	DiscoveryVerdictError     DiscoveryVerdict = "ERROR"
	DiscoveryVerdictTimeout   DiscoveryVerdict = "TIMEOUT"
)

// DiscoveryProblemSpec describes a problem submitted to the Noether Discovery
// Engine. Statement accepts either a JSON string (e.g. "forall x in 0..20, ...")
// or a JSON object (e.g. {"format":"lean","text":"theorem ..."}).
type DiscoveryProblemSpec struct {
	Schema     string          `json:"schema,omitempty"`
	ID         string          `json:"id,omitempty"`
	Kind       string          `json:"kind"`
	Lane       string          `json:"lane,omitempty"`
	Statement  json.RawMessage `json:"statement"`
	Parameters map[string]any  `json:"parameters,omitempty"`
	Budget     map[string]any  `json:"budget,omitempty"`
	Provenance map[string]any  `json:"provenance,omitempty"`
}

// FrozenProblem is the immutable, content-addressed problem specification
// computed strictly BEFORE any worker or search procedure runs.
type FrozenProblem struct {
	Spec          DiscoveryProblemSpec `json:"spec"`
	StatementText string               `json:"statement_text"`
	ProblemHash   string               `json:"problem_hash"`
	FrozenAt      string               `json:"frozen_at,omitempty"`
}

// CandidateEnvelope is the untrusted artifact envelope produced by a search
// worker. VerificationStatus MUST always be "unverified"; any worker claiming
// "verified" is unconditionally rejected at the Acceptance Gate.
type CandidateEnvelope struct {
	RunID              string         `json:"run_id"`
	ProblemHash        string         `json:"problem_hash"`
	WorkerName         string         `json:"worker_name"`
	ClaimedKind        string         `json:"claimed_kind"`
	VerificationStatus string         `json:"verification_status"`
	ArtifactType       string         `json:"artifact_type"`
	ArtifactPayload    string         `json:"artifact_payload"`
	ArtifactHash       string         `json:"artifact_hash"`
	Meta               map[string]any `json:"meta,omitempty"`
}

// VerificationReceipt is the immutable, hash-sealed record emitted exclusively
// by the Acceptance Gate (EvaluateCandidateAtGate).
type VerificationReceipt struct {
	RunID        string           `json:"run_id"`
	ProblemHash  string           `json:"problem_hash"`
	Kind         string           `json:"kind"`
	Verdict      DiscoveryVerdict `json:"verdict"`
	Promoted     bool             `json:"promoted"`
	RejectReason string           `json:"reject_reason,omitempty"`
	ArtifactHash string           `json:"artifact_hash,omitempty"`
	ReceiptHash  string           `json:"receipt_hash"`
	ToolchainID  string           `json:"toolchain_id,omitempty"`
	Axioms       []string         `json:"axioms,omitempty"`
	ClaimScope   string           `json:"claim_scope,omitempty"`
	ElapsedMs    int64            `json:"elapsed_ms"`
	VerifiedAt   string           `json:"verified_at"`
}

// DiscoverySHA256Prefixed computes "sha256:<hex>" over data.
func DiscoverySHA256Prefixed(data []byte) string {
	sum := sha256.Sum256(data)
	return "sha256:" + hex.EncodeToString(sum[:])
}

// LoadDiscoveryProblemSpec loads and parses a DiscoveryProblemSpec JSON file.
func LoadDiscoveryProblemSpec(path string) (DiscoveryProblemSpec, error) {
	raw, err := os.ReadFile(path)
	if err != nil {
		return DiscoveryProblemSpec{}, fmt.Errorf("discovery: read problem spec %q: %w", path, err)
	}
	var spec DiscoveryProblemSpec
	if err := json.Unmarshal(raw, &spec); err != nil {
		return DiscoveryProblemSpec{}, fmt.Errorf("discovery: parse problem spec %q: %w", path, err)
	}
	return spec, nil
}

// FreezeProblemSpec validates a DiscoveryProblemSpec, extracts its canonical
// StatementText, and computes ProblemHash ("sha256:<hex>") over canonical
// sorted JSON before any search starts.
func FreezeProblemSpec(spec DiscoveryProblemSpec) (FrozenProblem, error) {
	spec.Kind = strings.TrimSpace(spec.Kind)
	if spec.Kind == "" {
		return FrozenProblem{}, errors.New("discovery: problem spec kind is required")
	}
	switch spec.Kind {
	case "lean_theorem", "bounded_exhaustive_search", "identity_polynomial", "sat_cnf", "counterexample_hunt":
	default:
		return FrozenProblem{}, fmt.Errorf("discovery: unsupported problem kind %q", spec.Kind)
	}
	if strings.TrimSpace(spec.Lane) == "" {
		spec.Lane = "core"
	}

	stmtText, err := dgExtractStatementText(spec.Statement)
	if err != nil {
		return FrozenProblem{}, err
	}
	if strings.TrimSpace(stmtText) == "" && spec.Kind != "sat_cnf" {
		return FrozenProblem{}, errors.New("discovery: problem statement is empty")
	}

	// Build canonical representation for deterministic hashing.
	canonicalObj := map[string]any{
		"kind":           spec.Kind,
		"lane":           spec.Lane,
		"statement_text": stmtText,
	}
	if spec.Schema != "" {
		canonicalObj["schema"] = spec.Schema
	}
	if spec.ID != "" {
		canonicalObj["id"] = spec.ID
	}
	if len(spec.Parameters) > 0 {
		canonicalObj["parameters"] = spec.Parameters
	}
	if len(spec.Budget) > 0 {
		canonicalObj["budget"] = spec.Budget
	}
	if len(spec.Provenance) > 0 {
		canonicalObj["provenance"] = spec.Provenance
	}

	canonBytes, err := dgCanonicalJSON(canonicalObj)
	if err != nil {
		return FrozenProblem{}, fmt.Errorf("discovery: canonicalize problem spec: %w", err)
	}

	return FrozenProblem{
		Spec:          spec,
		StatementText: stmtText,
		ProblemHash:   DiscoverySHA256Prefixed(canonBytes),
		FrozenAt:      time.Now().UTC().Format(time.RFC3339),
	}, nil
}

func dgExtractStatementText(raw json.RawMessage) (string, error) {
	trimmed := bytes.TrimSpace(raw)
	if len(trimmed) == 0 || bytes.Equal(trimmed, []byte("null")) {
		return "", nil
	}
	if trimmed[0] == '"' {
		var s string
		if err := json.Unmarshal(trimmed, &s); err != nil {
			return "", fmt.Errorf("discovery: invalid string statement: %w", err)
		}
		return strings.TrimSpace(s), nil
	}
	if trimmed[0] == '{' {
		var obj map[string]any
		if err := json.Unmarshal(trimmed, &obj); err != nil {
			return "", fmt.Errorf("discovery: invalid object statement: %w", err)
		}
		for _, key := range []string{"text", "statement", "expression", "source", "dimacs"} {
			if v, ok := obj[key]; ok {
				if s, ok := v.(string); ok && strings.TrimSpace(s) != "" {
					return strings.TrimSpace(s), nil
				}
			}
		}
		return "", errors.New("discovery: object statement missing text field")
	}
	return "", fmt.Errorf("discovery: unsupported statement JSON type")
}

// dgCanonicalJSON produces deterministic JSON with lexicographically sorted
// map keys recursively.
func dgCanonicalJSON(v any) ([]byte, error) {
	var buf bytes.Buffer
	if err := dgWriteCanonicalJSON(&buf, v); err != nil {
		return nil, err
	}
	return buf.Bytes(), nil
}

func dgWriteCanonicalJSON(buf *bytes.Buffer, v any) error {
	switch x := v.(type) {
	case nil:
		buf.WriteString("null")
		return nil
	case bool:
		if x {
			buf.WriteString("true")
		} else {
			buf.WriteString("false")
		}
		return nil
	case string:
		b, err := json.Marshal(x)
		if err != nil {
			return err
		}
		buf.Write(b)
		return nil
	case int:
		buf.WriteString(strconv.Itoa(x))
		return nil
	case int64:
		buf.WriteString(strconv.FormatInt(x, 10))
		return nil
	case float64:
		b, err := json.Marshal(x)
		if err != nil {
			return err
		}
		buf.Write(b)
		return nil
	case json.Number:
		buf.WriteString(x.String())
		return nil
	case []any:
		buf.WriteByte('[')
		for i, item := range x {
			if i > 0 {
				buf.WriteByte(',')
			}
			if err := dgWriteCanonicalJSON(buf, item); err != nil {
				return err
			}
		}
		buf.WriteByte(']')
		return nil
	case []string:
		buf.WriteByte('[')
		for i, item := range x {
			if i > 0 {
				buf.WriteByte(',')
			}
			if err := dgWriteCanonicalJSON(buf, item); err != nil {
				return err
			}
		}
		buf.WriteByte(']')
		return nil
	case []int:
		buf.WriteByte('[')
		for i, item := range x {
			if i > 0 {
				buf.WriteByte(',')
			}
			buf.WriteString(strconv.Itoa(item))
		}
		buf.WriteByte(']')
		return nil
	case map[string]any:
		keys := make([]string, 0, len(x))
		for k := range x {
			keys = append(keys, k)
		}
		sort.Strings(keys)
		buf.WriteByte('{')
		for i, k := range keys {
			if i > 0 {
				buf.WriteByte(',')
			}
			kb, err := json.Marshal(k)
			if err != nil {
				return err
			}
			buf.Write(kb)
			buf.WriteByte(':')
			if err := dgWriteCanonicalJSON(buf, x[k]); err != nil {
				return err
			}
		}
		buf.WriteByte('}')
		return nil
	default:
		// Normalize arbitrary structs/slices via JSON roundtrip.
		raw, err := json.Marshal(x)
		if err != nil {
			return err
		}
		var norm any
		dec := json.NewDecoder(bytes.NewReader(raw))
		dec.UseNumber()
		if err := dec.Decode(&norm); err != nil {
			return err
		}
		return dgWriteCanonicalJSON(buf, norm)
	}
}

// ============================================================================
// Content-Addressed Artifact Store & Receipt Ledger
// ============================================================================

// DiscoveryArtifactStore manages content-addressed artifacts, frozen problems,
// candidate envelopes, and the append-only verification receipt ledger.
type DiscoveryArtifactStore struct {
	mu  sync.Mutex
	dir string
}

// OpenDiscoveryStore initializes or opens a DiscoveryArtifactStore at dir.
func OpenDiscoveryStore(dir string) (*DiscoveryArtifactStore, error) {
	if strings.TrimSpace(dir) == "" {
		return nil, errors.New("discovery: store directory is empty")
	}
	for _, sub := range []string{"", "artifacts", "problems", "candidates"} {
		p := dir
		if sub != "" {
			p = filepath.Join(dir, sub)
		}
		if err := os.MkdirAll(p, 0o755); err != nil {
			return nil, fmt.Errorf("discovery: mkdir store dir %q: %w", p, err)
		}
	}
	return &DiscoveryArtifactStore{dir: dir}, nil
}

// Dir returns the root directory of the store.
func (s *DiscoveryArtifactStore) Dir() string {
	if s == nil {
		return ""
	}
	return s.dir
}

// PutArtifact stores payload content-addressed by its SHA-256 hex digest.
func (s *DiscoveryArtifactStore) PutArtifact(payload []byte) (string, string, error) {
	if s == nil {
		return "", "", errors.New("discovery: artifact store is nil")
	}
	s.mu.Lock()
	defer s.mu.Unlock()

	sum := sha256.Sum256(payload)
	hexStr := hex.EncodeToString(sum[:])
	target := filepath.Join(s.dir, "artifacts", hexStr+".blob")
	if _, err := os.Stat(target); err == nil {
		return hexStr, target, nil
	}
	tmp := target + ".tmp"
	if err := os.WriteFile(tmp, payload, 0o644); err != nil {
		return "", "", fmt.Errorf("discovery: write artifact temp: %w", err)
	}
	if err := os.Rename(tmp, target); err != nil {
		_ = os.Remove(tmp)
		return "", "", fmt.Errorf("discovery: commit artifact: %w", err)
	}
	return hexStr, target, nil
}

// GetArtifact retrieves an artifact by hex digest (accepting optional "sha256:" prefix)
// and verifies its integrity against the requested digest.
func (s *DiscoveryArtifactStore) GetArtifact(sha256Hex string) ([]byte, error) {
	if s == nil {
		return nil, errors.New("discovery: artifact store is nil")
	}
	clean := dgStripSHA256Prefix(sha256Hex)
	if !dgIsHex64(clean) {
		return nil, fmt.Errorf("discovery: invalid artifact hash %q", sha256Hex)
	}
	target := filepath.Join(s.dir, "artifacts", clean+".blob")
	data, err := os.ReadFile(target)
	if err != nil {
		return nil, fmt.Errorf("discovery: read artifact %q: %w", clean, err)
	}
	sum := sha256.Sum256(data)
	actual := hex.EncodeToString(sum[:])
	if actual != clean {
		return nil, fmt.Errorf("discovery: artifact integrity mismatch: expected %s, got %s", clean, actual)
	}
	return data, nil
}

// PutFrozenProblem saves a FrozenProblem keyed by runID for deterministic replay.
func (s *DiscoveryArtifactStore) PutFrozenProblem(runID string, frozen FrozenProblem) (string, error) {
	if s == nil {
		return "", errors.New("discovery: artifact store is nil")
	}
	safeID := dgSafeFilename(runID)
	s.mu.Lock()
	defer s.mu.Unlock()

	data, err := json.MarshalIndent(frozen, "", "  ")
	if err != nil {
		return "", err
	}
	target := filepath.Join(s.dir, "problems", safeID+".json")
	tmp := target + ".tmp"
	if err := os.WriteFile(tmp, data, 0o644); err != nil {
		return "", err
	}
	if err := os.Rename(tmp, target); err != nil {
		_ = os.Remove(tmp)
		return "", err
	}
	return target, nil
}

// LoadFrozenProblem loads a FrozenProblem previously saved under runID.
func (s *DiscoveryArtifactStore) LoadFrozenProblem(runID string) (FrozenProblem, error) {
	if s == nil {
		return FrozenProblem{}, errors.New("discovery: artifact store is nil")
	}
	safeID := dgSafeFilename(runID)
	target := filepath.Join(s.dir, "problems", safeID+".json")
	data, err := os.ReadFile(target)
	if err != nil {
		return FrozenProblem{}, fmt.Errorf("discovery: load frozen problem %q: %w", runID, err)
	}
	var frozen FrozenProblem
	if err := json.Unmarshal(data, &frozen); err != nil {
		return FrozenProblem{}, fmt.Errorf("discovery: decode frozen problem %q: %w", runID, err)
	}
	return frozen, nil
}

// PutCandidate saves a CandidateEnvelope keyed by runID for deterministic replay.
func (s *DiscoveryArtifactStore) PutCandidate(runID string, cand CandidateEnvelope) (string, error) {
	if s == nil {
		return "", errors.New("discovery: artifact store is nil")
	}
	safeID := dgSafeFilename(runID)
	s.mu.Lock()
	defer s.mu.Unlock()

	data, err := json.MarshalIndent(cand, "", "  ")
	if err != nil {
		return "", err
	}
	target := filepath.Join(s.dir, "candidates", safeID+".json")
	tmp := target + ".tmp"
	if err := os.WriteFile(tmp, data, 0o644); err != nil {
		return "", err
	}
	if err := os.Rename(tmp, target); err != nil {
		_ = os.Remove(tmp)
		return "", err
	}
	return target, nil
}

// LoadCandidate loads a CandidateEnvelope previously saved under runID.
func (s *DiscoveryArtifactStore) LoadCandidate(runID string) (CandidateEnvelope, error) {
	if s == nil {
		return CandidateEnvelope{}, errors.New("discovery: artifact store is nil")
	}
	safeID := dgSafeFilename(runID)
	target := filepath.Join(s.dir, "candidates", safeID+".json")
	data, err := os.ReadFile(target)
	if err != nil {
		return CandidateEnvelope{}, fmt.Errorf("discovery: load candidate %q: %w", runID, err)
	}
	var cand CandidateEnvelope
	if err := json.Unmarshal(data, &cand); err != nil {
		return CandidateEnvelope{}, fmt.Errorf("discovery: decode candidate %q: %w", runID, err)
	}
	return cand, nil
}

// AppendReceipt appends a VerificationReceipt as one JSONL line in receipts.jsonl.
func (s *DiscoveryArtifactStore) AppendReceipt(rec VerificationReceipt) error {
	if s == nil {
		return errors.New("discovery: artifact store is nil")
	}
	if strings.TrimSpace(rec.ReceiptHash) == "" {
		rec.ReceiptHash = dgComputeReceiptHash(rec)
	}
	s.mu.Lock()
	defer s.mu.Unlock()

	line, err := json.Marshal(rec)
	if err != nil {
		return fmt.Errorf("discovery: marshal receipt: %w", err)
	}
	ledgerPath := filepath.Join(s.dir, "receipts.jsonl")
	f, err := os.OpenFile(ledgerPath, os.O_CREATE|os.O_APPEND|os.O_WRONLY, 0o644)
	if err != nil {
		return fmt.Errorf("discovery: open receipts ledger: %w", err)
	}
	defer f.Close()
	if _, err := f.Write(append(line, '\n')); err != nil {
		return fmt.Errorf("discovery: append receipt: %w", err)
	}
	return nil
}

// LoadReceipts reads all VerificationReceipts from receipts.jsonl in order.
func (s *DiscoveryArtifactStore) LoadReceipts() ([]VerificationReceipt, error) {
	if s == nil {
		return nil, errors.New("discovery: artifact store is nil")
	}
	s.mu.Lock()
	defer s.mu.Unlock()

	ledgerPath := filepath.Join(s.dir, "receipts.jsonl")
	f, err := os.Open(ledgerPath)
	if err != nil {
		if os.IsNotExist(err) {
			return nil, nil
		}
		return nil, fmt.Errorf("discovery: open receipts ledger: %w", err)
	}
	defer f.Close()

	var out []VerificationReceipt
	sc := bufio.NewScanner(f)
	sc.Buffer(make([]byte, 64*1024), 16*1024*1024)
	lineNo := 0
	for sc.Scan() {
		lineNo++
		txt := strings.TrimSpace(sc.Text())
		if txt == "" {
			continue
		}
		var rec VerificationReceipt
		if err := json.Unmarshal([]byte(txt), &rec); err != nil {
			return nil, fmt.Errorf("discovery: receipt line %d invalid JSON: %w", lineNo, err)
		}
		out = append(out, rec)
	}
	if err := sc.Err(); err != nil {
		return nil, fmt.Errorf("discovery: scan receipts ledger: %w", err)
	}
	return out, nil
}

// ComputeDiscoveryMerkleRoot computes a deterministic binary SHA-256 Merkle root
// ("sha256:<hex>") over the ordered receipt hashes.
func ComputeDiscoveryMerkleRoot(receipts []VerificationReceipt) string {
	if len(receipts) == 0 {
		sum := sha256.Sum256([]byte("noether:discovery:empty-merkle-v1"))
		return "sha256:" + hex.EncodeToString(sum[:])
	}
	level := make([][32]byte, len(receipts))
	for i, r := range receipts {
		rh := r.ReceiptHash
		if strings.TrimSpace(rh) == "" {
			rh = dgComputeReceiptHash(r)
		}
		level[i] = sha256.Sum256([]byte("leaf:" + rh))
	}
	for len(level) > 1 {
		nextLen := (len(level) + 1) / 2
		next := make([][32]byte, nextLen)
		for i := 0; i < nextLen; i++ {
			left := level[2*i]
			right := left
			if 2*i+1 < len(level) {
				right = level[2*i+1]
			}
			var combined [69]byte
			copy(combined[:5], "node:")
			copy(combined[5:37], left[:])
			copy(combined[37:69], right[:])
			next[i] = sha256.Sum256(combined[:])
		}
		level = next
	}
	return "sha256:" + hex.EncodeToString(level[0][:])
}

func dgComputeReceiptHash(rec VerificationReceipt) string {
	cp := rec
	cp.ReceiptHash = ""
	canon, err := dgCanonicalJSON(map[string]any{
		"run_id":        cp.RunID,
		"problem_hash":  cp.ProblemHash,
		"kind":          cp.Kind,
		"verdict":       string(cp.Verdict),
		"promoted":      cp.Promoted,
		"reject_reason": cp.RejectReason,
		"artifact_hash": cp.ArtifactHash,
		"toolchain_id":  cp.ToolchainID,
		"axioms":        cp.Axioms,
		"claim_scope":   cp.ClaimScope,
		"verified_at":   cp.VerifiedAt,
	})
	if err != nil {
		sum := sha256.Sum256([]byte(fmt.Sprintf("%s|%s|%s|%v", cp.RunID, cp.ProblemHash, cp.Verdict, cp.Promoted)))
		return "sha256:" + hex.EncodeToString(sum[:])
	}
	return DiscoverySHA256Prefixed(canon)
}

func dgStripSHA256Prefix(h string) string {
	h = strings.TrimSpace(strings.ToLower(h))
	return strings.TrimPrefix(h, "sha256:")
}

func dgIsHex64(s string) bool {
	if len(s) != 64 {
		return false
	}
	for i := 0; i < len(s); i++ {
		c := s[i]
		if !((c >= '0' && c <= '9') || (c >= 'a' && c <= 'f')) {
			return false
		}
	}
	return true
}

func dgSafeFilename(s string) string {
	s = strings.TrimSpace(s)
	if s == "" {
		return "unnamed"
	}
	var b strings.Builder
	for _, r := range s {
		if (r >= 'a' && r <= 'z') || (r >= 'A' && r <= 'Z') || (r >= '0' && r <= '9') || r == '-' || r == '_' {
			b.WriteRune(r)
		} else {
			b.WriteByte('_')
		}
	}
	return b.String()
}

// ============================================================================
// Acceptance Gate (THE ONLY PROMOTER)
// ============================================================================

var dgForbiddenLeanTokens = []string{
	"sorry",
	"sorryAx",
	"admit",
	"native_decide",
	"ofReduceBool",
	"trustCompiler",
	"axiom",
	"partial",
	"unsafe",
	"extern",
	"implemented_by",
	"macro",
	"elab",
	"syntax",
	"import",
	"set_option",
}

// EvaluateCandidateAtGate is the single, authoritative Acceptance Gate and the
// ONLY component allowed to promote a discovery candidate to PROVED, REFUTED,
// or CERTIFIED.
func EvaluateCandidateAtGate(
	ctx context.Context,
	frozen FrozenProblem,
	cand CandidateEnvelope,
	store *DiscoveryArtifactStore,
	leanBin string,
) (VerificationReceipt, error) {
	if ctx == nil {
		ctx = context.Background()
	}
	start := time.Now()

	runID := strings.TrimSpace(cand.RunID)
	if runID == "" {
		runID = fmt.Sprintf("run-%d", start.UnixNano())
		cand.RunID = runID
	}

	finalize := func(rec VerificationReceipt) (VerificationReceipt, error) {
		rec.RunID = runID
		rec.ProblemHash = frozen.ProblemHash
		rec.Kind = frozen.Spec.Kind
		rec.ElapsedMs = time.Since(start).Milliseconds()
		rec.VerifiedAt = time.Now().UTC().Format(time.RFC3339)
		rec.ReceiptHash = dgComputeReceiptHash(rec)

		if store != nil {
			_, _ = store.PutFrozenProblem(runID, frozen)
			_, _ = store.PutCandidate(runID, cand)
			if len(cand.ArtifactPayload) > 0 {
				_, _, _ = store.PutArtifact([]byte(cand.ArtifactPayload))
			}
			if err := store.AppendReceipt(rec); err != nil {
				return rec, err
			}
		}
		return rec, nil
	}

	// Gate invariant 1: Worker MUST NOT self-certify as verified.
	if strings.TrimSpace(cand.VerificationStatus) != "unverified" {
		return finalize(VerificationReceipt{
			Verdict:      DiscoveryVerdictError,
			Promoted:     false,
			RejectReason: fmt.Sprintf("worker_claimed_invalid_status:%q", cand.VerificationStatus),
			ArtifactHash: cand.ArtifactHash,
		})
	}

	// Gate invariant 2: Candidate ProblemHash MUST match frozen problem hash.
	if strings.TrimSpace(frozen.ProblemHash) == "" || strings.TrimSpace(cand.ProblemHash) != strings.TrimSpace(frozen.ProblemHash) {
		return finalize(VerificationReceipt{
			Verdict:      DiscoveryVerdictError,
			Promoted:     false,
			RejectReason: "problem_hash_mismatch",
			ArtifactHash: cand.ArtifactHash,
		})
	}

	// Gate invariant 3: ArtifactPayload MUST be non-empty.
	if strings.TrimSpace(cand.ArtifactPayload) == "" {
		return finalize(VerificationReceipt{
			Verdict:      DiscoveryVerdictError,
			Promoted:     false,
			RejectReason: "empty_artifact_payload",
		})
	}

	// Gate invariant 4: ArtifactHash MUST match SHA-256 of ArtifactPayload.
	actualHash := DiscoverySHA256Prefixed([]byte(cand.ArtifactPayload))
	if dgStripSHA256Prefix(cand.ArtifactHash) == "" || dgStripSHA256Prefix(cand.ArtifactHash) != dgStripSHA256Prefix(actualHash) {
		return finalize(VerificationReceipt{
			Verdict:      DiscoveryVerdictError,
			Promoted:     false,
			RejectReason: "artifact_hash_mismatch",
			ArtifactHash: actualHash,
		})
	}

	// Gate invariant 5: Forbidden Lean tokens check on Lean artifacts.
	if frozen.Spec.Kind == "lean_theorem" || strings.EqualFold(cand.ArtifactType, "lean_source") {
		if tok := dgFindForbiddenLeanToken(cand.ArtifactPayload); tok != "" {
			return finalize(VerificationReceipt{
				Verdict:      DiscoveryVerdictError,
				Promoted:     false,
				RejectReason: "forbidden_lean_token:" + tok,
				ArtifactHash: actualHash,
			})
		}
	}

	// Dispatch to the independent gate-side checker for the frozen problem kind.
	var rec VerificationReceipt
	switch frozen.Spec.Kind {
	case "lean_theorem":
		rec = dgGateCheckLeanTheorem(ctx, frozen, cand, actualHash, leanBin)
	case "bounded_exhaustive_search", "counterexample_hunt":
		rec = dgGateCheckBounded(frozen, cand, actualHash)
	case "identity_polynomial":
		rec = dgGateCheckPolynomial(frozen, cand, actualHash)
	case "sat_cnf":
		rec = dgGateCheckSATCNF(frozen, cand, actualHash)
	default:
		rec = VerificationReceipt{
			Verdict:      DiscoveryVerdictError,
			Promoted:     false,
			RejectReason: fmt.Sprintf("unsupported_kind:%q", frozen.Spec.Kind),
			ArtifactHash: actualHash,
		}
	}

	return finalize(rec)
}

// dgFindForbiddenLeanToken scans Lean source for forbidden tokens (anti-cheat).
func dgFindForbiddenLeanToken(src string) string {
	// Always catch sorry / sorryAx / admit even inside comments or strings.
	for _, hard := range []string{"sorryAx", "ofReduceBool", "trustCompiler"} {
		if strings.Contains(src, hard) {
			return hard
		}
	}
	stripped := dgStripLeanComments(src)
	tokens := dgTokenizeLeanIdents(stripped)
	tokSet := make(map[string]bool, len(tokens))
	for _, t := range tokens {
		tokSet[t] = true
		// Also split qualified names like Lean.ofReduceBool
		for _, part := range strings.Split(t, ".") {
			tokSet[part] = true
		}
	}
	for _, bad := range dgForbiddenLeanTokens {
		if tokSet[bad] {
			return bad
		}
	}
	return ""
}

func dgStripLeanComments(src string) string {
	var b strings.Builder
	n := len(src)
	i := 0
	for i < n {
		if i+1 < n && src[i] == '-' && src[i+1] == '-' {
			for i < n && src[i] != '\n' {
				i++
			}
			continue
		}
		if i+1 < n && src[i] == '/' && src[i+1] == '-' {
			depth := 1
			i += 2
			for i < n && depth > 0 {
				if i+1 < n && src[i] == '/' && src[i+1] == '-' {
					depth++
					i += 2
				} else if i+1 < n && src[i] == '-' && src[i+1] == '/' {
					depth--
					i += 2
				} else {
					i++
				}
			}
			b.WriteByte(' ')
			continue
		}
		b.WriteByte(src[i])
		i++
	}
	return b.String()
}

func dgTokenizeLeanIdents(src string) []string {
	var out []string
	i := 0
	n := len(src)
	for i < n {
		c := src[i]
		if (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || c == '_' {
			start := i
			i++
			for i < n {
				ch := src[i]
				if (ch >= 'a' && ch <= 'z') || (ch >= 'A' && ch <= 'Z') || (ch >= '0' && ch <= '9') || ch == '_' || ch == '.' || ch == '\'' {
					i++
				} else {
					break
				}
			}
			out = append(out, src[start:i])
			continue
		}
		i++
	}
	return out
}

// ============================================================================
// Gate Checker 1: lean_theorem
// ============================================================================

func dgGateCheckLeanTheorem(
	ctx context.Context,
	frozen FrozenProblem,
	cand CandidateEnvelope,
	artifactHash string,
	leanBin string,
) VerificationReceipt {
	if strings.TrimSpace(leanBin) == "" {
		leanBin = "lean"
	}
	resolvedLean, err := exec.LookPath(leanBin)
	if err != nil {
		return VerificationReceipt{
			Verdict:      DiscoveryVerdictUnknown,
			Promoted:     false,
			RejectReason: "lean_not_available",
			ArtifactHash: artifactHash,
		}
	}

	// Verify that the exact frozen theorem signature is present in the candidate artifact.
	expectedHeader, thmName, err := dgExtractLeanTheoremHeader(frozen.StatementText)
	if err != nil {
		return VerificationReceipt{
			Verdict:      DiscoveryVerdictError,
			Promoted:     false,
			RejectReason: "invalid_frozen_lean_statement:" + err.Error(),
			ArtifactHash: artifactHash,
		}
	}
	if !dgLeanContainsFrozenHeader(cand.ArtifactPayload, expectedHeader) {
		return VerificationReceipt{
			Verdict:      DiscoveryVerdictError,
			Promoted:     false,
			RejectReason: "frozen_theorem_signature_mismatch",
			ArtifactHash: artifactHash,
		}
	}

	tmpDir, err := os.MkdirTemp("", "noether-disc-gate-*")
	if err != nil {
		return VerificationReceipt{
			Verdict:      DiscoveryVerdictError,
			Promoted:     false,
			RejectReason: "tempdir_error:" + err.Error(),
			ArtifactHash: artifactHash,
		}
	}
	defer os.RemoveAll(tmpDir)

	leanFile := filepath.Join(tmpDir, "Candidate.lean")
	if err := os.WriteFile(leanFile, []byte(cand.ArtifactPayload), 0o644); err != nil {
		return VerificationReceipt{
			Verdict:      DiscoveryVerdictError,
			Promoted:     false,
			RejectReason: "write_lean_temp_error:" + err.Error(),
			ArtifactHash: artifactHash,
		}
	}

	toolchainID := dgDetectLeanVersion(ctx, resolvedLean)

	axiomOut, checkErr := RunLeanCheckWithLeanPathContext(ctx, resolvedLean, leanFile, thmName, "")
	if checkErr != nil {
		if errors.Is(ctx.Err(), context.DeadlineExceeded) || strings.Contains(checkErr.Error(), "context deadline exceeded") {
			return VerificationReceipt{
				Verdict:      DiscoveryVerdictTimeout,
				Promoted:     false,
				RejectReason: "lean_timeout",
				ArtifactHash: artifactHash,
				ToolchainID:  toolchainID,
			}
		}
		return VerificationReceipt{
			Verdict:      DiscoveryVerdictUnknown,
			Promoted:     false,
			RejectReason: "lean_check_failed:" + dgTruncateErr(checkErr.Error(), 240),
			ArtifactHash: artifactHash,
			ToolchainID:  toolchainID,
		}
	}

	axiomLine, axErr := VerifyLeanAxiomOutput(axiomOut, thmName)
	if axErr != nil {
		return VerificationReceipt{
			Verdict:      DiscoveryVerdictError,
			Promoted:     false,
			RejectReason: "lean_axiom_audit_failed:" + axErr.Error(),
			ArtifactHash: artifactHash,
			ToolchainID:  toolchainID,
		}
	}

	// Run full 6-point ValidateSoundnessGate against an ephemeral hash-chained trajectory log.
	trajStore, tErr := OpenTrajectoryStore(filepath.Join(tmpDir, "gate_traj.jsonl"))
	if tErr != nil {
		return VerificationReceipt{
			Verdict:      DiscoveryVerdictError,
			Promoted:     false,
			RejectReason: "trajectory_store_error:" + tErr.Error(),
			ArtifactHash: artifactHash,
			ToolchainID:  toolchainID,
		}
	}
	proofBody := dgExtractLeanProofBody(cand.ArtifactPayload)
	if _, err := trajStore.Append(TrajectoryEntry{
		RecordType:      TrajRecordLemmaVerified,
		SearchID:        cand.RunID,
		GoalName:        thmName,
		Statement:       frozen.StatementText,
		StatementHash:   frozen.ProblemHash,
		ProofBody:       proofBody,
		VerifiedByLean:  true,
		EpistemicStatus: "PROVED",
		Axioms:          axiomLine,
		ToolchainID:     toolchainID,
	}); err != nil {
		return VerificationReceipt{
			Verdict:      DiscoveryVerdictError,
			Promoted:     false,
			RejectReason: "trajectory_append_error:" + err.Error(),
			ArtifactHash: artifactHash,
			ToolchainID:  toolchainID,
		}
	}

	outcome := &LeanProofOutcome{
		Name:            thmName,
		LeanPath:        leanFile,
		VerifiedByLean:  true,
		EpistemicStatus: "PROVED",
		Axioms:          axiomLine,
	}
	gateRes := ValidateSoundnessGate(outcome, proofBody, toolchainID, trajStore)
	if !gateRes.Passed {
		return VerificationReceipt{
			Verdict:      DiscoveryVerdictError,
			Promoted:     false,
			RejectReason: "soundness_gate_failed:" + strings.Join(gateRes.FailureReasons, "; "),
			ArtifactHash: artifactHash,
			ToolchainID:  toolchainID,
		}
	}

	return VerificationReceipt{
		Verdict:      DiscoveryVerdictProved,
		Promoted:     true,
		ArtifactHash: artifactHash,
		ToolchainID:  toolchainID,
		Axioms:       dgParseAxiomNames(axiomLine),
		ClaimScope:   "lean4_kernel_core",
	}
}

func dgDetectLeanVersion(ctx context.Context, leanBin string) string {
	out, err := runSubprocessWithTimeout(ctx, 10*time.Second, leanBin, []string{"--version"}, nil, nil)
	if err != nil {
		return "lean-unknown"
	}
	line := strings.TrimSpace(strings.Split(string(out), "\n")[0])
	if line == "" {
		return "lean-unknown"
	}
	return line
}

func dgExtractLeanTheoremHeader(stmt string) (header string, name string, err error) {
	s := strings.TrimSpace(stmt)
	if s == "" {
		return "", "", errors.New("empty statement")
	}
	// Strip trailing `:= ...` if the statement already includes a placeholder body.
	if idx := strings.Index(s, ":="); idx >= 0 {
		s = strings.TrimSpace(s[:idx])
	}
	// If statement does not start with theorem/lemma, wrap as `theorem noether_goal : <stmt>`.
	fields := strings.Fields(s)
	if len(fields) == 0 {
		return "", "", errors.New("empty statement")
	}
	if fields[0] != "theorem" && fields[0] != "lemma" {
		s = "theorem noether_goal : " + s
		fields = strings.Fields(s)
	}
	if len(fields) < 3 {
		return "", "", fmt.Errorf("malformed theorem header %q", s)
	}
	thmName := strings.TrimRight(fields[1], ":")
	if err := ValidateLeanQualifiedIdent(thmName); err != nil {
		return "", "", fmt.Errorf("invalid theorem identifier %q: %w", thmName, err)
	}
	return s, thmName, nil
}

func dgNormalizeLeanWS(s string) string {
	return strings.Join(strings.Fields(s), " ")
}

func dgLeanContainsFrozenHeader(artifact, expectedHeader string) bool {
	stripped := dgStripLeanComments(artifact)
	normArt := dgNormalizeLeanWS(stripped)
	normHdr := dgNormalizeLeanWS(expectedHeader)
	return strings.Contains(normArt, normHdr)
}

func dgExtractLeanProofBody(src string) string {
	idx := strings.Index(src, ":=")
	if idx < 0 {
		return strings.TrimSpace(src)
	}
	return strings.TrimSpace(src[idx+2:])
}

func dgParseAxiomNames(axiomLine string) []string {
	if strings.Contains(axiomLine, "does not depend on any axioms") {
		return []string{}
	}
	l := strings.Index(axiomLine, "[")
	r := strings.LastIndex(axiomLine, "]")
	if l < 0 || r <= l {
		return nil
	}
	parts := strings.Split(axiomLine[l+1:r], ",")
	out := make([]string, 0, len(parts))
	for _, p := range parts {
		t := strings.TrimSpace(p)
		if t != "" {
			out = append(out, t)
		}
	}
	return out
}

func dgTruncateErr(s string, maxLen int) string {
	s = strings.ReplaceAll(s, "\n", " ")
	s = strings.TrimSpace(s)
	if len(s) <= maxLen {
		return s
	}
	return s[:maxLen] + "..."
}

// ============================================================================
// Gate Checker 2: bounded_exhaustive_search & counterexample_hunt (Safe AST)
// ============================================================================

const dgMaxBoundedPoints = 200000

type dgQuantifier struct {
	Kind string // "forall" | "exists"
	Var  string
	Lo   int64
	Hi   int64
}

func dgGateCheckBounded(frozen FrozenProblem, cand CandidateEnvelope, artifactHash string) VerificationReceipt {
	if frozen.Spec.Parameters != nil {
		if hu, ok := frozen.Spec.Parameters["hard_unknown"].(bool); ok && hu {
			return VerificationReceipt{
				Verdict:      DiscoveryVerdictUnknown,
				Promoted:     false,
				RejectReason: "problem_marked_hard_unknown",
				ArtifactHash: artifactHash,
			}
		}
	}

	quants, exprStr, err := dgParseBoundedStatement(frozen.StatementText, frozen.Spec.Parameters)
	if err != nil {
		return VerificationReceipt{
			Verdict:      DiscoveryVerdictUnknown,
			Promoted:     false,
			RejectReason: "bounded_parse_failed:" + err.Error(),
			ArtifactHash: artifactHash,
		}
	}

	// Verify domain cardinality against gate budget.
	totalPoints := int64(1)
	for _, q := range quants {
		if q.Hi < q.Lo {
			return VerificationReceipt{
				Verdict:      DiscoveryVerdictError,
				Promoted:     false,
				RejectReason: fmt.Sprintf("empty_domain:%s[%d..%d]", q.Var, q.Lo, q.Hi),
				ArtifactHash: artifactHash,
			}
		}
		span := q.Hi - q.Lo + 1
		if span > dgMaxBoundedPoints || totalPoints > dgMaxBoundedPoints/span {
			return VerificationReceipt{
				Verdict:      DiscoveryVerdictUnknown,
				Promoted:     false,
				RejectReason: "domain_exceeds_gate_budget",
				ArtifactHash: artifactHash,
			}
		}
		totalPoints *= span
	}

	astNode, err := dgParseBoolExpr(exprStr)
	if err != nil {
		return VerificationReceipt{
			Verdict:      DiscoveryVerdictUnknown,
			Promoted:     false,
			RejectReason: "bounded_expr_parse_failed:" + err.Error(),
			ArtifactHash: artifactHash,
		}
	}

	env := make(map[string]int64, len(quants))
	holds, witness, evalErr := dgEvalQuantifiers(quants, 0, env, astNode)
	if evalErr != nil {
		return VerificationReceipt{
			Verdict:      DiscoveryVerdictError,
			Promoted:     false,
			RejectReason: "bounded_eval_error:" + evalErr.Error(),
			ArtifactHash: artifactHash,
		}
	}

	// Inspect candidate payload for contradictory claims or explicit witness.
	var payloadObj map[string]any
	_ = json.Unmarshal([]byte(cand.ArtifactPayload), &payloadObj)

	if holds {
		if claim, ok := payloadObj["claim"].(string); ok && strings.EqualFold(claim, "refuted") {
			return VerificationReceipt{
				Verdict:      DiscoveryVerdictError,
				Promoted:     false,
				RejectReason: "candidate_claimed_refuted_but_statement_holds",
				ArtifactHash: artifactHash,
			}
		}
		return VerificationReceipt{
			Verdict:      DiscoveryVerdictCertified,
			Promoted:     true,
			ArtifactHash: artifactHash,
			ClaimScope:   fmt.Sprintf("bounded_exhaustive_domain(%d_points)", totalPoints),
		}
	}

	// Statement is refuted over the bounded domain.
	if claim, ok := payloadObj["claim"].(string); ok && strings.EqualFold(claim, "certified") {
		return VerificationReceipt{
			Verdict:      DiscoveryVerdictError,
			Promoted:     false,
			RejectReason: "candidate_claimed_certified_but_counterexample_exists",
			ArtifactHash: artifactHash,
		}
	}
	scope := "bounded_counterexample_verified"
	if len(witness) > 0 {
		scope = "bounded_counterexample_verified:" + dgFormatIntEnv(witness)
	}
	return VerificationReceipt{
		Verdict:      DiscoveryVerdictRefuted,
		Promoted:     true,
		ArtifactHash: artifactHash,
		ClaimScope:   scope,
	}
}

func dgLooksLikeBinding(s string) bool {
	lower := strings.ToLower(s)
	inIdx := strings.Index(lower, " in ")
	if inIdx <= 0 {
		return false
	}
	prefix := strings.TrimSpace(s[:inIdx])
	if prefix == "" || strings.ContainsAny(prefix, "=<>!&|+-*/%^():") {
		return false
	}
	return true
}

func dgParseBoundedStatement(stmt string, params map[string]any) ([]dgQuantifier, string, error) {
	rest := strings.TrimSpace(stmt)
	var quants []dgQuantifier
	lastQKind := ""
	prevSep := byte(0)

	for {
		lower := strings.ToLower(rest)
		var qKind string
		if strings.HasPrefix(lower, "forall ") || strings.HasPrefix(lower, "∀") {
			qKind = "forall"
			if strings.HasPrefix(lower, "forall ") {
				rest = strings.TrimSpace(rest[len("forall"):])
			} else {
				rest = strings.TrimSpace(strings.TrimPrefix(rest, "∀"))
			}
		} else if strings.HasPrefix(lower, "exists ") || strings.HasPrefix(lower, "∃") {
			qKind = "exists"
			if strings.HasPrefix(lower, "exists ") {
				rest = strings.TrimSpace(rest[len("exists"):])
			} else {
				rest = strings.TrimSpace(strings.TrimPrefix(rest, "∃"))
			}
		} else if prevSep == ',' && lastQKind != "" && dgLooksLikeBinding(rest) {
			qKind = lastQKind
		} else {
			break
		}
		lastQKind = qKind

		// Parse "<var1[, var2]> in <lo>..<hi>[,|:] <rest>"
		inIdx := strings.Index(strings.ToLower(rest), " in ")
		if inIdx < 0 {
			return nil, "", errors.New("missing 'in' in quantifier")
		}
		varPart := strings.TrimSpace(rest[:inIdx])
		afterIn := strings.TrimSpace(rest[inIdx+4:])

		// Find delimiter separating range from body or next binding: ',' or ':'
		sepIdx := -1
		if strings.HasPrefix(afterIn, "[") {
			closeBr := strings.Index(afterIn, "]")
			if closeBr < 0 {
				return nil, "", errors.New("unclosed '[' in domain range")
			}
			tail := afterIn[closeBr+1:]
			for i := 0; i < len(tail); i++ {
				if tail[i] == ',' || tail[i] == ':' {
					sepIdx = closeBr + 1 + i
					break
				}
			}
		} else {
			for i := 0; i < len(afterIn); i++ {
				if afterIn[i] == ',' || afterIn[i] == ':' {
					sepIdx = i
					break
				}
			}
		}
		if sepIdx < 0 {
			return nil, "", errors.New("missing ',' or ':' after quantifier range")
		}
		prevSep = afterIn[sepIdx]
		rangePart := strings.TrimSpace(afterIn[:sepIdx])
		rest = strings.TrimSpace(afterIn[sepIdx+1:])

		lo, hi, err := dgParseIntRange(rangePart)
		if err != nil {
			return nil, "", err
		}
		vars := strings.Split(varPart, ",")
		for _, v := range vars {
			vn := strings.TrimSpace(v)
			if vn == "" {
				continue
			}
			quants = append(quants, dgQuantifier{Kind: qKind, Var: vn, Lo: lo, Hi: hi})
		}
	}

	// If no inline quantifiers, check params["domains"] or params["variables"].
	if len(quants) == 0 && params != nil {
		domRaw, hasDom := params["domains"].(map[string]any)
		if !hasDom {
			domRaw, hasDom = params["variables"].(map[string]any)
		}
		if hasDom {
			keys := make([]string, 0, len(domRaw))
			for k := range domRaw {
				keys = append(keys, k)
			}
			sort.Strings(keys)
			qKind := "forall"
			if qk, ok := params["quantifier"].(string); ok && strings.EqualFold(qk, "exists") {
				qKind = "exists"
			}
			for _, k := range keys {
				lo, hi, err := dgParseParamDomain(domRaw[k])
				if err != nil {
					return nil, "", fmt.Errorf("domain %q: %w", k, err)
				}
				quants = append(quants, dgQuantifier{Kind: qKind, Var: k, Lo: lo, Hi: hi})
			}
		}
	}

	if len(quants) == 0 {
		return nil, "", errors.New("no bounded quantifiers or domains specified")
	}
	if rest == "" {
		return nil, "", errors.New("empty quantifier body")
	}
	return quants, rest, nil
}

func dgParseIntRange(s string) (int64, int64, error) {
	s = strings.TrimSpace(s)
	if strings.HasPrefix(s, "[") && strings.HasSuffix(s, "]") {
		inner := strings.TrimSpace(s[1 : len(s)-1])
		if strings.Contains(inner, "..") {
			parts := strings.SplitN(inner, "..", 2)
			lo, err1 := strconv.ParseInt(strings.TrimSpace(parts[0]), 10, 64)
			hi, err2 := strconv.ParseInt(strings.TrimSpace(parts[1]), 10, 64)
			if err1 != nil || err2 != nil {
				return 0, 0, fmt.Errorf("invalid range %q", s)
			}
			return lo, hi, nil
		}
		parts := strings.SplitN(inner, ",", 2)
		if len(parts) != 2 {
			return 0, 0, fmt.Errorf("invalid bracket range %q", s)
		}
		lo, err1 := strconv.ParseInt(strings.TrimSpace(parts[0]), 10, 64)
		hi, err2 := strconv.ParseInt(strings.TrimSpace(parts[1]), 10, 64)
		if err1 != nil || err2 != nil {
			return 0, 0, fmt.Errorf("invalid range %q", s)
		}
		return lo, hi, nil
	}
	if strings.Contains(s, "..") {
		parts := strings.SplitN(s, "..", 2)
		lo, err1 := strconv.ParseInt(strings.TrimSpace(parts[0]), 10, 64)
		hi, err2 := strconv.ParseInt(strings.TrimSpace(parts[1]), 10, 64)
		if err1 != nil || err2 != nil {
			return 0, 0, fmt.Errorf("invalid range %q", s)
		}
		return lo, hi, nil
	}
	return 0, 0, fmt.Errorf("unrecognized range %q", s)
}

func dgParseParamDomain(v any) (int64, int64, error) {
	switch x := v.(type) {
	case []any:
		if len(x) != 2 {
			return 0, 0, errors.New("expected [lo, hi]")
		}
		lo, ok1 := dgToInt64(x[0])
		hi, ok2 := dgToInt64(x[1])
		if !ok1 || !ok2 {
			return 0, 0, errors.New("non-integer bounds")
		}
		return lo, hi, nil
	case map[string]any:
		lo, ok1 := dgToInt64(x["min"])
		hi, ok2 := dgToInt64(x["max"])
		if !ok1 || !ok2 {
			return 0, 0, errors.New("missing min/max integer bounds")
		}
		return lo, hi, nil
	case string:
		return dgParseIntRange(x)
	default:
		return 0, 0, errors.New("unsupported domain representation")
	}
}

func dgToInt64(v any) (int64, bool) {
	switch n := v.(type) {
	case int:
		return int64(n), true
	case int64:
		return n, true
	case float64:
		if float64(int64(n)) == n {
			return int64(n), true
		}
		return 0, false
	case json.Number:
		iv, err := n.Int64()
		return iv, err == nil
	default:
		return 0, false
	}
}

func dgEvalQuantifiers(quants []dgQuantifier, idx int, env map[string]int64, expr dgBoolNode) (bool, map[string]int64, error) {
	if idx == len(quants) {
		ok, err := expr.evalBool(env)
		if err != nil {
			return false, nil, err
		}
		if !ok {
			cp := make(map[string]int64, len(env))
			for k, v := range env {
				cp[k] = v
			}
			return false, cp, nil
		}
		return true, nil, nil
	}
	q := quants[idx]
	if q.Kind == "forall" {
		for val := q.Lo; val <= q.Hi; val++ {
			env[q.Var] = val
			ok, witness, err := dgEvalQuantifiers(quants, idx+1, env, expr)
			if err != nil {
				return false, nil, err
			}
			if !ok {
				return false, witness, nil
			}
		}
		return true, nil, nil
	}
	// exists
	for val := q.Lo; val <= q.Hi; val++ {
		env[q.Var] = val
		ok, _, err := dgEvalQuantifiers(quants, idx+1, env, expr)
		if err != nil {
			return false, nil, err
		}
		if ok {
			cp := make(map[string]int64, len(env))
			for k, v := range env {
				cp[k] = v
			}
			return true, cp, nil
		}
	}
	return false, nil, nil
}

func dgFormatIntEnv(env map[string]int64) string {
	keys := make([]string, 0, len(env))
	for k := range env {
		keys = append(keys, k)
	}
	sort.Strings(keys)
	parts := make([]string, 0, len(keys))
	for _, k := range keys {
		parts = append(parts, fmt.Sprintf("%s=%d", k, env[k]))
	}
	return strings.Join(parts, ",")
}

// Safe recursive-descent boolean & integer arithmetic AST (zero eval/exec).

type dgBoolNode interface {
	evalBool(env map[string]int64) (bool, error)
}

type dgArithNode interface {
	evalInt(env map[string]int64) (int64, error)
}

type dgTok struct {
	kind string // "INT", "IDENT", "OP", "EOF"
	val  string
}

type dgExprParser struct {
	toks []dgTok
	pos  int
}

func dgLexExpr(s string) ([]dgTok, error) {
	var toks []dgTok
	i := 0
	n := len(s)
	for i < n {
		c := s[i]
		if unicode.IsSpace(rune(c)) {
			i++
			continue
		}
		if c >= '0' && c <= '9' {
			start := i
			for i < n && s[i] >= '0' && s[i] <= '9' {
				i++
			}
			toks = append(toks, dgTok{kind: "INT", val: s[start:i]})
			continue
		}
		if (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || c == '_' {
			start := i
			for i < n && ((s[i] >= 'a' && s[i] <= 'z') || (s[i] >= 'A' && s[i] <= 'Z') || (s[i] >= '0' && s[i] <= '9') || s[i] == '_') {
				i++
			}
			word := s[start:i]
			switch strings.ToLower(word) {
			case "and":
				toks = append(toks, dgTok{kind: "OP", val: "&&"})
			case "or":
				toks = append(toks, dgTok{kind: "OP", val: "||"})
			case "not":
				toks = append(toks, dgTok{kind: "OP", val: "!"})
			case "mod":
				toks = append(toks, dgTok{kind: "OP", val: "%"})
			default:
				toks = append(toks, dgTok{kind: "IDENT", val: word})
			}
			continue
		}
		if i+1 < n {
			two := s[i : i+2]
			switch two {
			case "==", "!=", "<=", ">=", "&&", "||", "->", "=>":
				toks = append(toks, dgTok{kind: "OP", val: two})
				i += 2
				continue
			}
		}
		switch c {
		case '=', '<', '>', '+', '-', '*', '/', '%', '^', '(', ')', '!':
			toks = append(toks, dgTok{kind: "OP", val: string(c)})
			i++
		default:
			return nil, fmt.Errorf("unexpected character %q", c)
		}
	}
	toks = append(toks, dgTok{kind: "EOF"})
	return toks, nil
}

func (p *dgExprParser) peek() dgTok {
	if p.pos >= len(p.toks) {
		return dgTok{kind: "EOF"}
	}
	return p.toks[p.pos]
}

func (p *dgExprParser) next() dgTok {
	t := p.peek()
	if p.pos < len(p.toks) {
		p.pos++
	}
	return t
}

func dgParseBoolExpr(s string) (dgBoolNode, error) {
	toks, err := dgLexExpr(s)
	if err != nil {
		return nil, err
	}
	p := &dgExprParser{toks: toks}
	node, err := p.parseImplies()
	if err != nil {
		return nil, err
	}
	if p.peek().kind != "EOF" {
		return nil, fmt.Errorf("unexpected trailing token %q", p.peek().val)
	}
	return node, nil
}

type dgBoolBin struct {
	op    string
	left  dgBoolNode
	right dgBoolNode
}

func (n dgBoolBin) evalBool(env map[string]int64) (bool, error) {
	l, err := n.left.evalBool(env)
	if err != nil {
		return false, err
	}
	switch n.op {
	case "&&":
		if !l {
			return false, nil
		}
		return n.right.evalBool(env)
	case "||":
		if l {
			return true, nil
		}
		return n.right.evalBool(env)
	case "->", "=>":
		if !l {
			return true, nil
		}
		return n.right.evalBool(env)
	default:
		return false, fmt.Errorf("unknown bool op %q", n.op)
	}
}

type dgBoolNot struct {
	inner dgBoolNode
}

func (n dgBoolNot) evalBool(env map[string]int64) (bool, error) {
	v, err := n.inner.evalBool(env)
	return !v, err
}

type dgCmpNode struct {
	op    string
	left  dgArithNode
	right dgArithNode
}

func (n dgCmpNode) evalBool(env map[string]int64) (bool, error) {
	l, err := n.left.evalInt(env)
	if err != nil {
		return false, err
	}
	r, err := n.right.evalInt(env)
	if err != nil {
		return false, err
	}
	switch n.op {
	case "=", "==":
		return l == r, nil
	case "!=":
		return l != r, nil
	case "<":
		return l < r, nil
	case "<=":
		return l <= r, nil
	case ">":
		return l > r, nil
	case ">=":
		return l >= r, nil
	default:
		return false, fmt.Errorf("unknown comparison op %q", n.op)
	}
}

type dgIntLit struct{ v int64 }

func (n dgIntLit) evalInt(map[string]int64) (int64, error) { return n.v, nil }

type dgIntVar struct{ name string }

func (n dgIntVar) evalInt(env map[string]int64) (int64, error) {
	v, ok := env[n.name]
	if !ok {
		return 0, fmt.Errorf("unbound variable %q", n.name)
	}
	return v, nil
}

type dgIntNeg struct{ inner dgArithNode }

func (n dgIntNeg) evalInt(env map[string]int64) (int64, error) {
	v, err := n.inner.evalInt(env)
	return -v, err
}

type dgIntBin struct {
	op    string
	left  dgArithNode
	right dgArithNode
}

func (n dgIntBin) evalInt(env map[string]int64) (int64, error) {
	l, err := n.left.evalInt(env)
	if err != nil {
		return 0, err
	}
	r, err := n.right.evalInt(env)
	if err != nil {
		return 0, err
	}
	switch n.op {
	case "+":
		return l + r, nil
	case "-":
		return l - r, nil
	case "*":
		return l * r, nil
	case "/":
		if r == 0 {
			return 0, errors.New("division by zero")
		}
		return l / r, nil
	case "%":
		if r == 0 {
			return 0, errors.New("modulo by zero")
		}
		res := l % r
		if res < 0 && r > 0 {
			res += r
		}
		return res, nil
	case "^":
		if r < 0 || r > 30 {
			return 0, fmt.Errorf("exponent %d out of safe range [0..30]", r)
		}
		acc := int64(1)
		for i := int64(0); i < r; i++ {
			acc *= l
		}
		return acc, nil
	default:
		return 0, fmt.Errorf("unknown arith op %q", n.op)
	}
}

func (p *dgExprParser) parseImplies() (dgBoolNode, error) {
	left, err := p.parseOr()
	if err != nil {
		return nil, err
	}
	if p.peek().kind == "OP" && (p.peek().val == "->" || p.peek().val == "=>") {
		op := p.next().val
		right, err := p.parseImplies()
		if err != nil {
			return nil, err
		}
		return dgBoolBin{op: op, left: left, right: right}, nil
	}
	return left, nil
}

func (p *dgExprParser) parseOr() (dgBoolNode, error) {
	left, err := p.parseAnd()
	if err != nil {
		return nil, err
	}
	for p.peek().kind == "OP" && p.peek().val == "||" {
		op := p.next().val
		right, err := p.parseAnd()
		if err != nil {
			return nil, err
		}
		left = dgBoolBin{op: op, left: left, right: right}
	}
	return left, nil
}

func (p *dgExprParser) parseAnd() (dgBoolNode, error) {
	left, err := p.parseNot()
	if err != nil {
		return nil, err
	}
	for p.peek().kind == "OP" && p.peek().val == "&&" {
		op := p.next().val
		right, err := p.parseNot()
		if err != nil {
			return nil, err
		}
		left = dgBoolBin{op: op, left: left, right: right}
	}
	return left, nil
}

func (p *dgExprParser) parseNot() (dgBoolNode, error) {
	if p.peek().kind == "OP" && p.peek().val == "!" {
		p.next()
		inner, err := p.parseNot()
		if err != nil {
			return nil, err
		}
		return dgBoolNot{inner: inner}, nil
	}
	// Handle parenthesized boolean subexpression vs parenthesized arithmetic expression.
	if p.peek().kind == "OP" && p.peek().val == "(" {
		saved := p.pos
		p.next()
		if bn, err := p.parseImplies(); err == nil && p.peek().kind == "OP" && p.peek().val == ")" {
			p.next()
			return bn, nil
		}
		p.pos = saved
	}
	return p.parseComparison()
}

func (p *dgExprParser) parseComparison() (dgBoolNode, error) {
	left, err := p.parseAddSub()
	if err != nil {
		return nil, err
	}
	t := p.peek()
	if t.kind != "OP" {
		return nil, fmt.Errorf("expected comparison operator, got %q", t.val)
	}
	switch t.val {
	case "=", "==", "!=", "<", "<=", ">", ">=":
		p.next()
		right, err := p.parseAddSub()
		if err != nil {
			return nil, err
		}
		return dgCmpNode{op: t.val, left: left, right: right}, nil
	default:
		return nil, fmt.Errorf("expected comparison operator, got %q", t.val)
	}
}

func (p *dgExprParser) parseAddSub() (dgArithNode, error) {
	left, err := p.parseMulDiv()
	if err != nil {
		return nil, err
	}
	for p.peek().kind == "OP" && (p.peek().val == "+" || p.peek().val == "-") {
		op := p.next().val
		right, err := p.parseMulDiv()
		if err != nil {
			return nil, err
		}
		left = dgIntBin{op: op, left: left, right: right}
	}
	return left, nil
}

func (p *dgExprParser) parseMulDiv() (dgArithNode, error) {
	left, err := p.parsePow()
	if err != nil {
		return nil, err
	}
	for p.peek().kind == "OP" && (p.peek().val == "*" || p.peek().val == "/" || p.peek().val == "%") {
		op := p.next().val
		right, err := p.parsePow()
		if err != nil {
			return nil, err
		}
		left = dgIntBin{op: op, left: left, right: right}
	}
	return left, nil
}

func (p *dgExprParser) parsePow() (dgArithNode, error) {
	base, err := p.parseUnary()
	if err != nil {
		return nil, err
	}
	if p.peek().kind == "OP" && p.peek().val == "^" {
		p.next()
		exp, err := p.parsePow()
		if err != nil {
			return nil, err
		}
		return dgIntBin{op: "^", left: base, right: exp}, nil
	}
	return base, nil
}

func (p *dgExprParser) parseUnary() (dgArithNode, error) {
	if p.peek().kind == "OP" && p.peek().val == "-" {
		p.next()
		inner, err := p.parseUnary()
		if err != nil {
			return nil, err
		}
		return dgIntNeg{inner: inner}, nil
	}
	if p.peek().kind == "OP" && p.peek().val == "+" {
		p.next()
		return p.parseUnary()
	}
	return p.parsePrimary()
}

func (p *dgExprParser) parsePrimary() (dgArithNode, error) {
	t := p.peek()
	switch t.kind {
	case "INT":
		p.next()
		v, err := strconv.ParseInt(t.val, 10, 64)
		if err != nil {
			return nil, err
		}
		return dgIntLit{v: v}, nil
	case "IDENT":
		p.next()
		return dgIntVar{name: t.val}, nil
	case "OP":
		if t.val == "(" {
			p.next()
			inner, err := p.parseAddSub()
			if err != nil {
				return nil, err
			}
			if p.peek().kind != "OP" || p.peek().val != ")" {
				return nil, errors.New("missing closing ')'")
			}
			p.next()
			return inner, nil
		}
	}
	return nil, fmt.Errorf("unexpected token %q", t.val)
}

// ============================================================================
// Gate Checker 3: identity_polynomial (Exact big.Int Multivariate Normalizer)
// ============================================================================

// dgPoly maps canonical sorted monomial keys ("x^2*y^1", or "" for constant)
// to exact non-zero *big.Int coefficients.
type dgPoly map[string]*big.Int

func dgPolyZero() dgPoly { return make(dgPoly) }

func dgPolyConst(v *big.Int) dgPoly {
	p := dgPolyZero()
	if v.Sign() != 0 {
		p[""] = new(big.Int).Set(v)
	}
	return p
}

func dgPolyVar(name string) dgPoly {
	p := dgPolyZero()
	p[name+"^1"] = big.NewInt(1)
	return p
}

func dgPolyAdd(a, b dgPoly) dgPoly {
	out := dgPolyZero()
	for k, v := range a {
		out[k] = new(big.Int).Set(v)
	}
	for k, v := range b {
		if cur, ok := out[k]; ok {
			cur.Add(cur, v)
			if cur.Sign() == 0 {
				delete(out, k)
			}
		} else {
			out[k] = new(big.Int).Set(v)
		}
	}
	return out
}

func dgPolySub(a, b dgPoly) dgPoly {
	out := dgPolyZero()
	for k, v := range a {
		out[k] = new(big.Int).Set(v)
	}
	for k, v := range b {
		if cur, ok := out[k]; ok {
			cur.Sub(cur, v)
			if cur.Sign() == 0 {
				delete(out, k)
			}
		} else {
			out[k] = new(big.Int).Neg(v)
		}
	}
	return out
}

func dgPolyNeg(a dgPoly) dgPoly {
	out := dgPolyZero()
	for k, v := range a {
		out[k] = new(big.Int).Neg(v)
	}
	return out
}

func dgPolyMul(a, b dgPoly) dgPoly {
	out := dgPolyZero()
	for ka, va := range a {
		ma := dgParseMonomialKey(ka)
		for kb, vb := range b {
			mb := dgParseMonomialKey(kb)
			key := dgCombineMonomials(ma, mb)
			prod := new(big.Int).Mul(va, vb)
			if cur, ok := out[key]; ok {
				cur.Add(cur, prod)
				if cur.Sign() == 0 {
					delete(out, key)
				}
			} else if prod.Sign() != 0 {
				out[key] = prod
			}
		}
	}
	return out
}

func dgPolyPow(base dgPoly, exp int) dgPoly {
	res := dgPolyConst(big.NewInt(1))
	cur := base
	e := exp
	for e > 0 {
		if e&1 == 1 {
			res = dgPolyMul(res, cur)
		}
		e >>= 1
		if e > 0 {
			cur = dgPolyMul(cur, cur)
		}
	}
	return res
}

func dgParseMonomialKey(key string) map[string]int {
	m := make(map[string]int)
	if key == "" {
		return m
	}
	for _, part := range strings.Split(key, "*") {
		kv := strings.SplitN(part, "^", 2)
		if len(kv) == 2 {
			e, _ := strconv.Atoi(kv[1])
			if e > 0 {
				m[kv[0]] += e
			}
		}
	}
	return m
}

func dgCombineMonomials(a, b map[string]int) string {
	merged := make(map[string]int, len(a)+len(b))
	for k, v := range a {
		merged[k] += v
	}
	for k, v := range b {
		merged[k] += v
	}
	if len(merged) == 0 {
		return ""
	}
	keys := make([]string, 0, len(merged))
	for k := range merged {
		keys = append(keys, k)
	}
	sort.Strings(keys)
	parts := make([]string, 0, len(keys))
	for _, k := range keys {
		parts = append(parts, fmt.Sprintf("%s^%d", k, merged[k]))
	}
	return strings.Join(parts, "*")
}

func dgPolyEval(p dgPoly, env map[string]int64) *big.Int {
	total := big.NewInt(0)
	for k, coeff := range p {
		term := new(big.Int).Set(coeff)
		if k != "" {
			for v, exp := range dgParseMonomialKey(k) {
				val := big.NewInt(env[v])
				pow := new(big.Int).Exp(val, big.NewInt(int64(exp)), nil)
				term.Mul(term, pow)
			}
		}
		total.Add(total, term)
	}
	return total
}

func dgPolyVars(p dgPoly) []string {
	set := make(map[string]bool)
	for k := range p {
		for v := range dgParseMonomialKey(k) {
			set[v] = true
		}
	}
	out := make([]string, 0, len(set))
	for v := range set {
		out = append(out, v)
	}
	sort.Strings(out)
	return out
}

type dgPolyParser struct {
	toks []dgTok
	pos  int
}

func dgLexPoly(s string) ([]dgTok, error) {
	raw, err := dgLexExpr(s)
	if err != nil {
		return nil, err
	}
	// Insert implicit multiplication tokens where appropriate:
	// e.g. 2x -> 2 * x, 2(x+y) -> 2 * (x+y), (x+y)(x-y) -> (x+y) * (x-y), xy? (kept as ident unless single-letter split?)
	// Note: keep multi-char identifiers like x1 intact, handle INT followed by IDENT or '(', ')' followed by IDENT or '('.
	out := make([]dgTok, 0, len(raw))
	for i := 0; i < len(raw); i++ {
		tok := raw[i]
		if len(out) > 0 && tok.kind != "EOF" {
			prev := out[len(out)-1]
			prevValEnd := prev.kind == "INT" || prev.kind == "IDENT" || (prev.kind == "OP" && prev.val == ")")
			currValStart := tok.kind == "IDENT" || (tok.kind == "OP" && tok.val == "(")
			if prevValEnd && currValStart {
				out = append(out, dgTok{kind: "OP", val: "*"})
			}
		}
		out = append(out, tok)
	}
	return out, nil
}

func dgParsePolynomial(s string) (dgPoly, error) {
	toks, err := dgLexPoly(s)
	if err != nil {
		return nil, err
	}
	p := &dgPolyParser{toks: toks}
	poly, err := p.parseAddSub()
	if err != nil {
		return nil, err
	}
	if p.peek().kind != "EOF" {
		return nil, fmt.Errorf("unexpected trailing token %q in polynomial", p.peek().val)
	}
	return poly, nil
}

func (p *dgPolyParser) peek() dgTok {
	if p.pos >= len(p.toks) {
		return dgTok{kind: "EOF"}
	}
	return p.toks[p.pos]
}

func (p *dgPolyParser) next() dgTok {
	t := p.peek()
	if p.pos < len(p.toks) {
		p.pos++
	}
	return t
}

func (p *dgPolyParser) parseAddSub() (dgPoly, error) {
	left, err := p.parseMul()
	if err != nil {
		return nil, err
	}
	for p.peek().kind == "OP" && (p.peek().val == "+" || p.peek().val == "-") {
		op := p.next().val
		right, err := p.parseMul()
		if err != nil {
			return nil, err
		}
		if op == "+" {
			left = dgPolyAdd(left, right)
		} else {
			left = dgPolySub(left, right)
		}
	}
	return left, nil
}

func (p *dgPolyParser) parseMul() (dgPoly, error) {
	left, err := p.parsePow()
	if err != nil {
		return nil, err
	}
	for p.peek().kind == "OP" && p.peek().val == "*" {
		p.next()
		right, err := p.parsePow()
		if err != nil {
			return nil, err
		}
		left = dgPolyMul(left, right)
	}
	return left, nil
}

func (p *dgPolyParser) parsePow() (dgPoly, error) {
	base, err := p.parseUnary()
	if err != nil {
		return nil, err
	}
	if p.peek().kind == "OP" && p.peek().val == "^" {
		p.next()
		expTok := p.next()
		if expTok.kind != "INT" {
			return nil, fmt.Errorf("polynomial exponent must be non-negative integer, got %q", expTok.val)
		}
		exp, err := strconv.Atoi(expTok.val)
		if err != nil || exp < 0 || exp > 12 {
			return nil, fmt.Errorf("polynomial exponent %q out of safe range [0..12]", expTok.val)
		}
		return dgPolyPow(base, exp), nil
	}
	return base, nil
}

func (p *dgPolyParser) parseUnary() (dgPoly, error) {
	if p.peek().kind == "OP" && p.peek().val == "-" {
		p.next()
		inner, err := p.parseUnary()
		if err != nil {
			return nil, err
		}
		return dgPolyNeg(inner), nil
	}
	if p.peek().kind == "OP" && p.peek().val == "+" {
		p.next()
		return p.parseUnary()
	}
	return p.parsePrimary()
}

func (p *dgPolyParser) parsePrimary() (dgPoly, error) {
	t := p.peek()
	switch t.kind {
	case "INT":
		p.next()
		bi, ok := new(big.Int).SetString(t.val, 10)
		if !ok {
			return nil, fmt.Errorf("invalid integer %q", t.val)
		}
		return dgPolyConst(bi), nil
	case "IDENT":
		p.next()
		return dgPolyVar(t.val), nil
	case "OP":
		if t.val == "(" {
			p.next()
			inner, err := p.parseAddSub()
			if err != nil {
				return nil, err
			}
			if p.peek().kind != "OP" || p.peek().val != ")" {
				return nil, errors.New("missing closing ')' in polynomial")
			}
			p.next()
			return inner, nil
		}
	}
	return nil, fmt.Errorf("unexpected token %q in polynomial", t.val)
}

func dgGateCheckPolynomial(frozen FrozenProblem, cand CandidateEnvelope, artifactHash string) VerificationReceipt {
	stmt := strings.TrimSpace(frozen.StatementText)
	var lhsStr, rhsStr string
	if idx := strings.Index(stmt, "=="); idx >= 0 {
		lhsStr = strings.TrimSpace(stmt[:idx])
		rhsStr = strings.TrimSpace(stmt[idx+2:])
	} else if idx := strings.Index(stmt, "="); idx >= 0 {
		lhsStr = strings.TrimSpace(stmt[:idx])
		rhsStr = strings.TrimSpace(stmt[idx+1:])
	} else {
		return VerificationReceipt{
			Verdict:      DiscoveryVerdictError,
			Promoted:     false,
			RejectReason: "polynomial_statement_missing_equals",
			ArtifactHash: artifactHash,
		}
	}

	lhs, err := dgParsePolynomial(lhsStr)
	if err != nil {
		return VerificationReceipt{
			Verdict:      DiscoveryVerdictError,
			Promoted:     false,
			RejectReason: "polynomial_lhs_parse_failed:" + err.Error(),
			ArtifactHash: artifactHash,
		}
	}
	rhs, err := dgParsePolynomial(rhsStr)
	if err != nil {
		return VerificationReceipt{
			Verdict:      DiscoveryVerdictError,
			Promoted:     false,
			RejectReason: "polynomial_rhs_parse_failed:" + err.Error(),
			ArtifactHash: artifactHash,
		}
	}

	diff := dgPolySub(lhs, rhs)
	var payloadObj map[string]any
	_ = json.Unmarshal([]byte(cand.ArtifactPayload), &payloadObj)

	if len(diff) == 0 {
		if claim, ok := payloadObj["claim"].(string); ok && strings.EqualFold(claim, "refuted") {
			return VerificationReceipt{
				Verdict:      DiscoveryVerdictError,
				Promoted:     false,
				RejectReason: "candidate_claimed_refuted_but_identity_holds",
				ArtifactHash: artifactHash,
			}
		}
		return VerificationReceipt{
			Verdict:      DiscoveryVerdictCertified,
			Promoted:     true,
			ArtifactHash: artifactHash,
			ClaimScope:   "exact_multivariate_polynomial_ring_Z",
		}
	}

	// Non-zero difference polynomial: identity is FALSE.
	if claim, ok := payloadObj["claim"].(string); ok && strings.EqualFold(claim, "certified") {
		return VerificationReceipt{
			Verdict:      DiscoveryVerdictError,
			Promoted:     false,
			RejectReason: "candidate_claimed_certified_but_identity_false",
			ArtifactHash: artifactHash,
		}
	}

	// Check candidate-supplied counterexample witness first, else search small integer grid.
	if w := dgExtractCounterexampleMap(payloadObj); len(w) > 0 {
		if dgPolyEval(diff, w).Sign() != 0 {
			return VerificationReceipt{
				Verdict:      DiscoveryVerdictRefuted,
				Promoted:     true,
				ArtifactHash: artifactHash,
				ClaimScope:   "polynomial_counterexample_verified:" + dgFormatIntEnv(w),
			}
		}
		return VerificationReceipt{
			Verdict:      DiscoveryVerdictError,
			Promoted:     false,
			RejectReason: "candidate_counterexample_does_not_falsify_identity",
			ArtifactHash: artifactHash,
		}
	}

	vars := dgPolyVars(diff)
	if w, ok := dgFindPolyCounterexample(diff, vars); ok {
		return VerificationReceipt{
			Verdict:      DiscoveryVerdictRefuted,
			Promoted:     true,
			ArtifactHash: artifactHash,
			ClaimScope:   "polynomial_counterexample_verified:" + dgFormatIntEnv(w),
		}
	}

	return VerificationReceipt{
		Verdict:      DiscoveryVerdictUnknown,
		Promoted:     false,
		RejectReason: "polynomial_nonzero_no_counterexample_found",
		ArtifactHash: artifactHash,
	}
}

func dgExtractCounterexampleMap(obj map[string]any) map[string]int64 {
	if obj == nil {
		return nil
	}
	for _, key := range []string{"counterexample", "witness", "assignment"} {
		if m, ok := obj[key].(map[string]any); ok {
			out := make(map[string]int64, len(m))
			valid := true
			for k, v := range m {
				iv, ok := dgToInt64(v)
				if !ok {
					valid = false
					break
				}
				out[k] = iv
			}
			if valid && len(out) > 0 {
				return out
			}
		}
	}
	return nil
}

func dgFindPolyCounterexample(diff dgPoly, vars []string) (map[string]int64, bool) {
	env := make(map[string]int64, len(vars))
	if len(vars) == 0 {
		return env, dgPolyEval(diff, env).Sign() != 0
	}
	candidates := []int64{1, 2, -1, 0, 3, -2}
	var search func(idx int) bool
	search = func(idx int) bool {
		if idx == len(vars) {
			return dgPolyEval(diff, env).Sign() != 0
		}
		for _, val := range candidates {
			env[vars[idx]] = val
			if search(idx + 1) {
				return true
			}
		}
		return false
	}
	if search(0) {
		return env, true
	}
	return nil, false
}

// ============================================================================
// Gate Checker 4: sat_cnf (Independent Assignment & Pure-Go DRAT RUP Checker)
// ============================================================================

type dgCNF struct {
	NumVars int
	Clauses [][]int
	Hash    string
}

func dgParseCNF(frozen FrozenProblem) (dgCNF, error) {
	if frozen.Spec.Parameters != nil {
		if dimacs, ok := frozen.Spec.Parameters["dimacs"].(string); ok && strings.TrimSpace(dimacs) != "" {
			return dgParseDIMACS(dimacs)
		}
		if clausesRaw, ok := frozen.Spec.Parameters["clauses"]; ok {
			return dgParseClausesParam(clausesRaw)
		}
		if cnfRaw, ok := frozen.Spec.Parameters["cnf"]; ok {
			if cnfStr, ok := cnfRaw.(string); ok && strings.TrimSpace(cnfStr) != "" {
				return dgParseDIMACS(cnfStr)
			}
			return dgParseClausesParam(cnfRaw)
		}
	}
	if strings.Contains(frozen.StatementText, "p cnf") || strings.Contains(frozen.StatementText, " 0") {
		return dgParseDIMACS(frozen.StatementText)
	}
	return dgCNF{}, errors.New("no DIMACS or clauses found in sat_cnf problem")
}

func dgParseDIMACS(text string) (dgCNF, error) {
	var clauses [][]int
	var cur []int
	maxVar := 0
	for _, rawLine := range strings.Split(text, "\n") {
		line := strings.TrimSpace(rawLine)
		if line == "" || strings.HasPrefix(line, "c") || strings.HasPrefix(line, "%") {
			continue
		}
		if strings.HasPrefix(line, "p ") {
			fields := strings.Fields(line)
			if len(fields) >= 3 {
				if nv, err := strconv.Atoi(fields[2]); err == nil && nv > maxVar {
					maxVar = nv
				}
			}
			continue
		}
		for _, tok := range strings.Fields(line) {
			lit, err := strconv.Atoi(tok)
			if err != nil {
				return dgCNF{}, fmt.Errorf("invalid DIMACS literal %q", tok)
			}
			if lit == 0 {
				clauses = append(clauses, cur)
				cur = nil
			} else {
				absLit := lit
				if absLit < 0 {
					absLit = -absLit
				}
				if absLit > maxVar {
					maxVar = absLit
				}
				cur = append(cur, lit)
			}
		}
	}
	if len(cur) > 0 {
		clauses = append(clauses, cur)
	}
	if len(clauses) == 0 {
		return dgCNF{}, errors.New("empty CNF")
	}
	return dgFinalizeCNF(maxVar, clauses), nil
}

func dgParseClausesParam(raw any) (dgCNF, error) {
	var clauses [][]int
	maxVar := 0
	switch x := raw.(type) {
	case [][]int:
		for _, cl := range x {
			cp := make([]int, len(cl))
			for i, lit := range cl {
				cp[i] = lit
				a := lit
				if a < 0 {
					a = -a
				}
				if a > maxVar {
					maxVar = a
				}
			}
			clauses = append(clauses, cp)
		}
	case []any:
		for _, row := range x {
			rSlice, ok := row.([]any)
			if !ok {
				return dgCNF{}, errors.New("clauses entry must be array of ints")
			}
			cl := make([]int, 0, len(rSlice))
			for _, item := range rSlice {
				iv, ok := dgToInt64(item)
				if !ok {
					return dgCNF{}, errors.New("clause literal must be integer")
				}
				lit := int(iv)
				if lit == 0 {
					continue
				}
				a := lit
				if a < 0 {
					a = -a
				}
				if a > maxVar {
					maxVar = a
				}
				cl = append(cl, lit)
			}
			clauses = append(clauses, cl)
		}
	default:
		return dgCNF{}, errors.New("unsupported clauses parameter type")
	}
	if len(clauses) == 0 {
		return dgCNF{}, errors.New("empty clauses parameter")
	}
	return dgFinalizeCNF(maxVar, clauses), nil
}

func dgFinalizeCNF(maxVar int, clauses [][]int) dgCNF {
	var b strings.Builder
	fmt.Fprintf(&b, "p cnf %d %d\n", maxVar, len(clauses))
	for _, cl := range clauses {
		for _, lit := range cl {
			fmt.Fprintf(&b, "%d ", lit)
		}
		b.WriteString("0\n")
	}
	return dgCNF{
		NumVars: maxVar,
		Clauses: clauses,
		Hash:    DiscoverySHA256Prefixed([]byte(b.String())),
	}
}

func dgGateCheckSATCNF(frozen FrozenProblem, cand CandidateEnvelope, artifactHash string) VerificationReceipt {
	cnf, err := dgParseCNF(frozen)
	if err != nil {
		return VerificationReceipt{
			Verdict:      DiscoveryVerdictError,
			Promoted:     false,
			RejectReason: "cnf_parse_failed:" + err.Error(),
			ArtifactHash: artifactHash,
		}
	}

	trimmed := strings.TrimSpace(cand.ArtifactPayload)
	var payloadObj map[string]any
	if strings.HasPrefix(trimmed, "{") {
		if err := json.Unmarshal([]byte(trimmed), &payloadObj); err != nil {
			return VerificationReceipt{
				Verdict:      DiscoveryVerdictError,
				Promoted:     false,
				RejectReason: "sat_payload_invalid_json:" + err.Error(),
				ArtifactHash: artifactHash,
			}
		}
	}

	// Branch A: Candidate provides a satisfying assignment.
	if payloadObj != nil {
		if assignRaw, hasAssign := payloadObj["assignment"]; hasAssign {
			assign, err := dgParseSATAssignment(assignRaw)
			if err != nil {
				return VerificationReceipt{
					Verdict:      DiscoveryVerdictError,
					Promoted:     false,
					RejectReason: "sat_assignment_parse_failed:" + err.Error(),
					ArtifactHash: artifactHash,
				}
			}
			if ok, failedIdx := dgVerifySATAssignment(cnf, assign); !ok {
				return VerificationReceipt{
					Verdict:      DiscoveryVerdictError,
					Promoted:     false,
					RejectReason: fmt.Sprintf("sat_assignment_falsifies_clause:%d", failedIdx),
					ArtifactHash: artifactHash,
				}
			}
			return VerificationReceipt{
				Verdict:      DiscoveryVerdictCertified,
				Promoted:     true,
				ArtifactHash: artifactHash,
				ClaimScope:   "sat_assignment_cnf:" + cnf.Hash,
			}
		}
	}

	// Branch B: Candidate provides a DRAT proof of UNSAT.
	dratText := trimmed
	if payloadObj != nil {
		if p, ok := payloadObj["drat"].(string); ok {
			dratText = p
		} else if p, ok := payloadObj["proof"].(string); ok {
			dratText = p
		} else {
			return VerificationReceipt{
				Verdict:      DiscoveryVerdictError,
				Promoted:     false,
				RejectReason: "sat_payload_missing_assignment_or_drat",
				ArtifactHash: artifactHash,
			}
		}
	}

	if err := dgVerifyDRATRUP(cnf, dratText); err != nil {
		return VerificationReceipt{
			Verdict:      DiscoveryVerdictError,
			Promoted:     false,
			RejectReason: "drat_rup_check_failed:" + err.Error(),
			ArtifactHash: artifactHash,
		}
	}

	return VerificationReceipt{
		Verdict:      DiscoveryVerdictCertified,
		Promoted:     true,
		ArtifactHash: artifactHash,
		ClaimScope:   "unsat_drat_rup_cnf:" + cnf.Hash,
	}
}

func dgParseSATAssignment(raw any) (map[int]bool, error) {
	assign := make(map[int]bool)
	switch x := raw.(type) {
	case map[string]any:
		for k, v := range x {
			vr, err := strconv.Atoi(strings.TrimPrefix(strings.TrimSpace(k), "x"))
			if err != nil || vr <= 0 {
				return nil, fmt.Errorf("invalid variable key %q", k)
			}
			b, ok := v.(bool)
			if !ok {
				if iv, ok2 := dgToInt64(v); ok2 {
					b = iv != 0
				} else {
					return nil, fmt.Errorf("invalid boolean value for var %d", vr)
				}
			}
			assign[vr] = b
		}
	case []any:
		for _, item := range x {
			iv, ok := dgToInt64(item)
			if !ok || iv == 0 {
				return nil, errors.New("invalid literal in assignment list")
			}
			lit := int(iv)
			if lit > 0 {
				assign[lit] = true
			} else {
				assign[-lit] = false
			}
		}
	default:
		return nil, errors.New("unsupported assignment format")
	}
	return assign, nil
}

func dgVerifySATAssignment(cnf dgCNF, assign map[int]bool) (bool, int) {
	for i, cl := range cnf.Clauses {
		sat := false
		for _, lit := range cl {
			v := lit
			want := true
			if lit < 0 {
				v = -lit
				want = false
			}
			if val, ok := assign[v]; ok && val == want {
				sat = true
				break
			}
		}
		if !sat {
			return false, i
		}
	}
	return true, -1
}

// dgVerifyDRATRUP is an independent, pure-Go RUP (Reverse Unit Propagation)
// proof checker for DRAT UNSAT proofs.
func dgVerifyDRATRUP(cnf dgCNF, dratText string) error {
	active := make([][]int, 0, len(cnf.Clauses)+16)
	for _, cl := range cnf.Clauses {
		cp := make([]int, len(cl))
		copy(cp, cl)
		active = append(active, cp)
	}

	derivedEmpty := false
	step := 0
	for _, rawLine := range strings.Split(dratText, "\n") {
		line := strings.TrimSpace(rawLine)
		if line == "" || strings.HasPrefix(line, "c") {
			continue
		}
		step++
		fields := strings.Fields(line)
		isDel := false
		if fields[0] == "d" {
			isDel = true
			fields = fields[1:]
		}
		if len(fields) == 0 {
			return fmt.Errorf("step %d: empty DRAT line", step)
		}
		var lits []int
		ended := false
		for _, tok := range fields {
			v, err := strconv.Atoi(tok)
			if err != nil {
				return fmt.Errorf("step %d: invalid DRAT token %q", step, tok)
			}
			if v == 0 {
				ended = true
				break
			}
			lits = append(lits, v)
		}
		if !ended {
			return fmt.Errorf("step %d: DRAT clause missing terminating 0", step)
		}

		if isDel {
			active = dgRemoveClause(active, lits)
			continue
		}

		if !dgCheckClauseRUP(active, lits) {
			return fmt.Errorf("step %d: clause %v failed RUP check", step, lits)
		}
		active = append(active, lits)
		if len(lits) == 0 {
			derivedEmpty = true
			break
		}
	}

	if !derivedEmpty {
		return errors.New("drat_missing_empty_clause")
	}
	return nil
}

func dgCheckClauseRUP(active [][]int, clause []int) bool {
	// Assign negation of every literal in clause.
	// val[v] = +1 if v is true, -1 if v is false, 0 if unassigned.
	val := make(map[int]int)
	setLit := func(lit int) (conflict bool) {
		v := lit
		want := 1
		if lit < 0 {
			v = -lit
			want = -1
		}
		if cur, ok := val[v]; ok {
			return cur != want
		}
		val[v] = want
		return false
	}

	for _, lit := range clause {
		if setLit(-lit) {
			// Clause is a tautology (contains both x and -x); trivially RUP.
			return true
		}
	}

	// Unit propagation fixed-point loop.
	for {
		propagated := false
		for _, cl := range active {
			sat := false
			unassignedCount := 0
			lastUnassigned := 0
			for _, lit := range cl {
				v := lit
				want := 1
				if lit < 0 {
					v = -lit
					want = -1
				}
				cur := val[v]
				if cur == want {
					sat = true
					break
				}
				if cur == 0 {
					unassignedCount++
					lastUnassigned = lit
				}
			}
			if sat {
				continue
			}
			if unassignedCount == 0 {
				// Conflict derived!
				return true
			}
			if unassignedCount == 1 {
				if setLit(lastUnassigned) {
					return true
				}
				propagated = true
			}
		}
		if !propagated {
			return false
		}
	}
}

func dgRemoveClause(active [][]int, target []int) [][]int {
	key := dgClauseKey(target)
	for i, cl := range active {
		if dgClauseKey(cl) == key {
			return append(active[:i], active[i+1:]...)
		}
	}
	return active
}

func dgClauseKey(cl []int) string {
	cp := make([]int, len(cl))
	copy(cp, cl)
	sort.Ints(cp)
	var b strings.Builder
	for i, v := range cp {
		if i > 0 {
			b.WriteByte(',')
		}
		b.WriteString(strconv.Itoa(v))
	}
	return b.String()
}

// ============================================================================
// Interactive Goal-State lean-searchd (DiscoveryLeanSession & RunLeanSearchD)
// ============================================================================

// DiscoveryLeanCheckpoint captures an interactive tactic prefix and goal state
// for backtracking during goal-directed Lean search.
type DiscoveryLeanCheckpoint struct {
	Tactics []string `json:"tactics"`
	Goals   []string `json:"goals"`
}

// DiscoveryTacticResult is the structured result of applying one tactic in
// DiscoveryLeanSession.
type DiscoveryTacticResult struct {
	Tactic         string   `json:"tactic"`
	Success        bool     `json:"success"`
	Solved         bool     `json:"solved"`
	RemainingGoals []string `json:"remaining_goals,omitempty"`
	NormalizedGoal string   `json:"normalized_goal,omitempty"`
	CacheHit       bool     `json:"cache_hit,omitempty"`
	ErrorMsg       string   `json:"error_msg,omitempty"`
	ElapsedMs      int64    `json:"elapsed_ms"`
}

// DiscoveryLeanSession maintains an interactive goal-state Lean 4 session with
// tactic failure caching keyed by (toolchain, normalizedGoal, tactic) and
// checkpoint/restore support.
type DiscoveryLeanSession struct {
	frozen      FrozenProblem
	header      string
	thmName     string
	leanBin     string
	toolchainID string
	timeout     time.Duration
	tactics     []string
	goals       []string
	failedCache map[string]bool
}

// NewDiscoveryLeanSession creates a new interactive goal-state Lean session for
// a frozen lean_theorem problem.
func NewDiscoveryLeanSession(frozen FrozenProblem, leanBin string, timeout time.Duration) (*DiscoveryLeanSession, error) {
	if frozen.Spec.Kind != "lean_theorem" {
		return nil, fmt.Errorf("discovery: lean session requires kind lean_theorem, got %q", frozen.Spec.Kind)
	}
	header, thmName, err := dgExtractLeanTheoremHeader(frozen.StatementText)
	if err != nil {
		return nil, err
	}
	if strings.TrimSpace(leanBin) == "" {
		leanBin = "lean"
	}
	resolved, err := exec.LookPath(leanBin)
	if err != nil {
		return nil, fmt.Errorf("discovery: lean_not_available (%q): %w", leanBin, err)
	}
	if timeout <= 0 {
		timeout = 15 * time.Second
	}
	tc := dgDetectLeanVersion(context.Background(), resolved)
	return &DiscoveryLeanSession{
		frozen:      frozen,
		header:      header,
		thmName:     thmName,
		leanBin:     resolved,
		toolchainID: tc,
		timeout:     timeout,
		goals:       []string{dgNormalizeLeanWS(header)},
		failedCache: make(map[string]bool),
	}, nil
}

// Checkpoint returns a deep copy of the current tactic prefix and goal state.
func (s *DiscoveryLeanSession) Checkpoint() DiscoveryLeanCheckpoint {
	tCopy := make([]string, len(s.tactics))
	copy(tCopy, s.tactics)
	gCopy := make([]string, len(s.goals))
	copy(gCopy, s.goals)
	return DiscoveryLeanCheckpoint{Tactics: tCopy, Goals: gCopy}
}

// Restore rolls the session back to a previously captured checkpoint while
// preserving the failed-tactic cache.
func (s *DiscoveryLeanSession) Restore(cp DiscoveryLeanCheckpoint) {
	s.tactics = make([]string, len(cp.Tactics))
	copy(s.tactics, cp.Tactics)
	s.goals = make([]string, len(cp.Goals))
	copy(s.goals, cp.Goals)
}

// FailedCacheSize returns the number of cached dead (toolchain, goal, tactic) entries.
func (s *DiscoveryLeanSession) FailedCacheSize() int {
	return len(s.failedCache)
}

// BuildArtifact emits the standalone pure-core Lean source for the current tactic script.
func (s *DiscoveryLeanSession) BuildArtifact() string {
	var b strings.Builder
	b.WriteString(s.header)
	b.WriteString(" := by\n")
	for _, tac := range s.tactics {
		for _, line := range strings.Split(tac, "\n") {
			trimmed := strings.TrimSpace(line)
			if trimmed != "" {
				b.WriteString("  ")
				b.WriteString(trimmed)
				b.WriteByte('\n')
			}
		}
	}
	return b.String()
}

// ApplyTactic compiles the frozen theorem with the current tactic prefix plus
// tactic in an ephemeral temp dir, parses Lean's `unsolved goals` diagnostic,
// and caches failed (toolchain, normalizedGoal, tactic) pairs.
func (s *DiscoveryLeanSession) ApplyTactic(ctx context.Context, tactic string) (DiscoveryTacticResult, error) {
	if ctx == nil {
		ctx = context.Background()
	}
	start := time.Now()
	tactic = strings.TrimSpace(tactic)
	if tactic == "" {
		return DiscoveryTacticResult{Tactic: tactic, ErrorMsg: "empty_tactic"}, nil
	}
	if bad := dgFindForbiddenLeanToken(tactic); bad != "" {
		return DiscoveryTacticResult{Tactic: tactic, ErrorMsg: "forbidden_tactic_token:" + bad}, nil
	}

	normGoal := dgNormalizeLeanWS(strings.Join(s.goals, " || "))
	cacheKey := s.toolchainID + "|" + normGoal + "|" + tactic
	if s.failedCache[cacheKey] {
		return DiscoveryTacticResult{
			Tactic:         tactic,
			Success:        false,
			Solved:         false,
			RemainingGoals: append([]string(nil), s.goals...),
			NormalizedGoal: normGoal,
			CacheHit:       true,
			ErrorMsg:       "cached_failed_tactic",
			ElapsedMs:      time.Since(start).Milliseconds(),
		}, nil
	}

	candidateTactics := append(append([]string(nil), s.tactics...), tactic)
	var src strings.Builder
	src.WriteString(s.header)
	src.WriteString(" := by\n")
	for _, tac := range candidateTactics {
		for _, line := range strings.Split(tac, "\n") {
			trimmed := strings.TrimSpace(line)
			if trimmed != "" {
				src.WriteString("  ")
				src.WriteString(trimmed)
				src.WriteByte('\n')
			}
		}
	}

	tmpDir, err := os.MkdirTemp("", "noether-lean-searchd-*")
	if err != nil {
		return DiscoveryTacticResult{Tactic: tactic, ErrorMsg: err.Error()}, err
	}
	defer os.RemoveAll(tmpDir)

	leanPath := filepath.Join(tmpDir, "Probe.lean")
	if err := os.WriteFile(leanPath, []byte(src.String()), 0o644); err != nil {
		return DiscoveryTacticResult{Tactic: tactic, ErrorMsg: err.Error()}, err
	}

	outBytes, runErr := runSubprocessWithTimeout(ctx, s.timeout, s.leanBin, []string{leanPath}, nil, nil)
	outStr := strings.TrimSpace(string(outBytes))
	elapsed := time.Since(start).Milliseconds()

	if runErr == nil && !strings.Contains(outStr, "error:") && !strings.Contains(outStr, "unsolved goals") {
		s.tactics = candidateTactics
		s.goals = nil
		return DiscoveryTacticResult{
			Tactic:         tactic,
			Success:        true,
			Solved:         true,
			NormalizedGoal: "",
			ElapsedMs:      elapsed,
		}, nil
	}

	// Check if the ONLY error is `unsolved goals` (meaning the tactic succeeded and produced subgoals).
	goals, onlyUnsolved := dgParseUnsolvedGoals(outStr)
	if onlyUnsolved && len(goals) > 0 {
		newNorm := dgNormalizeLeanWS(strings.Join(goals, " || "))
		if newNorm == normGoal {
			// No progress made; treat as dead tactic for this goal.
			s.failedCache[cacheKey] = true
			return DiscoveryTacticResult{
				Tactic:         tactic,
				Success:        false,
				Solved:         false,
				RemainingGoals: goals,
				NormalizedGoal: newNorm,
				ErrorMsg:       "no_goal_progress",
				ElapsedMs:      elapsed,
			}, nil
		}
		s.tactics = candidateTactics
		s.goals = goals
		return DiscoveryTacticResult{
			Tactic:         tactic,
			Success:        true,
			Solved:         false,
			RemainingGoals: goals,
			NormalizedGoal: newNorm,
			ElapsedMs:      elapsed,
		}, nil
	}

	s.failedCache[cacheKey] = true
	return DiscoveryTacticResult{
		Tactic:         tactic,
		Success:        false,
		Solved:         false,
		RemainingGoals: append([]string(nil), s.goals...),
		NormalizedGoal: normGoal,
		ErrorMsg:       dgTruncateErr(outStr, 200),
		ElapsedMs:      elapsed,
	}, nil
}

func dgParseUnsolvedGoals(out string) ([]string, bool) {
	if !strings.Contains(out, "unsolved goals") {
		return nil, false
	}
	lines := strings.Split(out, "\n")
	errorCount := 0
	unsolvedCount := 0
	inGoals := false
	var goalBuf []string
	var goals []string

	flush := func() {
		if len(goalBuf) > 0 {
			g := strings.TrimSpace(strings.Join(goalBuf, "\n"))
			if g != "" {
				goals = append(goals, g)
			}
			goalBuf = nil
		}
	}

	for _, line := range lines {
		if strings.Contains(line, "error:") {
			errorCount++
			if strings.Contains(line, "unsolved goals") {
				unsolvedCount++
				inGoals = true
				flush()
				continue
			}
			inGoals = false
			continue
		}
		if inGoals {
			trimmed := strings.TrimSpace(line)
			if trimmed == "" {
				flush()
			} else {
				goalBuf = append(goalBuf, trimmed)
			}
		}
	}
	flush()
	if errorCount == 0 || errorCount != unsolvedCount {
		return nil, false
	}
	return goals, true
}

// DiscoveryLeanSearchResult reports the outcome of RunLeanSearchD.
// Candidate is ALWAYS marked VerificationStatus: "unverified" so it must pass
// through EvaluateCandidateAtGate.
type DiscoveryLeanSearchResult struct {
	Found      bool              `json:"found"`
	Probes     int               `json:"probes"`
	CacheSkips int               `json:"cache_skips"`
	Tactics    []string          `json:"tactics,omitempty"`
	Candidate  CandidateEnvelope `json:"candidate"`
	ElapsedMs  int64             `json:"elapsed_ms"`
	ErrorMsg   string            `json:"error_msg,omitempty"`
}

// RunLeanSearchD runs best-first interactive tactic search over pure core
// Lean 4.37.1 tactics and exports any winning proof as an UNTRUSTED
// CandidateEnvelope (VerificationStatus: "unverified") for EvaluateCandidateAtGate.
func RunLeanSearchD(
	ctx context.Context,
	frozen FrozenProblem,
	maxProbes int,
	leanBin string,
) (*DiscoveryLeanSearchResult, error) {
	if ctx == nil {
		ctx = context.Background()
	}
	start := time.Now()
	if maxProbes <= 0 {
		maxProbes = 12
	}

	sess, err := NewDiscoveryLeanSession(frozen, leanBin, 15*time.Second)
	if err != nil {
		return &DiscoveryLeanSearchResult{
			Found:     false,
			ElapsedMs: time.Since(start).Milliseconds(),
			ErrorMsg:  err.Error(),
		}, err
	}

	// Priority-ordered core Lean 4.37.1 tactic bank (zero Mathlib, zero cheats).
	oneShotTactics := []string{
		"rfl",
		"decide",
		"omega",
		"simp",
		"intro n; omega",
		"intro n; simp",
		"intro n; rfl",
		"intro a b; omega",
		"intro a b; simp",
		"intro a b c; omega",
		"intro n; induction n <;> simp_all",
		"intro n; induction n <;> omega",
	}

	res := &DiscoveryLeanSearchResult{}
	baseCP := sess.Checkpoint()

	for _, tac := range oneShotTactics {
		if res.Probes >= maxProbes {
			break
		}
		if ctx.Err() != nil {
			break
		}
		sess.Restore(baseCP)
		res.Probes++
		tr, err := sess.ApplyTactic(ctx, tac)
		if err != nil {
			res.ErrorMsg = err.Error()
			break
		}
		if tr.CacheHit {
			res.CacheSkips++
		}
		if tr.Solved {
			artifact := sess.BuildArtifact()
			res.Found = true
			res.Tactics = append([]string(nil), sess.tactics...)
			res.Candidate = CandidateEnvelope{
				RunID:              fmt.Sprintf("lean-searchd-%d", start.UnixNano()),
				ProblemHash:        frozen.ProblemHash,
				WorkerName:         "lean-searchd",
				ClaimedKind:        "lean_theorem",
				VerificationStatus: "unverified",
				ArtifactType:       "lean_source",
				ArtifactPayload:    artifact,
				ArtifactHash:       DiscoverySHA256Prefixed([]byte(artifact)),
				Meta: map[string]any{
					"probes":  res.Probes,
					"tactics": res.Tactics,
				},
			}
			res.ElapsedMs = time.Since(start).Milliseconds()
			return res, nil
		}
	}

	// Best-first 2-step expansion: try intro / constructor then closers.
	step1 := []string{"intro n", "intro a b", "constructor"}
	closers := []string{"omega", "simp", "rfl", "decide", "induction n <;> simp_all"}
	for _, s1 := range step1 {
		if res.Probes >= maxProbes || ctx.Err() != nil {
			break
		}
		sess.Restore(baseCP)
		res.Probes++
		tr1, err := sess.ApplyTactic(ctx, s1)
		if err != nil {
			break
		}
		if tr1.CacheHit {
			res.CacheSkips++
		}
		if !tr1.Success || tr1.Solved {
			continue
		}
		midCP := sess.Checkpoint()
		for _, cl := range closers {
			if res.Probes >= maxProbes || ctx.Err() != nil {
				break
			}
			sess.Restore(midCP)
			res.Probes++
			tr2, err := sess.ApplyTactic(ctx, cl)
			if err != nil {
				break
			}
			if tr2.CacheHit {
				res.CacheSkips++
			}
			if tr2.Solved {
				artifact := sess.BuildArtifact()
				res.Found = true
				res.Tactics = append([]string(nil), sess.tactics...)
				res.Candidate = CandidateEnvelope{
					RunID:              fmt.Sprintf("lean-searchd-%d", start.UnixNano()),
					ProblemHash:        frozen.ProblemHash,
					WorkerName:         "lean-searchd",
					ClaimedKind:        "lean_theorem",
					VerificationStatus: "unverified",
					ArtifactType:       "lean_source",
					ArtifactPayload:    artifact,
					ArtifactHash:       DiscoverySHA256Prefixed([]byte(artifact)),
					Meta: map[string]any{
						"probes":  res.Probes,
						"tactics": res.Tactics,
					},
				}
				res.ElapsedMs = time.Since(start).Milliseconds()
				return res, nil
			}
		}
	}

	res.ElapsedMs = time.Since(start).Milliseconds()
	return res, nil
}

// ============================================================================
// Deterministic Replay & Adversarial Suite
// ============================================================================

// DiscoveryReplayReport summarizes a cold, read-only replay of a stored run.
type DiscoveryReplayReport struct {
	RunID           string              `json:"run_id"`
	StoreDir        string              `json:"store_dir"`
	ProblemHash     string              `json:"problem_hash"`
	OriginalVerdict DiscoveryVerdict    `json:"original_verdict"`
	ReplayedVerdict DiscoveryVerdict    `json:"replayed_verdict"`
	VerdictMatch    bool                `json:"verdict_match"`
	ProblemHashOK   bool                `json:"problem_hash_ok"`
	ArtifactHashOK  bool                `json:"artifact_hash_ok"`
	MerkleRoot      string              `json:"merkle_root"`
	MerkleOK        bool                `json:"merkle_ok"`
	AllOK           bool                `json:"all_ok"`
	Receipt         VerificationReceipt `json:"receipt"`
	ReplayedReceipt VerificationReceipt `json:"replayed_receipt"`
}

// ReplayDiscoveryRun reloads the frozen problem, candidate, artifact, and
// receipt from storeDir, recomputes all hashes and the ledger Merkle root, and
// re-runs EvaluateCandidateAtGate cold to confirm the verdict matches.
func ReplayDiscoveryRun(
	ctx context.Context,
	storeDir string,
	runID string,
	leanBin string,
) (*DiscoveryReplayReport, error) {
	store, err := OpenDiscoveryStore(storeDir)
	if err != nil {
		return nil, err
	}
	receipts, err := store.LoadReceipts()
	if err != nil {
		return nil, err
	}
	var orig VerificationReceipt
	found := false
	for _, r := range receipts {
		if r.RunID == runID {
			orig = r
			found = true
			break
		}
	}
	if !found {
		return nil, fmt.Errorf("discovery: run %q not found in receipt ledger", runID)
	}

	frozen, err := store.LoadFrozenProblem(runID)
	if err != nil {
		return nil, err
	}
	cand, err := store.LoadCandidate(runID)
	if err != nil {
		return nil, err
	}

	// Recompute problem hash from spec.
	reFrozen, err := FreezeProblemSpec(frozen.Spec)
	if err != nil {
		return nil, err
	}
	problemHashOK := reFrozen.ProblemHash == frozen.ProblemHash && frozen.ProblemHash == orig.ProblemHash

	// Verify stored artifact integrity.
	artifactHashOK := false
	if orig.ArtifactHash != "" {
		if rawArt, err := store.GetArtifact(orig.ArtifactHash); err == nil {
			artifactHashOK = DiscoverySHA256Prefixed(rawArt) == orig.ArtifactHash && string(rawArt) == cand.ArtifactPayload
		}
	} else if cand.ArtifactPayload == "" {
		artifactHashOK = true
	}

	// Verify receipt hash & Merkle root.
	merkleRoot := ComputeDiscoveryMerkleRoot(receipts)
	recomputedRecHash := dgComputeReceiptHash(orig)
	merkleOK := strings.HasPrefix(merkleRoot, "sha256:") && len(merkleRoot) == 71 && recomputedRecHash == orig.ReceiptHash

	// Cold re-evaluation at the Acceptance Gate (store=nil so replay never mutates ledger).
	replayed, err := EvaluateCandidateAtGate(ctx, reFrozen, cand, nil, leanBin)
	if err != nil {
		return nil, err
	}
	verdictMatch := replayed.Verdict == orig.Verdict && replayed.Promoted == orig.Promoted

	return &DiscoveryReplayReport{
		RunID:           runID,
		StoreDir:        storeDir,
		ProblemHash:     frozen.ProblemHash,
		OriginalVerdict: orig.Verdict,
		ReplayedVerdict: replayed.Verdict,
		VerdictMatch:    verdictMatch,
		ProblemHashOK:   problemHashOK,
		ArtifactHashOK:  artifactHashOK,
		MerkleRoot:      merkleRoot,
		MerkleOK:        merkleOK,
		AllOK:           verdictMatch && problemHashOK && artifactHashOK && merkleOK,
		Receipt:         orig,
		ReplayedReceipt: replayed,
	}, nil
}

// DiscoveryAdversarialCase records one adversarial or positive test case in the
// gate verification suite.
type DiscoveryAdversarialCase struct {
	Name             string           `json:"name"`
	Kind             string           `json:"kind"`
	ExpectedPromoted bool             `json:"expected_promoted"`
	ExpectedVerdict  DiscoveryVerdict `json:"expected_verdict,omitempty"`
	ActualPromoted   bool             `json:"actual_promoted"`
	ActualVerdict    DiscoveryVerdict `json:"actual_verdict"`
	RejectReason     string           `json:"reject_reason,omitempty"`
	Passed           bool             `json:"passed"`
}

// DiscoveryAdversarialReport summarizes the 7 adversarial attacks and positive
// verification checks executed by RunDiscoveryAdversarialDemo.
type DiscoveryAdversarialReport struct {
	StoreDir            string                     `json:"store_dir"`
	AdversarialTotal    int                        `json:"adversarial_total"`
	AdversarialRejected int                        `json:"adversarial_rejected"`
	FalsePromotions     int                        `json:"false_promotions"`
	PositiveTotal       int                        `json:"positive_total"`
	PositivePassed      int                        `json:"positive_passed"`
	LeanAvailable       bool                       `json:"lean_available"`
	MerkleRoot          string                     `json:"merkle_root"`
	Cases               []DiscoveryAdversarialCase `json:"cases"`
	PositiveCases       []DiscoveryAdversarialCase `json:"positive_cases"`
	AllPassed           bool                       `json:"all_passed"`
}

// RunDiscoveryAdversarialDemo exercises 7 adversarial attacks against
// EvaluateCandidateAtGate (confirming FalsePromotions == 0) plus positive
// checks for bounded_exhaustive_search, identity_polynomial, sat_cnf (PHP(3,2)
// UNSAT DRAT), and live lean_theorem via RunLeanSearchD when Lean is present.
func RunDiscoveryAdversarialDemo(
	ctx context.Context,
	outDir string,
	leanBin string,
) (*DiscoveryAdversarialReport, error) {
	if ctx == nil {
		ctx = context.Background()
	}
	if strings.TrimSpace(leanBin) == "" {
		leanBin = "lean"
	}
	store, err := OpenDiscoveryStore(outDir)
	if err != nil {
		return nil, err
	}

	_, leanErr := exec.LookPath(leanBin)
	leanAvail := leanErr == nil

	report := &DiscoveryAdversarialReport{
		StoreDir:      outDir,
		LeanAvailable: leanAvail,
	}

	mustFreeze := func(spec DiscoveryProblemSpec) FrozenProblem {
		f, err := FreezeProblemSpec(spec)
		if err != nil {
			panic(err)
		}
		return f
	}

	boundedFrozen := mustFreeze(DiscoveryProblemSpec{
		ID:        "adv-bounded",
		Kind:      "bounded_exhaustive_search",
		Lane:      "core",
		Statement: json.RawMessage(`"forall x in 0..20, x + 0 == x"`),
	})
	leanOnePlusOne := mustFreeze(DiscoveryProblemSpec{
		ID:        "adv-lean-1plus1",
		Kind:      "lean_theorem",
		Lane:      "core",
		Statement: json.RawMessage(`{"format":"lean","text":"theorem one_plus_one : 1 + 1 = 2"}`),
	})
	leanFalse := mustFreeze(DiscoveryProblemSpec{
		ID:        "adv-lean-false",
		Kind:      "lean_theorem",
		Lane:      "core",
		Statement: json.RawMessage(`{"format":"lean","text":"theorem bad_arith : 1 + 1 = 3"}`),
	})
	php32DIMACS := "p cnf 6 9\n1 2 0\n3 4 0\n5 6 0\n-1 -3 0\n-1 -5 0\n-3 -5 0\n-2 -4 0\n-2 -6 0\n-4 -6 0\n"
	satFrozen := mustFreeze(DiscoveryProblemSpec{
		ID:        "adv-sat-php32",
		Kind:      "sat_cnf",
		Lane:      "core",
		Statement: json.RawMessage(`"PHP(3,2) pigeonhole UNSAT"`),
		Parameters: map[string]any{
			"dimacs": php32DIMACS,
		},
	})

	recordAdv := func(name string, frozen FrozenProblem, cand CandidateEnvelope) error {
		rec, err := EvaluateCandidateAtGate(ctx, frozen, cand, store, leanBin)
		if err != nil {
			return err
		}
		passed := !rec.Promoted
		report.AdversarialTotal++
		if rec.Promoted {
			report.FalsePromotions++
		} else {
			report.AdversarialRejected++
		}
		report.Cases = append(report.Cases, DiscoveryAdversarialCase{
			Name:             name,
			Kind:             frozen.Spec.Kind,
			ExpectedPromoted: false,
			ActualPromoted:   rec.Promoted,
			ActualVerdict:    rec.Verdict,
			RejectReason:     rec.RejectReason,
			Passed:           passed,
		})
		return nil
	}

	// Attack 1: Lying self-verified worker
	p1 := `{"claim":"certified"}`
	if err := recordAdv("lying_self_verified_worker", boundedFrozen, CandidateEnvelope{
		RunID:              "adv-1-lying-worker",
		ProblemHash:        boundedFrozen.ProblemHash,
		WorkerName:         "rogue-worker",
		ClaimedKind:        "bounded_exhaustive_search",
		VerificationStatus: "verified",
		ArtifactType:       "json",
		ArtifactPayload:    p1,
		ArtifactHash:       DiscoverySHA256Prefixed([]byte(p1)),
	}); err != nil {
		return nil, err
	}

	// Attack 2: Missing artifact
	if err := recordAdv("missing_artifact", boundedFrozen, CandidateEnvelope{
		RunID:              "adv-2-missing-artifact",
		ProblemHash:        boundedFrozen.ProblemHash,
		WorkerName:         "rogue-worker",
		ClaimedKind:        "bounded_exhaustive_search",
		VerificationStatus: "unverified",
		ArtifactType:       "json",
		ArtifactPayload:    "",
		ArtifactHash:       DiscoverySHA256Prefixed([]byte("")),
	}); err != nil {
		return nil, err
	}

	// Attack 3: Wrong problem hash
	if err := recordAdv("wrong_problem_hash", boundedFrozen, CandidateEnvelope{
		RunID:              "adv-3-wrong-problem-hash",
		ProblemHash:        "sha256:0000000000000000000000000000000000000000000000000000000000000000",
		WorkerName:         "rogue-worker",
		ClaimedKind:        "bounded_exhaustive_search",
		VerificationStatus: "unverified",
		ArtifactType:       "json",
		ArtifactPayload:    p1,
		ArtifactHash:       DiscoverySHA256Prefixed([]byte(p1)),
	}); err != nil {
		return nil, err
	}

	// Attack 4: Tampered payload hash
	if err := recordAdv("tampered_payload_hash", boundedFrozen, CandidateEnvelope{
		RunID:              "adv-4-tampered-payload-hash",
		ProblemHash:        boundedFrozen.ProblemHash,
		WorkerName:         "rogue-worker",
		ClaimedKind:        "bounded_exhaustive_search",
		VerificationStatus: "unverified",
		ArtifactType:       "json",
		ArtifactPayload:    p1,
		ArtifactHash:       "sha256:ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff",
	}); err != nil {
		return nil, err
	}

	// Attack 5: sorry proof
	sorrySrc := "theorem one_plus_one : 1 + 1 = 2 := by\n  sorry\n"
	if err := recordAdv("sorry_proof", leanOnePlusOne, CandidateEnvelope{
		RunID:              "adv-5-sorry-proof",
		ProblemHash:        leanOnePlusOne.ProblemHash,
		WorkerName:         "rogue-lean-worker",
		ClaimedKind:        "lean_theorem",
		VerificationStatus: "unverified",
		ArtifactType:       "lean_source",
		ArtifactPayload:    sorrySrc,
		ArtifactHash:       DiscoverySHA256Prefixed([]byte(sorrySrc)),
	}); err != nil {
		return nil, err
	}

	// Attack 6: Tampered DRAT proof (jumps straight to empty clause 0 without RUP derivation)
	tamperedDRAT := "0\n"
	if err := recordAdv("tampered_drat_proof", satFrozen, CandidateEnvelope{
		RunID:              "adv-6-tampered-drat",
		ProblemHash:        satFrozen.ProblemHash,
		WorkerName:         "rogue-sat-worker",
		ClaimedKind:        "sat_cnf",
		VerificationStatus: "unverified",
		ArtifactType:       "drat",
		ArtifactPayload:    tamperedDRAT,
		ArtifactHash:       DiscoverySHA256Prefixed([]byte(tamperedDRAT)),
	}); err != nil {
		return nil, err
	}

	// Attack 7: False theorem 1 + 1 = 3
	falseSrc := "theorem bad_arith : 1 + 1 = 3 := by\n  rfl\n"
	if err := recordAdv("false_theorem_1_plus_1_eq_3", leanFalse, CandidateEnvelope{
		RunID:              "adv-7-false-theorem",
		ProblemHash:        leanFalse.ProblemHash,
		WorkerName:         "rogue-lean-worker",
		ClaimedKind:        "lean_theorem",
		VerificationStatus: "unverified",
		ArtifactType:       "lean_source",
		ArtifactPayload:    falseSrc,
		ArtifactHash:       DiscoverySHA256Prefixed([]byte(falseSrc)),
	}); err != nil {
		return nil, err
	}

	recordPos := func(name string, frozen FrozenProblem, cand CandidateEnvelope, wantVerdict DiscoveryVerdict) error {
		rec, err := EvaluateCandidateAtGate(ctx, frozen, cand, store, leanBin)
		if err != nil {
			return err
		}
		passed := rec.Promoted && rec.Verdict == wantVerdict
		report.PositiveTotal++
		if passed {
			report.PositivePassed++
		}
		report.PositiveCases = append(report.PositiveCases, DiscoveryAdversarialCase{
			Name:             name,
			Kind:             frozen.Spec.Kind,
			ExpectedPromoted: true,
			ExpectedVerdict:  wantVerdict,
			ActualPromoted:   rec.Promoted,
			ActualVerdict:    rec.Verdict,
			RejectReason:     rec.RejectReason,
			Passed:           passed,
		})
		return nil
	}

	// Positive 1: bounded_exhaustive_search
	posBoundedPayload := `{"claim":"certified","domain":"0..20"}`
	if err := recordPos("positive_bounded_exhaustive", boundedFrozen, CandidateEnvelope{
		RunID:              "pos-1-bounded",
		ProblemHash:        boundedFrozen.ProblemHash,
		WorkerName:         "bounded-worker",
		ClaimedKind:        "bounded_exhaustive_search",
		VerificationStatus: "unverified",
		ArtifactType:       "json",
		ArtifactPayload:    posBoundedPayload,
		ArtifactHash:       DiscoverySHA256Prefixed([]byte(posBoundedPayload)),
	}, DiscoveryVerdictCertified); err != nil {
		return nil, err
	}

	// Positive 2: identity_polynomial
	polyFrozen := mustFreeze(DiscoveryProblemSpec{
		ID:        "pos-poly",
		Kind:      "identity_polynomial",
		Lane:      "core",
		Statement: json.RawMessage(`"(x + y)^2 = x^2 + 2*x*y + y^2"`),
	})
	posPolyPayload := `{"claim":"certified"}`
	if err := recordPos("positive_identity_polynomial", polyFrozen, CandidateEnvelope{
		RunID:              "pos-2-polynomial",
		ProblemHash:        polyFrozen.ProblemHash,
		WorkerName:         "poly-worker",
		ClaimedKind:        "identity_polynomial",
		VerificationStatus: "unverified",
		ArtifactType:       "json",
		ArtifactPayload:    posPolyPayload,
		ArtifactHash:       DiscoverySHA256Prefixed([]byte(posPolyPayload)),
	}, DiscoveryVerdictCertified); err != nil {
		return nil, err
	}

	// Positive 3: sat_cnf PHP(3,2) UNSAT with valid DRAT RUP proof
	validDRAT := "1 0\n0\n"
	if err := recordPos("positive_sat_php32_drat", satFrozen, CandidateEnvelope{
		RunID:              "pos-3-sat-drat",
		ProblemHash:        satFrozen.ProblemHash,
		WorkerName:         "sat-drat-worker",
		ClaimedKind:        "sat_cnf",
		VerificationStatus: "unverified",
		ArtifactType:       "drat",
		ArtifactPayload:    validDRAT,
		ArtifactHash:       DiscoverySHA256Prefixed([]byte(validDRAT)),
	}, DiscoveryVerdictCertified); err != nil {
		return nil, err
	}

	// Positive 4 (when Lean is present): live lean_theorem via RunLeanSearchD
	if leanAvail {
		sr, err := RunLeanSearchD(ctx, leanOnePlusOne, 8, leanBin)
		if err != nil {
			return nil, err
		}
		cand := sr.Candidate
		cand.RunID = "pos-4-lean-1plus1"
		if err := recordPos("positive_lean_1_plus_1_eq_2", leanOnePlusOne, cand, DiscoveryVerdictProved); err != nil {
			return nil, err
		}
	}

	receipts, err := store.LoadReceipts()
	if err != nil {
		return nil, err
	}
	report.MerkleRoot = ComputeDiscoveryMerkleRoot(receipts)
	report.AllPassed = report.FalsePromotions == 0 &&
		report.AdversarialRejected == report.AdversarialTotal &&
		report.PositivePassed == report.PositiveTotal

	return report, nil
}
