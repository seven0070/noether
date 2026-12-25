package vade

import (
	"bufio"
	"bytes"
	"context"
	"encoding/json"
	"fmt"
	"os"
	"path/filepath"
	"sort"
	"strings"
	"sync"
	"time"
)

// StrategyRecord persists observed success/failure counts for a proof tactic
// keyed by normalized statement signature and domain.
type StrategyRecord struct {
	Signature string `json:"signature"`
	Domain    string `json:"domain,omitempty"`
	Tactic    string `json:"tactic"`
	Successes int    `json:"successes"`
	Failures  int    `json:"failures"`
	LastError string `json:"last_error,omitempty"`
	UpdatedAt string `json:"updated_at"`
}

// countLeadingForallBinders counts the total number of bound variables across
// all leading `∀` / `forall` binder groups in stmt (supporting both bare groups
// like `∀ a b : Nat,` and parenthesized groups like `∀ (a b : Nat) (c : Nat),`).
func countLeadingForallBinders(stmt string) int {
	rest := strings.TrimSpace(stmt)
	total := 0
	for {
		var after string
		switch {
		case strings.HasPrefix(rest, "∀"):
			after = rest[len("∀"):]
		case strings.HasPrefix(rest, "forall ") || strings.HasPrefix(rest, "forall("):
			after = rest[len("forall"):]
		default:
			return total
		}
		depth := 0
		commaIdx := -1
		for i := 0; i < len(after); i++ {
			switch after[i] {
			case '(', '[', '{':
				depth++
			case ')', ']', '}':
				if depth > 0 {
					depth--
				}
			case ',':
				if depth == 0 {
					commaIdx = i
				}
			}
			if commaIdx >= 0 {
				break
			}
		}
		if commaIdx < 0 {
			return total
		}
		header := strings.TrimSpace(after[:commaIdx])
		total += countBinderVarsInHeader(header)
		rest = strings.TrimSpace(after[commaIdx+1:])
	}
}

func countBinderVarsInHeader(header string) int {
	// Split top-level grouped binders ((), {}, []) if present.
	if strings.ContainsAny(header, "({[") {
		count := 0
		depth := 0
		start := -1
		var openCh byte
		for i := 0; i < len(header); i++ {
			ch := header[i]
			switch ch {
			case '(', '{', '[':
				if depth == 0 {
					start = i + 1
					openCh = ch
				}
				depth++
			case ')', '}', ']':
				if depth > 0 {
					depth--
					if depth == 0 && start >= 0 {
						// Count explicit () and implicit {} variable names; skip typeclass [] instances.
						if openCh == '(' || openCh == '{' {
							count += countVarsBeforeColon(header[start:i])
						}
						start = -1
					}
				}
			}
		}
		return count
	}
	return countVarsBeforeColon(header)
}

func countVarsBeforeColon(group string) int {
	colon := strings.IndexByte(group, ':')
	if colon < 0 {
		return 0
	}
	names := strings.Fields(group[:colon])
	return len(names)
}

// ExtractStatementSignature computes a normalized structural signature (including
// leading binder arity) for a Lean 4 statement so cached tactics never replay
// across mismatched quantifier counts.
func ExtractStatementSignature(stmt string) string {
	s := strings.TrimSpace(stmt)
	var tags []string
	if strings.HasPrefix(s, "∀") || strings.HasPrefix(s, "forall ") || strings.HasPrefix(s, "forall(") {
		arity := countLeadingForallBinders(s)
		if strings.Contains(s, "Nat") {
			tags = append(tags, fmt.Sprintf("forall_nat_%d", arity))
		} else {
			tags = append(tags, fmt.Sprintf("forall_%d", arity))
		}
	} else {
		tags = append(tags, "ground")
	}

	checks := []struct {
		match bool
		tag   string
	}{
		{strings.Contains(s, "↔") || strings.Contains(s, "<->"), "iff"},
		{strings.Contains(s, "→") || strings.Contains(s, "->"), "imp"},
		{strings.Contains(s, "∧") || strings.Contains(s, `/\`), "conj"},
		{strings.Contains(s, "∨") || strings.Contains(s, `\/`), "disj"},
		{strings.Contains(s, "¬") || strings.Contains(s, "!"), "neg"},
		{strings.Contains(s, "length") || strings.Contains(s, "["), "list"},
		{strings.Contains(s, "%"), "mod"},
		{strings.Contains(s, "^"), "pow"},
		{strings.Contains(s, "*"), "mul"},
		{strings.Contains(s, "+"), "add"},
		{strings.Contains(s, "-"), "sub"},
		{strings.Contains(s, "/"), "div"},
		{strings.Contains(s, "≤") || strings.Contains(s, "<="), "le"},
		{strings.Contains(s, "≥") || strings.Contains(s, ">="), "ge"},
		{strings.Contains(s, "<"), "lt"},
		{strings.Contains(s, ">"), "gt"},
		{strings.Contains(s, "="), "eq"},
	}
	for _, c := range checks {
		if c.match {
			tags = append(tags, c.tag)
		}
	}
	return strings.Join(tags, "|")
}

// StrategyMemory is a thread-safe, anti-cheat-gated store of winning and failing
// tactic bodies indexed by statement signature and domain.
type StrategyMemory struct {
	mu      sync.RWMutex
	records map[string]*StrategyRecord
}

func stratKey(sig, domain, tactic string) string {
	return sig + "\x00" + strings.ToLower(strings.TrimSpace(domain)) + "\x00" + tactic
}

// NewStrategyMemory creates an empty StrategyMemory.
func NewStrategyMemory() *StrategyMemory {
	return &StrategyMemory{
		records: make(map[string]*StrategyRecord),
	}
}

// Len returns the number of unique strategy records stored.
func (m *StrategyMemory) Len() int {
	m.mu.RLock()
	defer m.mu.RUnlock()
	return len(m.records)
}

// RecordSuccess records a Lean-verified winning tactic body. Any body rejected by
// VerifyCandidateProofBody is refused so unsafe tactics never enter memory.
func (m *StrategyMemory) RecordSuccess(sig, domain, tactic string) error {
	norm := strings.TrimSpace(strings.ReplaceAll(tactic, "\r\n", "\n"))
	if err := VerifyCandidateProofBody(norm); err != nil {
		return fmt.Errorf("strategy memory rejected unsafe tactic: %w", err)
	}
	m.mu.Lock()
	defer m.mu.Unlock()
	key := stratKey(sig, domain, norm)
	rec, ok := m.records[key]
	if !ok {
		rec = &StrategyRecord{
			Signature: sig,
			Domain:    strings.ToLower(strings.TrimSpace(domain)),
			Tactic:    norm,
		}
		m.records[key] = rec
	}
	rec.Successes++
	rec.UpdatedAt = time.Now().UTC().Format(time.RFC3339)
	return nil
}

// RecordFailure records a failed attempt for a tactic body on a signature/domain.
func (m *StrategyMemory) RecordFailure(sig, domain, tactic, errMsg string) {
	norm := strings.TrimSpace(strings.ReplaceAll(tactic, "\r\n", "\n"))
	if norm == "" {
		return
	}
	if len(errMsg) > 240 {
		errMsg = errMsg[:240]
	}
	m.mu.Lock()
	defer m.mu.Unlock()
	key := stratKey(sig, domain, norm)
	rec, ok := m.records[key]
	if !ok {
		rec = &StrategyRecord{
			Signature: sig,
			Domain:    strings.ToLower(strings.TrimSpace(domain)),
			Tactic:    norm,
		}
		m.records[key] = rec
	}
	rec.Failures++
	rec.LastError = errMsg
	rec.UpdatedAt = time.Now().UTC().Format(time.RFC3339)
}

// TopStrategies returns up to limit proven tactic bodies for sig (preferring exact
// domain matches) ordered by success count descending, failure count ascending.
func (m *StrategyMemory) TopStrategies(sig, domain string, limit int) []string {
	if limit <= 0 {
		limit = 3
	}
	dom := strings.ToLower(strings.TrimSpace(domain))
	m.mu.RLock()
	defer m.mu.RUnlock()

	type candidate struct {
		tactic    string
		sameDom   int
		successes int
		failures  int
	}
	bestByTactic := make(map[string]candidate)
	for _, r := range m.records {
		if r.Signature != sig || r.Successes == 0 {
			continue
		}
		same := 0
		if dom != "" && r.Domain == dom {
			same = 1
		}
		prev, exists := bestByTactic[r.Tactic]
		if !exists || same > prev.sameDom || (same == prev.sameDom && r.Successes > prev.successes) {
			bestByTactic[r.Tactic] = candidate{
				tactic:    r.Tactic,
				sameDom:   same,
				successes: r.Successes,
				failures:  r.Failures,
			}
		}
	}

	cands := make([]candidate, 0, len(bestByTactic))
	for _, c := range bestByTactic {
		cands = append(cands, c)
	}
	sort.Slice(cands, func(i, j int) bool {
		if cands[i].sameDom != cands[j].sameDom {
			return cands[i].sameDom > cands[j].sameDom
		}
		if cands[i].successes != cands[j].successes {
			return cands[i].successes > cands[j].successes
		}
		if cands[i].failures != cands[j].failures {
			return cands[i].failures < cands[j].failures
		}
		return cands[i].tactic < cands[j].tactic
	})

	if len(cands) > limit {
		cands = cands[:limit]
	}
	out := make([]string, len(cands))
	for i, c := range cands {
		out[i] = c.tactic
	}
	return out
}

// IsKnownFailure reports whether tactic has repeatedly failed (>= 2 failures and 0 successes) on sig.
func (m *StrategyMemory) IsKnownFailure(sig, tactic string) bool {
	norm := strings.TrimSpace(strings.ReplaceAll(tactic, "\r\n", "\n"))
	m.mu.RLock()
	defer m.mu.RUnlock()
	totalFail := 0
	for _, r := range m.records {
		if r.Signature == sig && r.Tactic == norm {
			if r.Successes > 0 {
				return false
			}
			totalFail += r.Failures
		}
	}
	return totalFail >= 2
}

// SaveJSONL persists all strategy records as newline-delimited JSON.
func (m *StrategyMemory) SaveJSONL(path string) error {
	if err := os.MkdirAll(filepath.Dir(path), 0o755); err != nil {
		return fmt.Errorf("vade: mkdir strategy memory dir: %w", err)
	}
	m.mu.RLock()
	recs := make([]StrategyRecord, 0, len(m.records))
	for _, r := range m.records {
		recs = append(recs, *r)
	}
	m.mu.RUnlock()

	sort.Slice(recs, func(i, j int) bool {
		if recs[i].Signature != recs[j].Signature {
			return recs[i].Signature < recs[j].Signature
		}
		if recs[i].Domain != recs[j].Domain {
			return recs[i].Domain < recs[j].Domain
		}
		return recs[i].Tactic < recs[j].Tactic
	})

	var buf bytes.Buffer
	for _, r := range recs {
		b, err := json.Marshal(r)
		if err != nil {
			return fmt.Errorf("vade: marshal strategy record: %w", err)
		}
		buf.Write(b)
		buf.WriteByte('\n')
	}
	if err := os.WriteFile(path, buf.Bytes(), 0o644); err != nil {
		return fmt.Errorf("vade: write strategy memory %q: %w", path, err)
	}
	return nil
}

// LoadJSONL reads strategy records from path, validating any tactic with Successes > 0
// against VerifyCandidateProofBody, and replaces memory contents.
func (m *StrategyMemory) LoadJSONL(path string) error {
	f, err := os.Open(path)
	if err != nil {
		return fmt.Errorf("vade: open strategy memory %q: %w", path, err)
	}
	defer f.Close()

	loaded := make(map[string]*StrategyRecord)
	sc := bufio.NewScanner(f)
	sc.Buffer(make([]byte, 64*1024), 8*1024*1024)
	lineNo := 0
	for sc.Scan() {
		lineNo++
		txt := strings.TrimSpace(sc.Text())
		if txt == "" {
			continue
		}
		var r StrategyRecord
		if err := json.Unmarshal([]byte(txt), &r); err != nil {
			return fmt.Errorf("vade: strategy memory line %d invalid JSON: %w", lineNo, err)
		}
		if r.Signature == "" || strings.TrimSpace(r.Tactic) == "" {
			return fmt.Errorf("vade: strategy memory line %d missing signature or tactic", lineNo)
		}
		if r.Successes > 0 {
			if err := VerifyCandidateProofBody(r.Tactic); err != nil {
				return fmt.Errorf("vade: strategy memory line %d unsafe winning tactic: %w", lineNo, err)
			}
		}
		recCopy := r
		loaded[stratKey(r.Signature, r.Domain, r.Tactic)] = &recCopy
	}
	if err := sc.Err(); err != nil {
		return fmt.Errorf("vade: scan strategy memory: %w", err)
	}

	m.mu.Lock()
	defer m.mu.Unlock()
	m.records = loaded
	return nil
}

// MemoryGuidedProposer wraps a LeanProposer with a StrategyMemory.
// On early attempts it replays proven tactics for the statement's signature
// without calling Inner (saving AI calls), and observes all Lean outcomes via
// LeanAttemptObserver to continuously improve future attempts.
type MemoryGuidedProposer struct {
	Inner  LeanProposer
	Memory *StrategyMemory

	mu    sync.Mutex
	hits  int
	tried map[string]map[string]bool
}

// NewMemoryGuidedProposer constructs a thread-safe MemoryGuidedProposer.
func NewMemoryGuidedProposer(inner LeanProposer, mem *StrategyMemory) *MemoryGuidedProposer {
	if mem == nil {
		mem = NewStrategyMemory()
	}
	return &MemoryGuidedProposer{
		Inner:  inner,
		Memory: mem,
		tried:  make(map[string]map[string]bool),
	}
}

// Hits returns the number of proposals served directly from StrategyMemory.
func (p *MemoryGuidedProposer) Hits() int {
	p.mu.Lock()
	defer p.mu.Unlock()
	return p.hits
}

// isReplayableTactic rejects long or theorem-specific proofs (such as multi-line
// bodies containing `have`) so StrategyMemory only replays short general tactics.
func isReplayableTactic(tactic string) bool {
	norm := strings.TrimSpace(strings.ReplaceAll(tactic, "\r\n", "\n"))
	if norm == "" || len(norm) > 120 {
		return false
	}
	nonEmptyLines := 0
	for _, line := range strings.Split(norm, "\n") {
		if strings.TrimSpace(line) != "" {
			nonEmptyLines++
		}
	}
	if nonEmptyLines > 2 {
		return false
	}
	for _, tok := range reWordToken.FindAllString(norm, -1) {
		if tok == "have" {
			return false
		}
	}
	return true
}

// Propose replays at most one short, arity-matched winning tactic from Memory on
// attempt 1; all subsequent attempts (or misses) delegate directly to Inner with
// the real Lean compiler error.
func (p *MemoryGuidedProposer) Propose(ctx context.Context, conj LeanConjecture, prior []VerifiedLemma, attempt int, prevErr string) (string, error) {
	if err := ctx.Err(); err != nil {
		return "", err
	}
	sig := ExtractStatementSignature(conj.Statement)

	if attempt == 1 {
		cands := p.Memory.TopStrategies(sig, conj.Domain, 5)
		p.mu.Lock()
		seen := p.tried[conj.Name]
		if seen == nil {
			seen = make(map[string]bool)
			p.tried[conj.Name] = seen
		}
		for _, tac := range cands {
			if !isReplayableTactic(tac) || seen[tac] {
				continue
			}
			seen[tac] = true
			p.hits++
			p.mu.Unlock()
			return tac, nil
		}
		p.mu.Unlock()
	}

	if p.Inner == nil {
		return "", fmt.Errorf("MemoryGuidedProposer: no cached strategy for %q and Inner proposer is nil", sig)
	}
	return p.Inner.Propose(ctx, conj, prior, attempt, prevErr)
}

// OnAttemptResult implements LeanAttemptObserver so ProveConjectureLoop feeds
// every real Lean verification pass/fail directly back into StrategyMemory.
func (p *MemoryGuidedProposer) OnAttemptResult(conj LeanConjecture, body string, proved bool, errMsg string) {
	sig := ExtractStatementSignature(conj.Statement)
	if proved {
		_ = p.Memory.RecordSuccess(sig, conj.Domain, body)
		p.mu.Lock()
		delete(p.tried, conj.Name)
		p.mu.Unlock()
		return
	}
	p.Memory.RecordFailure(sig, conj.Domain, body, errMsg)
}
