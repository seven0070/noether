package shortcuts

import (
	"crypto/sha256"
	"encoding/hex"
	"encoding/json"
	"errors"
	"fmt"
	"os"
	"strings"
	"sync"
	"time"

	"noether/internal/kernel"
)

const SchemaV1 = "noether.shortcuts/v1"

// Shortcut is a reusable, kernel-verified proof lemma or formula shortcut
// mined from PROVED or CERTIFIED obligations. Never stores anything weaker.
type Shortcut struct {
	ID                 string        `json:"id"`
	GoalNorm           string        `json:"goal_norm"`
	Rule               kernel.Rule   `json:"rule"`
	Status             kernel.Status `json:"status"`
	CertDigest         string        `json:"cert_digest"`
	KernelDigestSHA256 string        `json:"kernel_digest_sha256"`
	EntryDigest        string        `json:"entry_digest"` // sha256 over id|goal|rule|status|kernel digest
	SourceTarget       string        `json:"source_target"`
	SavedAt            string        `json:"saved_at"`
	ProveMs            float64       `json:"prove_ms"` // cost of the original proof: what each hit saves
	Hits               int           `json:"hits"`
}

// Library holds content-addressed verified shortcuts.
type Library struct {
	Schema    string     `json:"schema"`
	Shortcuts []Shortcut `json:"shortcuts"`

	mu    sync.Mutex
	stats Stats
}

// Stats is the cache telemetry of a Library.
type Stats struct {
	Hits           int     `json:"hits"`
	Misses         int     `json:"misses"`
	SavedMs        float64 `json:"saved_ms"`
	Stored         int     `json:"stored"`
	SkippedWeak    int     `json:"skipped_weak"`    // results not PROVED/CERTIFIED (never cached)
	RejectedTamper int     `json:"rejected_tamper"` // entries failing integrity check
	ProverErrors   int     `json:"prover_errors"`
}

func isHex64(s string) bool {
	if len(s) != 64 {
		return false
	}
	_, err := hex.DecodeString(s)
	return err == nil
}

func strongForCache(s kernel.Status) bool {
	return s == kernel.StatusProved || s == kernel.StatusCertified
}

func isIdent(b byte) bool {
	return b == '_' || b == '.' || (b >= '0' && b <= '9') || (b >= 'a' && b <= 'z') || (b >= 'A' && b <= 'Z') || b >= 0x80
}

// squeeze removes whitespace, keeping a single space only between two
// identifier/number characters ("a b" stays, "a + b" becomes "a+b").
func squeeze(s string) string {
	f := strings.Fields(s)
	var b strings.Builder
	for i, tok := range f {
		if i > 0 && isIdent(f[i-1][len(f[i-1])-1]) && isIdent(tok[0]) {
			b.WriteByte(' ')
		}
		b.WriteString(tok)
	}
	return b.String()
}

// wrapped reports whether s is "(" ... ")" with the first paren closing at the end.
func wrapped(s string) bool {
	if len(s) < 2 || s[0] != '(' || s[len(s)-1] != ')' {
		return false
	}
	depth := 0
	for i := 0; i < len(s); i++ {
		switch s[i] {
		case '(':
			depth++
		case ')':
			depth--
			if depth == 0 && i != len(s)-1 {
				return false
			}
		}
	}
	return depth == 0
}

func stripParens(s string) string {
	for wrapped(s) {
		s = strings.TrimSpace(s[1 : len(s)-1])
	}
	return s
}

// splitTopEq splits on the single top-level "==" (not part of <=, >=, !=, ===).
func splitTopEq(s string) (l, r string, ok bool) {
	depth, idx, n := 0, -1, 0
	for i := 0; i < len(s); i++ {
		switch s[i] {
		case '(', '[', '{':
			depth++
		case ')', ']', '}':
			depth--
		case '=':
			if depth == 0 && i+1 < len(s) && s[i+1] == '=' {
				prev := byte(0)
				if i > 0 {
					prev = s[i-1]
				}
				next := byte(0)
				if i+2 < len(s) {
					next = s[i+2]
				}
				if prev == '<' || prev == '>' || prev == '!' || prev == '=' || next == '=' {
					i++
					continue
				}
				idx = i
				n++
				i++
			}
		}
	}
	if n != 1 {
		return "", "", false
	}
	return s[:idx], s[idx+2:], true
}

// NormalizeGoal canonicalises a goal: whitespace-insensitive, redundant outer
// parentheses removed, and a top-level equality "a == b" is order-insensitive
// (the two sides are sorted) so "a == b" and "b == a" collide.
func NormalizeGoal(g string) string {
	s := stripParens(strings.TrimSpace(squeeze(g)))
	if l, r, ok := splitTopEq(s); ok {
		l, r = stripParens(strings.TrimSpace(l)), stripParens(strings.TrimSpace(r))
		if r < l {
			l, r = r, l
		}
		return l + "==" + r
	}
	return s
}

func normGoal(g string) string { return NormalizeGoal(g) }

func shortcutID(goalNorm string, rule kernel.Rule) string {
	h := sha256.Sum256([]byte(string(rule) + "::" + goalNorm))
	return hex.EncodeToString(h[:8])
}

func entryDigest(s *Shortcut) string {
	h := sha256.Sum256([]byte(strings.Join([]string{"noether.shortcut/v1", s.ID, s.GoalNorm, string(s.Rule), string(s.Status), s.KernelDigestSHA256}, "|")))
	return hex.EncodeToString(h[:])
}

// verifyEntry is the integrity check: epistemic rank, kernel_digest_sha256 shape,
// id/goal consistency and the entry digest must all hold.
func verifyEntry(s *Shortcut) error {
	if !strongForCache(s.Status) {
		return fmt.Errorf("shortcut %s has non-strong status %q", s.ID, s.Status)
	}
	if !isHex64(s.KernelDigestSHA256) {
		return fmt.Errorf("shortcut %s has invalid kernel_digest_sha256", s.ID)
	}
	if s.GoalNorm == "" || s.ID != shortcutID(s.GoalNorm, s.Rule) {
		return fmt.Errorf("shortcut %s id does not match goal/rule", s.ID)
	}
	if s.EntryDigest != entryDigest(s) {
		return fmt.Errorf("shortcut %s entry digest mismatch (tampered)", s.ID)
	}
	return nil
}

func seal(s *Shortcut) { s.EntryDigest = entryDigest(s) }

// Load reads a shortcut library from disk (returns empty library if missing).
// Legacy v1 entries without digests are upgraded when their kernel digest is
// present; entries failing the integrity check are dropped and counted.
func Load(path string) (*Library, error) {
	b, err := os.ReadFile(path)
	if os.IsNotExist(err) {
		return &Library{Schema: SchemaV1}, nil
	}
	if err != nil {
		return nil, err
	}
	var lib Library
	if err := json.Unmarshal(b, &lib); err != nil {
		return nil, fmt.Errorf("shortcuts: invalid JSON: %w", err)
	}
	if lib.Schema == "" {
		lib.Schema = SchemaV1
	}
	kept := lib.Shortcuts[:0]
	seen := map[string]bool{}
	for _, s := range lib.Shortcuts {
		if s.EntryDigest == "" && s.KernelDigestSHA256 == "" && isHex64(s.CertDigest) && strongForCache(s.Status) {
			// legacy entry: upgrade using the stored cert digest, re-canonicalise the goal
			s.KernelDigestSHA256 = s.CertDigest
			s.GoalNorm = NormalizeGoal(s.GoalNorm)
			s.ID = shortcutID(s.GoalNorm, s.Rule)
			seal(&s)
		}
		if err := verifyEntry(&s); err != nil {
			lib.stats.RejectedTamper++
			continue
		}
		if seen[s.ID] {
			continue
		}
		seen[s.ID] = true
		kept = append(kept, s)
	}
	lib.Shortcuts = kept
	return &lib, nil
}

// Save writes the shortcut library to disk.
func Save(path string, lib *Library) error {
	lib.mu.Lock()
	defer lib.mu.Unlock()
	lib.Schema = SchemaV1
	b, err := json.MarshalIndent(lib, "", "  ")
	if err != nil {
		return err
	}
	return os.WriteFile(path, append(b, '\n'), 0o644)
}

func (l *Library) indexOf(id string) int {
	for i := range l.Shortcuts {
		if l.Shortcuts[i].ID == id {
			return i
		}
	}
	return -1
}

func (l *Library) add(goal string, rule kernel.Rule, status kernel.Status, kernelDigest, source string, proveMs float64) bool {
	gn := NormalizeGoal(goal)
	if gn == "" {
		return false
	}
	id := shortcutID(gn, rule)
	if l.indexOf(id) >= 0 {
		return false
	}
	s := Shortcut{
		ID: id, GoalNorm: gn, Rule: rule, Status: status,
		CertDigest: kernelDigest, KernelDigestSHA256: kernelDigest,
		SourceTarget: source, SavedAt: time.Now().UTC().Format(time.RFC3339), ProveMs: proveMs,
	}
	seal(&s)
	l.Shortcuts = append(l.Shortcuts, s)
	l.stats.Stored++
	return true
}

// HarvestCert verifies a certificate against internal/kernel and mines every
// PROVED or CERTIFIED obligation as a reusable shortcut.
func (l *Library) HarvestCert(sourceTarget string, cert *kernel.Cert) (int, error) {
	if cert == nil {
		return 0, fmt.Errorf("shortcuts: nil cert")
	}
	if err := kernel.Verify(cert); err != nil {
		return 0, fmt.Errorf("shortcuts: refusing unverified cert: %w", err)
	}
	if !isHex64(cert.KernelDigestSHA256) {
		return 0, fmt.Errorf("shortcuts: cert has no valid kernel_digest_sha256")
	}
	l.mu.Lock()
	defer l.mu.Unlock()
	added := 0
	for _, ob := range cert.Obligations {
		if !strongForCache(ob.Status) {
			l.stats.SkippedWeak++
			continue
		}
		if l.add(ob.Goal, ob.Rule, ob.Status, cert.KernelDigestSHA256, sourceTarget, 0) {
			added++
		}
	}
	return added, nil
}

// Lookup finds a verified shortcut matching a normalized goal. Entries that fail
// the integrity check are never returned. Returns a copy.
func (l *Library) Lookup(goal string) (*Shortcut, bool) {
	l.mu.Lock()
	defer l.mu.Unlock()
	return l.lookupLocked(goal)
}

func (l *Library) lookupLocked(goal string) (*Shortcut, bool) {
	gn := NormalizeGoal(goal)
	for i := range l.Shortcuts {
		if l.Shortcuts[i].GoalNorm != gn {
			continue
		}
		if err := verifyEntry(&l.Shortcuts[i]); err != nil {
			l.stats.RejectedTamper++
			continue
		}
		l.Shortcuts[i].Hits++
		cp := l.Shortcuts[i]
		return &cp, true
	}
	return nil, false
}

// Proof is what a prover returns for a goal. Cert, when present, is re-verified
// by the kernel and its digest overrides KernelDigestSHA256.
type Proof struct {
	Status             kernel.Status
	Rule               kernel.Rule
	KernelDigestSHA256 string
	Cert               *kernel.Cert
	SourceTarget       string
}

// Resolution is the outcome of ResolveOrProve.
type Resolution struct {
	Goal      string
	Status    kernel.Status // never stronger than what was proved/stored
	Rule      kernel.Rule
	FromCache bool
	Cached    bool // true if this call stored a new shortcut
	ElapsedMs float64
	SavedMs   float64 // time saved by this call (cache hits only)
}

// ResolveOrProve consults the verified shortcut store first (hit => proverFn is
// not run). On a miss it runs proverFn and caches the result ONLY when its status
// is PROVED or CERTIFIED and it carries a valid kernel digest. CHECKED, BOUNDED,
// REFUTED and UNKNOWN results are returned to the caller but never cached.
func (l *Library) ResolveOrProve(goal string, proverFn func() (Proof, error)) (Resolution, error) {
	if proverFn == nil {
		return Resolution{}, errors.New("shortcuts: nil prover")
	}
	t0 := time.Now()
	l.mu.Lock()
	if sc, ok := l.lookupLocked(goal); ok {
		l.stats.Hits++
		l.stats.SavedMs += sc.ProveMs
		l.mu.Unlock()
		return Resolution{Goal: goal, Status: sc.Status, Rule: sc.Rule, FromCache: true,
			ElapsedMs: msSince(t0), SavedMs: sc.ProveMs}, nil
	}
	l.stats.Misses++
	l.mu.Unlock()

	p0 := time.Now()
	pr, err := proverFn()
	proveMs := msSince(p0)
	l.mu.Lock()
	defer l.mu.Unlock()
	if err != nil {
		l.stats.ProverErrors++
		return Resolution{Goal: goal, Status: kernel.StatusUnknown, ElapsedMs: msSince(t0)}, err
	}
	res := Resolution{Goal: goal, Status: pr.Status, Rule: pr.Rule, ElapsedMs: msSince(t0)}
	if !kernel.ValidStatus(pr.Status) {
		res.Status = kernel.StatusUnknown
		l.stats.SkippedWeak++
		return res, nil
	}
	if !strongForCache(pr.Status) {
		l.stats.SkippedWeak++
		return res, nil
	}
	digest := pr.KernelDigestSHA256
	if pr.Cert != nil {
		if verr := kernel.Verify(pr.Cert); verr != nil {
			l.stats.SkippedWeak++
			return res, fmt.Errorf("shortcuts: prover returned a cert the kernel rejects: %w", verr)
		}
		digest = pr.Cert.KernelDigestSHA256
	}
	if !isHex64(digest) {
		l.stats.SkippedWeak++ // no kernel digest => cannot be integrity-checked => not cached
		return res, nil
	}
	if !ValidCacheRule(pr.Rule) {
		l.stats.SkippedWeak++
		return res, nil
	}
	res.Cached = l.add(goal, pr.Rule, pr.Status, digest, pr.SourceTarget, proveMs)
	return res, nil
}

// ValidCacheRule reports whether r is a rule the kernel knows.
func ValidCacheRule(r kernel.Rule) bool { return kernel.ValidRule(r) }

// Stats returns a snapshot of the cache telemetry.
func (l *Library) Stats() Stats {
	l.mu.Lock()
	defer l.mu.Unlock()
	return l.stats
}

func msSince(t time.Time) float64 { return float64(time.Since(t).Microseconds()) / 1000.0 }
