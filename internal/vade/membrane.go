package vade

import (
	"context"
	"crypto/sha256"
	"encoding/hex"
	"fmt"
	"os"
	"path/filepath"
	"regexp"
	"strings"
	"sync"
	"time"
)

// MembraneAction indicates how the semi-permeable ProofMembrane gates a candidate output.
type MembraneAction int

const (
	// MembraneAllow permits the candidate proof body to enter Lean 4 kernel verification.
	MembraneAllow MembraneAction = iota
	// MembraneBlockRepeatBody blocks a duplicate candidate in 0ms without invoking Lean
	// and returns pivot guidance so the next attempt switches strategy.
	MembraneBlockRepeatBody
	// MembraneBreakStagnant trips the anti-repetition circuit breaker when consecutive
	// outputs keep repeating dead tactics or producing identical non-progressing errors.
	MembraneBreakStagnant
)

// MembraneDecision describes the gate decision for a single candidate output.
type MembraneDecision struct {
	Action        MembraneAction
	Digest        string
	Reason        string
	PivotGuidance string
}

// MembraneStats snapshots activity across a ProofMembrane's lifetime.
type MembraneStats struct {
	BlockedRepeats   int      `json:"blocked_repeats,omitempty"`
	StagnationBreaks int      `json:"stagnation_breaks,omitempty"`
	AbsorbedLemmas   []string `json:"absorbed_lemmas,omitempty"`
}

// AbsorbedSubclaim represents a closed, universally quantified `have` sub-claim
// extracted from a failed candidate proof for independent kernel verification.
type AbsorbedSubclaim struct {
	Name      string
	Statement string
	ProofBody string
}

type proofMembraneCtxKey struct{}

// WithProofMembrane attaches a shared ProofMembrane to ctx so callers like
// ProveWithTreeSearch preserve negative knowledge (rejected body digests and
// tested sub-claims) across branches without repeating dead ends.
func WithProofMembrane(ctx context.Context, m *ProofMembrane) context.Context {
	if m == nil {
		return ctx
	}
	return context.WithValue(ctx, proofMembraneCtxKey{}, m)
}

// ProofMembraneFromContext retrieves any ProofMembrane attached to ctx, or nil.
func ProofMembraneFromContext(ctx context.Context) *ProofMembrane {
	if ctx == nil {
		return nil
	}
	m, _ := ctx.Value(proofMembraneCtxKey{}).(*ProofMembrane)
	return m
}

// ProofMembrane is Noether's semi-permeable absorbing boundary for proof search.
//
// Selectively impermeable to noise and repetition:
//   - Canonicalizes every candidate proof body into a 256-bit SHA-256 content digest
//     (ignoring comments and cosmetic whitespace) and blocks repeated dead tactics
//     in 0ms before spawning Lean.
//   - Fingerprints Lean errors (stripping volatile file paths and line/column numbers)
//     and trips an early circuit breaker after MaxConsecutiveStalls non-progressing
//     attempts, emitting explicit `[MEMBRANE PIVOT]` guidance to switch strategies.
//
// Selectively permeable & absorbing:
//   - Extracts closed, universally quantified `have <id> : ∀ ... := by ...` sub-claims
//     from failed proof attempts, independently verifies them with Lean 4 + `#print axioms`,
//     and absorbs valid ones directly into LemmaLibrary and StrategyMemory so partial
//     progress is never wasted.
type ProofMembrane struct {
	mu                   sync.Mutex
	MaxConsecutiveStalls int
	MaxAbsorbPerAttempt  int

	seenBodies         map[string]string
	rejectedSnippets   []string
	seenSubclaims      map[string]bool
	lastErrFingerprint string
	consecutiveStalls  int
	blockedRepeats     int
	stagnationBreaks   int
	absorbedLemmas     []string
}

// NewProofMembrane creates a ProofMembrane with sensible anti-repetition defaults
// (2 consecutive stalls trip the breaker; up to 2 valid closed sub-claims absorbed
// per failed attempt).
func NewProofMembrane() *ProofMembrane {
	return &ProofMembrane{
		MaxConsecutiveStalls: 2,
		MaxAbsorbPerAttempt:  2,
		seenBodies:           make(map[string]string),
		seenSubclaims:        make(map[string]bool),
	}
}

func (m *ProofMembrane) maxStalls() int {
	if m.MaxConsecutiveStalls <= 0 {
		return 2
	}
	return m.MaxConsecutiveStalls
}

func (m *ProofMembrane) maxAbsorb() int {
	if m.MaxAbsorbPerAttempt <= 0 {
		return 2
	}
	return m.MaxAbsorbPerAttempt
}

// CanonicalBodyDigest strips comments, normalizes newlines/whitespace, and returns
// a 256-bit SHA-256 hex digest plus the canonical text so cosmetic edits cannot
// disguise repeated failing tactics.
func CanonicalBodyDigest(body string) (string, string) {
	norm := strings.ReplaceAll(body, "\r\n", "\n")
	if stripped, err := StripLeanComments(norm); err == nil {
		norm = stripped
	}
	rawLines := strings.Split(norm, "\n")
	lines := make([]string, 0, len(rawLines))
	for _, line := range rawLines {
		fields := strings.Fields(line)
		if len(fields) == 0 {
			continue
		}
		lines = append(lines, strings.Join(fields, " "))
	}
	canonical := strings.Join(lines, "\n")
	sum := sha256.Sum256([]byte(canonical))
	return hex.EncodeToString(sum[:]), canonical
}

var (
	reErrLeanFileLoc = regexp.MustCompile(`(?:<stdin>|[^\s:'"]+\.lean):\d+:\d+:`)
	reErrLeanPath    = regexp.MustCompile(`[^\s:'"]+\.lean`)
	reErrTmpPath     = regexp.MustCompile(`/(?:tmp|var/folders)/[^\s:'"]+`)
)

// NormalizeLeanErrorFingerprint strips volatile temp paths, line/column numbers,
// and extra whitespace from a Lean error so identical underlying failure modes
// map to the same fingerprint.
func NormalizeLeanErrorFingerprint(errMsg string) string {
	s := strings.TrimSpace(strings.ReplaceAll(errMsg, "\r\n", "\n"))
	if s == "" {
		return ""
	}
	// Drop any previous membrane banner before fingerprinting the underlying error.
	if idx := strings.Index(s, "\nRaw error:\n"); idx >= 0 {
		s = strings.TrimSpace(s[idx+len("\nRaw error:\n"):])
	}
	s = reErrLeanFileLoc.ReplaceAllString(s, "<lean>:")
	s = reErrLeanPath.ReplaceAllString(s, "<lean>")
	s = reErrTmpPath.ReplaceAllString(s, "<tmp>")
	s = strings.Join(strings.Fields(s), " ")
	if len(s) > 240 {
		s = s[:240]
	}
	return s
}

func compactSnippet(canonical string) string {
	s := strings.Join(strings.Fields(canonical), " ")
	if len(s) > 60 {
		s = s[:57] + "..."
	}
	return s
}

// ScreenCandidate checks a candidate proof body before spawning Lean.
// If the canonical body was already rejected on this goal, Lean execution is
// skipped in 0ms; after MaxConsecutiveStalls repeats, the breaker trips early.
func (m *ProofMembrane) ScreenCandidate(body string) MembraneDecision {
	digest, _ := CanonicalBodyDigest(body)

	m.mu.Lock()
	defer m.mu.Unlock()

	prevFp, seen := m.seenBodies[digest]
	if !seen {
		return MembraneDecision{
			Action: MembraneAllow,
			Digest: digest,
		}
	}

	m.blockedRepeats++
	m.consecutiveStalls++

	rejected := strings.Join(m.rejectedSnippets, " | ")
	if rejected == "" {
		rejected = "(previous attempt)"
	}
	guidance := fmt.Sprintf(
		"[MEMBRANE PIVOT] Stop repeating: candidate proof matches an already-rejected attempt (prior error: %s). Do NOT repeat rejected tactics [%s]. Switch to a fundamentally different proof strategy (e.g., induction, case split, helper `have`, or an existing lemma).",
		prevFp, rejected,
	)

	if m.consecutiveStalls >= m.maxStalls() {
		m.stagnationBreaks++
		return MembraneDecision{
			Action:        MembraneBreakStagnant,
			Digest:        digest,
			Reason:        "stagnant_repeat_body",
			PivotGuidance: guidance,
		}
	}
	return MembraneDecision{
		Action:        MembraneBlockRepeatBody,
		Digest:        digest,
		Reason:        "duplicate_candidate_body",
		PivotGuidance: guidance,
	}
}

// RecordOutcome absorbs the verified pass/fail outcome of a Lean attempt and
// detects error-fingerprint stagnation when distinct bodies keep hitting the
// exact same underlying Lean error without making progress.
func (m *ProofMembrane) RecordOutcome(body string, proved bool, errMsg string) (stagnant bool, pivotGuidance string) {
	if proved {
		m.mu.Lock()
		m.consecutiveStalls = 0
		m.lastErrFingerprint = ""
		m.mu.Unlock()
		return false, ""
	}

	digest, canonical := CanonicalBodyDigest(body)
	errFp := NormalizeLeanErrorFingerprint(errMsg)

	m.mu.Lock()
	defer m.mu.Unlock()

	if _, exists := m.seenBodies[digest]; !exists {
		m.seenBodies[digest] = errFp
		if snip := compactSnippet(canonical); snip != "" && len(m.rejectedSnippets) < 6 {
			m.rejectedSnippets = append(m.rejectedSnippets, snip)
		}
	}

	if errFp != "" && errFp == m.lastErrFingerprint {
		m.consecutiveStalls++
		guidance := fmt.Sprintf(
			"[MEMBRANE PIVOT] Stop repeating: Lean returned the exact same error (%s) again with no forward progress. Abandon this tactic family and try a fundamentally different approach.",
			errFp,
		)
		if m.consecutiveStalls >= m.maxStalls() {
			m.stagnationBreaks++
			return true, guidance
		}
		return false, guidance
	}

	m.lastErrFingerprint = errFp
	m.consecutiveStalls = 0
	return false, ""
}

// NoteProgress resets the consecutive-stall counter (for example after the
// membrane absorbs a newly verified helper lemma from a partial proof).
func (m *ProofMembrane) NoteProgress() {
	m.mu.Lock()
	defer m.mu.Unlock()
	m.consecutiveStalls = 0
}

// ResetBranchStalls resets per-branch stall counters when TreeSearch switches
// to a new strategy branch, while keeping seenBodies and seenSubclaims so dead
// tactics from earlier branches are never re-run in Lean.
func (m *ProofMembrane) ResetBranchStalls() {
	m.mu.Lock()
	defer m.mu.Unlock()
	m.consecutiveStalls = 0
	m.lastErrFingerprint = ""
}

// Stats returns a thread-safe snapshot of membrane counters and absorbed lemmas.
func (m *ProofMembrane) Stats() MembraneStats {
	m.mu.Lock()
	defer m.mu.Unlock()
	var abs []string
	if len(m.absorbedLemmas) > 0 {
		abs = make([]string, len(m.absorbedLemmas))
		copy(abs, m.absorbedLemmas)
	}
	return MembraneStats{
		BlockedRepeats:   m.blockedRepeats,
		StagnationBreaks: m.stagnationBreaks,
		AbsorbedLemmas:   abs,
	}
}

var reHaveHeader = regexp.MustCompile(`^(\s*)have\s+([A-Za-z_][A-Za-z0-9_]*)\s*:\s*(.+?)\s*:=\s*by(?:\s+(.*))?$`)

func leadingSpaces(line string) int {
	n := 0
	for i := 0; i < len(line); i++ {
		if line[i] == ' ' {
			n++
		} else if line[i] == '\t' {
			n += 2
		} else {
			break
		}
	}
	return n
}

func isTrivialAbsorbStatement(stmt string) bool {
	s := strings.TrimSpace(stmt)
	if len(s) < 10 {
		return true
	}
	// Require universal quantification so only genuinely reusable theorems (never
	// local-variable-bound steps or trivial ground arithmetic) are absorbed.
	if !strings.HasPrefix(s, "∀") && !strings.HasPrefix(s, "forall ") && !strings.HasPrefix(s, "forall(") {
		return true
	}
	// Reject trivial `∀ x : T, x = x` or `∀ x : T, True`.
	_, body := splitLeadingForallPrefix(s)
	body = strings.TrimSpace(body)
	if body == "" || body == "True" {
		return true
	}
	if parts := strings.Split(body, "="); len(parts) == 2 {
		if strings.TrimSpace(parts[0]) == strings.TrimSpace(parts[1]) {
			return true
		}
	}
	return false
}

// ExtractClosedHaveSubclaims scans a candidate Lean proof body for universally
// quantified `have <name> : ∀ ... := by ...` sub-proofs that pass lexical
// statement and anti-cheat validation.
func ExtractClosedHaveSubclaims(body string, maxCount int) []AbsorbedSubclaim {
	if maxCount <= 0 {
		maxCount = 2
	}
	norm := strings.ReplaceAll(body, "\r\n", "\n")
	lines := strings.Split(norm, "\n")

	var out []AbsorbedSubclaim
	seenStmts := make(map[string]bool)

	for i := 0; i < len(lines) && len(out) < maxCount; i++ {
		m := reHaveHeader.FindStringSubmatch(lines[i])
		if m == nil {
			continue
		}
		baseIndent := leadingSpaces(m[1])
		ident := strings.TrimSpace(m[2])
		stmt := strings.TrimSpace(m[3])
		inlineBody := strings.TrimSpace(m[4])

		if ValidateLeanIdent(ident) != nil || ValidateLeanStatement(stmt) != nil {
			continue
		}
		if isTrivialAbsorbStatement(stmt) {
			continue
		}

		// Collect indented tactic block following `:= by`.
		var blockLines []string
		if inlineBody != "" {
			blockLines = append(blockLines, inlineBody)
		}
		j := i + 1
		minIndent := -1
		var indented []string
		for j < len(lines) {
			ln := lines[j]
			if strings.TrimSpace(ln) == "" {
				if len(indented) > 0 {
					indented = append(indented, "")
				}
				j++
				continue
			}
			ind := leadingSpaces(ln)
			if ind <= baseIndent {
				break
			}
			if minIndent < 0 || ind < minIndent {
				minIndent = ind
			}
			indented = append(indented, ln)
			j++
		}
		// Trim trailing blank lines from indented block.
		for len(indented) > 0 && strings.TrimSpace(indented[len(indented)-1]) == "" {
			indented = indented[:len(indented)-1]
		}
		for _, ln := range indented {
			if strings.TrimSpace(ln) == "" {
				continue
			}
			// Dedent by minIndent characters (spaces/tabs).
			cut := 0
			col := 0
			for cut < len(ln) && col < minIndent {
				if ln[cut] == '\t' {
					col += 2
				} else if ln[cut] == ' ' {
					col++
				} else {
					break
				}
				cut++
			}
			blockLines = append(blockLines, strings.TrimRight(ln[cut:], " \t"))
		}

		subBody := strings.TrimSpace(strings.Join(blockLines, "\n"))
		if subBody == "" {
			continue
		}
		if VerifyCandidateProofBody(subBody) != nil {
			continue
		}
		stmtKey := normalizeStatementKey(stmt)
		if seenStmts[stmtKey] {
			continue
		}
		seenStmts[stmtKey] = true
		out = append(out, AbsorbedSubclaim{
			Name:      ident,
			Statement: stmt,
			ProofBody: subBody,
		})
	}
	return out
}

// AbsorbFailedAttemptNutrients inspects a failed proof body for self-contained
// universally quantified `have` sub-claims, independently verifies each through
// Lean 4 + `#print axioms` anti-cheat, and commits verified sub-claims into lib.
// Returns the names of any newly absorbed lemmas.
func (m *ProofMembrane) AbsorbFailedAttemptNutrients(
	conj LeanConjecture,
	failedBody string,
	lib *LemmaLibrary,
	obs LeanAttemptObserver,
	leanBin, outDir, preamble, cachedMod, cachedDir string,
) []string {
	if lib == nil || leanBin == "" || outDir == "" {
		return nil
	}
	// Fast path: skip parsing when no `have` keyword appears in failedBody.
	if !strings.Contains(failedBody, "have ") {
		return nil
	}
	maxProbes := m.maxAbsorb()
	subclaims := ExtractClosedHaveSubclaims(failedBody, maxProbes*3)
	if len(subclaims) == 0 {
		return nil
	}

	targetKey := normalizeStatementKey(conj.Statement)
	existingStmts := make(map[string]bool)
	for _, l := range lib.All() {
		existingStmts[normalizeStatementKey(l.Statement)] = true
	}

	var absorbed []string
	probes := 0
	for _, sc := range subclaims {
		if probes >= maxProbes {
			break
		}
		sKey := normalizeStatementKey(sc.Statement)
		if sKey == targetKey || existingStmts[sKey] {
			continue
		}

		m.mu.Lock()
		if m.seenSubclaims[sKey] {
			m.mu.Unlock()
			continue
		}
		m.seenSubclaims[sKey] = true
		m.mu.Unlock()
		probes++

		// Choose a non-colliding valid Lean identifier.
		absName := conj.Name + "_abs_" + sc.Name
		if lib.Has(absName) {
			for suffix := 2; suffix <= 20; suffix++ {
				cand := fmt.Sprintf("%s_%d", absName, suffix)
				if !lib.Has(cand) {
					absName = cand
					break
				}
			}
		}
		if ValidateLeanIdent(absName) != nil || lib.Has(absName) {
			continue
		}

		subStart := time.Now()
		thmSrc := renderLeanTheorem(absName, sc.Statement, sc.ProofBody)
		subPreamble := EnsureCoreDefsFor(preamble, sc.Statement)
		checkSrc := subPreamble + thmSrc
		useCache := cachedMod != "" && subPreamble == preamble
		if useCache {
			checkSrc = "import " + cachedMod + "\n\n" + thmSrc
		}

		absPath := filepath.Join(outDir, absName+".lean")
		if err := os.WriteFile(absPath, []byte(checkSrc), 0o644); err != nil {
			continue
		}

		var out string
		var err error
		if useCache {
			out, err = RunLeanCheckWithLeanPath(leanBin, absPath, absName, cachedDir)
		} else {
			out, err = RunLeanCheck(leanBin, absPath, absName)
		}
		if err != nil {
			_ = os.Remove(absPath)
			continue
		}

		axiomLine, err := VerifyLeanAxiomOutput(out, absName)
		if err != nil {
			_ = os.Remove(absPath)
			continue
		}

		// Persist standalone self-contained .lean file for the absorbed theorem.
		if useCache {
			_ = os.WriteFile(absPath, []byte(subPreamble+thmSrc), 0o644)
		}

		lemma := VerifiedLemma{
			Name:       absName,
			Statement:  sc.Statement,
			Domain:     conj.Domain,
			ProofBody:  sc.ProofBody,
			Axioms:     axiomLine,
			LeanPath:   absPath,
			VerifiedAt: time.Now().UTC().Format(time.RFC3339),
			ElapsedMs:  time.Since(subStart).Milliseconds(),
		}
		if err := lib.Add(lemma); err != nil {
			_ = os.Remove(absPath)
			continue
		}

		existingStmts[sKey] = true
		absorbed = append(absorbed, absName)
		m.mu.Lock()
		m.absorbedLemmas = append(m.absorbedLemmas, absName)
		m.mu.Unlock()

		if obs != nil {
			obs.OnAttemptResult(LeanConjecture{
				Name:      absName,
				Statement: sc.Statement,
				Domain:    conj.Domain,
			}, sc.ProofBody, true, "")
		}
	}

	return absorbed
}
