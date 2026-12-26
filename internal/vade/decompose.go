package vade

import (
	"bytes"
	"context"
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"net/http"
	"strings"
	"time"
)

// LeanDecomposer proposes smaller helper sub-lemmas when direct proving fails.
type LeanDecomposer interface {
	Decompose(ctx context.Context, conj LeanConjecture, prior []VerifiedLemma, lastErr string) ([]LeanConjecture, error)
}

// DecomposeOptions tunes the auto-decomposition loop in ProveWithDecomposition.
type DecomposeOptions struct {
	DirectAttempts int // attempts before decomposing (default 2)
	MaxSubLemmas   int // max helper lemmas to attempt (default 3, hard cap 5)
	SubAttempts    int // max attempts per helper lemma (default 3)
}

func (o DecomposeOptions) normalized(mainMaxAttempts int) (direct, maxSubs, subAttempts int) {
	direct = o.DirectAttempts
	if direct <= 0 {
		direct = 2
	}
	if mainMaxAttempts > 0 && direct > mainMaxAttempts {
		direct = mainMaxAttempts
	}
	maxSubs = o.MaxSubLemmas
	if maxSubs <= 0 {
		maxSubs = 3
	}
	if maxSubs > 5 {
		maxSubs = 5
	}
	subAttempts = o.SubAttempts
	if subAttempts <= 0 {
		subAttempts = 3
	}
	return direct, maxSubs, subAttempts
}

// OfflinePatternDecomposer is a deterministic zero-key decomposer that splits
// top-level conjunctions (both ground and universally quantified) into two
// smaller helper lemmas (<name>_left and <name>_right) preserving leading binders.
type OfflinePatternDecomposer struct{}

// Decompose splits conj at a top-level `∧` or `/\` outside parentheses.
// Returns nil, nil when conj is not a top-level conjunction.
func (OfflinePatternDecomposer) Decompose(ctx context.Context, conj LeanConjecture, _ []VerifiedLemma, _ string) ([]LeanConjecture, error) {
	if err := ctx.Err(); err != nil {
		return nil, err
	}
	prefix, body := splitLeadingForallPrefix(conj.Statement)
	left, right, ok := splitTopLevelConjunction(body)
	if !ok {
		return nil, nil
	}
	leftStmt := strings.TrimSpace(prefix + left)
	rightStmt := strings.TrimSpace(prefix + right)
	if err := ValidateLeanStatement(leftStmt); err != nil {
		return nil, nil
	}
	if err := ValidateLeanStatement(rightStmt); err != nil {
		return nil, nil
	}
	return []LeanConjecture{
		{Name: conj.Name + "_left", Statement: leftStmt, Domain: conj.Domain},
		{Name: conj.Name + "_right", Statement: rightStmt, Domain: conj.Domain},
	}, nil
}

// splitLeadingForallPrefix splits leading `∀ ..., ` or `forall ..., ` quantifier
// prefixes (including chained quantifiers and parenthesized binders) from the body.
func splitLeadingForallPrefix(stmt string) (prefix, body string) {
	rest := strings.TrimSpace(stmt)
	var pref strings.Builder
	for {
		var after string
		switch {
		case strings.HasPrefix(rest, "∀"):
			after = rest[len("∀"):]
		case strings.HasPrefix(rest, "forall ") || strings.HasPrefix(rest, "forall("):
			after = rest[len("forall"):]
		default:
			return pref.String(), strings.TrimSpace(rest)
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
			return pref.String(), strings.TrimSpace(rest)
		}
		// Copy quantifier segment including the trailing comma and one space.
		qLen := len(rest) - len(after) + commaIdx + 1
		pref.WriteString(rest[:qLen])
		pref.WriteByte(' ')
		rest = strings.TrimSpace(rest[qLen:])
	}
}

// splitTopLevelConjunction finds the first `∧` or `/\` at parenthesis depth 0.
func splitTopLevelConjunction(body string) (left, right string, ok bool) {
	depth := 0
	for i := 0; i < len(body); {
		ch := body[i]
		if ch == '(' || ch == '[' || ch == '{' {
			depth++
			i++
			continue
		}
		if ch == ')' || ch == ']' || ch == '}' {
			if depth > 0 {
				depth--
			}
			i++
			continue
		}
		if depth == 0 {
			if strings.HasPrefix(body[i:], "∧") {
				l := strings.TrimSpace(body[:i])
				r := strings.TrimSpace(body[i+len("∧"):])
				if l != "" && r != "" {
					return l, r, true
				}
			}
			if strings.HasPrefix(body[i:], `/\`) {
				l := strings.TrimSpace(body[:i])
				r := strings.TrimSpace(body[i+2:])
				if l != "" && r != "" {
					return l, r, true
				}
			}
			// Do not split inside a top-level implication/biconditional or quantifier.
			if strings.HasPrefix(body[i:], "→") || strings.HasPrefix(body[i:], "->") ||
				strings.HasPrefix(body[i:], "↔") || strings.HasPrefix(body[i:], "<->") ||
				strings.HasPrefix(body[i:], "∃") || strings.HasPrefix(body[i:], "∀") ||
				hasQuantifierKeywordAt(body, i, "exists") || hasQuantifierKeywordAt(body, i, "forall") {
				return "", "", false
			}
		}
		i++
	}
	return "", "", false
}

func hasQuantifierKeywordAt(s string, i int, kw string) bool {
	if !strings.HasPrefix(s[i:], kw) {
		return false
	}
	if i > 0 {
		prev := s[i-1]
		if (prev >= 'a' && prev <= 'z') || (prev >= 'A' && prev <= 'Z') || (prev >= '0' && prev <= '9') || prev == '_' || prev == '\'' {
			return false
		}
	}
	end := i + len(kw)
	if end >= len(s) {
		return false
	}
	next := s[end]
	return next == ' ' || next == '\t' || next == '('
}

// HTTPChatLeanDecomposer queries an OpenAI-compatible chat completions endpoint
// for 1..MaxSubLemmas helper sub-lemmas using stdlib net/http.
type HTTPChatLeanDecomposer struct {
	BaseURL      string
	Model        string
	APIKey       string
	Timeout      time.Duration
	MaxSubLemmas int
}

// Decompose asks the LLM to propose helper Lean 4 lemmas as a JSON array and
// strictly filters out malformed, unsafe, or self-identical entries.
func (d *HTTPChatLeanDecomposer) Decompose(ctx context.Context, conj LeanConjecture, prior []VerifiedLemma, lastErr string) ([]LeanConjecture, error) {
	if strings.TrimSpace(d.BaseURL) == "" {
		return nil, errors.New("HTTPChatLeanDecomposer: BaseURL is required")
	}
	maxSubs := d.MaxSubLemmas
	if maxSubs <= 0 {
		maxSubs = 3
	}
	if maxSubs > 5 {
		maxSubs = 5
	}
	timeout := d.Timeout
	if timeout <= 0 {
		timeout = 30 * time.Second
	}

	var prompt strings.Builder
	fmt.Fprintf(&prompt, "Propose between 1 and %d smaller, TRUE, self-contained helper Lean 4 lemmas that help prove this theorem.\n", maxSubs)
	prompt.WriteString("Output ONLY a JSON array of objects: [{\"name\": \"valid_ident\", \"statement\": \"single_line_prop\"}].\n")
	prompt.WriteString("Rules: valid ASCII identifier names matching ^[A-Za-z_][A-Za-z0-9_]*$, single-line Lean 4 propositions without sorry/axiom/native_decide/comments, no repeating the target theorem itself.\n\n")
	if len(prior) > 0 {
		prompt.WriteString("Already verified lemmas (do not repeat these):\n")
		for _, l := range prior {
			fmt.Fprintf(&prompt, "- %s : %s\n", l.Name, l.Statement)
		}
		prompt.WriteByte('\n')
	}
	fmt.Fprintf(&prompt, "Target theorem:\ntheorem %s : %s\n", conj.Name, conj.Statement)
	if lastErr != "" {
		fmt.Fprintf(&prompt, "\nDirect proof attempts failed with:\n%s\n", lastErr)
	}

	reqBody := chatCompletionRequest{
		Model:       d.Model,
		Temperature: 0,
		Messages: []chatMessage{
			{Role: "system", Content: "You decompose hard Lean 4 theorems into smaller true helper lemmas. Output only valid JSON."},
			{Role: "user", Content: prompt.String()},
		},
	}
	payload, err := json.Marshal(reqBody)
	if err != nil {
		return nil, fmt.Errorf("HTTPChatLeanDecomposer marshal: %w", err)
	}

	endpoint := strings.TrimRight(d.BaseURL, "/")
	if !strings.HasSuffix(endpoint, "/chat/completions") {
		endpoint += "/chat/completions"
	}

	reqCtx, cancel := context.WithTimeout(ctx, timeout)
	defer cancel()

	req, err := http.NewRequestWithContext(reqCtx, http.MethodPost, endpoint, bytes.NewReader(payload))
	if err != nil {
		return nil, fmt.Errorf("HTTPChatLeanDecomposer request: %w", err)
	}
	req.Header.Set("Content-Type", "application/json")
	if d.APIKey != "" {
		req.Header.Set("Authorization", "Bearer "+d.APIKey)
	}

	client := &http.Client{Timeout: timeout}
	resp, err := client.Do(req)
	if err != nil {
		return nil, fmt.Errorf("HTTPChatLeanDecomposer do: %w", err)
	}
	defer resp.Body.Close()

	respBytes, err := io.ReadAll(io.LimitReader(resp.Body, 2*1024*1024))
	if err != nil {
		return nil, fmt.Errorf("HTTPChatLeanDecomposer read: %w", err)
	}
	if resp.StatusCode < 200 || resp.StatusCode >= 300 {
		return nil, fmt.Errorf("HTTPChatLeanDecomposer HTTP %d: %s", resp.StatusCode, strings.TrimSpace(string(respBytes)))
	}

	var parsed chatCompletionResponse
	if err := json.Unmarshal(respBytes, &parsed); err != nil {
		return nil, fmt.Errorf("HTTPChatLeanDecomposer decode: %w", err)
	}
	if parsed.Error != nil && parsed.Error.Message != "" {
		return nil, fmt.Errorf("HTTPChatLeanDecomposer API error: %s", parsed.Error.Message)
	}
	if len(parsed.Choices) == 0 {
		return nil, errors.New("HTTPChatLeanDecomposer: empty choices")
	}

	raw := stripMarkdownFences(parsed.Choices[0].Message.Content)
	var items []struct {
		Name      string `json:"name"`
		Statement string `json:"statement"`
	}
	if err := json.Unmarshal([]byte(raw), &items); err != nil {
		return nil, fmt.Errorf("HTTPChatLeanDecomposer invalid JSON array: %w", err)
	}

	targetNorm := strings.TrimSpace(conj.Statement)
	var out []LeanConjecture
	seen := make(map[string]bool)
	for _, it := range items {
		if len(out) >= maxSubs {
			break
		}
		name := strings.TrimSpace(it.Name)
		stmt := strings.TrimSpace(it.Statement)
		if name == "" || stmt == "" || name == conj.Name || seen[name] {
			continue
		}
		if stmt == targetNorm {
			continue
		}
		if ValidateLeanIdent(name) != nil || ValidateLeanStatement(stmt) != nil {
			continue
		}
		seen[name] = true
		out = append(out, LeanConjecture{
			Name:      name,
			Statement: stmt,
			Domain:    conj.Domain,
		})
	}
	return out, nil
}

// ProveWithDecomposition runs Stair 7 counterexample checking and direct proving first;
// only if direct attempts end UNKNOWN does it invoke decomposer to propose smaller helper
// lemmas, verify each (with counterexample checking ON so false helpers are refuted),
// commit proved helpers to lib, and re-attempt the main conjecture using them.
func ProveWithDecomposition(ctx context.Context, conj LeanConjecture, lib *LemmaLibrary, proposer LeanProposer, decomposer LeanDecomposer, leanBin, outDir string, opts DecomposeOptions) (*LeanProofOutcome, error) {
	start := time.Now()
	if err := ValidateLeanIdent(conj.Name); err != nil {
		return nil, err
	}
	if err := ValidateLeanStatement(conj.Statement); err != nil {
		return nil, err
	}

	mainMax := conj.MaxAttempts
	if mainMax <= 0 {
		mainMax = 4
	}
	directAttempts, maxSubs, subAttempts := opts.normalized(mainMax)

	// Phase 1: Direct attempt (includes Stair 7 Counterexample-First).
	directConj := conj
	directConj.MaxAttempts = directAttempts
	directOut, err := ProveConjectureLoop(ctx, directConj, lib, proposer, leanBin, outDir)
	if err != nil {
		return nil, err
	}
	if directOut.EpistemicStatus == "PROVED" || directOut.EpistemicStatus == "REFUTED" || decomposer == nil {
		return directOut, nil
	}

	// Phase 2: Propose helper sub-lemmas.
	var prior []VerifiedLemma
	if lib != nil {
		prior = lib.All()
	}
	subs, derr := decomposer.Decompose(ctx, conj, prior, directOut.LastError)
	if derr != nil {
		if directOut.LastError != "" {
			directOut.LastError += "; "
		}
		directOut.LastError += fmt.Sprintf("decompose error: %v", derr)
		directOut.ElapsedMs = time.Since(start).Milliseconds()
		return directOut, nil
	}

	targetNorm := strings.TrimSpace(conj.Statement)
	seenNames := map[string]bool{conj.Name: true}
	var validSubs []LeanConjecture
	for _, s := range subs {
		if len(validSubs) >= maxSubs {
			break
		}
		sName := strings.TrimSpace(s.Name)
		sStmt := strings.TrimSpace(s.Statement)
		if sName == "" || sStmt == "" || seenNames[sName] || sStmt == targetNorm {
			continue
		}
		if lib != nil && lib.Has(sName) {
			continue
		}
		if ValidateLeanIdent(sName) != nil || ValidateLeanStatement(sStmt) != nil {
			continue
		}
		seenNames[sName] = true
		validSubs = append(validSubs, LeanConjecture{
			Name:               sName,
			Statement:          sStmt,
			Domain:             s.Domain,
			MaxAttempts:        subAttempts,
			SkipCounterexample: false, // Always screen helper lemmas with Stair 7!
		})
	}
	if len(validSubs) == 0 {
		directOut.ElapsedMs = time.Since(start).Milliseconds()
		return directOut, nil
	}

	// Phase 3: Prove (or refute) each helper lemma into lib.
	var provedSubs []string
	var refutedSubs []string
	for _, sub := range validSubs {
		subOut, serr := ProveConjectureLoop(ctx, sub, lib, proposer, leanBin, outDir)
		if serr != nil {
			continue
		}
		if subOut.EpistemicStatus == "PROVED" && subOut.VerifiedByLean {
			provedSubs = append(provedSubs, sub.Name)
		} else if subOut.EpistemicStatus == "REFUTED" && subOut.VerifiedByLean {
			refutedSubs = append(refutedSubs, sub.Name)
		}
	}

	// Phase 4: Re-attempt the main conjecture with the new verified helpers in lib.Preamble().
	retryConj := conj
	retryConj.MaxAttempts = mainMax
	retryConj.SkipCounterexample = true // Main claim already passed Stair 7 in Phase 1.
	finalOut, err := ProveConjectureLoop(ctx, retryConj, lib, proposer, leanBin, outDir)
	if err != nil {
		return nil, err
	}
	finalOut.Decomposed = true
	finalOut.SubLemmas = provedSubs
	finalOut.RefutedSubLemmas = refutedSubs
	finalOut.AbsorbedLemmas = append(directOut.AbsorbedLemmas, finalOut.AbsorbedLemmas...)
	finalOut.BlockedRepeats += directOut.BlockedRepeats
	finalOut.Attempts += directOut.Attempts
	finalOut.ElapsedMs = time.Since(start).Milliseconds()
	return finalOut, nil
}
