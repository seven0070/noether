package vade

import (
	"bytes"
	"context"
	"crypto/sha256"
	"encoding/hex"
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"math"
	"math/big"
	"net/http"
	"os"
	"sort"
	"strconv"
	"strings"
	"unicode"
)

const (
	// BeamStatusCandidateUnverified marks any unverified proposer output.
	BeamStatusCandidateUnverified = "CANDIDATE_UNVERIFIED"
	// BeamStatusVerifiedByGate marks a candidate accepted by the configured gate.
	BeamStatusVerifiedByGate = "VERIFIED_BY_GATE"

	// ProposerLabelNotAnLLM clearly labels deterministic mock proposers.
	ProposerLabelNotAnLLM = "NOT_AN_LLM"
	// ProposerLabelUntestedLive marks external HTTP adapters not called live.
	ProposerLabelUntestedLive = "UNTESTED_LIVE"
)

// BeamCandidate is one proposed lemma emitted by a BeamProposer.
type BeamCandidate struct {
	ID            string   `json:"id"`
	Name          string   `json:"name"`
	Statement     string   `json:"statement"`
	Tactic        string   `json:"tactic"`
	LeanSource    string   `json:"lean_source,omitempty"`
	Score         float64  `json:"score"`
	Deps          []string `json:"deps,omitempty"`
	Status        string   `json:"status"`
	ProposerLabel string   `json:"proposer_label"`
}

// ComputeBeamCandidateID computes a deterministic short SHA-256 ID.
func ComputeBeamCandidateID(statement, tactic string) string {
	sum := sha256.Sum256([]byte(statement + "|" + tactic))
	return hex.EncodeToString(sum[:])[:12]
}

// BeamProposer generates candidate lemmas given a goal and previously verified context.
type BeamProposer interface {
	Label() string
	Propose(ctx context.Context, goal string, verifiedContext []BeamCandidate) ([]BeamCandidate, error)
}

// PolyWitness records the smallest integer counterexample where LHS != RHS.
type PolyWitness struct {
	Var   string `json:"var"`
	Value int64  `json:"value"`
	LHS   string `json:"lhs"`
	RHS   string `json:"rhs"`
}

// BeamGateVerdict is the result of evaluating a candidate against a BeamGate.
type BeamGateVerdict struct {
	Passed  bool         `json:"passed"`
	Reason  string       `json:"reason"`
	Witness *PolyWitness `json:"witness,omitempty"`
}

// BeamGate checks a candidate lemma before it may enter the verified beam context.
type BeamGate interface {
	Verify(ctx context.Context, cand BeamCandidate) BeamGateVerdict
}

// BeamRecord captures a single gated candidate inside a BeamSearchReport.
type BeamRecord struct {
	Candidate BeamCandidate `json:"candidate"`
	Goal      string        `json:"goal"`
	Verdict   BeamGateVerdict `json:"verdict"`
	Depth     int           `json:"depth"`
}

// BeamSearchOptions controls beam width, branching factor, and goal sequence.
type BeamSearchOptions struct {
	Goals           []string
	BeamWidth       int
	BranchingFactor int
}

// BeamSearchReport summarizes a gated beam search run.
type BeamSearchReport struct {
	ProposerLabel string         `json:"proposer_label"`
	Tried         int            `json:"tried"`
	Kept          int            `json:"kept"`
	Killed        int            `json:"killed"`
	KillRate      float64        `json:"kill_rate"`
	ChainDepth    int            `json:"chain_depth"`
	VerifiedChain []BeamRecord   `json:"verified_chain"`
	Rejected      []BeamRecord   `json:"rejected"`
	KillReasons   map[string]int `json:"kill_reasons"`
	ContextIDs    []string       `json:"context_ids"`
}

// RunGatedBeamSearch runs beam search with a verifier gate at every level.
// Only verified candidates may enter context and parent the next level.
func RunGatedBeamSearch(ctx context.Context, proposer BeamProposer, gate BeamGate, opts BeamSearchOptions) (*BeamSearchReport, error) {
	if proposer == nil {
		return nil, errors.New("vade: beam search requires non-nil proposer")
	}
	if gate == nil {
		return nil, errors.New("vade: beam search requires non-nil gate")
	}
	width := opts.BeamWidth
	if width <= 0 {
		width = 3
	}
	rep := &BeamSearchReport{
		ProposerLabel: proposer.Label(),
		VerifiedChain: make([]BeamRecord, 0),
		Rejected:      make([]BeamRecord, 0),
		KillReasons:   make(map[string]int),
		ContextIDs:    make([]string, 0),
	}
	verifiedCtx := make([]BeamCandidate, 0)
	depthOf := make(map[string]int)
	seen := make(map[string]bool)

	for _, goal := range opts.Goals {
		cands, err := proposer.Propose(ctx, goal, verifiedCtx)
		if err != nil {
			return nil, fmt.Errorf("vade: proposer error on goal %q: %w", goal, err)
		}
		sort.SliceStable(cands, func(i, j int) bool {
			return cands[i].Score > cands[j].Score
		})
		if opts.BranchingFactor > 0 && len(cands) > opts.BranchingFactor {
			cands = cands[:opts.BranchingFactor]
		}
		levelWinners := make([]BeamCandidate, 0)
		for _, c := range cands {
			if c.ID == "" {
				c.ID = ComputeBeamCandidateID(c.Statement, c.Tactic)
			}
			if c.ProposerLabel == "" {
				c.ProposerLabel = proposer.Label()
			}
			if seen[c.Statement] {
				continue
			}
			seen[c.Statement] = true
			rep.Tried++
			verdict := gate.Verify(ctx, c)
			depth := 1
			for _, dep := range c.Deps {
				if d := depthOf[dep] + 1; d > depth {
					depth = d
				}
			}
			if verdict.Passed {
				c.Status = BeamStatusVerifiedByGate
				depthOf[c.ID] = depth
				levelWinners = append(levelWinners, c)
				rep.VerifiedChain = append(rep.VerifiedChain, BeamRecord{
					Candidate: c,
					Goal:      goal,
					Verdict:   verdict,
					Depth:     depth,
				})
				if depth > rep.ChainDepth {
					rep.ChainDepth = depth
				}
			} else {
				c.Status = BeamStatusCandidateUnverified
				key := strings.SplitN(strings.SplitN(verdict.Reason, ":", 2)[0], " at ", 2)[0]
				rep.KillReasons[key]++
				rep.Rejected = append(rep.Rejected, BeamRecord{
					Candidate: c,
					Goal:      goal,
					Verdict:   verdict,
					Depth:     depth,
				})
			}
		}
		sort.SliceStable(levelWinners, func(i, j int) bool {
			return levelWinners[i].Score > levelWinners[j].Score
		})
		if len(levelWinners) > width {
			levelWinners = levelWinners[:width]
		}
		verifiedCtx = append(verifiedCtx, levelWinners...)
	}

	rep.Kept = len(rep.VerifiedChain)
	rep.Killed = len(rep.Rejected)
	if rep.Tried > 0 {
		rep.KillRate = math.Round(float64(rep.Killed)/float64(rep.Tried)*10000) / 10000
	}
	for _, c := range verifiedCtx {
		rep.ContextIDs = append(rep.ContextIDs, c.ID)
	}
	return rep, nil
}

// ---------------------------------------------------------------- deterministic adversarial chain

// DeterministicChainProposer is a deterministic mock (labelled NOT_AN_LLM)
// generating a depth-4 compounding chain where each level emits 1 true lemma
// (score 0.80) and 2 plausible-but-false adversarial candidates (score 0.94..0.99).
type DeterministicChainProposer struct{}

// Label returns ProposerLabelNotAnLLM.
func (DeterministicChainProposer) Label() string { return ProposerLabelNotAnLLM }

type chainTemplate struct {
	name      string
	statement string
	tactic    string
	score     float64
	leanBody  string
}

var deterministicChainLevels = map[string][]chainTemplate{
	"chain1": {
		{
			name:      "ChainLemma1",
			statement: "forall n, (n + 1) ^ 2 = n ^ 2 + 2 * n + 1",
			tactic:    "omega_poly",
			score:     0.80,
			leanBody:  "theorem chain_lemma_1 (n : Nat) : (n + 1) * (n + 1) = n * n + 2 * n + 1 := by simp [Nat.mul_add, Nat.add_mul]; omega",
		},
		{
			name:      "ChainTrap1A",
			statement: "forall n, (n + 1) ^ 2 = n ^ 2 + 1",
			tactic:    "simp",
			score:     0.99,
			leanBody:  "theorem chain_trap_1a (n : Nat) : (n + 1) * (n + 1) = n * n + 1 := by omega",
		},
		{
			name:      "ChainTrap1B",
			statement: "forall n, n ^ 2 + n = n ^ 2",
			tactic:    "simp",
			score:     0.97,
			leanBody:  "theorem chain_trap_1b (n : Nat) : n * n + n = n * n := by omega",
		},
	},
	"chain2": {
		{
			name:      "ChainLemma2",
			statement: "forall n, (n + 1) ^ 3 = n ^ 3 + 3 * n ^ 2 + 3 * n + 1",
			tactic:    "omega_poly",
			score:     0.80,
			leanBody:  "theorem chain_lemma_2 (n : Nat) : (n + 1) * ((n + 1) * (n + 1)) = n * n * n + 3 * n * n + 3 * n + 1 := by rw [chain_lemma_1 n]; grind",
		},
		{
			name:      "ChainTrap2A",
			statement: "forall n, (n + 1) ^ 3 = n ^ 3 + 1",
			tactic:    "simp",
			score:     0.99,
			leanBody:  "theorem chain_trap_2a (n : Nat) : (n + 1) * (n + 1) * (n + 1) = n * n * n + 1 := by omega",
		},
		{
			name:      "ChainTrap2B",
			statement: "forall n, 2 * n + 2 = 2 * (n + 2)",
			tactic:    "simp",
			score:     0.96,
			leanBody:  "theorem chain_trap_2b (n : Nat) : 2 * n + 2 = 2 * (n + 2) := by omega",
		},
	},
	"chain3": {
		{
			name:      "ChainLemma3",
			statement: "forall n, (n + 2) ^ 2 = n ^ 2 + 4 * n + 4",
			tactic:    "omega_poly",
			score:     0.80,
			leanBody:  "theorem chain_lemma_3 (n : Nat) : (n + 2) * (n + 2) = n * n + 4 * n + 4 := by have h := chain_lemma_1 (n + 1); grind",
		},
		{
			name:      "ChainTrap3A",
			statement: "forall n, (n + 2) ^ 2 = n ^ 2 + 4",
			tactic:    "simp",
			score:     0.99,
			leanBody:  "theorem chain_trap_3a (n : Nat) : (n + 2) * (n + 2) = n * n + 4 := by omega",
		},
		{
			name:      "ChainTrap3B",
			statement: "forall n, n / 2 + n / 2 = n + 1",
			tactic:    "simp",
			score:     0.95,
			leanBody:  "theorem chain_trap_3b (n : Nat) : n / 2 + n / 2 = n + 1 := by omega",
		},
	},
	"chain4": {
		{
			name:      "ChainLemma4",
			statement: "forall n, (n + 1) ^ 4 = n ^ 4 + 4 * n ^ 3 + 6 * n ^ 2 + 4 * n + 1",
			tactic:    "omega_poly",
			score:     0.80,
			leanBody:  "theorem chain_lemma_4 (n : Nat) : (n + 1) * ((n + 1) * ((n + 1) * (n + 1))) = n * n * n * n + 4 * n * n * n + 6 * n * n + 4 * n + 1 := by rw [chain_lemma_2 n]; grind",
		},
		{
			name:      "ChainTrap4A",
			statement: "forall n, (n + 1) ^ 4 = n ^ 4 + 1",
			tactic:    "simp",
			score:     0.99,
			leanBody:  "theorem chain_trap_4a (n : Nat) : (n + 1) * (n + 1) * (n + 1) * (n + 1) = n * n * n * n + 1 := by omega",
		},
		{
			name:      "ChainTrap4B",
			statement: "forall n, (n - 1) ^ 2 = n ^ 2 - 2 * n - 1",
			tactic:    "simp",
			score:     0.94,
			leanBody:  "theorem chain_trap_4b (n : Nat) : (n - 1) * (n - 1) = n * n - 2 * n - 1 := by omega",
		},
	},
}

// DefaultChainGoals returns the 4-level compounding goal sequence.
func DefaultChainGoals() []string {
	return []string{"chain1", "chain2", "chain3", "chain4"}
}

// Propose emits 1 true lemma and 2 higher-scored false candidates per chain level.
func (p DeterministicChainProposer) Propose(_ context.Context, goal string, verifiedContext []BeamCandidate) ([]BeamCandidate, error) {
	deps := make([]string, 0, len(verifiedContext))
	imports := make([]string, 0, len(verifiedContext))
	for _, vc := range verifiedContext {
		deps = append(deps, vc.ID)
		if vc.Name != "" {
			imports = append(imports, "import NoetherLib."+vc.Name)
		}
	}
	rows, ok := deterministicChainLevels[goal]
	if !ok {
		return []BeamCandidate{{
			ID:            ComputeBeamCandidateID("goal: "+goal, "sorry"),
			Name:          "UnknownGoal",
			Statement:     "goal: " + goal,
			Tactic:        "sorry",
			Score:         0.1,
			Deps:          deps,
			Status:        BeamStatusCandidateUnverified,
			ProposerLabel: p.Label(),
		}}, nil
	}
	out := make([]BeamCandidate, 0, len(rows))
	importHeader := ""
	if len(imports) > 0 {
		importHeader = strings.Join(imports, "\n") + "\n\n"
	}
	for _, r := range rows {
		out = append(out, BeamCandidate{
			ID:            ComputeBeamCandidateID(r.statement, r.tactic),
			Name:          r.name,
			Statement:     r.statement,
			Tactic:        r.tactic,
			LeanSource:    importHeader + r.leanBody + "\n",
			Score:         r.score,
			Deps:          append([]string{}, deps...),
			Status:        BeamStatusCandidateUnverified,
			ProposerLabel: p.Label(),
		})
	}
	return out, nil
}

// ---------------------------------------------------------------- OpenAI-compatible adapter (UNTESTED_LIVE)

// HTTPJSONSender sends an HTTP POST JSON request and returns decoded JSON bytes.
// Injectable so OpenAICompatBeamProposer is 100% testable offline.
type HTTPJSONSender func(ctx context.Context, endpoint string, payload []byte, headers map[string]string) ([]byte, error)

// OpenAICompatBeamProposer reads endpoint/model/api-key strictly from environment
// variables (NOETHER_LLM_ENDPOINT, NOETHER_LLM_MODEL, NOETHER_LLM_API_KEY).
// Never logs, prints, or exposes the API key in String()/GoString().
type OpenAICompatBeamProposer struct {
	endpoint string
	model    string
	apiKey   string
	sender   HTTPJSONSender
}

// NewOpenAICompatBeamProposerFromEnv constructs an OpenAI-compatible proposer from env.
func NewOpenAICompatBeamProposerFromEnv(env map[string]string, sender HTTPJSONSender) *OpenAICompatBeamProposer {
	lookup := func(k string) string {
		if env != nil {
			return env[k]
		}
		return os.Getenv(k)
	}
	return &OpenAICompatBeamProposer{
		endpoint: strings.TrimSpace(lookup("NOETHER_LLM_ENDPOINT")),
		model:    strings.TrimSpace(lookup("NOETHER_LLM_MODEL")),
		apiKey:   strings.TrimSpace(lookup("NOETHER_LLM_API_KEY")),
		sender:   sender,
	}
}

// Label returns ProposerLabelUntestedLive.
func (*OpenAICompatBeamProposer) Label() string { return ProposerLabelUntestedLive }

// String strictly redacts the API key.
func (p *OpenAICompatBeamProposer) String() string {
	keyState := "unset"
	if p.apiKey != "" {
		keyState = "set"
	}
	return fmt.Sprintf("OpenAICompatBeamProposer(endpoint=%q, model=%q, key=%s, label=%s)",
		p.endpoint, p.model, keyState, p.Label())
}

// GoString strictly redacts the API key.
func (p *OpenAICompatBeamProposer) GoString() string { return p.String() }

func (p *OpenAICompatBeamProposer) defaultSender(ctx context.Context, endpoint string, payload []byte, headers map[string]string) ([]byte, error) {
	req, err := http.NewRequestWithContext(ctx, http.MethodPost, endpoint, bytes.NewReader(payload))
	if err != nil {
		return nil, err
	}
	req.Header.Set("Content-Type", "application/json")
	for k, v := range headers {
		req.Header.Set(k, v)
	}
	client := &http.Client{}
	resp, err := client.Do(req)
	if err != nil {
		return nil, err
	}
	defer resp.Body.Close()
	body, err := io.ReadAll(io.LimitReader(resp.Body, 4<<20))
	if err != nil {
		return nil, err
	}
	if resp.StatusCode < 200 || resp.StatusCode >= 300 {
		return nil, fmt.Errorf("vade: proposer HTTP %d", resp.StatusCode)
	}
	return body, nil
}

// Propose sends a /chat/completions request (or calls injected sender) and parses JSON-line candidates.
func (p *OpenAICompatBeamProposer) Propose(ctx context.Context, goal string, verifiedContext []BeamCandidate) ([]BeamCandidate, error) {
	if p.endpoint == "" || p.model == "" || p.apiKey == "" {
		return nil, errors.New("vade: set NOETHER_LLM_ENDPOINT, NOETHER_LLM_MODEL, and NOETHER_LLM_API_KEY")
	}
	ctxLines := make([]string, 0, len(verifiedContext))
	deps := make([]string, 0, len(verifiedContext))
	for _, vc := range verifiedContext {
		ctxLines = append(ctxLines, vc.Statement)
		deps = append(deps, vc.ID)
	}
	reqBody := map[string]any{
		"model": p.model,
		"messages": []map[string]string{
			{
				"role":    "system",
				"content": `Propose lemma candidates as JSON lines: {"statement": "...", "tactic": "...", "score": 0.0}`,
			},
			{
				"role":    "user",
				"content": fmt.Sprintf("Goal: %s\nVerified context:\n%s", goal, strings.Join(ctxLines, "\n")),
			},
		},
		"temperature": 0.2,
	}
	payload, err := json.Marshal(reqBody)
	if err != nil {
		return nil, err
	}
	sender := p.sender
	if sender == nil {
		sender = p.defaultSender
	}
	url := strings.TrimRight(p.endpoint, "/") + "/chat/completions"
	raw, err := sender(ctx, url, payload, map[string]string{"Authorization": "Bearer " + p.apiKey})
	if err != nil {
		return nil, err
	}
	var resp struct {
		Choices []struct {
			Message struct {
				Content string `json:"content"`
			} `json:"message"`
		} `json:"choices"`
	}
	if err := json.Unmarshal(raw, &resp); err != nil {
		return nil, fmt.Errorf("vade: decode proposer response: %w", err)
	}
	if len(resp.Choices) == 0 {
		return nil, errors.New("vade: proposer returned no choices")
	}
	out := make([]BeamCandidate, 0)
	for _, line := range strings.Split(resp.Choices[0].Message.Content, "\n") {
		line = strings.Trim(strings.TrimSpace(line), "`")
		if !strings.HasPrefix(line, "{") {
			continue
		}
		var rec struct {
			Name      string  `json:"name"`
			Statement string  `json:"statement"`
			Tactic    string  `json:"tactic"`
			Score     float64 `json:"score"`
		}
		if err := json.Unmarshal([]byte(line), &rec); err != nil {
			continue
		}
		if strings.TrimSpace(rec.Statement) == "" {
			continue
		}
		if rec.Score == 0 {
			rec.Score = 0.5
		}
		out = append(out, BeamCandidate{
			ID:            ComputeBeamCandidateID(rec.Statement, rec.Tactic),
			Name:          rec.Name,
			Statement:     rec.Statement,
			Tactic:        rec.Tactic,
			Score:         rec.Score,
			Deps:          append([]string{}, deps...),
			Status:        BeamStatusCandidateUnverified,
			ProposerLabel: p.Label(),
		})
	}
	return out, nil
}

// ---------------------------------------------------------------- Exact rational polynomial identity gate

// ExactPolyIdentityGate verifies univariate polynomial identities over Q
// (math/big.Rat) using a safe recursive-descent parser (+ - * / ^0..12).
// Pass = exact zero-polynomial difference. Fail = smallest integer witness.
type ExactPolyIdentityGate struct{}

// Verify checks a candidate statement of shape "forall <v>, LHS = RHS".
func (ExactPolyIdentityGate) Verify(_ context.Context, cand BeamCandidate) BeamGateVerdict {
	tl := strings.ToLower(cand.Tactic)
	if strings.Contains(tl, "sorry") || strings.Contains(tl, "admit") {
		return BeamGateVerdict{Passed: false, Reason: "sorry is not a proof"}
	}
	stmt := strings.TrimSpace(cand.Statement)
	if !strings.HasPrefix(stmt, "forall ") {
		return BeamGateVerdict{Passed: false, Reason: "statement shape not checkable by exact poly gate"}
	}
	rest := strings.TrimPrefix(stmt, "forall ")
	comma := strings.IndexByte(rest, ',')
	if comma <= 0 {
		return BeamGateVerdict{Passed: false, Reason: "statement shape not checkable by exact poly gate"}
	}
	varName := strings.TrimSpace(rest[:comma])
	if !isAllowedPolyVar(varName) {
		return BeamGateVerdict{Passed: false, Reason: fmt.Sprintf("uncheckable: unsupported variable %q", varName)}
	}
	body := rest[comma+1:]
	eq := strings.IndexByte(body, '=')
	if eq < 0 {
		return BeamGateVerdict{Passed: false, Reason: "statement shape not checkable by exact poly gate"}
	}
	lhsStr := strings.TrimSpace(body[:eq])
	rhsStr := strings.TrimSpace(body[eq+1:])
	if strings.ContainsRune(rhsStr, '=') {
		return BeamGateVerdict{Passed: false, Reason: "uncheckable: multiple '=' signs"}
	}

	lhsPoly, err := parseExactPoly(lhsStr, varName)
	if err != nil {
		return BeamGateVerdict{Passed: false, Reason: "uncheckable: " + err.Error()}
	}
	rhsPoly, err := parseExactPoly(rhsStr, varName)
	if err != nil {
		return BeamGateVerdict{Passed: false, Reason: "uncheckable: " + err.Error()}
	}
	diff := polySub(lhsPoly, rhsPoly)
	if len(diff) == 0 {
		return BeamGateVerdict{
			Passed: true,
			Reason: "exact polynomial identity (coefficients equal over Q)",
		}
	}
	// Search smallest integer counterexample witness in 0, 1, -1, 2, -2, ..., 200, -200.
	for n := int64(0); n <= 200; n++ {
		xs := []int64{n}
		if n > 0 {
			xs = append(xs, -n)
		}
		for _, x := range xs {
			if polyEvalRat(diff, x).Sign() != 0 {
				lv := polyEvalRat(lhsPoly, x).RatString()
				rv := polyEvalRat(rhsPoly, x).RatString()
				return BeamGateVerdict{
					Passed: false,
					Reason: fmt.Sprintf("counterexample at %s=%d", varName, x),
					Witness: &PolyWitness{
						Var:   varName,
						Value: x,
						LHS:   lv,
						RHS:   rv,
					},
				}
			}
		}
	}
	return BeamGateVerdict{Passed: false, Reason: "nonzero polynomial, no small witness found"}
}

func isAllowedPolyVar(v string) bool {
	switch v {
	case "n", "x", "y", "k", "a", "b":
		return true
	default:
		return false
	}
}

type bpRatPoly map[int]*big.Rat

func polyNormalize(p bpRatPoly) bpRatPoly {
	out := make(bpRatPoly, len(p))
	for d, c := range p {
		if c != nil && c.Sign() != 0 {
			out[d] = new(big.Rat).Set(c)
		}
	}
	return out
}

func polyAdd(a, b bpRatPoly) bpRatPoly {
	out := polyNormalize(a)
	for d, c := range b {
		if c == nil || c.Sign() == 0 {
			continue
		}
		if cur, ok := out[d]; ok {
			cur.Add(cur, c)
			if cur.Sign() == 0 {
				delete(out, d)
			}
		} else {
			out[d] = new(big.Rat).Set(c)
		}
	}
	return out
}

func polySub(a, b bpRatPoly) bpRatPoly {
	neg := make(bpRatPoly, len(b))
	for d, c := range b {
		if c != nil && c.Sign() != 0 {
			neg[d] = new(big.Rat).Neg(c)
		}
	}
	return polyAdd(a, neg)
}

func polyMul(a, b bpRatPoly) bpRatPoly {
	out := make(bpRatPoly)
	for d1, c1 := range a {
		for d2, c2 := range b {
			prod := new(big.Rat).Mul(c1, c2)
			d := d1 + d2
			if cur, ok := out[d]; ok {
				cur.Add(cur, prod)
			} else {
				out[d] = prod
			}
		}
	}
	return polyNormalize(out)
}

func polyPow(base bpRatPoly, exp int) bpRatPoly {
	res := bpRatPoly{0: big.NewRat(1, 1)}
	for i := 0; i < exp; i++ {
		res = polyMul(res, base)
	}
	return res
}

func polyEvalRat(p bpRatPoly, x int64) *big.Rat {
	sum := big.NewRat(0, 1)
	xr := big.NewRat(x, 1)
	for d, c := range p {
		term := new(big.Rat).Set(c)
		for i := 0; i < d; i++ {
			term.Mul(term, xr)
		}
		sum.Add(sum, term)
	}
	return sum
}

type bpPolyParser struct {
	src string
	pos int
	varName string
}

func parseExactPoly(expr, varName string) (bpRatPoly, error) {
	// Normalize Python-style ** to ^ for compatibility.
	normalized := strings.ReplaceAll(expr, "**", "^")
	p := &bpPolyParser{src: normalized, varName: varName}
	res, err := p.parseExpr()
	if err != nil {
		return nil, err
	}
	p.skipWS()
	if p.pos != len(p.src) {
		return nil, fmt.Errorf("unexpected token at %q", p.src[p.pos:])
	}
	return polyNormalize(res), nil
}

func (p *bpPolyParser) skipWS() {
	for p.pos < len(p.src) && unicode.IsSpace(rune(p.src[p.pos])) {
		p.pos++
	}
}

func (p *bpPolyParser) parseExpr() (bpRatPoly, error) {
	left, err := p.parseTerm()
	if err != nil {
		return nil, err
	}
	for {
		p.skipWS()
		if p.pos >= len(p.src) {
			break
		}
		op := p.src[p.pos]
		if op != '+' && op != '-' {
			break
		}
		p.pos++
		right, err := p.parseTerm()
		if err != nil {
			return nil, err
		}
		if op == '+' {
			left = polyAdd(left, right)
		} else {
			left = polySub(left, right)
		}
	}
	return left, nil
}

func (p *bpPolyParser) parseTerm() (bpRatPoly, error) {
	left, err := p.parseUnary()
	if err != nil {
		return nil, err
	}
	for {
		p.skipWS()
		if p.pos >= len(p.src) {
			break
		}
		op := p.src[p.pos]
		if op != '*' && op != '/' {
			break
		}
		p.pos++
		right, err := p.parseUnary()
		if err != nil {
			return nil, err
		}
		if op == '*' {
			left = polyMul(left, right)
		} else {
			// Division only by nonzero constant.
			denom, ok := polyAsConst(right)
			if !ok || denom.Sign() == 0 {
				return nil, errors.New("division only by nonzero constant")
			}
			inv := new(big.Rat).Inv(denom)
			scaled := make(bpRatPoly, len(left))
			for d, c := range left {
				scaled[d] = new(big.Rat).Mul(c, inv)
			}
			left = polyNormalize(scaled)
		}
	}
	return left, nil
}

func (p *bpPolyParser) parseUnary() (bpRatPoly, error) {
	p.skipWS()
	if p.pos < len(p.src) && (p.src[p.pos] == '+' || p.src[p.pos] == '-') {
		op := p.src[p.pos]
		p.pos++
		inner, err := p.parseUnary()
		if err != nil {
			return nil, err
		}
		if op == '-' {
			neg := make(bpRatPoly, len(inner))
			for d, c := range inner {
				neg[d] = new(big.Rat).Neg(c)
			}
			return neg, nil
		}
		return inner, nil
	}
	return p.parsePower()
}

func (p *bpPolyParser) parsePower() (bpRatPoly, error) {
	base, err := p.parseAtom()
	if err != nil {
		return nil, err
	}
	p.skipWS()
	if p.pos < len(p.src) && p.src[p.pos] == '^' {
		p.pos++
		expPoly, err := p.parseUnary()
		if err != nil {
			return nil, err
		}
		expRat, ok := polyAsConst(expPoly)
		if !ok || !expRat.IsInt() {
			return nil, errors.New("exponent must be integer 0..12")
		}
		expVal := expRat.Num().Int64()
		if expVal < 0 || expVal > 12 {
			return nil, errors.New("exponent must be integer 0..12")
		}
		return polyPow(base, int(expVal)), nil
	}
	return base, nil
}

func (p *bpPolyParser) parseAtom() (bpRatPoly, error) {
	p.skipWS()
	if p.pos >= len(p.src) {
		return nil, errors.New("unexpected end of expression")
	}
	ch := p.src[p.pos]
	if ch == '(' {
		p.pos++
		inner, err := p.parseExpr()
		if err != nil {
			return nil, err
		}
		p.skipWS()
		if p.pos >= len(p.src) || p.src[p.pos] != ')' {
			return nil, errors.New("missing closing parenthesis")
		}
		p.pos++
		return inner, nil
	}
	if unicode.IsDigit(rune(ch)) {
		start := p.pos
		for p.pos < len(p.src) && (unicode.IsDigit(rune(p.src[p.pos])) || p.src[p.pos] == '.') {
			p.pos++
		}
		tok := p.src[start:p.pos]
		if strings.ContainsRune(tok, '.') {
			r, ok := new(big.Rat).SetString(tok)
			if !ok {
				return nil, fmt.Errorf("bad constant %q", tok)
			}
			return bpRatPoly{0: r}, nil
		}
		n, err := strconv.ParseInt(tok, 10, 64)
		if err != nil {
			return nil, fmt.Errorf("bad integer %q", tok)
		}
		return bpRatPoly{0: big.NewRat(n, 1)}, nil
	}
	if unicode.IsLetter(rune(ch)) || ch == '_' {
		start := p.pos
		for p.pos < len(p.src) && (unicode.IsLetter(rune(p.src[p.pos])) || unicode.IsDigit(rune(p.src[p.pos])) || p.src[p.pos] == '_') {
			p.pos++
		}
		ident := p.src[start:p.pos]
		if ident != p.varName {
			return nil, fmt.Errorf("unknown variable %q", ident)
		}
		return bpRatPoly{1: big.NewRat(1, 1)}, nil
	}
	return nil, fmt.Errorf("unsupported syntax near %q", p.src[p.pos:])
}

func polyAsConst(p bpRatPoly) (*big.Rat, bool) {
	for d := range p {
		if d != 0 {
			return nil, false
		}
	}
	if c, ok := p[0]; ok {
		return c, true
	}
	return big.NewRat(0, 1), true
}

// ---------------------------------------------------------------- Lean 4 kernel beam gate

// LeanKernelBeamGate checks candidate Lean 4 source by staging and promoting
// into $NOETHER_HOME/library/ via PromoteLibraryModule (cold Lean 4.37.1 check + axiom audit).
type LeanKernelBeamGate struct {
	Home    string
	LeanBin string
	LakeDir string
}

// Verify runs cold Lean 4 kernel verification on cand.LeanSource.
func (g LeanKernelBeamGate) Verify(ctx context.Context, cand BeamCandidate) BeamGateVerdict {
	if strings.TrimSpace(cand.LeanSource) == "" {
		return BeamGateVerdict{Passed: false, Reason: "missing LeanSource for kernel gate"}
	}
	modName := cand.Name
	if modName == "" {
		modName = "BeamLemma_" + cand.ID
	}
	res, err := PromoteLibraryModule(ctx, g.Home, LibraryModuleSpec{
		Name:   modName,
		Source: cand.LeanSource,
		Domain: "beam_search",
	}, LibraryPromoteOptions{
		LeanBin: g.LeanBin,
		LakeDir: g.LakeDir,
	})
	if err != nil || res == nil || !res.Promoted {
		msg := "lean kernel rejected candidate"
		if err != nil {
			msg = "lean kernel rejected: " + err.Error()
		} else if res != nil && res.Error != "" {
			msg = "lean kernel rejected: " + res.Error
		}
		return BeamGateVerdict{Passed: false, Reason: msg}
	}
	return BeamGateVerdict{
		Passed: true,
		Reason: "cold Lean 4 kernel verified and promoted (" + res.LibraryHash[:12] + ")",
	}
}
