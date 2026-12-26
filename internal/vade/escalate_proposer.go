package vade

import (
	"context"
	"fmt"
	"strings"
	"sync"
)

// EscalationStats reports how many proposals were served by each tier of EscalatingProposer.
type EscalationStats struct {
	MemoryHits         int            `json:"memory_hits"`
	OfflineHits        int            `json:"offline_hits"`
	SymbolicEngineHits map[string]int `json:"symbolic_engine_hits,omitempty"`
	PrimaryCalls       int            `json:"primary_calls"`
	EscalatedCalls     int            `json:"escalated_calls"`
}

// EscalatingProposer routes proof attempts across a cost-and-latency ladder:
//  1. Exact-match prelude/library lemma reuse via `exact <name>` (0 AI calls on attempt 1)
//     1.5. Unified zero-AI symbolic engines (`SynthesizeSymbolicProof`: quotient_ring, algebraic_gap_cone_sos, threshold_induction)
//  2. StrategyMemory (0 AI calls, arity-matched short tactic on attempt 1)
//  3. Primary fast model (e.g. claude-sonnet-5-6) for attempts 1..EscalateAfterAttempt
//  4. Strong escalated model (e.g. claude-opus-5-6) only for attempts > EscalateAfterAttempt
type EscalatingProposer struct {
	Memory               *StrategyMemory
	Primary              LeanProposer
	Escalated            LeanProposer
	EscalateAfterAttempt int // default 2

	mu    sync.Mutex
	stats EscalationStats
	tried map[string]map[string]bool
}

// NewEscalatingProposer creates a thread-safe EscalatingProposer.
func NewEscalatingProposer(mem *StrategyMemory, primary, escalated LeanProposer, escalateAfter int) *EscalatingProposer {
	if escalateAfter <= 0 {
		escalateAfter = 2
	}
	return &EscalatingProposer{
		Memory:               mem,
		Primary:              primary,
		Escalated:            escalated,
		EscalateAfterAttempt: escalateAfter,
		tried:                make(map[string]map[string]bool),
	}
}

// Stats returns a thread-safe snapshot of tier routing counts.
func (e *EscalatingProposer) Stats() EscalationStats {
	e.mu.Lock()
	defer e.mu.Unlock()
	snap := e.stats
	if len(e.stats.SymbolicEngineHits) > 0 {
		snap.SymbolicEngineHits = make(map[string]int, len(e.stats.SymbolicEngineHits))
		for k, v := range e.stats.SymbolicEngineHits {
			snap.SymbolicEngineHits[k] = v
		}
	}
	return snap
}

// Propose routes conj to the cheapest/fastest eligible tier.
func (e *EscalatingProposer) Propose(ctx context.Context, conj LeanConjecture, prior []VerifiedLemma, attempt int, prevErr string) (string, error) {
	if err := ctx.Err(); err != nil {
		return "", err
	}

	// Tier 1 (0 AI calls): exact-match verified lemma already in prior/prelude.
	if attempt == 1 && len(prior) > 0 {
		targetStmt := strings.TrimSpace(conj.Statement)
		for _, l := range prior {
			if strings.TrimSpace(l.Statement) == targetStmt {
				e.mu.Lock()
				e.stats.OfflineHits++
				e.mu.Unlock()
				return fmt.Sprintf("exact %s", l.Name), nil
			}
		}
	}

	// Tier 1.5 (0 AI calls): unified zero-AI symbolic engine registry
	// (quotient_ring, algebraic_gap_cone_sos, threshold_induction).
	if attempt == 1 {
		if hit, ok := SynthesizeSymbolicProof(conj.Statement); ok {
			e.mu.Lock()
			e.stats.OfflineHits++
			if e.stats.SymbolicEngineHits == nil {
				e.stats.SymbolicEngineHits = make(map[string]int)
			}
			e.stats.SymbolicEngineHits[hit.Engine]++
			e.mu.Unlock()
			return hit.Tactic, nil
		}
	}

	// Tier 2 (0 AI calls): arity-matched short tactic from StrategyMemory on attempt 1.
	if attempt == 1 && e.Memory != nil {
		sig := ExtractStatementSignature(conj.Statement)
		cands := e.Memory.TopStrategies(sig, conj.Domain, 5)
		e.mu.Lock()
		seen := e.tried[conj.Name]
		if seen == nil {
			seen = make(map[string]bool)
			e.tried[conj.Name] = seen
		}
		for _, tac := range cands {
			if !isReplayableTactic(tac) || seen[tac] {
				continue
			}
			seen[tac] = true
			e.stats.MemoryHits++
			e.mu.Unlock()
			return tac, nil
		}
		e.mu.Unlock()
	}

	// Tier 3 & 4: Primary fast model -> Escalated strong model on hard failures or membrane pivot.
	if (attempt > e.EscalateAfterAttempt || strings.Contains(prevErr, "[MEMBRANE PIVOT]")) && e.Escalated != nil {
		e.mu.Lock()
		e.stats.EscalatedCalls++
		e.mu.Unlock()
		return e.Escalated.Propose(ctx, conj, prior, attempt, prevErr)
	}
	if e.Primary != nil {
		e.mu.Lock()
		e.stats.PrimaryCalls++
		e.mu.Unlock()
		return e.Primary.Propose(ctx, conj, prior, attempt, prevErr)
	}
	if e.Escalated != nil {
		e.mu.Lock()
		e.stats.EscalatedCalls++
		e.mu.Unlock()
		return e.Escalated.Propose(ctx, conj, prior, attempt, prevErr)
	}
	return "", fmt.Errorf("EscalatingProposer: no primary or escalated proposer configured")
}

// OnAttemptResult implements LeanAttemptObserver so wins/losses update StrategyMemory.
func (e *EscalatingProposer) OnAttemptResult(conj LeanConjecture, body string, proved bool, errMsg string) {
	if e.Memory == nil {
		return
	}
	sig := ExtractStatementSignature(conj.Statement)
	if proved {
		_ = e.Memory.RecordSuccess(sig, conj.Domain, body)
		e.mu.Lock()
		delete(e.tried, conj.Name)
		e.mu.Unlock()
		return
	}
	e.Memory.RecordFailure(sig, conj.Domain, body, errMsg)
}
