package vade

import (
	"context"
	"fmt"
	"strings"
	"time"
)

// TreeSearchOptions configures branching proof-tree search with backtracking.
type TreeSearchOptions struct {
	Branches          int      // max distinct strategy branches to explore (default 3, cap 5)
	AttemptsPerBranch int      // repair attempts per branch before backtracking (default 2)
	Hints             []string // strategy angles tried across branches
	DecomposeOpts     DecomposeOptions
}

var defaultTreeHints = []string{
	"direct algebraic rewrite, Nat.add_mul/Nat.mul_add, and omega/simp",
	"structural induction on a Nat variable (induction n with | zero => ... | succ k ih => ...)",
	"modular arithmetic case split (rcases on n % k) or Nat.le_total case split",
}

func (o TreeSearchOptions) normalized() (branches, perBranch int, hints []string) {
	branches = o.Branches
	if branches <= 0 {
		branches = 3
	}
	if branches > 5 {
		branches = 5
	}
	perBranch = o.AttemptsPerBranch
	if perBranch <= 0 {
		perBranch = 2
	}
	hints = o.Hints
	if len(hints) == 0 {
		hints = defaultTreeHints
	}
	return branches, perBranch, hints
}

// hintInjectingProposer injects a branch-specific strategy hint on attempt 1
// (and forwards real Lean errors on repair attempts) so each branch of
// ProveWithTreeSearch explores a distinct proof angle instead of repeating dead ends.
type hintInjectingProposer struct {
	inner LeanProposer
	hint  string
}

func (h *hintInjectingProposer) Propose(ctx context.Context, conj LeanConjecture, prior []VerifiedLemma, attempt int, prevErr string) (string, error) {
	msg := prevErr
	if h.hint != "" {
		if msg == "" {
			msg = fmt.Sprintf("Strategy angle for this branch: %s", h.hint)
		} else {
			msg = fmt.Sprintf("Strategy angle: %s\nPrevious error: %s", h.hint, msg)
		}
	}
	return h.inner.Propose(ctx, conj, prior, attempt, msg)
}

func (h *hintInjectingProposer) OnAttemptResult(conj LeanConjecture, body string, proved bool, errMsg string) {
	if obs, ok := h.inner.(LeanAttemptObserver); ok {
		obs.OnAttemptResult(conj, body, proved, errMsg)
	}
}

// ProveWithTreeSearch runs Stair 7 Counterexample-First, then explores up to
// opts.Branches distinct strategy branches with backtracking before falling back
// to Stair 8 Auto-Decomposition if all direct branches end UNKNOWN.
func ProveWithTreeSearch(ctx context.Context, conj LeanConjecture, lib *LemmaLibrary, proposer LeanProposer, decomposer LeanDecomposer, leanBin, outDir string, opts TreeSearchOptions) (*LeanProofOutcome, error) {
	start := time.Now()
	if err := ValidateLeanIdent(conj.Name); err != nil {
		return nil, err
	}
	if err := ValidateLeanStatement(conj.Statement); err != nil {
		return nil, err
	}

	// Phase 1: Stair 7 Counterexample-First (0 proposer calls on false claims).
	if !conj.SkipCounterexample {
		if cex := HuntCounterexample(conj.Statement); cex.Found {
			if refPath, axLine, rerr := VerifyCounterexampleInLean(leanBin, outDir, conj.Name, conj.Statement, cex); rerr == nil {
				return &LeanProofOutcome{
					Name:            conj.Name,
					Statement:       conj.Statement,
					Domain:          conj.Domain,
					EpistemicStatus: "REFUTED",
					VerifiedByLean:  true,
					Axioms:          axLine,
					Counterexample:  cex.Summary,
					LeanPath:        refPath,
					Attempts:        0,
					ElapsedMs:       time.Since(start).Milliseconds(),
				}, nil
			}
		}
	}

	branches, perBranch, hints := opts.normalized()
	totalAttempts := 0
	var lastOut *LeanProofOutcome
	sharedMembrane := ProofMembraneFromContext(ctx)
	if sharedMembrane == nil {
		sharedMembrane = NewProofMembrane()
	}
	branchCtx := WithProofMembrane(ctx, sharedMembrane)

	// Phase 2: Branching proof-tree search with backtracking.
	for b := 0; b < branches; b++ {
		if err := ctx.Err(); err != nil {
			if lastOut != nil {
				lastOut.ElapsedMs = time.Since(start).Milliseconds()
				return lastOut, err
			}
			return nil, err
		}
		if b > 0 {
			sharedMembrane.ResetBranchStalls()
		}

		branchConj := conj
		branchConj.MaxAttempts = perBranch
		branchConj.SkipCounterexample = true // Already checked in Phase 1.

		var branchProposer LeanProposer = proposer
		if b > 0 || (len(hints) > 0 && strings.TrimSpace(hints[0]) != "") {
			hint := hints[b%len(hints)]
			if b == 0 {
				// Branch 0 keeps clean attempt-1 behavior (allows StrategyMemory/Offline exact hits).
				branchProposer = proposer
			} else {
				branchProposer = &hintInjectingProposer{inner: proposer, hint: hint}
			}
		}

		out, err := ProveConjectureLoop(branchCtx, branchConj, lib, branchProposer, leanBin, outDir)
		if err != nil {
			return nil, err
		}
		totalAttempts += out.Attempts
		out.TreeBranchesTried = b + 1
		lastOut = out

		if out.EpistemicStatus == "PROVED" && out.VerifiedByLean {
			out.Attempts = totalAttempts
			out.ElapsedMs = time.Since(start).Milliseconds()
			return out, nil
		}
	}

	// Phase 3: Fallback to Stair 8 Auto-Decomposition if direct branches stalled.
	if decomposer != nil {
		decompConj := conj
		decompConj.SkipCounterexample = true
		dOpts := opts.DecomposeOpts
		dOpts.DirectAttempts = 1
		dOut, err := ProveWithDecomposition(ctx, decompConj, lib, proposer, decomposer, leanBin, outDir, dOpts)
		if err != nil {
			return nil, err
		}
		dOut.Attempts += totalAttempts
		dOut.TreeBranchesTried = branches
		dOut.ElapsedMs = time.Since(start).Milliseconds()
		return dOut, nil
	}

	if lastOut != nil {
		lastOut.Attempts = totalAttempts
		lastOut.ElapsedMs = time.Since(start).Milliseconds()
	}
	return lastOut, nil
}
