package vade

import (
	"context"
	"time"
)

// CurriculumReport summarizes a multi-pass Wake-Sleep frontier-carryover batch run.
type CurriculumReport struct {
	PassesRequested  int                `json:"passes_requested"`
	PassesRun        int                `json:"passes_run"`
	ProvedByPass     []int              `json:"proved_by_pass"`
	CarryoverRescued []string           `json:"carryover_rescued,omitempty"`
	TotalProved      int                `json:"total_proved"`
	TotalRefuted     int                `json:"total_refuted"`
	TotalUnknown     int                `json:"total_unknown"`
	LibrarySizeAfter int                `json:"library_size_after"`
	ElapsedMs        int64              `json:"elapsed_ms"`
	Outcomes         []LeanProofOutcome `json:"outcomes"`
}

// RunCurriculumBatch executes up to passes rounds of RunProofBatch. After each
// pass, any conjecture that remains UNKNOWN is carried over into the next pass
// ONLY if the LemmaLibrary grew during the pass (meaning newly proved theorems
// or helper sub-lemmas can now unlock previously stuck conjectures).
// Original conjecture ordering is preserved in Outcomes.
func RunCurriculumBatch(
	ctx context.Context,
	conjectures []LeanConjecture,
	lib *LemmaLibrary,
	proposer LeanProposer,
	decomposer LeanDecomposer,
	cfg BatchConfig,
	passes int,
) (*CurriculumReport, error) {
	if passes <= 0 {
		passes = 1
	}
	if passes > 4 {
		passes = 4
	}
	if lib == nil {
		lib = NewLemmaLibrary()
	}

	start := time.Now()
	outcomes := make([]LeanProofOutcome, len(conjectures))
	pendingIdx := make([]int, len(conjectures))
	for i := range conjectures {
		pendingIdx[i] = i
	}

	rep := &CurriculumReport{
		PassesRequested: passes,
		ProvedByPass:    make([]int, 0, passes),
	}

	for pass := 1; pass <= passes && len(pendingIdx) > 0; pass++ {
		if err := ctx.Err(); err != nil {
			break
		}
		libBefore := len(lib.Names())
		batchConjs := make([]LeanConjecture, len(pendingIdx))
		for i, origIdx := range pendingIdx {
			batchConjs[i] = conjectures[origIdx]
		}

		passCfg := cfg
		if pass > 1 {
			// On carryover passes, allow extra exploration with tree search enabled.
			passCfg.TreeSearch = true
		}

		passOutcomes, err := RunProofBatch(ctx, batchConjs, lib, proposer, decomposer, passCfg)
		if err != nil {
			return nil, err
		}

		provedThisPass := 0
		nextPending := make([]int, 0)
		for i, origIdx := range pendingIdx {
			out := passOutcomes[i]
			outcomes[origIdx] = out
			if out.EpistemicStatus == "PROVED" && out.VerifiedByLean {
				provedThisPass++
				if pass > 1 {
					rep.CarryoverRescued = append(rep.CarryoverRescued, out.Name)
				}
			} else if out.EpistemicStatus != "REFUTED" || !out.VerifiedByLean {
				nextPending = append(nextPending, origIdx)
			}
		}

		rep.PassesRun++
		rep.ProvedByPass = append(rep.ProvedByPass, provedThisPass)
		pendingIdx = nextPending

		// Stop early if the library did not grow (no new lemmas to unlock stuck items).
		if len(lib.Names()) <= libBefore {
			break
		}
	}

	for _, o := range outcomes {
		switch {
		case o.EpistemicStatus == "PROVED" && o.VerifiedByLean:
			rep.TotalProved++
		case o.EpistemicStatus == "REFUTED" && o.VerifiedByLean:
			rep.TotalRefuted++
		default:
			rep.TotalUnknown++
		}
	}
	rep.LibrarySizeAfter = len(lib.Names())
	rep.ElapsedMs = time.Since(start).Milliseconds()
	rep.Outcomes = outcomes
	return rep, nil
}
