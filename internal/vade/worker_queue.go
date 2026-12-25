package vade

import (
	"context"
	"sync"
)

// BatchConfig configures sequential or parallel conjecture execution in RunProofBatch.
type BatchConfig struct {
	Workers          int
	LeanBin          string
	OutDir           string
	Decompose        bool
	DecomposeOpts    DecomposeOptions
	TreeSearch       bool
	TreeOpts         TreeSearchOptions
	MaxContextLemmas int
	Passes           int
}

// RunProofBatch executes conjectures sequentially (Workers <= 1, preserving exact
// compounding order across dependent lemmas) or across a bounded worker pool
// (Workers in 2..8) writing each result into its deterministic output slot.
// Thread-safe LemmaLibrary and StrategyMemory instances may be shared across workers.
func RunProofBatch(ctx context.Context, conjectures []LeanConjecture, lib *LemmaLibrary, proposer LeanProposer, decomposer LeanDecomposer, cfg BatchConfig) ([]LeanProofOutcome, error) {
	n := len(conjectures)
	if n == 0 {
		return nil, nil
	}

	workers := cfg.Workers
	if workers <= 0 {
		workers = 1
	}
	if workers > 8 {
		workers = 8
	}
	if workers > n {
		workers = n
	}

	outcomes := make([]LeanProofOutcome, n)
	runOne := func(runCtx context.Context, conj LeanConjecture) (*LeanProofOutcome, error) {
		if cfg.MaxContextLemmas > 0 && conj.MaxContextLemmas == 0 {
			conj.MaxContextLemmas = cfg.MaxContextLemmas
		}
		if cfg.TreeSearch {
			tOpts := cfg.TreeOpts
			tOpts.DecomposeOpts = cfg.DecomposeOpts
			var d LeanDecomposer
			if cfg.Decompose {
				d = decomposer
			}
			return ProveWithTreeSearch(runCtx, conj, lib, proposer, d, cfg.LeanBin, cfg.OutDir, tOpts)
		}
		if cfg.Decompose && decomposer != nil {
			return ProveWithDecomposition(runCtx, conj, lib, proposer, decomposer, cfg.LeanBin, cfg.OutDir, cfg.DecomposeOpts)
		}
		return ProveConjectureLoop(runCtx, conj, lib, proposer, cfg.LeanBin, cfg.OutDir)
	}

	if workers == 1 {
		for i, conj := range conjectures {
			out, err := runOne(ctx, conj)
			if err != nil {
				return outcomes[:i], err
			}
			outcomes[i] = *out
		}
		return outcomes, nil
	}

	runCtx, cancel := context.WithCancel(ctx)
	defer cancel()

	jobs := make(chan int, n)
	for i := 0; i < n; i++ {
		jobs <- i
	}
	close(jobs)

	var (
		wg       sync.WaitGroup
		errOnce  sync.Once
		firstErr error
	)
	for w := 0; w < workers; w++ {
		wg.Add(1)
		go func() {
			defer wg.Done()
			for idx := range jobs {
				if runCtx.Err() != nil {
					return
				}
				out, err := runOne(runCtx, conjectures[idx])
				if err != nil {
					errOnce.Do(func() {
						firstErr = err
						cancel()
					})
					return
				}
				outcomes[idx] = *out
			}
		}()
	}
	wg.Wait()
	if firstErr != nil {
		return nil, firstErr
	}
	return outcomes, nil
}
