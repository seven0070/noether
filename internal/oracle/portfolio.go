package oracle

import (
	"context"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"sync"
	"time"

	"noether/internal/drat"
	"noether/internal/sat"
	"noether/internal/sat/rup"
)

// PortfolioAttempt records telemetry for one solver inside a portfolio race.
type PortfolioAttempt struct {
	Backend       string `json:"backend"`
	Status        string `json:"status"` // SAT | UNSAT | UNKNOWN | CANCELED | ERROR
	VerifiedByTCB bool   `json:"verified_by_tcb"`
	ElapsedMs     int64  `json:"elapsed_ms"`
	Detail        string `json:"detail,omitempty"`
}

// PortfolioResult holds the winning TCB-verified SATResult alongside telemetry
// from every solver raced in the portfolio.
type PortfolioResult struct {
	Winner   *SATResult         `json:"winner"`
	Attempts []PortfolioAttempt `json:"attempts"`
}

// RunSATPortfolio concurrently races multiple untrusted SAT backends (e.g.
// ["kissat", "cadical", "builtin"]) on dimacsPath. The FIRST backend whose
// result passes Noether's mandatory TCB verification (internal/drat for UNSAT,
// direct clause evaluation for SAT) wins and cancels all remaining solvers.
func RunSATPortfolio(ctx context.Context, dimacsPath string, backends []string, opts SATOptions) (*PortfolioResult, error) {
	if len(backends) == 0 {
		backends = []string{"kissat", "cadical", "builtin"}
	}
	type resolved struct {
		name string
		bin  string
	}
	seen := make(map[string]bool)
	var pool []resolved
	for _, req := range backends {
		name, bin, err := ResolveSATBackend(req)
		if err != nil {
			continue
		}
		if seen[name] {
			continue
		}
		seen[name] = true
		pool = append(pool, resolved{name: name, bin: bin})
	}
	if len(pool) == 0 {
		pool = []resolved{{name: "builtin", bin: ""}}
	}

	raceCtx, cancel := context.WithCancel(ctx)
	defer cancel()

	attempts := make([]PortfolioAttempt, len(pool))
	var winMu sync.Mutex
	var winner *SATResult
	var wg sync.WaitGroup

	for i, solver := range pool {
		wg.Add(1)
		go func(idx int, s resolved) {
			defer wg.Done()
			t0 := time.Now()
			var res *SATResult
			var err error

			if s.bin == "" {
				res, err = runBuiltinSAT(raceCtx, dimacsPath, opts)
			} else {
				subOpts := opts
				if opts.WorkDir != "" {
					subDir := filepath.Join(opts.WorkDir, fmt.Sprintf("race_%d_%s", idx, s.name))
					_ = os.MkdirAll(subDir, 0o755)
					subOpts.WorkDir = subDir
				}
				res, err = RunExternalSAT(raceCtx, s.bin, s.name, dimacsPath, subOpts)
			}
			elapsed := time.Since(t0).Milliseconds()

			if err != nil {
				st := "ERROR"
				if raceCtx.Err() != nil {
					st = "CANCELED"
				}
				attempts[idx] = PortfolioAttempt{
					Backend:   s.name,
					Status:    st,
					ElapsedMs: elapsed,
					Detail:    err.Error(),
				}
				return
			}
			attempts[idx] = PortfolioAttempt{
				Backend:       s.name,
				Status:        res.Status,
				VerifiedByTCB: res.VerifiedByTCB,
				ElapsedMs:     elapsed,
				Detail:        res.VerifyDetail,
			}
			if (res.Status == "SAT" || res.Status == "UNSAT") && res.VerifiedByTCB {
				winMu.Lock()
				if winner == nil {
					winner = res
					cancel()
				}
				winMu.Unlock()
			}
		}(i, solver)
	}

	wg.Wait()
	out := &PortfolioResult{
		Winner:   winner,
		Attempts: attempts,
	}
	if winner == nil {
		return out, fmt.Errorf("oracle portfolio: no backend returned a TCB-verified SAT/UNSAT result")
	}
	return out, nil
}

func runBuiltinSAT(ctx context.Context, dimacsPath string, opts SATOptions) (*SATResult, error) {
	t0 := time.Now()
	cnfBytes, err := os.ReadFile(dimacsPath)
	if err != nil {
		return nil, err
	}
	nv, cls32, err := drat.ParseDIMACS(strings.NewReader(string(cnfBytes)), opts.DRATOptions)
	if err != nil {
		return nil, err
	}
	rupClauses := make([]rup.Clause, len(cls32))
	for i, c := range cls32 {
		rupClauses[i] = rup.Clause(c)
	}
	timeout := opts.Timeout
	if timeout <= 0 {
		timeout = 60 * time.Second
	}
	runCtx, cancel := context.WithTimeout(ctx, timeout)
	defer cancel()

	res := sat.SolveWithOptions(sat.CNF{NumVars: nv, Clauses: rupClauses}, nil, sat.SolveOptions{
		Mode:     "v3",
		EmitDRAT: true,
		Restart:  "glucose",
		Ctx:      runCtx,
	})
	out := &SATResult{
		Backend: "builtin",
		Status:  res.Status,
		Elapsed: time.Since(t0),
	}
	switch res.Status {
	case "SAT":
		if err := drat.VerifyModel(nv, cls32, res.Model); err != nil {
			return nil, fmt.Errorf("builtin SAT model rejected by TCB: %w", err)
		}
		out.Model = res.Model
		out.VerifiedByTCB = true
		out.VerifyDetail = "SAT model verified by internal/drat"
	case "UNSAT":
		vres, err := drat.Verify(nv, cls32, res.DRATTrace, opts.DRATOptions)
		if err != nil || !vres.Valid {
			return nil, fmt.Errorf("builtin DRAT proof rejected by TCB: %v", err)
		}
		out.VerifiedByTCB = true
		out.RUPSteps = vres.RUPSteps
		out.RATSteps = vres.RATSteps
		out.DelSteps = vres.DelSteps
		out.VerifyDetail = "DRAT verified by internal/drat"
		if opts.WorkDir != "" {
			dp := filepath.Join(opts.WorkDir, "proof.drat")
			if werr := os.WriteFile(dp, []byte(drat.FormatDRAT(res.DRATTrace)), 0o644); werr == nil {
				out.DRATPath = dp
				if opts.CrossCheck {
					if dtBin, lerr := exec.LookPath("drat-trim"); lerr == nil {
						if ccOut, ccErr := exec.CommandContext(runCtx, dtBin, dimacsPath, dp).CombinedOutput(); ccErr == nil && strings.Contains(string(ccOut), "s VERIFIED") {
							out.CrossCheckOK = true
						}
					}
				}
			}
		}
	}
	return out, nil
}
