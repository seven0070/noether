package vade

import (
	"context"
	"encoding/json"
	"fmt"
	"os"
	"path/filepath"
	"strings"
	"time"

	"noether/internal/sat"
	"noether/internal/sat/rup"
)

// CombinatorialOutcome summarizes one Graph Ramsey or van der Waerden discovery run.
type CombinatorialOutcome struct {
	Name            string `json:"name"`
	Kind            string `json:"kind"` // "graph_ramsey" | "vdw"
	ExactValue      int    `json:"exact_value,omitempty"`
	LowerBound      int    `json:"lower_bound,omitempty"`
	EpistemicStatus string `json:"epistemic_status"` // PROVED | BOUNDED | UNKNOWN
	Solver          string `json:"solver"`
	Tier            int    `json:"tier"`
	VerifiedByTCB   bool   `json:"verified_by_tcb"`
	CrossCheckOK    bool   `json:"cross_check_ok,omitempty"`
	Detail          string `json:"detail"`
	Artifacts       map[string]string `json:"artifacts,omitempty"`
	ElapsedMs       int64  `json:"elapsed_ms"`
}

func formatCombinatorialFormula(task CombinatorialTask) string {
	switch task.Kind {
	case "graph_ramsey":
		return fmt.Sprintf("R(%d, %d)", task.R, task.S)
	case "vdw":
		if len(task.Ks) > 0 {
			parts := make([]string, len(task.Ks))
			for i, k := range task.Ks {
				parts[i] = fmt.Sprintf("%d", k)
			}
			return fmt.Sprintf("W(%s)", strings.Join(parts, ", "))
		}
		return fmt.Sprintf("W(%d; %d)", task.K, task.Colors)
	default:
		return task.Name
	}
}

func encodeCombinatorialCNF(task CombinatorialTask, n int, useSym bool) (sat.CNF, bool, error) {
	switch task.Kind {
	case "graph_ramsey":
		if task.R < 2 || task.S < 2 {
			return sat.CNF{}, false, fmt.Errorf("graph_ramsey %s requires r >= 2 and s >= 2", task.Name)
		}
		cnf, _ := sat.RamseyCNF(n, task.R, task.S)
		sym := sat.RamseyStarSymmetryClauses(n)
		hasSym := len(sym) > 0
		if useSym && hasSym {
			clauses := make([]rup.Clause, len(cnf.Clauses)+len(sym))
			copy(clauses, cnf.Clauses)
			copy(clauses[len(cnf.Clauses):], sym)
			cnf.Clauses = clauses
		}
		return cnf, hasSym, nil
	case "vdw":
		if len(task.Ks) > 0 {
			return sat.VanDerWaerdenAsymCNF(n, task.Ks), false, nil
		}
		if task.Colors < 1 || task.K < 2 {
			return sat.CNF{}, false, fmt.Errorf("vdw %s requires colors >= 1 and k >= 2 (or ks list)", task.Name)
		}
		cnf := sat.VanDerWaerdenCNF(n, task.Colors, task.K)
		if task.Colors < 2 {
			return cnf, false, nil
		}
		sym := sat.ColorSymmetryClauses(n, task.Colors)
		hasSym := len(sym) > 0
		if useSym && hasSym {
			clauses := make([]rup.Clause, len(cnf.Clauses)+len(sym))
			copy(clauses, cnf.Clauses)
			copy(clauses[len(cnf.Clauses):], sym)
			cnf.Clauses = clauses
		}
		return cnf, hasSym, nil
	default:
		return sat.CNF{}, false, fmt.Errorf("unsupported combinatorial kind %q", task.Kind)
	}
}

// RunCombinatorialTask discovers the exact threshold N for a Graph Ramsey R(r,s)
// or van der Waerden W(k; colors) / W(k_1,...,k_r) problem using adaptive Tier 0->1
// SAT escalation and verifies both SAT witness (N-1) and UNSAT DRAT proof (N)
// strictly through Noether's frozen TCB.
func RunCombinatorialTask(
	ctx context.Context,
	task CombinatorialTask,
	outDir string,
	adaptive bool,
	tier0Budget time.Duration,
	backendName, binPath string,
	portfolioBackends []string,
	timeout time.Duration,
	crossCheck bool,
) (*CombinatorialOutcome, error) {
	t0 := time.Now()
	taskDir := filepath.Join(outDir, sanitizeIdent(task.Name))
	if err := os.MkdirAll(taskDir, 0o755); err != nil {
		return nil, fmt.Errorf("vade combinatorics: mkdir %q: %w", taskDir, err)
	}

	maxN := task.MaxN
	if maxN <= 0 {
		if task.Kind == "graph_ramsey" {
			maxN = 20
		} else {
			maxN = 40
		}
	}
	startN := 2
	switch task.Kind {
	case "graph_ramsey":
		if task.R > startN {
			startN = task.R
		}
		if task.S > startN {
			startN = task.S
		}
	case "vdw":
		if len(task.Ks) > 0 {
			for _, k := range task.Ks {
				if k > startN {
					startN = k
				}
			}
		} else if task.K > startN {
			startN = task.K
		}
	}
	if startN > maxN {
		startN = 1
	}

	cache := make(map[int]*RawSATOutcome)
	maxTier := 0
	check := func(n int) (*RawSATOutcome, error) {
		if o, ok := cache[n]; ok {
			return o, nil
		}
		rawCNF, hasSym, err := encodeCombinatorialCNF(task, n, false)
		if err != nil {
			return nil, err
		}
		var symCNF sat.CNF
		if hasSym && (task.SymBreak || task.SymRace) {
			symCNF, _, err = encodeCombinatorialCNF(task, n, true)
			if err != nil {
				return nil, err
			}
		}
		o, _, err := SolveRawVsSymBreak(ctx, rawCNF, symCNF, hasSym, task.SymRace, task.SymBreak, adaptive, tier0Budget, backendName, binPath, portfolioBackends, timeout, crossCheck)
		if err != nil {
			return nil, err
		}
		if o.Tier > maxTier {
			maxTier = o.Tier
		}
		cache[n] = o
		return o, nil
	}

	formula := formatCombinatorialFormula(task)
	outcome := &CombinatorialOutcome{
		Name:   task.Name,
		Kind:   task.Kind,
		Solver: backendName,
	}

	var lastSAT, unsatOut *RawSATOutcome
	lo := startN
	oLo, err := check(lo)
	if err != nil {
		return nil, err
	}
	if oLo.Status == "UNKNOWN" {
		outcome.EpistemicStatus = "UNKNOWN"
		outcome.Tier = maxTier
		outcome.Solver = oLo.SolverName
		outcome.Detail = fmt.Sprintf("%s unknown at starting N=%d (timeout/budget reached)", formula, lo)
		outcome.ElapsedMs = time.Since(t0).Milliseconds()
		return outcome, nil
	}

	var exactN int
	var bestLB int
	if oLo.Status == "UNSAT" {
		// Threshold is <= startN; binary search down from [1, startN].
		if lo <= 1 {
			exactN = 1
			unsatOut = oLo
			lastSAT = &RawSATOutcome{Status: "SAT", VerifiedTCB: true}
		} else {
			hi := lo
			lo = 1
			o1, err := check(1)
			if err != nil {
				return nil, err
			}
			if o1.Status == "UNSAT" {
				exactN = 1
				unsatOut = o1
				lastSAT = &RawSATOutcome{Status: "SAT", VerifiedTCB: true}
			} else if o1.Status == "SAT" {
				lastSAT = o1
				bestLB = 1
				unsatOut = oLo
				for lo+1 < hi {
					mid := (lo + hi) / 2
					om, err := check(mid)
					if err != nil {
						return nil, err
					}
					if om.Status == "SAT" {
						lo = mid
						lastSAT = om
						bestLB = mid
					} else if om.Status == "UNSAT" {
						hi = mid
						unsatOut = om
					} else {
						break
					}
				}
				if lo+1 == hi && unsatOut != nil {
					exactN = hi
				}
			}
		}
	} else {
		// Gallop upward from startN while SAT.
		lastSAT = oLo
		bestLB = lo
		hi := lo
		delta := 1
		for {
			cand := hi + delta
			if cand > maxN {
				cand = maxN
			}
			if cand == hi {
				break
			}
			oc, err := check(cand)
			if err != nil {
				return nil, err
			}
			if oc.Status == "SAT" {
				lo = cand
				hi = cand
				lastSAT = oc
				bestLB = cand
				delta *= 2
			} else if oc.Status == "UNSAT" {
				hi = cand
				unsatOut = oc
				break
			} else {
				break
			}
		}
		if unsatOut != nil {
			for lo+1 < hi {
				mid := (lo + hi) / 2
				om, err := check(mid)
				if err != nil {
					return nil, err
				}
				if om.Status == "SAT" {
					lo = mid
					lastSAT = om
					bestLB = mid
				} else if om.Status == "UNSAT" {
					hi = mid
					unsatOut = om
				} else {
					unsatOut = nil
					break
				}
			}
			if lo+1 == hi && unsatOut != nil {
				exactN = hi
			}
		}
	}

	outcome.Tier = maxTier
	outcome.LowerBound = bestLB

	if exactN > 0 && unsatOut != nil {
		stem := sanitizeIdent(task.Name)
		unsatCNFRel := filepath.Join(stem, fmt.Sprintf("%s_n%d_unsat.cnf", stem, exactN))
		unsatDRATRel := filepath.Join(stem, fmt.Sprintf("%s_n%d_unsat.drat", stem, exactN))
		satModelRel := filepath.Join(stem, fmt.Sprintf("%s_n%d_sat.model.json", stem, exactN-1))

		if err := os.WriteFile(filepath.Join(outDir, unsatCNFRel), unsatOut.CNFBytes, 0o644); err != nil {
			return nil, err
		}
		if err := os.WriteFile(filepath.Join(outDir, unsatDRATRel), unsatOut.DRATBytes, 0o644); err != nil {
			return nil, err
		}
		var modelData []bool
		if lastSAT != nil {
			modelData = lastSAT.Model
		}
		mJSON, _ := json.MarshalIndent(map[string]any{
			"name":    task.Name,
			"kind":    task.Kind,
			"formula": formula,
			"n":       exactN - 1,
			"model":   modelData,
		}, "", "  ")
		if err := os.WriteFile(filepath.Join(outDir, satModelRel), append(mJSON, '\n'), 0o644); err != nil {
			return nil, err
		}

		arts := make(map[string]string, 3)
		for _, rel := range []string{unsatCNFRel, unsatDRATRel, satModelRel} {
			if h, herr := HashFile(filepath.Join(outDir, rel)); herr == nil {
				arts[rel] = h
			}
		}

		satSolver := "none"
		satOK := true
		if lastSAT != nil {
			if lastSAT.SolverName != "" {
				satSolver = lastSAT.SolverName
			}
			satOK = lastSAT.VerifiedTCB
		}

		outcome.ExactValue = exactN
		outcome.LowerBound = exactN - 1
		outcome.EpistemicStatus = "PROVED"
		outcome.Solver = unsatOut.SolverName
		outcome.VerifiedByTCB = satOK && unsatOut.VerifiedTCB
		outcome.CrossCheckOK = unsatOut.CrossCheckOK
		outcome.Artifacts = arts
		satSym := lastSAT != nil && lastSAT.SymBroken
		unsatSym := unsatOut.SymBroken
		symTag := ""
		if satSym || unsatSym {
			symTag = fmt.Sprintf(", sym-broken (sat=%v, unsat=%v)", satSym, unsatSym)
		}
		outcome.Detail = fmt.Sprintf("%s = %d (SAT@%d[%s] + UNSAT@%d[%s], tier=%d, cross=%v%s)",
			formula, exactN, exactN-1, satSolver, exactN, unsatOut.SolverName, maxTier, unsatOut.CrossCheckOK, symTag)
		outcome.ElapsedMs = time.Since(t0).Milliseconds()
		return outcome, nil
	}

	outcome.EpistemicStatus = "BOUNDED"
	outcome.VerifiedByTCB = bestLB > 0
	if lastSAT != nil && lastSAT.SolverName != "" {
		outcome.Solver = lastSAT.SolverName
	}
	symTag := ""
	if lastSAT != nil && lastSAT.SymBroken {
		symTag = ", sym-broken"
	}
	outcome.Detail = fmt.Sprintf("%s >= %d (max_n=%d or budget cap reached; tier=%d%s)", formula, bestLB+1, maxN, maxTier, symTag)
	outcome.ElapsedMs = time.Since(t0).Milliseconds()
	return outcome, nil
}
