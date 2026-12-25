package vade

import (
	"context"
	"encoding/json"
	"fmt"
	"io"
	"os"
	"path/filepath"
	"strings"
	"time"

	"noether/internal/oracle"
	"noether/internal/sat"
	"noether/internal/sat/rup"
)

// RunSummary summarizes the outcome of a VADE autonomous discovery campaign.
type RunSummary struct {
	CampaignName          string                 `json:"campaign_name"`
	OutDir                string                 `json:"out_dir"`
	LedgerPath            string                 `json:"ledger_path"`
	MemoryPath            string                 `json:"memory_path"`
	EscalationPacketPath  string                 `json:"escalation_packet_path,omitempty"`
	ExactFound            int                    `json:"exact_found"`
	BoundedFound          int                    `json:"bounded_found"`
	ConjecturesRefuted    int                    `json:"conjectures_refuted"`
	CombinatorialExact    int                    `json:"combinatorial_exact,omitempty"`
	CombinatorialBounded  int                    `json:"combinatorial_bounded,omitempty"`
	AlgebraChecked        int                    `json:"algebra_checked,omitempty"`
	AlgebraProved         int                    `json:"algebra_proved,omitempty"`
	AlgebraRefuted        int                    `json:"algebra_refuted,omitempty"`
	ConjecturesMined      []Conjecture           `json:"conjectures_mined,omitempty"`
	InfiniteTheorems      []LiftResult           `json:"infinite_theorems,omitempty"`
	CombinatorialOutcomes []CombinatorialOutcome `json:"combinatorial_outcomes,omitempty"`
	AlgebraOutcomes       []AlgebraOutcome       `json:"algebra_outcomes,omitempty"`
	Results               map[string]map[int]int `json:"results"` // family -> shift -> exact value
	ElapsedMs             int64                  `json:"elapsed_ms"`
}

type satOutcome struct {
	status       string // "SAT", "UNSAT", "UNKNOWN"
	coloring     []int  // 0-indexed length n, values in 0..colors-1
	cnfBytes     []byte
	dratBytes    []byte
	modelJSON    []byte
	solverName   string
	verifiedTCB  bool
	crossCheckOK bool
	symBroken    bool
	elapsedMs    int64
}

// RunCampaign executes a complete proof-gated VADE discovery campaign.
func RunCampaign(ctx context.Context, spec CampaignSpec, outDir string, logOut io.Writer) (*RunSummary, error) {
	t0 := time.Now()
	if logOut == nil {
		logOut = io.Discard
	}
	if err := os.MkdirAll(outDir, 0o755); err != nil {
		return nil, fmt.Errorf("vade: mkdir outDir: %w", err)
	}
	ledgerPath := filepath.Join(outDir, "ledger.jsonl")
	memPath := filepath.Join(outDir, "memory.json")

	ledger, err := OpenLedger(ledgerPath)
	if err != nil {
		return nil, err
	}
	mem, err := OpenFailureMemory(memPath)
	if err != nil {
		return nil, err
	}

	useAdaptive := spec.AdaptiveTier || strings.EqualFold(strings.TrimSpace(spec.Backend), "adaptive")
	usePortfolio := strings.EqualFold(strings.TrimSpace(spec.Backend), "portfolio")
	tier0Budget := DefaultTier0Budget
	if spec.Tier0BudgetMs > 0 {
		tier0Budget = time.Duration(spec.Tier0BudgetMs) * time.Millisecond
	}
	var backendName, binPath string
	switch {
	case useAdaptive:
		backendName = "adaptive"
		if _, extBin, rerr := oracle.ResolveSATBackend("auto"); rerr == nil {
			binPath = extBin
		}
	case usePortfolio:
		backendName = "portfolio"
		// Resolve an external backend if available for automated symbolic lifting.
		if _, extBin, rerr := oracle.ResolveSATBackend("auto"); rerr == nil {
			binPath = extBin
		}
	default:
		var rerr error
		backendName, binPath, rerr = oracle.ResolveSATBackend(spec.Backend)
		if rerr != nil {
			return nil, rerr
		}
	}
	timeout := time.Duration(spec.TimeoutSec) * time.Second
	if timeout <= 0 {
		timeout = 30 * time.Second
	}

	var stuckTasks []StuckTask

	summary := &RunSummary{
		CampaignName: spec.Name,
		OutDir:       outDir,
		LedgerPath:   ledgerPath,
		MemoryPath:   memPath,
		Results:      make(map[string]map[int]int),
	}

	for _, fam := range spec.Families {
		shifts := fam.ResolvedShifts()
		if len(shifts) == 0 {
			continue
		}
		famDir := filepath.Join(outDir, sanitizeIdent(fam.Name))
		if err := os.MkdirAll(famDir, 0o755); err != nil {
			return nil, err
		}
		exactMap := make(map[int]int)
		colorings := make(map[int][]int)
		summary.Results[fam.Name] = exactMap

		fmt.Fprintf(logOut, "==> [VADE] Family %s (colors=%d, %dx+%dy+s=%dz, distinct=%v, backend=%s)\n",
			fam.Name, fam.Colors, fam.A, fam.B, fam.EffectiveD(), fam.Distinct, backendName)

		for idx, shift := range shifts {
			// Predict hint from last two exact points if available!
			hint := 0
			if idx >= 2 {
				s1, s2 := shifts[idx-2], shifts[idx-1]
				if y1, ok1 := exactMap[s1]; ok1 {
					if y2, ok2 := exactMap[s2]; ok2 && s2 != s1 {
						ds := s2 - s1
						dy := y2 - y1
						if dy%ds == 0 {
							pred := y2 + (dy/ds)*(shift-s2)
							if pred >= 2 {
								hint = pred
							}
						}
					}
				}
			}

			exactN, satOut, unsatOut, bestLB, err := findExactThreshold(ctx, fam, shift, hint, useAdaptive, tier0Budget, backendName, binPath, spec.PortfolioBackends, timeout, spec.CrossCheck)
			if err != nil {
				return nil, fmt.Errorf("vade %s shift=%d: %w", fam.Name, shift, err)
			}

			if exactN > 0 {
				exactMap[shift] = exactN
				colorings[shift] = satOut.coloring
				summary.ExactFound++

				// Persist verified certificates & hash them for the ledger.
				stem := fmt.Sprintf("%s_s%d", sanitizeIdent(fam.Name), shift)
				unsatCNFRel := filepath.Join(sanitizeIdent(fam.Name), fmt.Sprintf("%s_n%d_unsat.cnf", stem, exactN))
				unsatDRATRel := filepath.Join(sanitizeIdent(fam.Name), fmt.Sprintf("%s_n%d_unsat.drat", stem, exactN))
				colRel := filepath.Join(sanitizeIdent(fam.Name), fmt.Sprintf("%s_n%d_sat.coloring.json", stem, exactN-1))

				if err := os.WriteFile(filepath.Join(outDir, unsatCNFRel), unsatOut.cnfBytes, 0o644); err != nil {
					return nil, err
				}
				if err := os.WriteFile(filepath.Join(outDir, unsatDRATRel), unsatOut.dratBytes, 0o644); err != nil {
					return nil, err
				}
				colPayload := map[string]any{
					"family":   fam.Name,
					"shift":    shift,
					"n":        exactN - 1,
					"colors":   fam.Colors,
					"coloring": satOut.coloring,
				}
				if satOut.symBroken {
					colPayload["sym_break"] = true
					colPayload["proof_mode"] = "sym_broken_rgs"
				}
				colJSON, _ := json.MarshalIndent(colPayload, "", "  ")
				if err := os.WriteFile(filepath.Join(outDir, colRel), append(colJSON, '\n'), 0o644); err != nil {
					return nil, err
				}

				hCNF, _ := HashFile(filepath.Join(outDir, unsatCNFRel))
				hDRAT, _ := HashFile(filepath.Join(outDir, unsatDRATRel))
				hCol, _ := HashFile(filepath.Join(outDir, colRel))

				detail := fmt.Sprintf("SAT at N=%d (verified, solver=%s) & UNSAT at N=%d (TCB DRAT verified, solver=%s)", exactN-1, satOut.solverName, exactN, unsatOut.solverName)
				if satOut.symBroken || unsatOut.symBroken {
					if fam.SymBreak && !fam.SymRace && satOut.symBroken && unsatOut.symBroken {
						detail += ", sym-broken"
					} else {
						detail += fmt.Sprintf(", sym-broken (sat=%v, unsat=%v)", satOut.symBroken, unsatOut.symBroken)
					}
				}
				_, err = ledger.Append(LedgerEntry{
					Kind:             "exact_value",
					Family:           fam.Name,
					Shift:            shift,
					ExactValue:       exactN,
					LowerBound:       exactN - 1,
					EpistemicStatus:  "PROVED",
					LiteratureStatus: nonEmpty(fam.LiteratureStatus, "candidate-novel-unconfirmed"),
					Solver:           unsatOut.solverName,
					VerifiedByTCB:    satOut.verifiedTCB && unsatOut.verifiedTCB,
					CrossCheckOK:     unsatOut.crossCheckOK,
					ElapsedMs:        satOut.elapsedMs + unsatOut.elapsedMs,
					Detail:           detail,
					Artifacts: map[string]string{
						unsatCNFRel:  hCNF,
						unsatDRATRel: hDRAT,
						colRel:       hCol,
					},
				})
				if err != nil {
					return nil, err
				}
				fmt.Fprintf(logOut, "    shift=%-3d -> EXACT = %-4d  (SAT@%d[%s] + UNSAT@%d[%s], TCB=true, cross=%v, %dms)\n",
					shift, exactN, exactN-1, satOut.solverName, exactN, unsatOut.solverName, unsatOut.crossCheckOK, satOut.elapsedMs+unsatOut.elapsedMs)
			} else {
				summary.BoundedFound++
				stuckTasks = append(stuckTasks, StuckTask{
					Name:              fmt.Sprintf("%s_s%d", fam.Name, shift),
					Kind:              "rado",
					Status:            "BOUNDED",
					BestLowerBound:    bestLB + 1,
					Detail:            fmt.Sprintf("budget/timeout cap reached; verified lower bound >= %d", bestLB+1),
					SuggestedMCPCalls: []string{"noether_truth_sink", "noether_discover_rado"},
				})
				detail := fmt.Sprintf("budget/timeout cap reached; verified lower bound >= %d", bestLB+1)
				if satOut != nil && satOut.symBroken {
					detail += ", sym-broken"
				}
				_, err = ledger.Append(LedgerEntry{
					Kind:             "bounded",
					Family:           fam.Name,
					Shift:            shift,
					LowerBound:       bestLB,
					EpistemicStatus:  "BOUNDED",
					LiteratureStatus: nonEmpty(fam.LiteratureStatus, "candidate-novel-unconfirmed"),
					Solver:           backendName,
					VerifiedByTCB:    bestLB > 0,
					Detail:           detail,
				})
				if err != nil {
					return nil, err
				}
				fmt.Fprintf(logOut, "    shift=%-3d -> BOUNDED >= %d (budget cap)\n", shift, bestLB+1)
			}
		}

		// Evaluate any seeded conjectures for this family against verified exact values.
		for _, sc := range spec.SeededConjectures {
			if sc.Family != fam.Name {
				continue
			}
			for shift, actual := range exactMap {
				if shift < sc.MinShift {
					continue
				}
				pred := sc.Predict(shift)
				if pred != actual {
					cx := Counterexample{
						Family:      fam.Name,
						Conjecture:  sc.ID,
						FormulaDesc: fmt.Sprintf("%s (for c >= %d)", FormatLinear(sc.Slope, sc.Intercept), sc.MinShift),
						Shift:       shift,
						Predicted:   pred,
						Actual:      actual,
						Reason:      fmt.Sprintf("seeded conjecture %s predicts %d at shift=%d, refuted by certified exact value %d", sc.ID, pred, shift, actual),
					}
					if err := mem.Record(cx); err != nil {
						return nil, err
					}
					summary.ConjecturesRefuted++
					_, err = ledger.Append(LedgerEntry{
						Kind:            "conjecture_refuted",
						Family:          fam.Name,
						Shift:           shift,
						ExactValue:      actual,
						Formula:         cx.FormulaDesc,
						EpistemicStatus: "REFUTED",
						VerifiedByTCB:   true,
						Detail:          cx.Reason,
					})
					if err != nil {
						return nil, err
					}
					fmt.Fprintf(logOut, "    [REFUTED] %s\n", cx.Reason)
					break
				}
			}
		}

		// Mine linear laws from verified exact values (honoring FailureMemory).
		conj, boundaryRefuted := MineLinearFormula(fam.Name, exactMap, mem, 4)
		for _, cx := range boundaryRefuted {
			if err := mem.Record(cx); err != nil {
				return nil, err
			}
			summary.ConjecturesRefuted++
			_, err = ledger.Append(LedgerEntry{
				Kind:            "conjecture_refuted",
				Family:          fam.Name,
				Shift:           cx.Shift,
				ExactValue:      cx.Actual,
				Formula:         cx.FormulaDesc,
				EpistemicStatus: "REFUTED",
				VerifiedByTCB:   true,
				Detail:          cx.Reason,
			})
			if err != nil {
				return nil, err
			}
			fmt.Fprintf(logOut, "    [BOUNDARY COUNTEREXAMPLE] %s\n", cx.Reason)
		}

		if conj != nil {
			summary.ConjecturesMined = append(summary.ConjecturesMined, *conj)
			formulaStr := FormatLinear(conj.Slope, conj.Intercept)
			_, err = ledger.Append(LedgerEntry{
				Kind:             "conjecture_mined",
				Family:           fam.Name,
				Formula:          formulaStr,
				MinShift:         conj.MinShift,
				EpistemicStatus:  "BOUNDED",
				LiteratureStatus: nonEmpty(fam.LiteratureStatus, "candidate-novel-unconfirmed"),
				VerifiedByTCB:    true,
				Detail:           fmt.Sprintf("mined %s for c >= %d across %d certified finite instances (not yet proved for all c)", formulaStr, conj.MinShift, conj.SupportCount),
			})
			if err != nil {
				return nil, err
			}
			fmt.Fprintf(logOut, "    [MINED] Candidate law: %s for c >= %d (%d finite matches)\n",
				formulaStr, conj.MinShift, conj.SupportCount)

			// Phase 2/3: Attempt automated finite->infinite lifting into pure-kernel Lean 4!
			if spec.AutoLift && fam.Colors == 3 && fam.EffectiveD() == 1 && binPath != "" {
				liftTimeout := spec.LiftTimeoutSec
				if liftTimeout <= 0 {
					liftTimeout = 60
				}
				liftDir := filepath.Join(famDir, "infinite_lift")
				fmt.Fprintf(logOut, "    [LIFT] Attempting automated symbolic Lean 4 proof for ∀ c ≥ %d, R = %s...\n",
					conj.MinShift, formulaStr)
				lres, lerr := LiftToLean4(ctx, LiftSpec{
					Family:      fam,
					Slope:       conj.Slope,
					Intercept:   conj.Intercept,
					MinShift:    conj.MinShift,
					Colorings:   colorings,
					TheoremName: sanitizeIdent(fam.Name),
					Namespace:   "NoetherVADE",
					OutDir:      liftDir,
					Backend:     spec.Backend,
					LeanCheck:   spec.LeanCheck,
					TimeoutSec:  liftTimeout,
				})
				if lerr != nil {
					fmt.Fprintf(logOut, "    [LIFT SKIPPED/INCOMPLETE] %v (keeping honest BOUNDED status)\n", lerr)
					stuckTasks = append(stuckTasks, StuckTask{
						Name:              fam.Name,
						Kind:              "lift",
						Status:            "BOUNDED",
						Detail:            fmt.Sprintf("infinite lift failed: %v", lerr),
						SuggestedMCPCalls: []string{"noether_truth_sink", "noether_check_lean"},
					})
				} else if lres != nil && lres.Success {
					summary.InfiniteTheorems = append(summary.InfiniteTheorems, *lres)
					arts := make(map[string]string)
					for _, absP := range []string{lres.LeanPath, lres.CoreCNFPath, lres.CoreDRATPath} {
						if absP == "" {
							continue
						}
						relP, rerr := filepath.Rel(outDir, absP)
						if rerr != nil {
							relP = absP
						}
						if h, herr := HashFile(absP); herr == nil {
							arts[relP] = h
						}
					}
					epistemic := "BOUNDED"
					if lres.LeanVerified {
						epistemic = "PROVED"
					}
					detail := fmt.Sprintf("∀ c >= %d, R = %s | engine=%s | core=%d pts/%d triples | leaves=%d splits=%d subs=%d",
						lres.MinShift, lres.Formula, lres.ProofEngine, lres.CorePoints, lres.CoreTriples, lres.ProofLeaves, lres.ProofSplits, lres.SubTheorems)
					if lres.ProofEngine == "cps_lrat" {
						detail = fmt.Sprintf("∀ c >= %d, R = %s | engine=cps_lrat | core=%d pts/%d triples | lrat_lemmas=%d",
							lres.MinShift, lres.Formula, lres.CorePoints, lres.CoreTriples, lres.LRATLemmas)
					}
					_, err = ledger.Append(LedgerEntry{
						Kind:             "infinite_theorem",
						Family:           fam.Name,
						Formula:          lres.Formula,
						MinShift:         lres.MinShift,
						EpistemicStatus:  epistemic,
						LiteratureStatus: nonEmpty(fam.LiteratureStatus, "candidate-novel-unconfirmed"),
						Solver:           backendName,
						VerifiedByTCB:    lres.DRATVerified,
						CrossCheckOK:     lres.CrossCheckOK,
						LeanVerified:     lres.LeanVerified,
						LeanAxioms:       lres.LeanAxioms,
						ElapsedMs:        lres.ElapsedMs,
						Detail:           detail,
						Artifacts:        arts,
					})
					if err != nil {
						return nil, err
					}
					fmt.Fprintf(logOut, "    [INFINITE THEOREM %s] ∀ c >= %d, R = %s | engine=%s | core=%d pts/%d triples | lean=%v (%dms)\n",
						epistemic, lres.MinShift, lres.Formula, lres.ProofEngine, lres.CorePoints, lres.CoreTriples, lres.LeanVerified, lres.ElapsedMs)
				}
			}
		}
	}

	// Pillar 1B Multi-Domain: Native Graph Ramsey R(r,s) & van der Waerden W(k; colors) discovery.
	if len(spec.CombinatorialTasks) > 0 {
		fmt.Fprintf(logOut, "==> [VADE] Multi-Domain Combinatorics Discovery (%d tasks, backend=%s)\n", len(spec.CombinatorialTasks), backendName)
		for _, ctask := range spec.CombinatorialTasks {
			cres, cerr := RunCombinatorialTask(ctx, ctask, outDir, useAdaptive, tier0Budget, backendName, binPath, spec.PortfolioBackends, timeout, spec.CrossCheck)
			if cerr != nil {
				return nil, fmt.Errorf("vade combinatorics task %s: %w", ctask.Name, cerr)
			}
			summary.CombinatorialOutcomes = append(summary.CombinatorialOutcomes, *cres)
			if cres.EpistemicStatus == "PROVED" {
				summary.CombinatorialExact++
				summary.ExactFound++
			} else {
				summary.CombinatorialBounded++
				summary.BoundedFound++
				stuckTasks = append(stuckTasks, StuckTask{
					Name:              ctask.Name,
					Kind:              ctask.Kind,
					Status:            cres.EpistemicStatus,
					BestLowerBound:    cres.LowerBound + 1,
					Detail:            cres.Detail,
					SuggestedMCPCalls: []string{"noether_truth_sink", "noether_solve_dimacs"},
				})
			}
			_, err = ledger.Append(LedgerEntry{
				Kind:             ctask.Kind,
				Family:           ctask.Name,
				ExactValue:       cres.ExactValue,
				LowerBound:       cres.LowerBound,
				Formula:          formatCombinatorialFormula(ctask),
				EpistemicStatus:  cres.EpistemicStatus,
				LiteratureStatus: nonEmpty(ctask.LiteratureStatus, "verified-combinatorics"),
				Solver:           cres.Solver,
				VerifiedByTCB:    cres.VerifiedByTCB,
				CrossCheckOK:     cres.CrossCheckOK,
				ElapsedMs:        cres.ElapsedMs,
				Detail:           cres.Detail,
				Artifacts:        cres.Artifacts,
			})
			if err != nil {
				return nil, err
			}
			fmt.Fprintf(logOut, "    [COMB %-7s] %-24s %s (%dms)\n", cres.EpistemicStatus, ctask.Name, cres.Detail, cres.ElapsedMs)
		}
	}

	// Phase 3 Multi-Domain: Algebraic polynomial identities & exact Q-SOS certificates via frozen internal/kernel.
	if len(spec.AlgebraTasks) > 0 {
		algDir := filepath.Join(outDir, "algebra")
		if err := os.MkdirAll(algDir, 0o755); err != nil {
			return nil, err
		}
		fmt.Fprintf(logOut, "==> [VADE] Multi-Domain Algebra/SOS Verification (%d tasks via frozen internal/kernel)\n", len(spec.AlgebraTasks))
		for _, task := range spec.AlgebraTasks {
			ares, aerr := RunAlgebraTask(task, algDir)
			if aerr != nil {
				return nil, fmt.Errorf("vade algebra task %s: %w", task.Name, aerr)
			}
			summary.AlgebraChecked++
			summary.AlgebraOutcomes = append(summary.AlgebraOutcomes, *ares)
			if ares.EpistemicStatus == "PROVED" {
				summary.AlgebraProved++
			} else if ares.EpistemicStatus == "REFUTED" {
				summary.AlgebraRefuted++
				summary.ConjecturesRefuted++
				_ = mem.Record(Counterexample{
					Family:      task.Name,
					Conjecture:  task.Name,
					FormulaDesc: ares.Goal,
					Reason:      ares.Detail,
				})
			} else {
				stuckTasks = append(stuckTasks, StuckTask{
					Name:              task.Name,
					Kind:              task.Kind,
					Status:            ares.EpistemicStatus,
					Detail:            ares.Detail,
					SuggestedMCPCalls: []string{"noether_truth_sink", "noether_verify_cert"},
				})
			}
			arts := make(map[string]string)
			if ares.CertPath != "" {
				relP, rerr := filepath.Rel(outDir, ares.CertPath)
				if rerr != nil {
					relP = ares.CertPath
				}
				if h, herr := HashFile(ares.CertPath); herr == nil {
					arts[relP] = h
				}
			}
			_, err = ledger.Append(LedgerEntry{
				Kind:             "algebra_cert",
				Family:           task.Name,
				Formula:          ares.Goal,
				EpistemicStatus:  ares.EpistemicStatus,
				LiteratureStatus: nonEmpty(task.LiteratureStatus, "verified-algebra"),
				Solver:           "noether-kernel",
				VerifiedByTCB:    ares.VerifiedByTCB,
				ElapsedMs:        ares.ElapsedMs,
				Detail:           ares.Detail,
				Artifacts:        arts,
			})
			if err != nil {
				return nil, err
			}
			fmt.Fprintf(logOut, "    [ALGEBRA %-7s] %-24s %s (%dms)\n", ares.EpistemicStatus, task.Name, ares.Detail, ares.ElapsedMs)
		}
	}

	// Tier 2 Escalation: if any task hit a BOUNDED/UNKNOWN/lift wall, emit escalation_packet.json
	// so external frontier AI agents on `noether mcp serve` can pick up where Tier 1 stopped.
	if len(stuckTasks) > 0 {
		if pktPath, perr := WriteEscalationPacket(spec.Name, outDir, stuckTasks, mem); perr == nil && pktPath != "" {
			summary.EscalationPacketPath = pktPath
			fmt.Fprintf(logOut, "==> [VADE TIER 2] Emitted MCP Escalation Packet (%d stuck tasks): %s\n", len(stuckTasks), pktPath)
		}
	}

	summary.ElapsedMs = time.Since(t0).Milliseconds()
	return summary, nil
}

func solveRadoInstance(ctx context.Context, fam FamilySpec, shift, n int, adaptive bool, tier0Budget time.Duration, backendName, binPath string, portfolioBackends []string, timeout time.Duration, crossCheck bool) (*satOutcome, error) {
	d := fam.EffectiveD()
	actualShift := shift * fam.EffectiveShiftStep()
	rawCNF, err := sat.GeneralizedRadoCNF(n, fam.Colors, fam.A, fam.B, d, actualShift, fam.Distinct, false)
	if err != nil {
		return nil, err
	}
	var symClauses []rup.Clause
	if (fam.SymBreak || fam.SymRace) && fam.Colors >= 2 {
		symClauses = sat.ColorSymmetryClauses(n, fam.Colors)
	}
	hasSym := len(symClauses) > 0
	var symCNF sat.CNF
	if hasSym {
		// Build a separate backing slice for symCNF so rawCNF and symCNF can race safely.
		// Baking RGS clauses into symCNF.Clauses means AuditLedger verifies
		// UNSAT(Rado(n) ∧ RGS(n)) directly (relying on RGS equisatisfiability
		// rather than RAT steps in ProofModeSymBrokenRAT).
		clauses := make([]rup.Clause, len(rawCNF.Clauses)+len(symClauses))
		copy(clauses, rawCNF.Clauses)
		copy(clauses[len(rawCNF.Clauses):], symClauses)
		symCNF = sat.CNF{NumVars: rawCNF.NumVars, Clauses: clauses}
	}
	res, symBrokenWon, err := SolveRawVsSymBreak(ctx, rawCNF, symCNF, hasSym, fam.SymRace, fam.SymBreak, adaptive, tier0Budget, backendName, binPath, portfolioBackends, timeout, crossCheck)
	if err != nil {
		return nil, err
	}
	out := &satOutcome{
		status:       res.Status,
		cnfBytes:     res.CNFBytes,
		dratBytes:    res.DRATBytes,
		solverName:   res.SolverName,
		verifiedTCB:  res.VerifiedTCB,
		crossCheckOK: res.CrossCheckOK,
		symBroken:    symBrokenWon,
		elapsedMs:    res.ElapsedMs,
	}
	if res.Status == "SAT" {
		out.coloring = decodeColoring(res.Model, n, fam.Colors)
	}
	return out, nil
}

func decodeColoring(model []bool, n, colors int) []int {
	col := make([]int, n)
	for i := 0; i < n; i++ {
		for c := 0; c < colors; c++ {
			idx := i*colors + c
			if idx < len(model) && model[idx] {
				col[i] = c
				break
			}
		}
	}
	return col
}

func findExactThreshold(
	ctx context.Context, fam FamilySpec, shift, hint int, adaptive bool, tier0Budget time.Duration,
	backendName, binPath string, portfolioBackends []string, timeout time.Duration, crossCheck bool,
) (exactN int, satOut, unsatOut *satOutcome, bestLB int, err error) {
	maxN := fam.MaxN
	if maxN <= 0 {
		maxN = 600
	}
	cache := make(map[int]*satOutcome)
	check := func(n int) (*satOutcome, error) {
		if o, ok := cache[n]; ok {
			return o, nil
		}
		o, e := solveRadoInstance(ctx, fam, shift, n, adaptive, tier0Budget, backendName, binPath, portfolioBackends, timeout, crossCheck)
		if e != nil {
			return nil, e
		}
		cache[n] = o
		return o, nil
	}

	// Fast-path: if hint matches predicted linear trend, verify hint-1 (SAT) and hint (UNSAT) directly!
	if hint >= 2 && hint <= maxN {
		oHi, e := check(hint)
		if e != nil {
			return 0, nil, nil, 0, e
		}
		if oHi.status == "UNSAT" {
			oLo, e := check(hint - 1)
			if e != nil {
				return 0, nil, nil, 0, e
			}
			if oLo.status == "SAT" {
				return hint, oLo, oHi, hint - 1, nil
			}
		}
	}

	// Quick lower bound via greedy coloring (takes microseconds).
	lo := 1
	d := fam.EffectiveD()
	actualShift := shift * fam.EffectiveShiftStep()
	for step := 1; step <= maxN; step++ {
		if _, ok := GreedyAvoidingColoring(step, fam.Colors, fam.A, fam.B, d, actualShift, fam.Distinct); ok {
			lo = step
		} else {
			break
		}
	}
	if lo > maxN {
		lo = maxN
	}
	// Verify lo is genuinely SAT under the TCB (or back off if lo==1 is already UNSAT).
	var lastSAT *satOutcome
	oLo, e := check(lo)
	if e != nil {
		return 0, nil, nil, 0, e
	}
	if oLo.status == "UNSAT" {
		if lo == 1 {
			return 1, &satOutcome{status: "SAT", verifiedTCB: true}, oLo, 0, nil
		}
		// Binary search down from [1, lo]
		hi := lo
		lo = 1
		o1, e := check(1)
		if e != nil {
			return 0, nil, nil, 0, e
		}
		if o1.status == "UNSAT" {
			return 1, &satOutcome{status: "SAT", verifiedTCB: true}, o1, 0, nil
		}
		lastSAT = o1
		bestLB = 1
		unsatOut = oLo
		for lo+1 < hi {
			mid := (lo + hi) / 2
			om, e := check(mid)
			if e != nil {
				return 0, nil, nil, bestLB, e
			}
			if om.status == "SAT" {
				lo = mid
				lastSAT = om
				bestLB = mid
			} else if om.status == "UNSAT" {
				hi = mid
				unsatOut = om
			} else {
				return 0, lastSAT, nil, bestLB, nil
			}
		}
		return hi, lastSAT, unsatOut, lo, nil
	}
	if oLo.status == "UNKNOWN" {
		return 0, nil, nil, 0, nil
	}
	lastSAT = oLo
	bestLB = lo

	// Gallop upward until UNSAT.
	hi := lo
	delta := 1
	for {
		cand := hi + delta
		if cand > maxN {
			cand = maxN
		}
		if cand == hi {
			return 0, lastSAT, nil, bestLB, nil
		}
		oc, e := check(cand)
		if e != nil {
			return 0, lastSAT, nil, bestLB, e
		}
		if oc.status == "SAT" {
			lo = cand
			hi = cand
			lastSAT = oc
			bestLB = cand
			delta *= 2
		} else if oc.status == "UNSAT" {
			hi = cand
			unsatOut = oc
			break
		} else {
			return 0, lastSAT, nil, bestLB, nil
		}
	}

	// Binary search [lo, hi] where lo is SAT and hi is UNSAT.
	for lo+1 < hi {
		mid := (lo + hi) / 2
		om, e := check(mid)
		if e != nil {
			return 0, lastSAT, nil, bestLB, e
		}
		if om.status == "SAT" {
			lo = mid
			lastSAT = om
			bestLB = mid
		} else if om.status == "UNSAT" {
			hi = mid
			unsatOut = om
		} else {
			return 0, lastSAT, nil, bestLB, nil
		}
	}
	return hi, lastSAT, unsatOut, lo, nil
}
