package vade

import (
	"crypto/sha256"
	"encoding/hex"
	"fmt"
	"os"
	"path/filepath"
	"regexp"
	"sort"
	"strconv"
	"strings"
	"time"

	"noether/internal/diag"
	"noether/internal/kernel"
)

// AlgebraOutcome summarizes one kernel-verified algebraic proof or refutation.
type AlgebraOutcome struct {
	Name            string `json:"name"`
	Kind            string `json:"kind"`
	Goal            string `json:"goal"`
	EpistemicStatus string `json:"epistemic_status"` // PROVED | REFUTED | UNKNOWN
	VerifiedByTCB   bool   `json:"verified_by_tcb"`
	CertPath        string `json:"cert_path,omitempty"`
	Detail          string `json:"detail"`
	ElapsedMs       int64  `json:"elapsed_ms"`
}

var reIdent = regexp.MustCompile(`[a-zA-Z][a-zA-Z0-9_]*`)

func extractVars(exprs ...string) []string {
	seen := make(map[string]bool)
	for _, e := range exprs {
		for _, tok := range reIdent.FindAllString(e, -1) {
			seen[tok] = true
		}
	}
	vars := make([]string, 0, len(seen))
	for v := range seen {
		vars = append(vars, v)
	}
	sort.Strings(vars)
	return vars
}

func sha256String(s string) string {
	sum := sha256.Sum256([]byte(s))
	return hex.EncodeToString(sum[:])
}

// RunAlgebraTask verifies or refutes an algebraic conjecture strictly through
// Noether's frozen internal/kernel (RulePolyEq or RuleSOS), emitting a
// cert/v1 JSON certificate independently checkable by `bin/noether-verify --cert`.
func RunAlgebraTask(task AlgebraTask, outDir string) (*AlgebraOutcome, error) {
	t0 := time.Now()
	if err := os.MkdirAll(outDir, 0o755); err != nil {
		return nil, fmt.Errorf("vade algebra: mkdir %q: %w", outDir, err)
	}
	span := diag.Span{File: "vade:" + task.Name, Line: 1, Col: 1}
	res := &AlgebraOutcome{
		Name: task.Name,
		Kind: task.Kind,
	}

	switch task.Kind {
	case "poly_eq":
		goal := task.Goal
		if goal == "" {
			goal = fmt.Sprintf("%s == %s", task.LHS, task.RHS)
		}
		res.Goal = goal

		// 1. Attempt exact multivariate polynomial identity proof in frozen internal/kernel.
		ob, err := kernel.NewObligation(sanitizeIdent(task.Name), span, kernel.StatusProved, kernel.RulePolyEq, goal, kernel.PolyEqEvidence{
			LHS: task.LHS,
			RHS: task.RHS,
		})
		if err == nil {
			cert := kernel.FinalizeCert(sha256String(goal), []kernel.Obligation{ob})
			if verr := kernel.Verify(cert); verr == nil {
				certPath := filepath.Join(outDir, sanitizeIdent(task.Name)+".cert.json")
				if werr := kernel.WriteJSON(certPath, cert); werr != nil {
					return nil, werr
				}
				res.EpistemicStatus = "PROVED"
				res.VerifiedByTCB = true
				res.CertPath = certPath
				res.Detail = "exact multivariate polynomial identity verified by internal/kernel (RulePolyEq)"
				res.ElapsedMs = time.Since(t0).Milliseconds()
				return res, nil
			}
		}

		// 2. Identity failed: search small exact integer points to construct a kernel-verified counterexample!
		vars := task.Vars
		if len(vars) == 0 {
			vars = extractVars(task.LHS, task.RHS)
		}
		if wit, ok := findPolyCounterexample(task.LHS, task.RHS, goal, vars, span, sanitizeIdent(task.Name)); ok {
			obRef, err := kernel.NewObligation(sanitizeIdent(task.Name), span, kernel.StatusRefuted, kernel.RulePolyEq, goal, kernel.PolyEqEvidence{
				LHS:     task.LHS,
				RHS:     task.RHS,
				Witness: wit,
			})
			if err == nil {
				cert := kernel.FinalizeCert(sha256String(goal), []kernel.Obligation{obRef})
				if verr := kernel.Verify(cert); verr == nil {
					certPath := filepath.Join(outDir, sanitizeIdent(task.Name)+".cert.json")
					if werr := kernel.WriteJSON(certPath, cert); werr != nil {
						return nil, werr
					}
					res.EpistemicStatus = "REFUTED"
					res.VerifiedByTCB = true
					res.CertPath = certPath
					res.Detail = fmt.Sprintf("refuted by kernel-verified counterexample %v (RulePolyEq)", wit)
					res.ElapsedMs = time.Since(t0).Milliseconds()
					return res, nil
				}
			}
		}

		res.EpistemicStatus = "UNKNOWN"
		res.Detail = "polynomial identity did not hold and no counterexample found in small witness grid"
		res.ElapsedMs = time.Since(t0).Milliseconds()
		return res, nil

	case "sos":
		lb := task.LowerBound
		if strings.TrimSpace(lb) == "" {
			lb = "0"
		}
		goal := task.Goal
		if goal == "" {
			goal = fmt.Sprintf("%s >= %s", task.Poly, lb)
		}
		res.Goal = goal
		terms := make([]kernel.SOSTerm, len(task.SOSTerms))
		for i, st := range task.SOSTerms {
			terms[i] = kernel.SOSTerm{Coeff: st.Coeff, Poly: st.Poly}
		}
		ev := kernel.SOSEvidence{
			Poly:       task.Poly,
			LowerBound: lb,
			Terms:      terms,
			Vars:       task.Vars,
		}
		ob, err := kernel.NewObligation(sanitizeIdent(task.Name), span, kernel.StatusProved, kernel.RuleSOS, goal, ev)
		if err == nil {
			cert := kernel.FinalizeCert(sha256String(goal), []kernel.Obligation{ob})
			if verr := kernel.Verify(cert); verr == nil {
				certPath := filepath.Join(outDir, sanitizeIdent(task.Name)+".cert.json")
				if werr := kernel.WriteJSON(certPath, cert); werr != nil {
					return nil, werr
				}
				res.EpistemicStatus = "PROVED"
				res.VerifiedByTCB = true
				res.CertPath = certPath
				res.Detail = fmt.Sprintf("exact Q-SOS certificate (%d squares) verified by internal/kernel (RuleSOS)", len(terms))
				res.ElapsedMs = time.Since(t0).Milliseconds()
				return res, nil
			} else {
				res.EpistemicStatus = "UNKNOWN"
				res.Detail = fmt.Sprintf("SOS certificate rejected by internal/kernel: %v", verr)
				res.ElapsedMs = time.Since(t0).Milliseconds()
				return res, nil
			}
		}
		res.EpistemicStatus = "UNKNOWN"
		res.Detail = fmt.Sprintf("failed to construct SOS obligation: %v", err)
		res.ElapsedMs = time.Since(t0).Milliseconds()
		return res, nil

	case "sos_synth":
		sr := SynthesizeSOS(task.Poly, task.LowerBound, task.Vars)
		if sr.refuted {
			res.Goal = fmt.Sprintf("%s >= %s", task.Poly, sr.lowerBound.RatString())
			res.EpistemicStatus = "REFUTED"
			res.VerifiedByTCB = true
			res.Detail = sr.reason
			res.ElapsedMs = time.Since(t0).Milliseconds()
			return res, nil
		}
		if sr.found {
			lbStr := sr.lowerBound.RatString()
			goal := task.Goal
			if goal == "" || strings.Contains(strings.ToLower(goal), "auto") {
				goal = fmt.Sprintf("%s >= %s", task.Poly, lbStr)
			}
			res.Goal = goal
			ev := kernel.SOSEvidence{
				Poly:       task.Poly,
				LowerBound: lbStr,
				Terms:      sr.terms,
				Vars:       sr.vars,
			}
			ob, err := kernel.NewObligation(sanitizeIdent(task.Name), span, kernel.StatusProved, kernel.RuleSOS, goal, ev)
			if err == nil {
				cert := kernel.FinalizeCert(sha256String(goal), []kernel.Obligation{ob})
				if verr := kernel.Verify(cert); verr == nil {
					certPath := filepath.Join(outDir, sanitizeIdent(task.Name)+".cert.json")
					if werr := kernel.WriteJSON(certPath, cert); werr != nil {
						return nil, werr
					}
					res.EpistemicStatus = "PROVED"
					res.VerifiedByTCB = true
					res.CertPath = certPath
					res.Detail = fmt.Sprintf("%s; certified by internal/kernel (RuleSOS)", sr.reason)
					res.ElapsedMs = time.Since(t0).Milliseconds()
					return res, nil
				} else {
					res.EpistemicStatus = "UNKNOWN"
					res.Detail = fmt.Sprintf("synthesized SOS rejected by internal/kernel: %v", verr)
					res.ElapsedMs = time.Since(t0).Milliseconds()
					return res, nil
				}
			}
			res.EpistemicStatus = "UNKNOWN"
			res.Detail = fmt.Sprintf("failed to construct synthesized SOS obligation: %v", err)
			res.ElapsedMs = time.Since(t0).Milliseconds()
			return res, nil
		}
		res.Goal = fmt.Sprintf("%s >= %s", task.Poly, task.LowerBound)
		res.EpistemicStatus = "UNKNOWN"
		res.Detail = sr.reason
		res.ElapsedMs = time.Since(t0).Milliseconds()
		return res, nil

	default:
		return nil, fmt.Errorf("vade algebra: unsupported task kind %q", task.Kind)
	}
}

func findPolyCounterexample(lhs, rhs, goal string, vars []string, span diag.Span, id string) (map[string]string, bool) {
	if len(vars) == 0 || len(vars) > 5 {
		return nil, false
	}
	vals := []int{0, 1, 2, -1, 3, -2}
	assign := make([]int, len(vars))
	var dfs func(idx int) (map[string]string, bool)
	dfs = func(idx int) (map[string]string, bool) {
		if idx == len(vars) {
			wit := make(map[string]string, len(vars))
			for i, v := range vars {
				wit[v] = strconv.Itoa(assign[i])
			}
			ob, err := kernel.NewObligation(id, span, kernel.StatusRefuted, kernel.RulePolyEq, goal, kernel.PolyEqEvidence{
				LHS:     lhs,
				RHS:     rhs,
				Witness: wit,
			})
			if err != nil {
				return nil, false
			}
			cert := kernel.FinalizeCert(sha256String(goal), []kernel.Obligation{ob})
			if kernel.Verify(cert) == nil {
				return wit, true
			}
			return nil, false
		}
		for _, v := range vals {
			assign[idx] = v
			if w, ok := dfs(idx + 1); ok {
				return w, true
			}
		}
		return nil, false
	}
	return dfs(0)
}
